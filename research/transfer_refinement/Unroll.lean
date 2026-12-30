import Heads

namespace Unroll
variable {I J : Type}

-- Generate a symbolic circuit for the right (requantized) cache. A range
-- check on multipliers and numerators replaces any output equality test.
inductive Term (I : Type) where
  | atom (e : Teacher.Expr I)
  | add (u v : Term I)
  | sub (u v : Term I)
  | mul (u v : Term I)
  | div (d : Int) (u : Term I)

open Term

def lit (k : Int) : Term I := atom (.bias (fun _ => k))

def val (x : I → Int) : Term I → Int
  | atom e => Teacher.eval true x e
  | add u v => val x u + val x v
  | sub u v => val x u - val x v
  | mul u v => val x u * val x v
  | div d u => Delta.nearest d (val x u)

def box (m : Nat) (a : Int) := -(m:Int) ≤ a ∧ a ≤ (m:Int)

def room (m : Nat) (x : I → Int) : Term I → Prop
  | atom _ => True
  | add u v | sub u v => room m x u ∧ room m x v
  | mul u v => room m x u ∧ room m x v ∧ box m (val x u) ∧ box m (val x v)
  | div _ u => room m x u ∧ box m (val x u)

def emit (i : I) (m : Nat) : Term I → Teacher.Expr I
  | atom e => e
  | add u v => .sum (emit i m u) (emit i m v)
  | sub u v => .sum (emit i m u) (.scale (fun _ => -1) (emit i m v))
  | mul u v => .product m m (emit i m u) (emit i m v)
  | div d u => Wiring.substExpr (fun _ => emit i m u)
      (Stair.lower i (Delta.nearest d) (-(m:Int)) (m+m))

private theorem free (m : Nat) (a : Int) (h : box m a) : Teacher.clamp m a = a := by
  unfold box at h
  unfold Teacher.clamp
  split <;> (try split) <;> omega

theorem execute (i : I) (m : Nat) (x : I → Int) (u : Term I) (h : room m x u) :
    Teacher.eval true x (emit i m u) = val x u := by
  induction u with
  | atom _ => rfl
  | add u v a b =>
    rw [room] at h
    simp only [emit,Teacher.eval,val,a h.1,b h.2]
  | sub u v a b =>
    rw [room] at h
    simp only [emit,Teacher.eval,val,a h.1,b h.2,Int.neg_mul,Int.one_mul]
    omega
  | mul u v a b =>
    rw [room] at h
    simp only [emit,Teacher.eval,val,a h.1,b h.2.1,free _ _ h.2.2.1,free _ _ h.2.2.2]
  | div d u ih =>
    rw [room] at h
    have lim := h.2
    unfold box at lim
    rw [emit,val,Wiring.substitution x _ (fun _ => val x u) (fun _ => ih h.1)]
    rw [Stair.saturating i (Delta.nearest d) (-(m:Int)) (m+m) (fun _ => val x u) lim.1]
    exact congrArg (Delta.nearest d) (by omega)

def inner : List J → (J → Term I) → (J → Teacher.Expr I) → Term I
  | [], _, _ => lit 0
  | j :: js, u, k => add (mul (u j) (atom (k j))) (inner js u k)

theorem innerValue (x : I → Int) (js : List J) (v : J → Term I) (k : J → Teacher.Expr I) :
    val x (inner js v k) = Delta.dot js (fun j => val x (v j)) (fun j => Teacher.eval true x (k j)) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [inner,val,Delta.dot,ih]

variable (t : Kernel.Tape I J)

def one (a : Kernel.Tick I J) (v : J → Term I) (j : J) : Term I :=
  let f := a.side false
  let k := atom (f.key j)
  let b := atom f.write
  let d := t.H*t.U*t.U
  let old := sub (mul (lit d) (v j)) (mul (mul b (inner t.sites v f.key)) k)
  let write := mul (mul (mul (mul (lit t.T) b) (lit t.U)) k) (atom f.value)
  div (t.T*d) (add (mul (atom f.decay) old) write)

def unfoldTicks : List (Kernel.Tick I J) → (J → Term I) → (J → Term I)
  | [], v => v
  | a :: as, v => unfoldTicks as (one t a v)

theorem stepValue (x : I → Int) (a : Kernel.Tick I J) (v : J → Term I) (j : J) :
    val x (one t a v j) =
      Delta.update t.sites (Kernel.tick t x a) false (fun i => val x (v i)) j := by
  simp only [one,val,innerValue]
  rfl

theorem history (x : I → Int) (as : List (Kernel.Tick I J)) (v : J → Term I) :
    (fun j => val x (unfoldTicks t as v j)) =
      Delta.scan t.sites false (as.map (Kernel.tick t x)) (fun j => val x (v j)) := by
  induction as generalizing v with
  | nil => rfl
  | cons a as ih =>
    simp only [unfoldTicks,List.map_cons,Delta.scan]
    rw [ih (one t a v)]
    simp only [stepValue]

def formula := div t.den (add
  (inner t.sites (unfoldTicks t t.steps (fun _ => lit 0)) (t.readout false)) (lit 0))

theorem exactPort (i : I) (m : Nat) (x : I → Int) (h : room m x (formula t)) :
    Delta.response (Kernel.run t x) false =
      Teacher.eval true x (emit i m (formula t)) := by
  rw [execute i m x _ h]
  simp only [formula,val,innerValue,history]
  rfl

end Unroll
