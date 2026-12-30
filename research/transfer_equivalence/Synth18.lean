import Cell18

namespace Synth18
open Cell18 LegalAnonymizer.Spec.DistillationBound

-- Integer abscissae with positive common spacing. Heights come from
-- an independently certified scalar primitive, never from task responses.
def node (d : Int) (a : Int) : Nat → Int
  | 0 => a
  | n+1 => node d (a+d) n

def last (z : Int) : List Int → Int
  | [] => z
  | y::ys => last y ys

-- p is the preceding height increment. The first increment is measured
-- from zero slope. The denominator d is shared by every interval.
def knots (d a z p : Int) : List Int → Knots
  | [] => []
  | y::ys => (a,y-z-p) :: knots d (a+d) y (y-z) ys

def compile (n : Nat) (a z : Int) (ys : List Int) : Code :=
  .line n (den n * z) (knots (den n) a z 0 ys)

theorem count (d a z p : Int) (ys : List Int) :
    (knots d a z p ys).length = ys.length := by
  induction ys generalizing a z p with
  | nil => rfl
  | cons y ys ih => rw [knots,List.length_cons,List.length_cons,ih]

theorem budget (d a z p B : Int) (ys : List Int) (hz : iabs z ≤ B)
    (hp : iabs p ≤ 2*B) (all : ∀ y ∈ ys, iabs y ≤ B) :
    variation (knots d a z p ys) ≤ (ys.length : Int)*(4*B) := by
  induction ys generalizing a z p with
  | nil => simp [knots,variation]
  | cons y ys ih =>
    have hy := all y List.mem_cons_self
    have b := (iabs_le_iff _ _).mp hy
    have e := (iabs_le_iff _ _).mp hz
    have s := (iabs_le_iff _ _).mp hp
    have gain : iabs (y-z) ≤ 2*B := (iabs_le_iff _ _).mpr (by omega)
    have w : iabs (y-z-p) ≤ 4*B := (iabs_le_iff _ _).mpr (by omega)
    have tail := ih (a+d) y (y-z) hy gain (fun u h => all u (List.mem_cons_of_mem _ h))
    rw [knots,variation,List.length_cons,
      show ((ys.length+1 : Nat) : Int) = (ys.length : Int) + 1 by omega,Int.add_mul,Int.one_mul]
    omega

private theorem forward (d a : Int) (n : Nat) (hd : 0 < d) : a ≤ node d a n := by
  induction n generalizing a with
  | zero => exact Int.le_refl _
  | succ n ih =>
    rw [node]
    exact Int.le_trans (by omega : a ≤ a+d) (ih _)

private theorem inactive (d a z p x : Int) (ys : List Int) (hd : 0 < d) (h : x ≤ a) :
    pieces x (knots d a z p ys) = 0 := by
  induction ys generalizing a z p with
  | nil => rfl
  | cons y ys ih =>
    have stop : Program.act true (x-a) = 0 := by
      simp only [Program.act,Controlled.relu,if_true]
      split <;> omega
    rw [knots,pieces,stop,Int.mul_zero,Int.zero_add]
    exact ih _ _ _ (by omega)

private def raw (d a z p : Int) (ys : List Int) (x : Int) :=
  d*z + p*(x-a) + pieces x (knots d a z p ys)

private theorem step (d a z p y x : Int) (ys : List Int) (h : a ≤ x) :
    raw d a z p (y::ys) x = raw d (a+d) y (y-z) ys x := by
  have active : Program.act true (x-a) = x-a := by
    simp only [Program.act,Controlled.relu,if_true]
    split <;> omega
  rw [raw,knots,pieces,active,raw]
  rw [show x-(a+d) = x-a-d by omega,Int.sub_mul (y-z) p,
    Int.mul_sub (y-z) (x-a) d,Int.mul_comm (y-z) d,Int.mul_sub d y z]
  omega

private theorem atNode (d a z p : Int) (l tail : List Int) (hd : 0 < d) :
    raw d a z p (l ++ tail) (node d a l.length) = d * last z l := by
  induction l generalizing a z p with
  | nil =>
    simp only [List.nil_append,List.length_nil,node,last,raw,Int.sub_self,Int.mul_zero,
      inactive d a z p a tail hd (Int.le_refl a),Int.add_zero]
  | cons y l ih =>
    rw [List.cons_append,List.length_cons,node,last]
    have go := forward d (a+d) l.length hd
    rw [step d a z p y (node d (a+d) l.length) (l ++ tail) (by omega)]
    exact ih _ _ _

private theorem onCell (d a z p : Int) (l : List Int) (y : Int) (tail : List Int)
    (t : Int) (hd : 0 < d) (lo : 0 ≤ t) (hi : t ≤ d) :
    raw d a z p (l ++ y::tail) (node d a l.length + t) =
      d * last z l + (y-last z l)*t := by
  induction l generalizing a z p with
  | nil =>
    rw [List.nil_append,List.length_nil,node,last,step d a z p y (a+t) tail (by omega),raw,
      inactive d (a+d) y (y-z) (a+t) tail hd (by omega),Int.add_zero]
    rw [show a+t-(a+d) = t-d by omega,Int.mul_sub (y-z) t d,
      Int.mul_comm (y-z) d,Int.mul_sub d y z]
    omega
  | cons w l ih =>
    rw [List.cons_append,List.length_cons,node,last]
    have go := forward d (a+d) l.length hd
    rw [step d a z p w (node d (a+d) l.length + t) (l ++ y::tail) (by omega)]
    exact ih _ _ _

theorem grid (n : Nat) (a z : Int) (l tail : List Int) (other : Int) :
    run (node (den n) a l.length) other (compile n a z (l ++ tail)) = last z l := by
  have pos : 0 < den n := by unfold den; omega
  have h := atNode (den n) a z 0 l tail pos
  simp only [raw,Int.zero_mul,Int.add_zero] at h
  rw [compile,run,h,Interval.exactScale _ _ pos]

theorem segment (n : Nat) (a z : Int) (l : List Int) (y : Int) (tail : List Int)
    (t other : Int) (lo : 0 ≤ t) (hi : t ≤ den n) :
    run (node (den n) a l.length + t) other (compile n a z (l ++ y::tail)) =
      Delta.nearest (den n) (den n * last z l + (y-last z l)*t) := by
  have h := onCell (den n) a z 0 l y tail t (by unfold den; omega) lo hi
  simp only [raw,Int.zero_mul,Int.add_zero] at h
  rw [compile,run,h]

structure Exact (n : Nat) (a z : Int) (ys : List Int) : Prop where
  width : (knots (den n) a z 0 ys).length = ys.length
  variationBound : ∀ B, iabs z ≤ B → (∀ y ∈ ys, iabs y ≤ B) →
    variation (knots (den n) a z 0 ys) ≤ (ys.length : Int)*(4*B)
  endpoints : ∀ l tail : List Int, ys = l ++ tail → ∀ other,
    run (node (den n) a l.length) other (compile n a z ys) = last z l
  between : ∀ (l : List Int) (y : Int) (tail : List Int), ys = l ++ y::tail →
    ∀ t other, 0 ≤ t → t ≤ den n →
      run (node (den n) a l.length + t) other (compile n a z ys) =
        Delta.nearest (den n) (den n * last z l + (y-last z l)*t)

theorem synthesis (n : Nat) (a z : Int) (ys : List Int) : Exact n a z ys := by
  refine ⟨count _ _ _ _ _,?_,?_,?_⟩
  · intro B hz hs
    have h := iabs_nonneg z
    have hh : iabs 0 = 0 := by decide
    exact budget (den n) a z 0 B ys hz (by omega) hs
  · intro l tail eq other
    rw [eq]
    exact grid _ _ _ _ _ _
  · intro l y tail eq t other lo hi
    rw [eq]
    exact segment _ _ _ _ _ _ _ _ lo hi

end Synth18
