import Binary

namespace Gate
inductive Op where
  | add | sub | mul | round | rect | clip
  deriving DecidableEq

def plain (a b : Int) : Op → Int
  | .add => a+b
  | .sub => a-b
  | .mul => a*b
  | .round => Delta.nearest a b
  | .rect => Program.act true a
  | .clip => Teacher.clamp a.toNat b

def body (w : Nat) (a b : Int) : Op → Option Int
  | .add => some (a+b)
  | .sub => some (a-b)
  | .mul => some (Binary.mul w a b)
  | .round => if 0 < a then some (Binary.nearest w a b) else none
  | .rect => some (Program.act true a)
  | .clip => if 0 ≤ a then some (Binary.clip a.toNat b) else none

def applyOp (w : Nat) (op : Op) (a b : Int) : Option Int := do
  let u ← Binary.narrow w a
  let v ← Binary.narrow w b
  let n ← body w u v op
  Binary.narrow w n

def fits (w : Nat) (v : Int) := -(2^w:Int) < v ∧ v < (2^w:Int)

theorem executed {w : Nat} {op : Op} {a b v : Int} (h : applyOp w op a b = some v) :
    v = plain a b op ∧ fits w a ∧ fits w b ∧ fits w v := by
  unfold applyOp at h
  cases u : Binary.narrow w a with
  | none => simp [u] at h
  | some x =>
    cases t : Binary.narrow w b with
    | none => simp [u,t] at h
    | some y =>
      have ha := (Binary.noWrap _ _ _).mp u
      have hb := (Binary.noWrap _ _ _).mp t
      have ex := ha.1
      have ey := hb.1
      subst x y
      cases e : body w a b op with
      | none => simp [u,t,e] at h
      | some r =>
        have n : Binary.narrow w r = some v := by simpa [u,t,e] using h
        obtain ⟨rfl,hv⟩ := (Binary.noWrap _ _ _).mp n
        refine ⟨?_,ha.2,hb.2,hv⟩
        cases op with
        | mul => simpa [body,plain,Binary.mul_eq w a b ha.2 hb.2] using e.symm
        | round =>
          by_cases pos : 0 < a
          · simpa [body,plain,pos,Binary.nearest_eq w a b ⟨pos,ha.2.2⟩ hb.2] using e.symm
          · simp [body,pos] at e
        | clip =>
          by_cases pos : 0 ≤ a
          · simpa [body,plain,pos,Binary.clip_eq] using e.symm
          · simp [body,pos] at e
        | _ => simpa [body,plain] using e.symm

/- Local pure expressions. Shared registers are read once by the outer
   evaluator and supplied as leaves. The counter charges every occurrence
   in an unshared expression, including operand checks. -/
inductive Expr where
  | lit (n : Int)
  | bin (op : Op) (a b : Expr)

def value : Expr → Int
  | .lit a => a
  | .bin op a b => plain (value a) (value b) op

def size : Expr → Nat
  | .lit _ => 1
  | .bin _ a b => size a + size b + 1

def run (w : Nat) : Expr → Option (Int × Nat)
  | .lit a => (Binary.narrow w a).map (fun r => (r,1))
  | .bin op a b => do
    let u ← run w a
    let v ← run w b
    let z ← applyOp w op u.1 v.1
    pure (z,u.2+v.2+1)

def safe (w : Nat) : Expr → Prop
  | .lit n => fits w n
  | .bin op a b => safe w a ∧ safe w b ∧ fits w (plain (value a) (value b) op)

theorem measured (w : Nat) (e : Expr) {p : Int × Nat} (h : run w e = some p) :
    p = (value e,size e) ∧ safe w e := by
  induction e generalizing p with
  | lit x =>
    cases he : Binary.narrow w x with
    | none => simp [run,he] at h
    | some y =>
      obtain ⟨eq,ok⟩ := (Binary.noWrap _ _ _).mp he
      subst y
      exact ⟨by simpa [run,he,value,size] using h.symm,ok⟩
  | bin op a b ia ib =>
    cases ha : run w a with
    | none => simp [run,ha] at h
    | some u =>
      cases hb : run w b with
      | none => simp [run,ha,hb] at h
      | some v =>
        obtain ⟨rfl,sa⟩ := ia ha
        obtain ⟨rfl,sb⟩ := ib hb
        cases hc : applyOp w op (value a) (value b) with
        | none => simp [run,ha,hb,hc] at h
        | some z =>
          have q := executed hc
          rw [q.1] at hc
          exact ⟨by simpa [run,ha,hb,hc,value,size] using h.symm,
            sa,sb,by rw [← q.1]; exact q.2.2.2⟩

end Gate
