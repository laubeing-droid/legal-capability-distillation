import Synth18
import Graph18

namespace Extract18
open Cell18 Graph18

-- A frozen primitive and its precision request. No candidate coefficient,
-- business label, input packet, goal trajectory or future receipt.
structure Request where
  op : Atom
  left : Box
  right : Box
  defect : Nat
  stepPred : Nat
  segments : Nat

abbrev Net := List (Node Request)
variable {X : Type} (m : Sem X) (lift : Int → X) (scalePred : Nat)

-- Evaluate only the source scalar primitive at knots of its own interval.
def sample (op : Atom) (x : Int) :=
  m.project (m.atom op (lift x) (lift 0))

def heights (t : Request) :=
  (List.range t.segments).map (fun i => sample m lift t.op
    (Synth18.node (den t.stepPred) t.left.lo (i+1)))

def spline (t : Request) :=
  Synth18.compile t.stepPred t.left.lo (sample m lift t.op t.left.lo) (heights m lift t)

def build (t : Request) : Code :=
  match t.op with
  | .copy => .copy
  | .add => .add
  | .sub => .sub
  | .mul => .product scalePred
  | .rect => .rect
  | .weight i => .constant (sample m lift (.weight i) 0)
  | _ => spline m lift t

def rule (t : Request) : Rule :=
  ⟨t.op,build m lift scalePred t,t.left,t.right,t.defect⟩

def compile (l : Net) := l.map (mapOp (rule m lift scalePred))
def original (l : Net) := l.map (mapOp Request.op)

-- No input-dependent recomposition. The original projection is recovered
-- before any execution. A span of k intervals is compiled to k hinges.
theorem projection (l : Net) :
    source (compile m lift scalePred l) = original l := by
  induction l with
  | nil => rfl
  | cons n l ih =>
    change _ :: source (compile m lift scalePred l) = _ :: original l
    rw [ih]
    rfl

theorem synthesis (t : Request) :
    (heights m lift t).length = t.segments ∧
    Synth18.Exact t.stepPred t.left.lo (sample m lift t.op t.left.lo) (heights m lift t) :=
  ⟨by simp [heights],Synth18.synthesis _ _ _ _⟩

def calls (t : Request) : Nat :=
  match t.op with
  | .add | .sub | .mul | .rect | .copy => 0
  | .weight _ => 1
  | _ => t.segments + 1

def count : Code → Nat
  | .line _ _ l => l.length
  | _ => 0

theorem capacity (l : Net) :
    ((lower (compile m lift scalePred l)).map (fun n => count n.op)).sum ≤
      (l.map (fun n => calls n.op)).sum := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons n l ih =>
    simp only [lower,compile,List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    change count (build m lift scalePred n.op) ≤ calls n.op
    have h := (synthesis m lift n.op).2.width
    rw [(synthesis m lift n.op).1] at h
    unfold build calls
    cases n.op.op <;> simp [count,spline,Synth18.compile,h]

end Extract18
