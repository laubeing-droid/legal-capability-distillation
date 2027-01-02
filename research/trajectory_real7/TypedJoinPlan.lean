import TypedBagJoin
open scoped BigOperators
namespace TypedJoinPlan
open TypedFactor TypedBagJoin
variable {n : Nat} (D : Vertex n→Type) [∀ i,Fintype (D i)] [∀ i,DecidableEq (D i)]

/-- Explicit staged bag plan. The retained separator can only be a
subset of the current joined scope. A legal variable-elimination plan
does not reintroduce an eliminated identity as a new free variable;
the plan is supplied from the existing elimination order/condition. -/
inductive Plan (D : Vertex n→Type) : Finset (Vertex n)→Finset (Vertex n)→Type
  | done (S) : Plan D S S
  | step {S T U V} (right : Finset (BagRow D T)) (keep : U⊆S∪T) (tail : Plan D U V) :
      Plan D S V

def runPlan {S V : Finset (Vertex n)} (A : Finset (BagRow D S)) :
    Plan D S V → Finset (BagRow D V)
  | .done _=>A
  | .step right keep tail=>runPlan (project D keep (join D A right)) tail

def relation {S V : Finset (Vertex n)} (P : BagRow D S→Prop) :
    Plan D S V → BagRow D V→Prop
  | .done _=>P
  | .step R keep tail=>relation
      (fun u=>∃ q, P (restrict D Finset.subset_union_left q) ∧
        restrict D Finset.subset_union_right q∈R ∧ restrict D keep q=u) tail

theorem plan_exact {S V : Finset (Vertex n)} (A : Finset (BagRow D S)) (plan : Plan D S V)
    (P : BagRow D S→Prop) (h : ∀ r,r∈A↔P r) (r : BagRow D V) :
    r∈runPlan D A plan ↔ relation D P plan r := by
  induction plan with
  | done => exact h r
  | step R keep tail ih =>
    apply ih
    intro u
    rw [joined_elimination_exact]
    constructor
    · rintro ⟨q,hq,hr,he⟩
      exact ⟨q,(h _).mp hq,hr,he⟩
    · rintro ⟨q,hq,hr,he⟩
      exact ⟨q,(h _).mpr hq,hr,he⟩

/-- Work trace generated using the actual intermediate tables. No bound
on a decomposition is asserted independent of actual separator size. -/
def stageCosts {S V : Finset (Vertex n)} (A : Finset (BagRow D S)) :
    Plan D S V→List Nat
  | .done _=>[]
  | @Plan.step _ _ _ _ U _ R keep tail=>
    let J:=join D A R
    let next:=project D keep J
    (joinBudget D A R+projectBudget D (T:=U) J)::stageCosts next tail

def totalCost {S V : Finset (Vertex n)} (A : Finset (BagRow D S)) (plan : Plan D S V) : Nat :=
  (stageCosts D A plan).sum

theorem stage_cost_add {S T U V : Finset (Vertex n)}
    (A : Finset (BagRow D S)) (R : Finset (BagRow D T)) (keep : U⊆S∪T) (tail : Plan D U V) :
    totalCost D A (.step R keep tail)=
      joinBudget D A R + projectBudget D (T:=U) (join D A R)+
      totalCost D (project D keep (join D A R)) tail := by simp [totalCost,stageCosts]

theorem stage_cost_upper {S T U V : Finset (Vertex n)}
    (A : Finset (BagRow D S)) (R : Finset (BagRow D T)) (keep : U⊆S∪T) (tail : Plan D U V) :
    totalCost D A (.step R keep tail)≤
      let v:=∏ p∈S∪T,Fintype.card (D p)
      joinBudget D A R+v*U.card+v*v*U.card+
      totalCost D (project D keep (join D A R)) tail := by
  rw [stage_cost_add]
  exact Nat.add_le_add_right (join_stage_budget_bound D keep A R) _

end TypedJoinPlan
