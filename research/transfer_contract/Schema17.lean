import Meaning

namespace Schema17
open Clocked Bridge
open Meaning (Schema Role Place Record Book)

-- This register is supplied independently of the proposed Book.
-- Both endpoint indices refer to slots in the complete ordered schema.
structure Register where
  version : Nat
  window : Nat
  columns : Schema
  required : List Nat
  retained : Schema

def filled (s : Schema) (v : Record) (i : Nat) : Bool :=
  match s[i]?, v[i]? with
  | some a, some z => decide (a = (z.1,z.2.1)) && z.2.2.isSome
  | _,_ => false

def Cell (s : Schema) (v : Record) (i : Nat) : Prop :=
  ∃ (t : Role) (p : Place) (n : Int),
    s[i]? = some (t,p) ∧ v[i]? = some (t,p,some n)

theorem present (s : Schema) (v : Record) (i : Nat) (ok : filled s v i = true) :
    Cell s v i := by
  cases one : s[i]? with
  | none => simp [filled,one] at ok
  | some a =>
    cases two : v[i]? with
    | none => simp [filled,one,two] at ok
    | some z =>
      obtain ⟨t,p,m⟩ := z
      cases m with
      | none => simp [filled,one,two] at ok
      | some n =>
        have e : a = (t,p) := by simpa [filled,one,two] using ok
        exact ⟨t,p,n,one.trans (congrArg some e),two⟩

def linked (r : Register) (v : Record) : Role → Bool
  | .relation i j => filled r.columns v i && filled r.columns v j
  | _ => true

def inspect (r : Register) (v : Record) :=
  r.required.all (filled r.columns v) &&
    r.columns.all (fun z => linked r v z.1)

variable {f : Origin.Image} {J Y : Type}
variable (d : Rig f J) (a : Slice f) (c : Window.Chart f) (b : Book f) (r : Register)

def layout : Prop :=
  r.version = f.version ∧ r.window = c.k ∧
  r.columns ≠ [] ∧ r.required ≠ [] ∧ r.retained ≠ [] ∧
  b.fields = r.columns ∧ b.retain = r.retained

instance : Decidable (layout c b r) := by unfold layout; infer_instance

def check :=
  decide (layout c b r) && r.retained.all (fun z => decide (z ∈ r.columns)) &&
    c.rows.all (fun z => inspect r (Meaning.state c b z))

structure Valid (z : Input f) : Prop where
  aligned : layout c b r
  subset : ∀ h ∈ r.retained, h ∈ r.columns
  populated : ∀ i ∈ r.required, Cell r.columns (Meaning.state c b z) i
  endpoints : ∀ i j p, (Role.relation i j,p) ∈ r.columns →
    Cell r.columns (Meaning.state c b z) i ∧ Cell r.columns (Meaning.state c b z) j

theorem liftRows [DecidableEq J] {g : Panel.Registry f Y} {F E : Int} {x : State f Y}
    (hit : Panel.Hit d a c g F E x) (ok : check c b r = true) :
    Valid c b r x.1 := by
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  obtain ⟨z,m,eq,_,_⟩ := hit.witness
  have seen := ok.2 z m
  have same : Meaning.state c b z = Meaning.state c b x.1 := by
    unfold Meaning.state
    rw [eq,Meaning.visible]
  rw [same] at seen
  simp only [inspect,Bool.and_eq_true,List.all_eq_true] at seen
  refine ⟨ok.1.1,ok.1.2,fun i h => present _ _ i (seen.1 i h),?_⟩
  intro i j p m
  have pair := seen.2 (Role.relation i j,p) m
  simp only [linked,Bool.and_eq_true] at pair
  exact ⟨present _ _ i pair.1,present _ _ j pair.2⟩

end Schema17
