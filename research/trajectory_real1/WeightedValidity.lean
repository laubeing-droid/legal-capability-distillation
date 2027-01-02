import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace WeightedValidity
noncomputable section

/-! Rcheck.10.band: real finite weighted event probabilities, independent
authority/role/checklist gate, anchor extraction separate from interval. -/
structure Band where
  low : ℝ
  high : ℝ
 deriving DecidableEq

variable {T : Type} [Fintype T] {Z : Type}

noncomputable def mass (p : T → ℝ) (event : T → Prop) [DecidablePred event] : ℝ :=
  ∑ t, if event t then p t else 0

theorem mass_mono (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (E F : T → Prop) [DecidablePred E] [DecidablePred F]
    (h : ∀ t, E t → F t) : mass p E ≤ mass p F := by
  unfold mass
  apply Finset.sum_le_sum
  intro t _
  by_cases he : E t
  · simp [he,h t he]
  · simp only [he,if_false]
    split <;> simp [hp]

theorem mass_congr (p : T → ℝ) (E F : T → Prop) [DecidablePred E] [DecidablePred F]
    (h : ∀ t, E t ↔ F t) : mass p E = mass p F := by
  unfold mass
  exact Finset.sum_congr rfl (fun t _ => by simp [h t])

theorem probability_mass_bounds (p : T → ℝ) (hp : ∀ t, 0 ≤ p t)
    (hNorm : ∑ t, p t = 1) (event : T → Prop) [DecidablePred event] :
    0 ≤ mass p event ∧ mass p event ≤ 1 := by
  constructor
  · unfold mass
    apply Finset.sum_nonneg
    intro t _
    split
    · exact hp t
    · exact le_rfl
  · have h := mass_mono p hp event (fun _ => True) (fun _ _ => trivial)
    simpa [mass,hNorm] using h

-- The band itself is defined by the independently signed legal rules.
structure ReviewOutput where
  band : Band
  requiredChecklist : Finset Nat
  roleAllowed : Bool
  authorityAllowed : Bool
 deriving DecidableEq

def qualified (required : Finset Nat) (o : ReviewOutput) : Prop :=
  required ⊆ o.requiredChecklist ∧ o.roleAllowed = true ∧ o.authorityAllowed = true

def qualifiedb (required : Finset Nat) (o : ReviewOutput) : Bool :=
  decide (required ⊆ o.requiredChecklist) && o.roleAllowed && o.authorityAllowed

theorem qualified_exact (required : Finset Nat) (o : ReviewOutput) :
    qualifiedb required o = true ↔ qualified required o := by
  simp [qualifiedb,qualified,Bool.and_eq_true]
  tauto

noncomputable def generate (bandFrom : Z → Band) (estimated : Z) (checklist : Finset Nat)
    (role authority : Bool) : ReviewOutput :=
     ⟨bandFrom estimated,checklist,role,authority⟩

noncomputable def correctb (truth : Band) (required : Finset Nat) (o : ReviewOutput) : Bool :=
   decide (o.band=truth) && qualifiedb required o

theorem correct_exact (truth : Band) (required : Finset Nat) (o : ReviewOutput) :
    correctb truth required o = true ↔ o.band = truth ∧ qualified required o := by
  simp [correctb,Bool.and_eq_true,qualified_exact]

noncomputable def studentOK (anchor truth : T → Z) (bandFrom : Z → Band)
  (required checklist : T → Finset Nat) (role auth : T → Bool) (t : T) : Bool :=
  correctb (bandFrom (truth t)) (required t) (generate bandFrom (anchor t) (checklist t) (role t) (auth t))

omit [Fintype T] in
theorem student_accepted_event (anchor truth : T → Z) (bandFrom : Z → Band)
    (required checklist : T → Finset Nat) (role auth : T → Bool) (t : T) :
    studentOK anchor truth bandFrom required checklist role auth t = true ↔
      bandFrom (anchor t)=bandFrom (truth t) ∧ required t ⊆ checklist t ∧ role t=true ∧ auth t=true := by
  rw [studentOK, correct_exact]
  simp [generate,qualified]

noncomputable def studentRate (p : T → ℝ) (anchor truth : T → Z) (bandFrom : Z → Band)
    (required checklist : T → Finset Nat) (role auth : T → Bool) : ℝ :=
  mass p (fun t => studentOK anchor truth bandFrom required checklist role auth t = true)

theorem student_joint_mass (p : T → ℝ) (anchor truth : T → Z) (bandFrom : Z → Band)
    (required checklist : T → Finset Nat) (role auth : T → Bool) :
    studentRate p anchor truth bandFrom required checklist role auth =
       ∑ t, if bandFrom (anchor t)=bandFrom (truth t) ∧
             required t ⊆ checklist t ∧ role t=true ∧ auth t=true then p t else 0 := by
  classical
  unfold studentRate mass
  apply Finset.sum_congr rfl
  intro t _
  simp [student_accepted_event]

theorem anchor_plus_gates_lower_bound [DecidableEq Z]
    (p : T → ℝ) (hp : ∀ t, 0 ≤ p t) (anchor truth : T → Z)
    (bandFrom : Z → Band) (required checklist : T → Finset Nat) (role auth : T → Bool)
    (hgate : ∀ t, anchor t=truth t → required t ⊆ checklist t ∧ role t=true ∧ auth t=true) :
    mass p (fun t => anchor t=truth t) ≤ studentRate p anchor truth bandFrom required checklist role auth := by
  unfold studentRate
  apply mass_mono p hp
  intro t ht
  rw [student_accepted_event]
  exact ⟨congrArg bandFrom ht,hgate t ht⟩

theorem identified_anchor_complete_gate_equality [DecidableEq Z]
    (p : T → ℝ) (anchor truth : T → Z)
    (bandFrom : Z → Band) (required checklist : T → Finset Nat) (role auth : T → Bool)
    (hinj : ∀ t, bandFrom (anchor t)=bandFrom (truth t) → anchor t=truth t)
    (hgate : ∀ t, anchor t=truth t → required t ⊆ checklist t ∧ role t=true ∧ auth t=true) :
    studentRate p anchor truth bandFrom required checklist role auth =
    mass p (fun t => anchor t=truth t) := by
  unfold studentRate
  apply mass_congr
  intro t
  rw [student_accepted_event]
  constructor
  · exact fun h => hinj t h.1
  · exact fun h => ⟨congrArg bandFrom h,hgate t h⟩

inductive Answer where
  | single : ℝ → Answer
  | review : ReviewOutput → Answer

noncomputable def teacherCheck (forbidUnique : Bool) (truth : Band) (required : Finset Nat) :
    Answer → Bool
  | .single v => !forbidUnique && decide (v ∈ Set.Icc truth.low truth.high)
  | .review o => correctb truth required o

theorem forbidden_single_point_teacher_zero (p : T → ℝ) (truth : T → Band)
    (required : T → Finset Nat) (point : T → ℝ) :
    mass p (fun t => teacherCheck true (truth t) (required t) (.single (point t))=true) = 0 := by
  simp [mass,teacherCheck]

theorem strict_superiority_iff_positive_student (p : T → ℝ) (truth : T → Band)
    (required : T → Finset Nat) (point : T → ℝ) (student : ℝ) :
    mass p (fun t => teacherCheck true (truth t) (required t) (.single (point t))=true) < student ↔
    0 < student := by rw [forbidden_single_point_teacher_zero]

noncomputable def sampleBand (n : Nat) : Band := ⟨(n : ℝ),(n : ℝ)+1⟩

theorem correct_anchor_not_sufficient_without_checklist :
    studentOK (fun _ : Unit => 1) (fun _ => 1) sampleBand
      (fun _ => {7}) (fun _ => ∅) (fun _ => true) (fun _ => true) () = false := by
  have h : ¬ ({7} : Finset Nat) ⊆ ∅ := by simp
  simp [studentOK,correctb,generate,qualifiedb,h]

end
end WeightedValidity
