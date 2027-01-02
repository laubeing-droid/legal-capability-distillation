import Std
namespace CapabilitySeparation

/-! A finite, executable syntax and a specific proper-subtree extractor.
No claims about arbitrary neural-network weight decomposition. -/
structure Input where
  due : Nat
  paid : Nat
 deriving DecidableEq

inductive Expr where
  | due
  | paid
  | lit (x : Nat)
  | sub (a b : Expr)
  | bxor (a b : Expr)
 deriving DecidableEq

def eval (x : Input) : Expr → Nat
  | .due => x.due
  | .paid => x.paid
  | .lit n => n
  | .sub a b => eval x a - eval x b
  | .bxor a b => if (eval x a = 0) != (eval x b = 0) then 1 else 0

-- All syntax constructors have a Nat-valued denotation; ill-formed tokens
-- cannot be represented. A proposal may still be absent or incorrect.
def typed : Option Expr → Bool
  | none => false
  | some _ => true

def syntaxCost : Expr → Nat
  | .due | .paid | .lit _ => 1
  | .sub a b | .bxor a b => 1 + syntaxCost a + syntaxCost b

def properSubcircuits : Expr → List Expr
  | .due | .paid | .lit _ => []
  | .sub a b | .bxor a b => a :: b :: (properSubcircuits a ++ properSubcircuits b)

structure Problem where
  candidates : List Input
  truth : Input → Nat

def externalVerify (problem : Problem) (p : Expr) : Bool :=
   problem.candidates.all fun x => decide (eval x p = problem.truth x)

def P1 (proposal : Option Expr) : Prop := typed proposal = true
def P2 (problem : Problem) (proposal : Option Expr) : Prop :=
  match proposal with
  | none => False
  | some p => externalVerify problem p = true

-- Weight extraction is explicit enumeration of actual proper subtrees, not
-- arbitrary generated programs or a premise that extraction is impossible.
def extractable (problem : Problem) (weight : Expr) : List Expr :=
  (properSubcircuits weight).filter fun e =>
    decide (syntaxCost e < syntaxCost weight) && externalVerify problem e

def P3 (problem : Problem) (weight : Expr) : Prop := extractable problem weight ≠ []

def verificationCost (problem : Problem) (p : Expr) : Nat :=
  problem.candidates.length * syntaxCost p

def allCost (problem : Problem) (weight proposal extracted : Expr) (calls : Nat) : Nat :=
  syntaxCost proposal + syntaxCost weight + verificationCost problem proposal +
    verificationCost problem extracted + calls * syntaxCost extracted
def baselineCost (weight : Expr) (calls : Nat) : Nat := calls * syntaxCost weight
def P4 (problem : Problem) (weight proposal extracted : Expr) (calls : Nat) : Prop :=
  allCost problem weight proposal extracted calls < baselineCost weight calls

theorem proposal_typed_of_present (p : Expr) : P1 (some p) := rfl

theorem verifier_exact (problem : Problem) (p : Expr) :
    externalVerify problem p = true ↔ ∀ x, x ∈ problem.candidates → eval x p = problem.truth x := by
  simp [externalVerify, List.all_eq_true]

theorem extraction_sound (problem : Problem) (weight e : Expr) :
    e ∈ extractable problem weight ↔
      e ∈ properSubcircuits weight ∧ syntaxCost e < syntaxCost weight ∧
        ∀ x, x ∈ problem.candidates → eval x e = problem.truth x := by
  simp [extractable, List.mem_filter, Bool.and_eq_true, verifier_exact]

def balanceProblem : Problem := ⟨[⟨100,40⟩],fun x => x.due - x.paid⟩
def omittedReceipt : Expr := .sub .due (.lit 0)

theorem typed_wrong_balance :
    P1 (some omittedReceipt) ∧ ¬ P2 balanceProblem (some omittedReceipt) := by
  unfold P1 P2
  decide +kernel

def xorProblem : Problem :=
   ⟨[⟨0,0⟩,⟨0,1⟩,⟨1,0⟩,⟨1,1⟩],fun x => if (x.due=0) != (x.paid=0) then 1 else 0⟩
def xorWeight : Expr := .bxor .due .paid

theorem xor_enumeration : properSubcircuits xorWeight = [.due,.paid] := rfl

theorem xor_correct_but_no_proper_extraction :
    P2 xorProblem (some xorWeight) ∧ ¬ P3 xorProblem xorWeight := by
  unfold P2 P3
  decide +kernel

-- Stronger finite obstruction: even the total family of unary maps of either
-- axis cannot compute the independently specified XOR table.
theorem left_unary_fails (f : Nat → Nat) :
    ¬ (∀ x, x ∈ xorProblem.candidates → f x.due = xorProblem.truth x) := by
  intro h
  have h0 := h ⟨0,0⟩ (by decide +kernel : (⟨0,0⟩ : Input) ∈ xorProblem.candidates)
  have h1 := h ⟨0,1⟩ (by decide +kernel : (⟨0,1⟩ : Input) ∈ xorProblem.candidates)
  change f 0 = 0 at h0
  change f 0 = 1 at h1
  omega

theorem right_unary_fails (f : Nat → Nat) :
    ¬ (∀ x, x ∈ xorProblem.candidates → f x.paid = xorProblem.truth x) := by
  intro h
  have h0 := h ⟨0,0⟩ (by decide +kernel : (⟨0,0⟩ : Input) ∈ xorProblem.candidates)
  have h1 := h ⟨1,0⟩ (by decide +kernel : (⟨1,0⟩ : Input) ∈ xorProblem.candidates)
  change f 0 = 0 at h0
  change f 0 = 1 at h1
  omega

def keepDue : Problem := ⟨[⟨0,0⟩,⟨2,1⟩],fun x => x.due⟩
def redundantWeight : Expr := .sub .due (.sub .paid .paid)

theorem extracted_wire_is_correct : ∀ x : Input, eval x redundantWeight = eval x .due := by
  intro x
  simp [eval,redundantWeight]

theorem valid_extract_costs_less_per_call :
    .due ∈ extractable keepDue redundantWeight ∧
    syntaxCost Expr.due < syntaxCost redundantWeight := by decide +kernel

theorem valid_proposal_and_extraction_not_total_saving :
    P1 (some Expr.due) ∧ P2 keepDue (some Expr.due) ∧ P3 keepDue redundantWeight ∧
    ¬ P4 keepDue redundantWeight Expr.due Expr.due 1 := by
  unfold P1 P2 P3 P4
  decide +kernel

theorem explicit_accounting_witness :
    allCost keepDue redundantWeight Expr.due Expr.due 1 = 11 ∧
    baselineCost redundantWeight 1 = 5 := by decide +kernel

end CapabilitySeparation
