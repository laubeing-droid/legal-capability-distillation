import ProgramBehavior411
namespace ProgramEquivalence411
open ProgramBehavior411

def fullEquivalent (p q : Program a) : Prop := ∀ env s, eval env p s = eval env q s

theorem exact_execution_context (p q : Program a) (h : fullEquivalent p q)
    (c : Ctx a b) : fullEquivalent (plug c p) (plug c q) := by
  induction c with
  | hole => exact h
  | binLeft o inner r ih =>
    intro env st
    have hi := ih p q h
    unfold fullEquivalent at hi
    simp only [plug,eval,hi]
  | binRight o l inner ih =>
    intro env st
    have hi := ih p q h
    unfold fullEquivalent at hi
    simp only [plug,eval,hi]
  | storeVal k inner ih =>
    intro env st
    have hi := ih p q h
    unfold fullEquivalent at hi
    simp only [plug,eval,hi]
  | emitVal k inner ih =>
    intro env st
    have hi := ih p q h
    unfold fullEquivalent at hi
    simp only [plug,eval,hi]
  | seqHead inner tail ih =>
    intro env st
    have hi := ih p q h
    unfold fullEquivalent at hi
    simp only [plug,eval,hi]
  | seqTail head inner ih =>
    intro env st
    have hi := ih p q h
    unfold fullEquivalent at hi
    simp only [plug,eval,hi]
  | branchTest inner y n ih =>
    intro env st
    have hi := ih p q h
    unfold fullEquivalent at hi
    simp only [plug,eval,hi]
  | branchYes t inner n ih =>
    intro env st
    have hi := ih p q h
    unfold fullEquivalent at hi
    simp only [plug,eval,hi]
  | branchNo t y inner ih =>
    intro env st
    have hi := ih p q h
    unfold fullEquivalent at hi
    simp only [plug,eval,hi]

theorem full_equality_observational (d : Domain) (p q : Program a)
    (h : fullEquivalent p q) : equivalent d p q := by
  intro b c hc s hs
  exact congrArg observe (exact_execution_context p q h c s.env s.state)

theorem add_zero_execution (p : Program .integer) :
    fullEquivalent p (.bin .add p (.num 0)) := by
  intro env s
  simp only [eval]
  generalize e : eval env p s = r
  cases r with
  | mk result state effects =>
    cases result <;> simp [ProgramBehavior411.bind,ok,applyOp]

theorem distinct_programs_same_class (d : Domain) :
    let p : Program .integer := .num 2
    let q : Program .integer := .bin .add p (.num 0)
    p ≠ q ∧ Quotient.mk (setoid d .integer) p = Quotient.mk (setoid d .integer) q := by
  constructor
  · intro h; cases h
  · exact (quotient_exact _ _ _).mpr (full_equality_observational d _ _ (add_zero_execution (.num 2)))

theorem fail_not_repaired_by_ordinary_matching :
    observe (eval env0 (.input 100) []) ≠
    observe (eval env0 (.num 0) []) ∧
    observe (eval env0 (.fail (.explicit 1) : Program .integer) []) ≠
    observe (eval env0 (.input 100) []) := by decide

theorem versioned_effects_distinct :
    observe (eval {env0 with permit := [7]} (.emit 7 (.num 4)) []) ≠
    observe (eval {env0 with permit := [7],sourceVersion := 8} (.emit 7 (.num 4)) []) := by decide
end ProgramEquivalence411
