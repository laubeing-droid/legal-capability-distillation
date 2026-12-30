import Recheck17

namespace Rescue18
open Repair Journeys Interfaces Evolution
variable {X I O K : Type} [DecidableEq I] [DecidableEq O]
variable (d : Finite.Data X I O K)

inductive Mode where
  | independent | assisted | hold
  deriving DecidableEq

-- The same policy must pass on every possible initial world. No live effects.
def passes (π : Controller X I) (n : Nat) :=
  !d.initial.isEmpty && d.initial.all (Repair.test d π n d.initial)

variable (candidate teacher : Controller X I) (allow : Bool) (n : Nat)

-- allow grants fallback only. Test the teacher only in that branch.
def classify : Mode :=
  if passes d candidate n then .independent
  else if allow then
    if passes d teacher n then .assisted else .hold
  else .hold

def Safe (π : Controller X I) (fuel : Nat) : Prop :=
  d.initial.isEmpty = false ∧
  ∀ x ∈ d.initial,
    (∃ r, r ∈ traces d π fuel d.initial x) ∧
    ∀ r ∈ traces d π fuel d.initial x, r ∈ collect d fuel d.initial x

theorem checked (π : Controller X I) (fuel : Nat) (go : passes d π fuel = true) :
    Safe d π fuel := by
  simp only [passes,Bool.and_eq_true,Bool.not_eq_true',List.all_eq_true] at go
  exact ⟨go.1,fun x hx => feasible d π fuel d.initial x (go.2 x hx)⟩

-- No condition on the other controller, no agreement with a teacher output.
theorem terminalGoal (π : Controller X I) (fuel : Nat) (h : Safe d π fuel)
    {Z : Type} (q : Flow.Job X Z I O K) (link : Finite.Link d q)
    (u : Interfaces.Task X K) (verify : Verifier q u) (keep : conserved q u)
    (x : X) (hx : x ∈ d.initial) :
    ∀ t l z, (t,l,z) ∈ traces d π fuel d.initial x →
      Done q fuel q.start x t (Finite.view l) z ∧ met u z ∧
      (∀ j, u.required x j → u.holds z j) ∧
      t.length ≤ fuel ∧ Regression.fees q x t ≤ t.length*q.ceiling := by
  intro t l z mem
  have path := Journeys.sound d q link fuel d.initial x t l z ((h.2 x hx).2 _ mem)
  have start : Finite.view d.initial x := hx
  rw [link.initial] at path start
  obtain ⟨_,goal,retained,len⟩ := Journeys.terminal q path verify keep start
  exact ⟨path,goal,retained,len,Regression.bill q path start⟩

structure Guarantee : Prop where
  own : classify d candidate teacher allow n = .independent ↔ passes d candidate n = true
  aid : classify d candidate teacher allow n = .assisted ↔
    passes d candidate n = false ∧ allow = true ∧ passes d teacher n = true
  stop : classify d candidate teacher allow n = .hold ↔
    passes d candidate n = false ∧ (allow = false ∨ passes d teacher n = false)
  autonomous : classify d candidate teacher allow n = .independent → Safe d candidate n
  backed : classify d candidate teacher allow n = .assisted → Safe d teacher n
  noAccess : allow = false → ∀ other,
    classify d candidate teacher allow n = classify d candidate other allow n
  empty : d.initial.isEmpty = true → classify d candidate teacher allow n = .hold
  contrast : passes d teacher n = false → passes d candidate n = true →
    classify d candidate teacher allow n = .independent ∧ candidate ≠ teacher

theorem authority : Guarantee d candidate teacher allow n := by
  have own : classify d candidate teacher allow n = .independent ↔
      passes d candidate n = true := by
    unfold classify
    cases passes d candidate n <;> cases allow <;> cases passes d teacher n <;> decide
  have aid : classify d candidate teacher allow n = .assisted ↔
      passes d candidate n = false ∧ allow = true ∧ passes d teacher n = true := by
    unfold classify
    cases passes d candidate n <;> cases allow <;> cases passes d teacher n <;> decide
  refine ⟨own,aid,?_,fun yes => checked d candidate n (own.mp yes),
    fun yes => checked d teacher n (aid.mp yes).2.2,?_,?_,?_⟩
  · unfold classify
    cases passes d candidate n <;> cases allow <;> cases passes d teacher n <;> decide
  · intro no other
    simp [classify,no]
  · intro none
    simp [classify,passes,none]
  · intro miss win
    refine ⟨own.mpr win,?_⟩
    intro eq
    rw [eq,miss] at win
    contradiction

-- A real obligation is open, yet the reference stops at the first decision.
-- No hypothesis about a failed test result is needed here.
theorem premature (openGoal : Finite.valid d d.initial = false)
    (stops : teacher d.initial = none) (win : passes d candidate (n+1) = true) :
    passes d teacher (n+1) = false ∧
    classify d candidate teacher allow (n+1) = .independent ∧ candidate ≠ teacher := by
  have miss : passes d teacher (n+1) = false := by
    apply Bool.eq_false_iff.mpr
    intro passed
    simp only [passes,Bool.and_eq_true,List.all_eq_true] at passed
    cases eq : d.initial with
    | nil => simp [eq] at passed
    | cons x l =>
      have mem : x ∈ d.initial := by simp [eq]
      have test := passed.2 x mem
      simp [Repair.test,stops,openGoal] at test
  exact ⟨miss,(authority d candidate teacher allow (n+1)).contrast miss win⟩

end Rescue18
