import Std
namespace FiniteOrderPreservation
def accepted {C : Type} (validate : C → Bool) (xs : List C) := xs.filter validate

theorem exhaustive_order_invariant {C : Type} (validate : C → Bool)
    (xs ys : List C) (perm : xs.Perm ys) :
    (accepted validate xs).Perm (accepted validate ys) := perm.filter validate

theorem exhaustive_accepts_exactly {C : Type} (validate : C → Bool) (xs : List C) (c : C) :
    c ∈ accepted validate xs ↔ c ∈ xs ∧ validate c = true := by simp [accepted]

structure Result (C : Type) where
  successes : List C
  unexplored : List C

def run {C : Type} (validate : C → Bool) (budget : Nat) (xs : List C) : Result C :=
  ⟨accepted validate (xs.take budget),xs.drop budget⟩

def complete {C : Type} (r : Result C) : Bool := r.unexplored.isEmpty

theorem actual_seen_correct {C : Type} (validate : C → Bool) (budget : Nat) (xs : List C) (c : C) :
    c ∈ (run validate budget xs).successes ↔
      c ∈ xs.take budget ∧ validate c = true := by simp [run,accepted]

theorem complete_iff {C : Type} (validate : C → Bool) (budget : Nat) (xs : List C) :
    complete (run validate budget xs) = true ↔ xs.length ≤ budget := by
  simp [complete,run,List.drop_eq_nil_iff]

theorem complete_same_members {C : Type} (validate : C → Bool) (budget : Nat)
    (xs : List C) (h : xs.length ≤ budget) :
    (run validate budget xs).successes = accepted validate xs := by
  simp [run, List.take_of_length_le h]

theorem budget_truncation_counterexample :
    let check : Nat → Bool := fun c => c == 2
    (run check 1 [1,2]).successes = [] ∧ complete (run check 1 [1,2]) = false ∧
    (run check 1 [2,1]).successes = [2] ∧ accepted check [1,2] = [2] := by decide

structure Gaps where
  fact : Bool
  authority : Bool
  operator : Bool
  tool : Bool
deriving DecidableEq

def deficiencyAxes (g : Gaps) : List Nat :=
  ([ (0,g.fact), (1,g.authority), (2,g.operator), (3,g.tool) ] : List (Nat×Bool))
    |>.filterMap (fun p => if p.2 then some p.1 else none)

theorem fact_authority_both_retained :
    deficiencyAxes ⟨true,true,false,false⟩ = [0,1] := by decide

end FiniteOrderPreservation
