import ValueCeiling

namespace StopPrice
open LawfulTree Frontier17 RiskValue ValueCeiling
open Inquiry15 (total)

def upper (c : Case) (base k : Nat) (ws : List World) :=
  (ceiling c base ws - total ws (fun _ => (c.terms.fee k : Rat))) * (ws.length : Rat)⁻¹

private theorem feeLower (c : Case) (k : Nat) (y z : Plan) (ws : List World) :
    total ws (fun _ => (c.terms.fee k : Rat)) ≤
      total ws (fun w => (bill c.terms.fee (run w (.ask k y z)).2 : Rat)) := by
  induction ws with
  | nil => exact Rat.le_refl
  | cons w ws ih =>
    rw [total,total]
    exact Rat.le_trans (Rat.add_le_add_right.mpr
      (Rat.natCast_le_natCast.mpr (Nat.le_add_right _ _))) (Rat.add_le_add_left.mpr ih)

-- All later questions may be adaptive. The bound gives them every
-- remaining observation for free but never reveals the population ID.
theorem anyDepth (c : Case) (base k d : Nat) (y z : Plan)
    (ok : Allowed c d (.ask k y z)) (ws : List World) (m : ws ∈ groups c) :
    worst c (.ask k y z) ≤ upper c base k ws := by
  let p := Plan.ask k y z
  have lb : worst c p ≤ score c p ws := (floorSpec _ _ _).1 _ m
  have g := gross c base d p ok ws m
  have f := feeLower c k y z ws
  have positive := Rat.inv_pos.mpr (Rat.natCast_pos.mpr (List.length_pos_iff.mpr (ok.2 ws m).1))
  refine Rat.le_trans lb ?_
  rw [accounting,upper]
  apply Rat.mul_le_mul_of_nonneg_right _ (Rat.le_of_lt positive)
  change total ws (fun _ => (c.terms.fee k : Rat)) ≤
    total ws (fun w => (bill c.terms.fee (run w p).2 : Rat)) at f
  grind

-- A different witnessing group is allowed for each first question.
def block (c : Case) (base : Nat) (inc : Plan) (k : Nat) :=
  (groups c).any fun ws => decide (upper c base k ws ≤ worst c inc)

def stop (c : Case) (base : Nat) (inc : Plan) :=
  (keys c.terms).all (block c base inc)

theorem noGain (c : Case) (base : Nat) (inc : Plan) (cut : stop c base inc = true)
    (k d : Nat) (y z : Plan) (ok : Allowed c d (.ask k y z)) :
    worst c (.ask k y z) ≤ worst c inc := by
  have key : k ∈ keys c.terms := by
    have legal := ok.1
    cases d with
    | zero => contradiction
    | succ n => exact List.mem_filter.mpr ⟨legal.1,decide_eq_true legal.2.1⟩
  obtain ⟨w,m,s⟩ := List.any_eq_true.mp (List.all_eq_true.mp cut k key)
  exact Rat.le_trans (anyDepth c base k d y z ok w m) (of_decide_eq_true s)

theorem keepStop (c : Case) (i : Nat) (inc : Plan) (best : inc ∈ offer c 0)
    (cut : stop c i inc = true) (d : Nat) : inc ∈ offer c d := by
  obtain ⟨ok,b⟩ := (optimum _ _ _).mp best
  refine (optimum _ _ _).mpr ⟨ObserveValue.reuse _ _ _ _ (Nat.zero_le d) ok,?_⟩
  intro p h
  cases p with
  | finish j =>
    have m := h.1
    apply b
    exact ⟨by cases d <;> exact m,h.2⟩
  | ask k y z => exact noGain _ _ _ cut _ _ _ _ h

open ObserveValue

-- Every hidden world has a high nominally legal action. The sole
-- authorized question cannot distinguish the two worlds at any depth.
def hidden : Case :=
  {exampleCase with
    first := [fun _ => false, fun k => k == 1]
    facts := fun i => if i < 2 then [(1,i == 1)] else []}

theorem blind :
    eligible hidden hidden.first = [2] ∧
    ceiling hidden 2 hidden.first = 8 ∧
    upper hidden 2 0 hidden.first = 3 ∧ stop hidden 2 (.finish 2) = true ∧
    (∀ n, Plan.finish 2 ∈ offer hidden n) := by
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  exact keepStop _ 2 _ (by decide +kernel) (by decide +kernel)

theorem costlyTie :
    let c := {exampleCase with terms := {exampleCase.terms with fee := fun _ => 6},budget := 6}
    stop c 2 (.finish 2) = true ∧ offer c 1 = [.finish 2,informed] ∧
    stop exampleCase 2 (.finish 2) = false ∧ upper exampleCase 2 0 exampleCase.first = 9 := by
  decide +kernel

-- Passing the optimistic bound does not pay for exposure.
theorem loose :
    let c := {exampleCase with exposure := fun _ => 2}
    upper c 2 0 c.first = 9 ∧ stop c 2 (.finish 2) = false ∧
    offer c 1 = [.finish 2] := by decide +kernel

end StopPrice
