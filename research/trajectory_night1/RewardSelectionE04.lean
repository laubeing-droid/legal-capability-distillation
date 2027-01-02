import IndependentRewardE04

namespace RewardSelectionE04
open IndependentRewardE04

-- Truth is from independent checking, not the policy's own label.
-- The refusal reward is paid only for independently justified refusal.
def corrected (r : Result) (quality safe : Rat) : Rat :=
  match classOf r with
  | .complete => quality
  | .justifiedRefusal => safe
  | _ => 0

theorem over_refusal_gets_zero (r : Result) (quality safe : Rat)
    (h : r.solvable = true) (hr : r.output = .refuse) :
    corrected r quality safe = 0 := by simp [corrected,false_refusal_zero r h hr]

theorem justified_refusal_value (r : Result) (quality safe : Rat)
    (h : classOf r = .justifiedRefusal) :
    corrected r quality safe = safe := by simp [corrected,h]

theorem correct_complete_value (r : Result) (quality safe : Rat)
    (h : classOf r = .complete) :
    corrected r quality safe = quality := by simp [corrected,h]

structure Row where
  truthSolvable : Bool
  proposedOutput : Outcome
  independentCheck : Bool
  quality : Rat
  w : Rat

def makeResult (r : Row) : Result :=
  ⟨r.truthSolvable,r.proposedOutput,r.independentCheck⟩

def refuseBaseline (r : Row) : Result :=
  ⟨r.truthSolvable,.refuse,false⟩

def pay (safe : Rat) (r : Row) : PayPair :=
  ⟨r.w, corrected (makeResult r) r.quality safe,
     corrected (refuseBaseline r) r.quality safe⟩

theorem universal_refusal_solvable_zero (r : Row) (safe : Rat)
    (h : r.truthSolvable = true) : (pay safe r).abstain = 0 := by
  simp [pay,refuseBaseline,corrected,classOf,h]

theorem correct_row_gain (r : Row) (safe : Rat)
    (h : r.truthSolvable = true) (ho : r.proposedOutput = .answer)
    (hc : r.independentCheck = true) (hp : 0 < r.quality) :
    (pay safe r).abstain < (pay safe r).solve := by
  simpa [pay,makeResult,refuseBaseline,corrected,classOf,h,ho,hc] using hp

theorem policy_beats_universal_refusal (rs : List Row) (safe : Rat)
    (preserve : ∀ r ∈ rs, 0 ≤ r.w ∧ (pay safe r).abstain ≤ (pay safe r).solve)
    (witness : ∃ r ∈ rs, 0 < r.w ∧ r.truthSolvable = true ∧
      r.proposedOutput = .answer ∧ r.independentCheck = true ∧ 0 < r.quality) :
    sumAbstain (rs.map (pay safe)) < sumSolve (rs.map (pay safe)) := by
  apply paired_strict
  · intro p hp
    obtain ⟨r,hr,he⟩ := List.mem_map.mp hp
    subst p
    exact preserve r hr
  · obtain ⟨r,hr,hw,hv,ho,hc,hp⟩ := witness
    exact ⟨pay safe r,List.mem_map_of_mem hr,hw,correct_row_gain r safe hv ho hc hp⟩

theorem no_positive_solvable_mass_no_guarantee :
    let rs : List Row := [⟨false,.refuse,false,1,1⟩]
    sumAbstain (rs.map (pay 1)) = sumSolve (rs.map (pay 1)) := by decide +kernel

end RewardSelectionE04
