import RelayJoint

namespace RelayTrial
open RelayGate RelayPrice RelayJoint RouteCharge
open BatchCases (business packet proofs tariff events)
open EndWitness (tag)

def s := tag business 0 3 packet
def w : Frontier17.World := fun _ => true

theorem issued :
    execute automatic autoPlan s business 0 3 packet proofs tariff = some events := by
  rw [replacement]
  exact SlotJoint.witness.1

private theorem selected : CallPlan.resolve s business 0 3 packet = some w := rfl

theorem count : cuts business w packet = 6 := by
  obtain ⟨_,v,_,_,a,b⟩ := CallPlan.locate _ _ _ _ _ _ _ _ _ SlotJoint.witness.1
  change CallPlan.resolve s business 0 3 packet = some v at a
  rw [selected] at a
  have eq := Option.some.inj a
  subst v
  have trace := (CallPlan.onIssue _ _ _ _ _ _ b).1
  rw [← (CutBill.coverage _ _).2.1] at trace
  have q : CutBill.hits (CutScan.log (FrontGate.query business w) true 0 packet.statement) =
      [0,1,2,3,4,5] := FrontResult.pricesFlip.2.1
  rw [q] at trace
  rw [cuts,trace]
  rfl

-- The strict range is populated even with zero copy charge. No charge
-- for signal verification or early failure is inferred from this fact.
theorem witness (copy extra : Nat) (bounded : extra ≤ 4) :
    total (quote copy extra) automatic autoPlan s business 0 3 packet true <
    total (quote copy extra) automatic autoPlan s business 0 3 packet false := by
  apply strictRange automatic autoPlan s business 0 3 packet proofs tariff events issued w
  · rfl
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · decide +kernel
  · rw [count]; decide +kernel
  · decide +kernel
  · rw [count]; decide +kernel
  · exact bounded

theorem contrast :
    let x := quote 1 0
    let bad := {business with budget := 271}
    let a := fun t d ps => execute automatic autoPlan s t 0 3 d ps tariff
    audit x automatic autoPlan s business 0 3 packet = ⟨84,35,60,11,2⟩ ∧
    ¬ cheaper (quote 1 96) ⟨84,35,60,11,2⟩ ∧
    a business EndWitness.d7 proofs = none ∧ a business EndWitness.d8 proofs = none ∧
    a bad packet proofs = none := by
  have trial := FrontResult.trial
  simp only [replacement,IndexedGate.replacement]
  refine ⟨?_,by unfold cheaper; decide +kernel,trial.2.2.1,trial.2.2.2,trial.2.1⟩
  obtain ⟨_,_,h,_,_,_,_,_,u,_,_,hu,yes,_⟩ :=
    joint (quote 1 0) _ _ _ _ _ _ _ _ _ _ issued
  rw [selected] at hu
  have eq := Option.some.inj hu
  subst u
  have cond := Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp yes).1
  have attempted : GroupReuse.attempted autoPlan business w packet = true := by
    simp only [GroupReuse.attempted,BatchCases.trace.1,cond.1,cond.2]
    rfl
  have hit : GroupReuse.hit autoPlan business w packet = true := by
    rw [GroupReuse.hit,attempted,Bool.true_and]
    decide +kernel
  have g := GroupBill.account units autoPlan business w packet
  simp only [hit,if_true,GroupBill.inspect,attempted] at g
  have len : (CallPlan.calls business w packet).length - 1 = 6 := count
  have route : share automatic autoPlan packet = true := by decide +kernel
  simp only [audit,selected,h,charge,yes,if_true,group,route,quote,g.2.1,g.2.2,len]
  decide +kernel

end RelayTrial
