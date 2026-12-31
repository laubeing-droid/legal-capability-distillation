import CallPlan

namespace SlotJoint
open ActionBank BookClosure TaskBridge IndexedGate
open EndWitness (Seal tag)
open CallPlan (Tariff invoice calls resolve)
open RouteCharge (autoPlan sample)

-- Exact selected group and row, not just an existential member of the population.
-- All cost statements concern supplied prices, not external settlement evidence.
theorem joint (x : Tariff) (p : Plan) (s : Seal) (t : Task) (g i : Nat)
    (d : Packet) (ps : List RawReply.Proof) (c : CheckCost.Tariff)
    (xs : List Event) (ok : execute p s t g i d ps c = some xs) :
    s = tag t g i d ∧ EventOrder.Covers s.limit d.left d.right ∧
    merge p d = some xs ∧ xs.map Event.serial = List.range s.limit ∧
    (xs.map Event.serial).Nodup ∧ (∀ e, e ∈ xs ↔ e ∈ d.left ∨ e ∈ d.right) ∧
    (invoice x p s t g i d true < invoice x p s t g i d false ↔ CallPlan.gain x p s t g i d) ∧
    ∃ ws w, (RiskValue.groups t.original.task.job.c)[g]? = some ws ∧
      ws[i]? = some w ∧ resolve s t g i d = some w ∧
      ValidAt t w d.last ∧ Certified (target t w) xs ∧ Accurate [target t w] d xs ∧
      cost t w d xs ps c ≤ t.budget ∧ (calls t w d).length ≤ s.limit+1 ∧
      (∀ j ∈ calls t w d, LivePrice.after t w j.1 j.2 = LivePrice.before t w j.1 j.2) ∧
      (∀ l ∈ d.statement, l.key = target t w ∧ Finality.HasReply xs ps l ∧
        ∀ j ≤ l.serial, (j,true) ∈ calls t w d ∧ LiveAt t w j) := by
  have prior := (replacement _ _ _ _ _ _ _ _).symm.trans ok
  have eq := (EndWitness.binding _ _ _ _ _ _ _ _).mp
    ((FrontGate.replacement _ _ _ _ _ _ _).symm.trans prior)
  obtain ⟨ws,w,a,b,v,u⟩ := CallPlan.locate _ _ _ _ _ _ _ _ _ ok
  have m := List.mem_of_getElem? a
  have y := List.mem_of_getElem? b
  obtain ⟨_,_,_,_,valid,cert,accurate,_,_,each,_,_,price,_⟩ :=
    TaskBridge.joint t w ws m y d ps c xs u
  have h := ((BookClosure.gate _ _ _).mp ((TaskBridge.criterion _ _ _ _ _ _).mp u).2.1).1
  have q := CallPlan.stops t w d
  have issued := (CallPlan.onIssue _ _ _ _ _ _ u).2
  refine ⟨eq.1,eq.2.2.1,(ordered _ _).trans h,eq.2.2.2,accurate.2.1,accurate.2.2.1,
    CallPlan.breakEven _ _ _ _ _ _ _,ws,w,a,b,v,valid,cert,accurate,price,?_,
    fun j mem => (q.2 _ mem).1,?_⟩
  · rw [eq.1]
    exact q.1
  · intro l mem
    obtain ⟨key,time,receipt⟩ := each l mem
    exact ⟨key,receipt,fun j lte => ⟨issued l mem j lte,time j lte⟩⟩

-- Even without pricing any saved authorization calls, these fixed
-- record rates can pay up to one *additional* residual unit per row.
theorem strictRange (x : Tariff) (p : Plan) (s : Seal) (t : Task) (g i : Nat)
    (d : Packet) (ps : List RawReply.Proof) (c : CheckCost.Tariff) (xs : List Event)
    (ok : execute p s t g i d ps c = some xs) (use : route p d = .indexed)
    (rate : x.merge = sample 1) (size : 12 ≤ d.left.length+d.right.length)
    (over : x.newRest ≤ x.oldRest + (d.left.length+d.right.length)) :
    invoice x p s t g i d true < invoice x p s t g i d false := by
  obtain ⟨_,w,_,_,z,u⟩ := CallPlan.locate _ _ _ _ _ _ _ _ _ ok
  have h := ((BookClosure.gate _ _ _).mp ((TaskBridge.criterion _ _ _ _ _ _).mp u).2.1).1
  rw [CallPlan.breakEven,CallPlan.gain,z]
  simp only [rate]
  have cap : SlotMeter.Capped (sample 1).slots 3 := fun _ => ⟨Nat.le_refl 3,fun _ => Nat.le_refl 3⟩
  have fast : RouteCharge.selected (sample 1) p d ≤ 10*(d.left.length+d.right.length)+2 :=
    RouteCharge.affine _ _ _ use _ cap
  have lower : (d.left.length+d.right.length)*(d.left.length+d.right.length) ≤
      RouteCharge.ordinary (sample 1) d := by
    have a := FirstBill.lower _ _ _ _ h 1 1 (RouteCharge.rest (sample 1) d)
    rw [Nat.one_mul] at a
    change _ ≤ FirstBill.charge 1 1 (RouteCharge.rest (sample 1) d) d.left d.right
    omega
  have sq := Nat.mul_le_mul_right (d.left.length+d.right.length) size
  omega

open BatchCases (business packet tariff proofs events)
def quote (hold : Nat) : Tariff :=
  ⟨sample 1,fun _ => ⟨1,3,2,2⟩,153,0,hold⟩

-- The very same eight events witness a strict saving in the stated model.
theorem witness :
    let s := tag business 0 3 packet
    execute autoPlan s business 0 3 packet proofs tariff = some events ∧
    invoice (quote 7) autoPlan s business 0 3 packet true <
      invoice (quote 7) autoPlan s business 0 3 packet false ∧
    execute {autoPlan with maxCells := 7} s business 0 3 packet proofs tariff = some events ∧
    execute autoPlan s business 0 3 EndWitness.d7 proofs tariff = none ∧
    execute autoPlan s business 0 3 EndWitness.d8 proofs tariff = none := by
  intro s
  have ok : execute autoPlan s business 0 3 packet proofs tariff = some events :=
    (replacement _ _ _ _ _ _ _ _).trans FrontResult.trial.1
  exact ⟨ok,strictRange _ _ _ _ _ _ _ _ _ _ ok RouteCharge.prices.1 rfl
    (by decide +kernel) (by decide +kernel),
    (replacement _ _ _ _ _ _ _ _).trans FrontResult.trial.1,
    (replacement _ _ _ _ _ _ _ _).trans FrontResult.trial.2.2.1,
    (replacement _ _ _ _ _ _ _ _).trans FrontResult.trial.2.2.2⟩

end SlotJoint
