import CheckCost
import WeaveRead

namespace TaskBridge
open ActionBank DispatchBook BookClosure
open LawfulTree
open Frontier17 (World)
open SeriesChoice (Trial)
open PulseCost (attempt)

-- An authorized *additional* delivery after the old route. The key is
-- indexed by the selected order. Its meaning and tariff are frozen.
structure Scope where
  tenant : Nat
  matter : Nat
  version : Nat
  payload : Nat → Nat

def addressFor (s : Scope) (i : Nat) : Protocol11.Key :=
  ⟨s.tenant,i,s.matter,s.version,s.payload i⟩

structure Task where
  original : Trial
  depth : Nat
  plan : Plan
  scope : Scope
  inputs : World → List (Nat × PulseRun.Pulse)
  budget : Nat
  dispatchClock : Nat → Nat
  currentPermit : Nat → CurrentRead.Permit
  currentOrders : Nat → List Nat

-- Available serial and event time play different roles. A correction
-- can be inserted into the historical position only once available.
def atCut (t : Task) (n : Nat) : Trial :=
  {t.original with task := {t.original.task with feed := fun w =>
    ((t.inputs w).filter (fun z => decide (z.1 ≤ n))).map Prod.snd}}

def tested (t : Task) (w : World) (n : Nat) :=
  let u := atCut t n
  let r := attempt u.task w t.plan
  WeaveRead.keep t.original u t.plan && SeriesChoice.row u w r &&
    decide (r.rows.length = (u.task.feed w).length)

def target (t : Task) (w : World) :=
  addressFor t.scope (run w t.plan).1

def originalOK (t : Task) :=
  decide (t.plan ∈ SeriesChoice.choose t.original t.depth)

-- The physical dispatch clock is not the serial counter, nor the time
-- of the last policy turn. At a later time age the actual residual
-- before renewing every ticket. The mailbox may still receive evidence
-- after the send grant has expired.
def currentPulse (t : Task) (n : Nat) : PulseRun.Pulse :=
  ⟨⟨t.dispatchClock n,[],by decide,.stay⟩,t.currentPermit n,t.currentOrders n,false⟩

def aged (t : Task) (w : World) (n : Nat) :=
  let h := (atCut t n).task
  let r := attempt h w t.plan
  SeriesWatch.residual (TimedLog.replay h.environment h.start r.events).2.base (t.dispatchClock n)

def live (t : Task) (w : World) (n : Nat) :=
  let h := (atCut t n).task
  let r := attempt h w t.plan
  let now := t.dispatchClock n
  let x := currentPulse t n
  tested t w n && decide (t.dispatchClock (n-1) ≤ now ∧ now ≤ x.permit.last ∧
    now ≤ h.job.a.last ∧ (target t w).action ∈ x.orders) &&
    (r.used.getLast?.any (fun a => decide (a.event.time ≤ now ∧ now ≤ a.permit.last ∧
      a.permit.epoch = x.permit.epoch ∧ a.permit.clock = x.permit.clock))) &&
    r.reads.all (PulseRun.fresh h.environment (aged t w n) x)

def chain (t : Task) (w : World) (n : Nat) :=
  (List.range (n+1)).all (live t w)


def checkpoint (t : Task) (w : World) (d : Packet) :=
  originalOK t && tested t w d.last &&
    d.statement.all (fun l => decide (l.key = target t w) && chain t w l.serial)

def filing (t : Task) (w : World) (n : Nat) :=
  let u := atCut t n
  SeriesChoice.price u w (attempt u.task w t.plan)

-- Verification work outside the explicitly metered traversal belongs
-- to Packet.verify. The old conditional route price appears once.
def cost (t : Task) (w : World) (d : Packet) (xs : List Event)
    (ps : List RawReply.Proof) (c : CheckCost.Tariff) :=
  filing t w d.last + CheckCost.shared ps d xs c

def release (t : Task) (w : World) (d : Packet) (ps : List RawReply.Proof)
    (c : CheckCost.Tariff) : Option (List Event) := do
  let xs ← closed d
  if checkpoint t w d && CheckCost.verify [target t w] d xs ps true &&
     decide (cost t w d xs ps c ≤ t.budget) then some xs else none

def ValidAt (t : Task) (w : World) (n : Nat) :=
  let u := atCut t n
  let r := attempt u.task w t.plan
  let j := t.original.task.job
  r.used = u.task.feed w ∧ r.exit = .issue (target t w).action ∧
  WeaveRead.SameRead (attempt t.original.task w t.plan) r ∧
  TemporalClosure.Continuity u w t.plan r ∧
  JointScope.Audit j r.times w ((target t w).action,r.log) ∧
  TemporalClosure.Accounts u w t.plan r

theorem current (t : Task) (w : World) (ws : List World)
    (reg : ws ∈ RiskValue.groups t.original.task.job.c) (m : w ∈ ws)
    (old : originalOK t = true) (n : Nat) (ok : tested t w n = true) :
    ValidAt t w n := by
  have prior := ((SeriesChoice.optimum _ _ _).mp (of_decide_eq_true old)).1
  have fixed : WeaveRead.Fixed t.original (atCut t n) := ⟨rfl,rfl,rfl⟩
  obtain ⟨rows,len⟩ := Bool.and_eq_true_iff.mp ok
  have keep := (Bool.and_eq_true_iff.mp rows).1
  obtain ⟨same,valid,audit,accounts⟩ := WeaveRead.warranted _ _ _ _ fixed prior keep _ reg w m
  refine ⟨?_,valid.1,same,valid,audit,accounts⟩
  let u := (atCut t n).task
  let r := attempt u w t.plan
  obtain ⟨⟨tail,e,_⟩,_⟩ := EpochProof.causal u.environment u.job.c.terms u.start t.plan [] (u.feed w)
  change u.feed w = r.used ++ tail at e
  have a : r.used.length = (u.feed w).length := by
    simp only [PulseRun.Report.used,List.length_map]
    exact of_decide_eq_true len
  have z := congrArg List.length e
  rw [List.length_append] at z
  have empty : tail = [] := List.length_eq_zero_iff.mp (by omega)
  rw [empty,List.append_nil] at e
  exact e.symm

def LiveAt (t : Task) (w : World) (n : Nat) :=
  let h := (atCut t n).task
  let r := attempt h w t.plan
  let now := t.dispatchClock n
  let x := currentPulse t n
  ValidAt t w n ∧ t.dispatchClock (n-1) ≤ now ∧ now ≤ x.permit.last ∧
  now ≤ h.job.a.last ∧ (target t w).action ∈ x.orders ∧
  (∃ a, r.used.getLast? = some a ∧ a.event.time ≤ now ∧ now ≤ a.permit.last ∧
      a.permit.epoch = x.permit.epoch ∧ a.permit.clock = x.permit.clock) ∧
  ∀ a ∈ r.reads, a.issued ≤ now ∧ now ≤ a.expiry ∧
    CurrentRead.view h.environment (aged t w n) x.permit now a.token.slot = some a.token

theorem through (t : Task) (w : World) (ws : List World)
    (reg : ws ∈ RiskValue.groups t.original.task.job.c) (m : w ∈ ws)
    (old : originalOK t = true) (n : Nat) (ok : chain t w n = true) :
    ∀ i ≤ n, LiveAt t w i := by
  intro i bound
  have valid := List.all_eq_true.mp ok i (List.mem_range.mpr (Nat.lt_succ_of_le bound))
  simp only [live,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at valid
  obtain ⟨⟨⟨checked,a,b,c,d⟩,last⟩,reads⟩ := valid
  refine ⟨current _ _ _ reg m old i checked,a,b,c,d,?_,?_⟩
  · let r := attempt (atCut t i).task w t.plan
    cases h : r.used.getLast? with
    | none =>
      unfold r at h
      simp [h] at last
    | some x =>
      refine ⟨x,rfl,?_⟩
      unfold r at h
      simpa [h] using last
  · intro a mem
    simpa only [PulseRun.fresh,Bool.and_eq_true,decide_eq_true_eq,and_assoc]
      using reads a mem


theorem criterion (t : Task) (w : World) (d : Packet) (ps : List RawReply.Proof)
    (c : CheckCost.Tariff) (xs : List Event) :
    release t w d ps c = some xs ↔
      checkpoint t w d = true ∧ clear [target t w] d = some xs ∧
      RawReply.attest xs ps = true ∧ cost t w d xs ps c ≤ t.budget := by
  cases h : closed d with
  | none => simp [release,gate,h]
  | some a =>
    rw [gate,h]
    simp only [release,h]
    by_cases eq : a = xs
    · subst a
      simp [CheckCost.sameVerdict _ _ _ _ h,gate,h,and_assoc]
    · simp [eq]

theorem joint (t : Task) (w : World) (ws : List World)
    (reg : ws ∈ RiskValue.groups t.original.task.job.c) (m : w ∈ ws)
    (d : Packet) (ps : List RawReply.Proof) (c : CheckCost.Tariff) (xs : List Event)
    (ok : release t w d ps c = some xs) :
    let j := t.original.task.job
    let k := target t w
    let keys := [k]
    let q := j.c.route k.action w
    let baseline := filing t w d.last + CheckCost.separate ps d xs
    Frontier17.verify j.c.edges j.c.facts j.c.stage j.c.terms.ids ws
      (RiskValue.acts t.plan ws) = true ∧
    execute j.c.terms w t.plan = some (run w t.plan) ∧
    RiskValue.order q = j.c.command k.action ∧ q.gaps = [] ∧
    ValidAt t w d.last ∧ Certified k xs ∧ Accurate keys d xs ∧
    (d.statement.map Line.serial).Nodup ∧
    (∀ l, l ∈ d.statement ↔ ∃ pre e post, xs = pre ++ e::post ∧
      decideStep e.key (stop e.key {} pre) e = .send ∧ line e = l) ∧
    (∀ l ∈ d.statement, l.key = k ∧ (∀ i ≤ l.serial, LiveAt t w i) ∧ Finality.HasReply xs ps l) ∧
    (∃ p ∈ ps, p.key = k ∧ RawReply.Evidence p true ∧
      ∃ l ∈ d.statement, l.key = k ∧ l.gen = p.gen ∧ l.serial = p.uid) ∧
    CheckCost.verify keys d xs ps false = true ∧
    cost t w d xs ps c ≤ t.budget ∧
    (cost t w d xs ps c < baseline ↔ CheckCost.extra c d < CheckCost.saved ps d) := by
  intro j k keys q baseline
  obtain ⟨ch,b,v,cap⟩ := (criterion _ _ _ _ _ _).mp ok
  obtain ⟨both,ls⟩ := Bool.and_eq_true_iff.mp ch
  obtain ⟨old,now⟩ := Bool.and_eq_true_iff.mp both
  have allowed := ((SeriesChoice.optimum _ _ _).mp (of_decide_eq_true old)).1.1
  obtain ⟨truth,rows⟩ := RiskValue.witnessed _ _ _ allowed _ reg
  obtain ⟨exec,ord,gaps,_⟩ := rows _ m
  have h := ((gate _ _ _).mp b).1
  have a := allCalls _ _ _ b
  refine ⟨truth,exec,ord,gaps,current _ _ _ reg m old _ now,outcomes _ _ _ b k (by simp [k]),
    account _ _ _ b,a.1,a.2,?_,Finality.effective _ _ _ _ b v k (by simp [k]),
    (CheckCost.sameVerdict _ _ _ _ h _).mpr ⟨b,v⟩,cap,?_⟩
  · intro l mem
    have checks := Bool.and_eq_true_iff.mp (List.all_eq_true.mp ls _ mem)
    exact ⟨of_decide_eq_true checks.1,through _ _ _ reg m old _ checks.2,
      Finality.noLoss _ _ _ _ b v _ mem⟩
  · unfold cost baseline
    rw [Nat.add_lt_add_iff_left]
    exact (CheckCost.comparison _ _ _ _ h).2.2

-- Select only from the frozen population. The group and row locate
-- an audit case, not a branch the plan gets to observe.
def indexed (t : Task) (g i : Nat) (d : Packet) (ps : List RawReply.Proof)
    (c : CheckCost.Tariff) : Option (List Event) := do
  let ws ← (RiskValue.groups t.original.task.job.c)[g]?
  let w ← ws[i]?
  release t w d ps c

theorem registered (t : Task) (g i : Nat) (d : Packet) (ps : List RawReply.Proof)
    (c : CheckCost.Tariff) (xs : List Event) (ok : indexed t g i d ps c = some xs) :
    ∃ ws ∈ RiskValue.groups t.original.task.job.c, ∃ w ∈ ws,
      release t w d ps c = some xs ∧ ValidAt t w d.last ∧
      Certified (target t w) xs ∧ (∀ l ∈ d.statement, (∀ z ≤ l.serial, LiveAt t w z) ∧
        Finality.HasReply xs ps l) := by
  cases a : (RiskValue.groups t.original.task.job.c)[g]? with
  | none => simp [indexed,a] at ok
  | some ws =>
    cases b : ws[i]? with
    | none => simp [indexed,a,b] at ok
    | some w =>
      have m := List.mem_of_getElem? a
      have n := List.mem_of_getElem? b
      have pass : release t w d ps c = some xs := by simpa [indexed,a,b] using ok
      obtain ⟨_,_,_,_,h,v,_,_,_,each,_⟩ := joint t w ws m n d ps c xs pass
      exact ⟨ws,m,w,n,pass,h,v,fun l j => (each l j).2⟩

end TaskBridge
