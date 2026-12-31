import FrontRates

namespace LiveOnce
open TaskBridge (Task atCut target)
open PulseRun (Report Pulse)
open SeriesWatch (Running Note Input)
open Frontier17 (World)
open SeriesChoice (Trial)
open LawfulTree (Plan)

private def make (u : Trial) (p : Plan) (ys : List Pulse) :=
  PulseRun.scan u.task.environment u.task.job.c.terms u.task.start p [] ys

-- One fresh feed per visited group member. The old signed report remains
-- independent. A new scan inside this branch follows the old integrity test.
def groupRow (t u : Trial) (p : Plan) (w : World) : Bool :=
  let ys := u.task.feed w
  WeaveRead.intact t w p ys &&
    (let r := make u p ys
     ReceiptUse.clear (u.prior ++ r.events) && decide (SeriesChoice.price u w r ≤ u.task.cap))

def keep (t u : Trial) (p : Plan) :=
  (RiskValue.groups t.task.job.c).all fun ws => ws.all (groupRow t u p)

theorem groups (t u : Trial) (p : Plan) : keep t u p = WeaveRead.keep t u p := rfl

-- Stop codes index the resources demanded by the selected row. Discharge
-- and ticket failure are distinct, even though both may produce a Boolean.
inductive Stage where
  | noGroup | blocked | journal | price | length | tested | clock | tickets (pass : Bool)
  deriving DecidableEq

def Stage.ok : Stage → Bool
  | .tested => true
  | .tickets b => b
  | _ => false

private def check (j : LiveChoice.Job) (w : World) (r : Report) (i : Nat)
    (fs : List Input) (ns : List Note) :=
  let tags := PolicyDiary.labels j.c (i,r.log)
  TimedLog.schedule j.c.terms (j.s.floor + j.c.time) (j.c.route i w).delay j.s.floor
      r.times tags &&
    ns.all Note.advanced &&
    decide ((ns.map Note.frame).mapM (FieldGate.decode j.c j.a) = some tags) &&
    CellIsolation.safe j.d j.a.destination j.s fs

private def quote (u : Trial) (w : World) (r : Report) (i : Nat)
    (inside outside : List Note) :=
  PathCharge.charge u.task.job.c w (i,r.log) inside +
    (PathCharge.overhead outside + PulseCost.material r) + SeriesChoice.auditFee u r

-- In the success arm, command notes serve the journal and invoice.
-- Observation notes and the updated source are the two projections of
-- another replay. Never conflate their inputs.
def row (u : Trial) (w : World) (r : Report) (ys : List Pulse)
    (next : Report → Running → Stage) : Stage :=
  match r.exit with
  | .issue i =>
    let events := r.events
    let h := u.task
    let j := h.job
    if ReceiptUse.clear (u.prior ++ events) &&
       NoGap.check h.environment h.start [] r.rows && SeriesChoice.agrees w r then
      let fs := TimedLog.frames j.c j.a r.times (i,r.log)
      let ns := (TimedLog.replay j.d j.s fs).1
      if check j w r i fs ns then
        let z := TimedLog.replay h.environment h.start events
        if quote u w r i ns z.1 ≤ h.cap then
          if r.rows.length = ys.length then next r z.2 else .length
        else .price
      else .journal
    else .blocked
  | _ => .blocked

def visit (t : Task) (w : World) (n : Nat) (next : Report → Running → Stage) :=
  let u := atCut t n
  let ys := u.task.feed w
  let r := make u t.plan ys
  if keep t.original u t.plan then row u w r ys next else .noGroup

def current (t : Task) (w : World) (n : Nat) (r : Report) (z : Running) :=
  let x := TaskBridge.currentPulse t n
  let now := x.event.time
  let h := t.original.task
  if decide (t.dispatchClock (n-1) ≤ now ∧ now ≤ x.permit.last ∧
      now ≤ h.job.a.last ∧ (target t w).action ∈ x.orders) &&
      (r.used.getLast?.any (fun a => decide (a.event.time ≤ now ∧ now ≤ a.permit.last ∧
        a.permit.epoch = x.permit.epoch ∧ a.permit.clock = x.permit.clock))) then
    .tickets (r.reads.all (PulseRun.fresh h.environment (SeriesWatch.residual z.base now) x))
  else Stage.clock

def tested (t : Task) (w : World) (n : Nat) :=
  (visit t w n (fun _ _ => .tested)).ok

def live (t : Task) (w : World) (n : Nat) :=
  (visit t w n (current t w n)).ok

private theorem truth (a b : Bool) (p q : Prop) [Decidable p] [Decidable q] (k : Stage) :
    (if a then if b then if p then if q then k else .length else .price
       else .journal else .blocked).ok = (a && b && decide p && decide q && k.ok) := by
  cases a <;> cases b <;> by_cases x : p <;> by_cases y : q <;> simp [x,y,Stage.ok]

private theorem rowOK (u : Trial) (w : World) (r : Report) (ys : List Pulse)
    (next : Report → Running → Stage) :
    (row u w r ys next).ok =
      (SeriesChoice.row u w r && decide (r.rows.length = ys.length) &&
       (next r (TimedLog.replay u.task.environment u.task.start r.events).2).ok) := by
  cases h : r.exit with
  | short | stale | blocked => simp [row,SeriesChoice.row,h,Stage.ok]
  | issue i =>
    let j := u.task.job
    let fs := TimedLog.frames j.c j.a r.times (i,r.log)
    let ns := (TimedLog.replay j.d j.s fs).1
    let z := TimedLog.replay u.task.environment u.task.start r.events
    have a : check j w r i fs ns = SeriesChoice.journal j w r i := rfl
    have b : quote u w r i ns z.1 = SeriesChoice.price u w r := by
      unfold SeriesChoice.price PulseCost.cost
      rw [h]
      rfl
    simp only [row,h,SeriesChoice.row]
    simp only [j,fs,ns,z] at a b
    rw [a,b]
    exact truth _ _ _ _ _

theorem effect (t : Task) (w : World) (n : Nat) (next : Report → Running → Stage) :
    let h := (atCut t n).task
    let r := PulseCost.attempt h w t.plan
    (visit t w n next).ok = (TaskBridge.tested t w n &&
      (next r (TimedLog.replay h.environment h.start r.events).2).ok) := by
  dsimp only [visit,TaskBridge.tested]
  rw [groups]
  cases a : WeaveRead.keep t.original (atCut t n) t.plan
  · rfl
  · simp only [Bool.true_and,if_true,rowOK]
    rfl

theorem tested_eq (t : Task) (w : World) (n : Nat) :
    tested t w n = TaskBridge.tested t w n := by
  unfold tested
  rw [effect]
  exact Bool.and_true _

theorem identical (t : Task) (w : World) (n : Nat) :
    live t w n = TaskBridge.live t w n := by
  simp only [live,effect,TaskBridge.live,current,TaskBridge.aged]
  split <;> simp_all [Stage.ok,Bool.and_assoc,TaskBridge.currentPulse,atCut]

end LiveOnce
