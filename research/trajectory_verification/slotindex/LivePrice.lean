import LiveOnce

namespace LivePrice
open LiveOnce (Stage)
open TaskBridge (Task atCut)
open Frontier17 (World)
open PulseRun (Report)
open SeriesChoice (Trial)

-- Diagnose the point reached by the old independent tests, including
-- failures after replay. Nothing here is needed by the fast evaluator.
def before (t : Task) (w : World) (n : Nat) (full : Bool) : Stage :=
  let u := atCut t n
  let h := u.task
  let r := PulseCost.attempt h w t.plan
  if WeaveRead.keep t.original u t.plan then
    match r.exit with
    | .issue i =>
      if ReceiptUse.clear (u.prior ++ r.events) &&
         NoGap.check h.environment h.start [] r.rows && SeriesChoice.agrees w r then
        if SeriesChoice.journal h.job w r i then
          if SeriesChoice.price u w r ≤ h.cap then
            if r.rows.length = (h.feed w).length then
              if full then LiveOnce.current t w n r
                (TimedLog.replay h.environment h.start r.events).2
              else .tested
            else .length
          else .price
        else .journal
      else .blocked
    | _ => .blocked
  else .noGroup

def after (t : Task) (w : World) (n : Nat) (full : Bool) :=
  LiveOnce.visit t w n (fun r z => if full then LiveOnce.current t w n r z else .tested)

theorem sameStop (t : Task) (w : World) (n : Nat) (full : Bool) :
    after t w n full = before t w n full := by
  let u := atCut t n
  let r := PulseCost.attempt u.task w t.plan
  let z := TimedLog.replay u.task.environment u.task.start r.events
  change (if WeaveRead.keep t.original u t.plan then
      LiveOnce.row u w r (u.task.feed w)
        (fun a b => if full then LiveOnce.current t w n a b else .tested)
    else .noGroup) = _
  unfold before
  change _ = if WeaveRead.keep t.original u t.plan then
    (match r.exit with
    | .issue i =>
      if ReceiptUse.clear (u.prior ++ r.events) &&
         NoGap.check u.task.environment u.task.start [] r.rows && SeriesChoice.agrees w r then
        if SeriesChoice.journal u.task.job w r i then
          if SeriesChoice.price u w r ≤ u.task.cap then
            if r.rows.length = (u.task.feed w).length then
              if full then LiveOnce.current t w n r z.2 else .tested
            else .length
          else .price
        else .journal
      else .blocked
    | _ => .blocked)
    else .noGroup
  unfold LiveOnce.row SeriesChoice.price PulseCost.cost
  cases r.exit <;> rfl

theorem decision (t : Task) (w : World) (n : Nat) (full : Bool) :
    (before t w n full).ok =
    (if full then TaskBridge.live t w n else TaskBridge.tested t w n) := by
  rw [← sameStop]
  cases full
  · exact LiveOnce.tested_eq _ _ _
  · exact LiveOnce.identical _ _ _

-- Number of group rows that reach integrity and affordability,
-- respectively. An intact row first passed through integrity, even
-- if the receipt or its budget comparison later fails.
def demand (t u : Trial) (p : LawfulTree.Plan) : List World → Bool × Nat × Nat
  | [] => (true,0,0)
  | w::ws =>
    if WeaveRead.intact t w p (u.task.feed w) then
      if WeaveRead.affordable u w p then
        let a := demand t u p ws
        (a.1,1+a.2.1,1+a.2.2)
      else (false,1,1)
    else (false,1,0)

theorem population (t u : Trial) (p : LawfulTree.Plan) (ws : List World) :
    let k := demand t u p ws
    k.1 = ws.all (LiveOnce.groupRow t u p) ∧
    k.2.1 ≤ ws.length ∧ k.2.2 ≤ k.2.1 ∧ k.2.1 ≤ k.2.2+1 ∧
    (k.1 = true → k.2.2 = ws.length) := by
  induction ws with
  | nil => simp [demand]
  | cons w ws ih =>
    have g : LiveOnce.groupRow t u p w =
        (WeaveRead.intact t w p (u.task.feed w) && WeaveRead.affordable u w p) := rfl
    cases h : WeaveRead.intact t w p (u.task.feed w) <;>
      cases j : WeaveRead.affordable u w p <;>
      simp only [demand,h,j,g,List.all_cons,List.length_cons,Bool.false_eq_true,
        if_true,if_false,Bool.false_and,Bool.true_and] at * <;> grind

def tally (t : Task) (n : Nat) :=
  demand t.original (atCut t n) t.plan (RiskValue.groups t.original.task.job.c).flatten

theorem groupCount (t : Task) (n : Nat) :
    let z := tally t n
    z.1 = WeaveRead.keep t.original (atCut t n) t.plan ∧
    z.2.2 ≤ z.2.1 ∧ z.2.1 ≤ (RiskValue.groups t.original.task.job.c).flatten.length ∧
    (z.1 = true → z.2.1 = z.2.2) := by
  have a := population t.original (atCut t n) t.plan (RiskValue.groups t.original.task.job.c).flatten
  refine ⟨?_,a.2.2.1,a.2.1,fun h =>
    Nat.le_antisymm (Nat.le_trans a.2.1 (Nat.le_of_eq (a.2.2.2.2 h).symm)) a.2.2.1⟩
  rw [tally,a.1,← LiveOnce.groups]
  simp [LiveOnce.keep]

-- Each flag is charged at most once per selected row. The history check
-- already generates a distinct report for each group member. Only
-- regeneration of the same current input there is counted below.
structure Work where
  feed : Nat
  selectedScan : Nat
  commandReplay : Nat
  sourceReplay : Nat
  deriving DecidableEq

def journal : Stage → Nat
  | .noGroup | .blocked => 0
  | _ => 1

def price : Stage → Nat
  | .price | .length | .tested | .clock | .tickets _ => 1
  | _ => 0

def lengthCheck : Stage → Nat
  | .length | .tested | .clock | .tickets _ => 1
  | _ => 0

def aged : Stage → Nat
  | .tickets _ => 1
  | _ => 0

def oldWork (s : Stage) (full : Bool) (seen intact : Nat) : Work :=
  let calls := 1 + (if full then 1 else 0) + aged s
  ⟨seen + intact + calls + lengthCheck s, calls, journal s + price s, price s + aged s⟩

def newWork (s : Stage) (seen : Nat) : Work :=
  ⟨seen + 1, 1, journal s, price s⟩

def removed (s : Stage) (full : Bool) (intact : Nat) : Work :=
  let redundant := (if full then 1 else 0) + aged s
  ⟨intact + redundant + lengthCheck s,redundant,price s,aged s⟩

def readings (t : Task) (w : World) (n : Nat) (full : Bool) :=
  let g := tally t n
  (oldWork (before t w n full) full g.2.1 g.2.2,
   newWork (after t w n full) g.2.1)

def charge (p d : Work) :=
  p.feed*d.feed + p.selectedScan*d.selectedScan +
  p.commandReplay*d.commandReplay + p.sourceReplay*d.sourceReplay

-- Same rates for retained operations, independent extra charges on both
-- sides. Differently priced retained work must also be repriced.
theorem saved (t : Task) (w : World) (n : Nat) (full : Bool)
    (p : Work) (oldOther newOther : Nat) :
    let seen := (tally t n).2
    let d := readings t w n full
    let drop := removed (after t w n full) full seen.2
    d.1.feed = d.2.feed + drop.feed ∧
    d.1.selectedScan = d.2.selectedScan + drop.selectedScan ∧
    d.1.commandReplay = d.2.commandReplay + drop.commandReplay ∧
    d.1.sourceReplay = d.2.sourceReplay + drop.sourceReplay ∧
    (newOther + charge p d.2 < oldOther + charge p d.1 ↔
      newOther < oldOther + charge p drop) := by
  intro seen d drop
  have a : d.1.feed = d.2.feed + drop.feed := by
    simp only [d,drop,seen,readings,sameStop,oldWork,newWork,removed]
    omega
  have b : d.1.selectedScan = d.2.selectedScan + drop.selectedScan := by
    simp only [d,drop,readings,sameStop,oldWork,newWork,removed]
    omega
  have c : d.1.commandReplay = d.2.commandReplay + drop.commandReplay := by
    simp only [d,drop,readings,sameStop,oldWork,newWork,removed]
  have e : d.1.sourceReplay = d.2.sourceReplay + drop.sourceReplay := by
    simp only [d,drop,readings,sameStop,oldWork,newWork,removed]
  refine ⟨a,b,c,e,?_⟩
  simp only [charge,a,b,c,e,Nat.mul_add]
  omega

-- A successful live turn reaches both replays and all group rows.
theorem success (t : Task) (w : World) (n : Nat) (ok : TaskBridge.live t w n = true) :
    let m := (RiskValue.groups t.original.task.job.c).flatten.length
    readings t w n true = (⟨m+m+3+1,3,2,2⟩,⟨m+1,1,1,1⟩) := by
  intro m
  have yes : (before t w n true).ok = true := (decision _ _ _ true).trans ok
  have keep : WeaveRead.keep t.original (atCut t n) t.plan = true := by
    by_cases h : WeaveRead.keep t.original (atCut t n) t.plan = true
    · exact h
    · simp [before,h,Stage.ok] at yes
  have stamp : before t w n true = .tickets true := by
    have no : before t w n true ≠ .tested := by
      unfold before
      simp only [keep,if_true]
      split
      · split
        · split
          · split
            · split
              · dsimp only [LiveOnce.current]
                split <;> simp
              · simp
            · simp
          · simp
        · simp
      · simp
    cases e : before t w n true <;> simp [e,Stage.ok] at no yes ⊢
    exact yes
  have x := population t.original (atCut t n) t.plan
    (RiskValue.groups t.original.task.job.c).flatten
  have z := groupCount t n
  have p := z.1.trans keep
  have a : (tally t n).2.2 = m := x.2.2.2.2 p
  rw [readings,sameStop,stamp,z.2.2.2 p,a]
  rfl

open BatchCases (business)

theorem invalidated :
    let w : World := fun _ => true
    let bump := {business with currentPermit := fun n =>
      {(business.currentPermit n) with epoch := 2}}
    let revoke := {business with currentPermit := fun n =>
      {(business.currentPermit n) with slots := []}}
    let empty := {business with inputs := fun _ => []}
    let q := fun t => after t w 2 true
    q business = .tickets true ∧ q bump = .clock ∧ q revoke = .tickets false ∧
    q empty = .noGroup ∧
    readings business w 2 true = (⟨12,3,2,2⟩,⟨5,1,1,1⟩) ∧
    readings empty w 2 true = (⟨3,2,0,0⟩,⟨2,1,0,0⟩) := by
  decide +kernel

end LivePrice
