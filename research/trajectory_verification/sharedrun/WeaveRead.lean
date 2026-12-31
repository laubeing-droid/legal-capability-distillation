import CarryProof

namespace WeaveRead

open PulseRun LawfulTree
open CurrentRead (view)
open SeriesWatch (Domain Source intake)
open Frontier17 (World)
open SeriesChoice (Trial)
open PulseCost (attempt)

-- After an edit, validate the old signed answers and the old turn times
-- while advancing the new source. Reject at the first incompatible turn.
def inspect (d : Domain) (b : Terms) (i : Nat) :
    Source → Plan → List Ticket → List Ticket → List Nat → List Pulse → Bool
  | _,_,_,_,_,[] => false
  | s,p,bag,want,ts,x::xs =>
    let t := post d s x
    if x.event.time < s.floor ∨ EventTrack.clear d s x.event = false ∨
        bag.all (fresh d t x) = false then false
    else
      bag.all (fresh d (intake d s x.event) x) &&
      (if x.turn then
        match p with
        | .finish j =>
          decide (j ∈ b.ids ∧ j ∈ x.orders ∧ x.event.time ≤ x.permit.last ∧
            j = i ∧ want = [] ∧ ts = [x.event.time])
        | .ask k y z =>
          if k ∈ b.grant ∧ k ∈ b.up then
            match view d t x.permit x.event.time k with
            | none => false
            | some a =>
              let u : Ticket := ⟨a,x.event.time,x.permit.last⟩
              decide (want.head? = some u ∧ ts.head? = some x.event.time) &&
              inspect d b i t (if a.bit then y else z) (u::bag) want.tail ts.tail xs
          else false
      else inspect d b i t p bag want ts xs)

def Match (d : Domain) (s : Source) (bag : List Ticket) (i : Nat)
    (want : List Ticket) (ts : List Nat) (r : Report) :=
  r.exit = .issue i ∧ r.reads = want ∧ r.times = ts ∧ NoGap.check d s bag r.rows = true

private theorem silent (d : Domain) (s : Source) (bag : List Ticket) (i : Nat)
    (want : List Ticket) (ts : List Nat) (x : Pulse) (off : x.turn = false) (r : Report) :
    Match d s bag i want ts (put x none r) ↔
      bag.all (fresh d (intake d s x.event) x) = true ∧
      Match d (post d s x) bag i want ts r := by
  simp [Match,put,Report.reads,Report.times,Report.used,off,NoGap.check,
    and_comm,and_left_comm,and_assoc]

private theorem query (d : Domain) (s : Source) (bag : List Ticket) (i : Nat)
    (want : List Ticket) (ts : List Nat) (x : Pulse) (on : x.turn = true)
    (u : Ticket) (r : Report) :
    Match d s bag i want ts (put x (some u) r) ↔
      bag.all (fresh d (intake d s x.event) x) = true ∧
      (want.head? = some u ∧ ts.head? = some x.event.time) ∧
      Match d (post d s x) (u::bag) i want.tail ts.tail r := by
  cases want <;> cases ts <;>
    simp [Match,put,Report.reads,Report.times,Report.used,on,NoGap.check,
      and_comm,and_left_comm,and_assoc] <;> grind

private theorem submit (d : Domain) (s : Source) (bag : List Ticket) (i j : Nat)
    (want : List Ticket) (ts : List Nat) (x : Pulse) (on : x.turn = true) :
    Match d s bag i want ts (halt x (.issue j)) ↔
      bag.all (fresh d (intake d s x.event) x) = true ∧ j = i ∧
      want = [] ∧ ts = [x.event.time] := by
  simp [Match,halt,Report.reads,Report.times,Report.used,on,NoGap.check,
    and_comm,and_left_comm,and_assoc] <;> grind


theorem exactScan (d : Domain) (b : Terms) (i : Nat)
    (s : Source) (p : Plan) (bag want : List Ticket) (ts : List Nat) (xs : List Pulse) :
    inspect d b i s p bag want ts xs = true ↔
      Match d s bag i want ts (scan d b s p bag xs) := by
  induction xs generalizing s p bag want ts with
  | nil => simp [inspect,Match,scan]
  | cons x xs ih =>
    simp only [inspect,scan]
    split
    · simp [Match,halt]
    · rw [Bool.and_eq_true]
      cases on : x.turn with
      | false =>
        simp only [Bool.false_eq_true,if_false,silent d s bag i want ts x on,ih]
      | true =>
        simp only [if_true]
        cases p with
        | finish j =>
          simp only [decide_eq_true_eq]
          split
          · rw [submit _ _ _ _ _ _ _ _ on]
            grind
          · simp only [Match,halt]; grind
        | ask k y z =>
          simp only
          split
          · cases view d (post d s x) x.permit x.event.time k
            · simp [Match,halt]
            · rw [query _ _ _ _ _ _ _ on]
              simp only [Bool.and_eq_true,decide_eq_true_eq,ih]
          · simp [Match,halt]

def intact (t : Trial) (w : World) (p : Plan) (ys : List Pulse) :=
  let h := t.task
  let old := attempt h w p
  match old.exit with
  | .issue i =>
    inspect h.environment h.job.c.terms i h.start p [] old.reads old.times ys
  | _ => false

theorem criterion (t : Trial) (w : World) (p : Plan) (ys : List Pulse)
    {i : Nat} (old : (attempt t.task w p).exit = .issue i) :
    intact t w p ys = true ↔
      let h := t.task
      let r := attempt h w p
      Match h.environment h.start [] i r.reads r.times
        (scan h.environment h.job.c.terms h.start p [] ys) := by
  simp only [intact,old,exactScan]


def Fixed (t u : Trial) :=
  t.task.job = u.task.job ∧ t.task.environment = u.task.environment ∧
    t.task.start = u.task.start

def SameRead (r q : Report) :=
  q.exit = r.exit ∧ q.reads = r.reads ∧ q.times = r.times

def Retained (t u : Trial) (p : Plan) :=
  ∀ ws ∈ RiskValue.groups t.task.job.c, ∀ w ∈ ws,
    SameRead (attempt t.task w p) (attempt u.task w p)

-- Replay prices and receipt keys on the new actual prefix. The old
-- journal check can be reused if the exact reads and times survived.
def affordable (u : Trial) (w : World) (p : Plan) :=
  let q := attempt u.task w p
  ReceiptUse.clear (u.prior ++ q.events) && decide (SeriesChoice.price u w q ≤ u.task.cap)

def keep (t u : Trial) (p : Plan) :=
  (RiskValue.groups t.task.job.c).all fun ws => ws.all fun w =>
    intact t w p (u.task.feed w) && affordable u w p

theorem oneRow (t u : Trial) (w : World) (p : Plan) (same : Fixed t u)
    (old : SeriesChoice.row t w (attempt t.task w p) = true) :
    (intact t w p (u.task.feed w) && affordable u w p) = true ↔
    SeriesChoice.row u w (attempt u.task w p) = true ∧
      SameRead (attempt t.task w p) (attempt u.task w p) := by
  let i := (run w p).1
  let r := attempt t.task w p
  let q := attempt u.task w p
  have ex : r.exit = .issue i := (SeriesChoice.replay t p w old).1
  have eq : intact t w p (u.task.feed w) = true ↔
      Match u.task.environment u.task.start [] i r.reads r.times q := by
    have h := criterion t w p (u.task.feed w) ex
    dsimp only at h
    rw [same.1,same.2.1,same.2.2] at h
    exact h
  change SeriesChoice.row t w r = true at old
  simp only [SeriesChoice.row,ex,Bool.and_eq_true] at old
  rw [Bool.and_eq_true,eq]
  change Match _ _ _ _ _ _ q ∧ affordable u w p = true ↔
    SeriesChoice.row u w q = true ∧ SameRead r q
  constructor
  · rintro ⟨⟨issue,read,time,gap⟩,ok⟩
    have pay : ReceiptUse.clear (u.prior ++ q.events) = true ∧
        decide (SeriesChoice.price u w q ≤ u.task.cap) = true :=
      Bool.and_eq_true_iff.mp ok
    have log : q.log = r.log := by simp only [Report.log,read]
    have agree : SeriesChoice.agrees w q = SeriesChoice.agrees w r := by
      rw [SeriesChoice.agrees,SeriesChoice.agrees,log]
    have journal : SeriesChoice.journal u.task.job w q i =
        SeriesChoice.journal t.task.job w r i := by
      simp only [SeriesChoice.journal,same.1,time,log]
    refine ⟨?_,issue.trans ex.symm,read,time⟩
    simp only [SeriesChoice.row,issue,Bool.and_eq_true,agree,journal]
    exact ⟨⟨⟨⟨pay.1,gap⟩,old.1.1.2⟩,old.1.2⟩,pay.2⟩
  · rintro ⟨pass,e,read,time⟩
    have issue := e.trans ex
    simp only [SeriesChoice.row,issue,Bool.and_eq_true] at pass
    exact ⟨⟨issue,read,time,pass.1.1.1.2⟩,
      Bool.and_eq_true_iff.mpr ⟨pass.1.1.1.1,pass.2⟩⟩

theorem preserved (t u : Trial) (n : Nat) (p : Plan) (same : Fixed t u)
    (old : SeriesChoice.Fit t n p) :
    keep t u p = true ↔ SeriesChoice.Fit u n p ∧ Retained t u p := by
  obtain ⟨legal,passed⟩ := old
  simp only [SeriesChoice.audit,Bool.and_eq_true,List.all_eq_true] at passed
  simp only [keep,List.all_eq_true,SeriesChoice.Fit,SeriesChoice.audit,
    Bool.and_eq_true,← same.1,Retained]
  have row := fun ws m w h => oneRow t u w p same (passed.2 ws m w h)
  constructor
  · intro valid
    have both := fun ws m w h =>
      (row ws m w h).mp (Bool.and_eq_true_iff.mpr (valid ws m w h))
    exact ⟨⟨legal,passed.1,fun ws m w h => (both ws m w h).1⟩,
      fun ws m w h => (both ws m w h).2⟩
  · rintro ⟨⟨_,_,all⟩,sameLog⟩ ws m w h
    exact Bool.and_eq_true_iff.mp ((row ws m w h).mpr ⟨all ws m w h,sameLog ws m w h⟩)


-- A plan need not remain optimal. Preserve its actual witnesses and
-- internal audit while recomputing the price of the new path.
theorem warranted (t u : Trial) (n : Nat) (p : Plan) (same : Fixed t u)
    (old : SeriesChoice.Fit t n p) (retained : keep t u p = true)
    (ws : List World) (reg : ws ∈ RiskValue.groups t.task.job.c) (w : World) (m : w ∈ ws) :
    let q := attempt u.task w p
    SameRead (attempt t.task w p) q ∧ TemporalClosure.Continuity u w p q ∧
      JointScope.Audit u.task.job q.times w ((run w p).1,q.log) ∧
      TemporalClosure.Accounts u w p q := by
  obtain ⟨fit,saved⟩ := (preserved t u n p same old).mp retained
  have rows := fit.2
  simp only [SeriesChoice.audit,Bool.and_eq_true,List.all_eq_true] at rows
  have pass := rows.2 ws (same.1 ▸ reg) w m
  have test := (SeriesChoice.replay u p w pass).2.2.2.2.1
  have audit := SeriesChoice.deliver _ _ _ _ rows.1 test
  exact ⟨saved ws reg w m,TemporalClosure.continuous u w p pass,audit,
    TemporalClosure.accounts _ _ _ pass audit⟩

private theorem gapSplit (d : Domain) (s : Source) (bag : List Ticket) (xs ys : List Row) :
    NoGap.check d s bag (xs ++ ys) =
      (NoGap.check d s bag xs &&
        NoGap.check d (EpochProof.after d s xs) ((EpochProof.tickets xs).reverse ++ bag) ys) := by
  induction xs generalizing s bag with
  | nil => rfl
  | cons z xs ih =>
    obtain ⟨x,u⟩ := z
    simp only [List.cons_append,NoGap.check,ih,EpochProof.advance,Bool.and_assoc]
    cases u <;> simp [EpochProof.tickets,List.append_assoc]

private def glue (r q : Report) : Report := ⟨q.exit,r.rows ++ q.rows⟩

private theorem addReads (r q : Report) :
    (glue r q).reads = r.reads ++ q.reads := by
  simp [glue,Report.reads]

private theorem addTimes (r q : Report) :
    (glue r q).times = r.times ++ q.times := by
  simp [glue,Report.times,Report.used]

private def sourceAt (d : Domain) (s : Source) (r : Report) :=
  (TimedLog.replay d s (EpochProof.events r.rows)).2.base

private theorem addGaps (d : Domain) (s : Source) (r q : Report) :
    NoGap.check d s [] (glue r q).rows =
      (NoGap.check d s [] r.rows && NoGap.check d (sourceAt d s r) r.reads.reverse q.rows) := by
  simp only [glue,gapSplit,EpochProof.actual,List.append_nil]
  rfl

-- The first argument after the plan is a trusted, previously checked
-- prefix. Rebuild the source and revisit observation checks on the edited
-- suffix when the prefix has not terminated.
def recheck (d : Domain) (b : Terms) (s : Source) (p : Plan)
    (front old : Report) (i : Nat) (suffix : List Pulse) :=
  if front.exit = .short then
    inspect d b i (sourceAt d s front) (CarryProof.rest p front.reads)
      front.reads.reverse (old.reads.drop front.reads.length)
      (old.times.drop front.times.length) suffix
  else true


private def suffixRun (d : Domain) (b : Terms) (s : Source) (p : Plan)
    (front : Report) (xs : List Pulse) :=
  scan d b (sourceAt d s front) (CarryProof.rest p front.reads) front.reads.reverse xs

private theorem opened (d : Domain) (b : Terms) (s : Source) (p : Plan)
    (front : Report) (xs : List Pulse) (h : front.exit = .short) :
    CarryProof.join d b s p [] front xs = glue front (suffixRun d b s p front xs) := by
  simp only [CarryProof.join,if_pos h,List.append_nil]
  rfl

theorem splice (d : Domain) (b : Terms) (s : Source) (p : Plan) (i : Nat)
    (left right middle : List Pulse)
    (ok : (scan d b s p [] (left ++ right)).exit = .issue i)
    (gap : NoGap.check d s [] (scan d b s p [] (left ++ right)).rows = true) :
    let old := scan d b s p [] (left ++ right)
    let front := scan d b s p [] left
    recheck d b s p front old i (middle ++ right) =
      inspect d b i s p [] old.reads old.times (left ++ middle ++ right) := by
  dsimp only
  apply Bool.eq_iff_iff.mpr
  rw [exactScan,List.append_assoc]
  rw [CarryProof.resume d b s p [] left right] at ok gap ⊢
  rw [CarryProof.resume d b s p [] left (middle ++ right)]
  generalize scan d b s p [] left = r at ok gap ⊢
  by_cases h : r.exit = .short
  · rw [opened _ _ _ _ _ _ h] at ok gap
    rw [opened _ _ _ _ _ right h,opened _ _ _ _ _ (middle ++ right) h]
    have pre := (Bool.and_eq_true_iff.mp ((addGaps _ _ _ _).symm ▸ gap)).1
    rw [recheck,if_pos h,addReads,addTimes,List.drop_left,List.drop_left,exactScan]
    change Match _ _ _ _ _ _ (suffixRun d b s p r (middle ++ right)) ↔ _
    simp only [Match,addReads,addTimes,addGaps,pre,Bool.true_and,List.append_cancel_left_eq]
    rfl
  · simp only [CarryProof.join,if_neg h] at ok gap ⊢
    simp [recheck,Match,ok,gap]


-- Synthetic shared stream. A rule with an active deadline is consumed
-- at the first question. Its negative result on key 4 is part of the seal.
private def rule (ds : List Nat) : Watch19.Rule :=
  ⟨1,8,.test 4 (some 9) (.leaf ⟨0,[]⟩) (.leaf ⟨1,ds⟩)⟩
private def domain : Domain :=
  ⟨[0],by decide,5,3,.atomic,fun _ => none,fun id =>
    if id = 7 then some ⟨5,2,[⟨0,some (rule []),some (rule [1])⟩]⟩ else none⟩
private def start : Source := ⟨fun _ => some (rule [1]),fun _ => none,0⟩
private def grant : CurrentRead.Permit := ⟨1,1,8,[0],[4]⟩
private def tick (t : Nat) (on : Bool) : Pulse :=
  ⟨⟨t,[],by simp,.stay⟩,grant,[1],on⟩
private def x := {tick 1 true with orders := []}
private def z := tick 4 true
private def revoked := {tick 2 false with permit := {grant with facts := []}}
private def restore := {tick 2 false with event := ⟨2,[],by simp,.externalSheet 7⟩}
private def write (k : Nat) := {tick 0 false with event := ⟨0,[(k,some 0)],by simp,.stay⟩}
private def p := ObserveValue.informed
private def world : World := fun _ => true
private def task (xs : List Pulse) (cap : Nat := 5000) : Trial :=
  let c := {ObserveValue.exampleCase with time := 7,limit := 2,first := [world]}
  let a : FieldGate.Permit := ⟨9,[0,9],8⟩
  let v : FrozenOrders.Stamp := ⟨7,2,1,1⟩
  let j : LiveChoice.Job := ⟨c,domain,start,a,FrozenOrders.freeze v c a,v⟩
  ⟨⟨j,domain,start,fun _ => xs,cap⟩,[]⟩
private def base := task [x,z]
private def report (xs : List Pulse) := attempt (task xs).task world p
private def revise (xs : List Pulse) :=
  recheck domain base.task.job.c.terms start p (report [x]) (report [x,z]) 1 (xs ++ [z])

theorem retroactive :
    p ∈ SeriesChoice.choose base 1 ∧
    (report [x,z,revoked]).exit = .issue 1 ∧
    keep base (task [x,z,revoked]) p = true ∧
    (report [x,revoked,tick 3 false,z]).exit = .stale ∧
    revise [revoked,tick 3 false] = false ∧
    keep base (task [x,revoked,tick 3 false,z]) p = false ∧
    revise [tick 2 false,tick 3 false] = true := by
  decide +kernel

theorem invisible :
    let q := report [x,restore,z]
    let r := report [x,z]
    let a := post domain start x
    let b := post domain a restore
    a.rules 0 = b.rules 0 ∧ (intake domain a restore.event).rules 0 ≠ a.rules 0 ∧
    q.exit = .issue 1 ∧ q.reads = r.reads ∧ q.times = r.times ∧
    NoGap.check domain start [] q.rows = false ∧
    revise [restore] = false ∧ keep base (task [x,restore,z]) p = false := by
  decide +kernel

theorem newWitness :
    let ys := [write 4,x,z]
    let q := report ys
    let r := report [x,z]
    q.exit = r.exit ∧ q.log = r.log ∧ q.reads ≠ r.reads ∧
    p ∈ SeriesChoice.poolAt (task ys) 1 ∧ keep base (task ys) p = false ∧
    keep base (task [write 7,x,z]) p = true := by
  decide +kernel

theorem priceChange :
    let ys := [x,tick 2 false,z]
    let paid := SeriesChoice.price base world (report [x,z])
    let u := task ys paid
    intact base world p ys = true ∧
    paid < SeriesChoice.price u world (report ys) ∧
    keep base u p = false ∧ keep base (task ys) p = true := by
  decide +kernel

end WeaveRead
