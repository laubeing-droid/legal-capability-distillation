import SlotJoint

namespace GroupReuse
open Frontier17 (World)
open PulseRun (Pulse)
open BookClosure (Packet closed)
open IndexedGate (Plan checkEnd control)
open TaskBridge (Task atCut)

-- Fixed task and plan, one retrospective check. The tag predicate is
-- exactly a test on the already visible headers, with no payload access.
def clear (last : Nat) (z : Nat × Pulse) := decide (z.1 = 0 ∨ last < z.1)

def guard (t : Task) (last : Nat) :=
  (RiskValue.groups t.original.task.job.c).all fun ws =>
    ws.all fun w => (t.inputs w).all (clear last)

theorem visible (xs : List (Nat × Pulse)) (last : Nat) :
    xs.all (clear last) =
      (((xs.map Prod.fst).filter (fun k => decide (k ≤ last))).all (fun k => decide (k = 0))) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    by_cases h : z.1 ≤ last
    · simp [clear,← ih,h,Nat.not_lt.mpr h]
    · simp [clear,← ih,h,Nat.lt_of_not_le h]

private theorem sameCut (xs : List (Nat × Pulse)) (n last : Nat)
    (h : n ≤ last) (ok : xs.all (clear last) = true) :
    xs.filter (fun z => decide (z.1 ≤ n)) = xs.filter (fun z => decide (z.1 ≤ last)) := by
  induction xs with
  | nil => rfl
  | cons z xs ih =>
    rw [List.all_cons] at ok
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    have u : z.1 = 0 ∨ last < z.1 := of_decide_eq_true a
    have e : (z.1 ≤ n) = (z.1 ≤ last) := propext (by omega)
    simp only [List.filter_cons,ih b,decide_eq_true_eq,e]

-- Every member is kept in its own original position, including duplicates.
theorem inherited (t : Task) (last n : Nat) (ok : guard t last = true)
    (done : LiveOnce.keep t.original (atCut t last) t.plan = true) (le : n ≤ last) :
    LiveOnce.keep t.original (atCut t n) t.plan = true := by
  apply List.all_eq_true.mpr
  intro ws m
  apply List.all_eq_true.mpr
  intro w i
  have a := List.all_eq_true.mp (List.all_eq_true.mp ok ws m) w i
  have b := List.all_eq_true.mp (List.all_eq_true.mp done ws m) w i
  have e : (atCut t n).task.feed w = (atCut t last).task.feed w :=
    congrArg (List.map Prod.snd) (sameCut _ _ _ le a)
  dsimp only [LiveOnce.groupRow] at b ⊢
  rw [e]
  exact b

-- This branch still evaluates the selected row, its current residual
-- and every ticket at n. It is never an authorization cache.
private def selected (t : Task) (w : World) (n : Nat) :=
  let u := atCut t n
  let ys := u.task.feed w
  let r := PulseRun.scan u.task.environment u.task.job.c.terms u.task.start t.plan [] ys
  (LiveOnce.row u w r ys (LiveOnce.current t w n)).ok

private def guarded (t : Task) (w : World) (last n : Nat) :=
  if n ≤ last then selected t w n else LiveOnce.live t w n

private theorem granted (p : Plan) (t : Task) (w : World) (d : Packet)
    (a : checkEnd p t w d = true) :
    LiveOnce.keep t.original (atCut t d.last) t.plan = true := by
  rw [(IndexedGate.sameControls p t w d).2] at a
  have b := (Bool.and_eq_true_iff.mp a).2
  exact (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp b).1).1

private theorem sameRead (p : Plan) (t : Task) (w : World) (d : Packet)
    (a : checkEnd p t w d = true) (b : guard t d.last = true) :
    guarded t w d.last = LiveOnce.live t w := by
  funext n
  unfold guarded
  split
  · next h =>
    have yes := inherited t d.last n b (granted p t w d a) h
    dsimp only [LiveOnce.live,LiveOnce.visit]
    rw [if_pos yes]
    rfl
  · rfl

-- This is reached only after a successful merge at the call site.
def scan (p : Plan) (t : Task) (w : World) (d : Packet) :=
  checkEnd p t w d && FrontGate.within d &&
    (if p.shareLive && guard t d.last then
       CutScan.run { FrontGate.query t w with read := guarded t w d.last } 0 d.statement
     else CutScan.run (control p t w) 0 d.statement)

theorem equivalent (p : Plan) (t : Task) (w : World) (d : Packet) :
    scan p t w d = (checkEnd p t w d && FrontGate.within d &&
      CutScan.run (control p t w) 0 d.statement) := by
  unfold scan
  cases h : checkEnd p t w d
  · rfl
  · split
    · next u =>
      obtain ⟨yes,ok⟩ := Bool.and_eq_true_iff.mp u
      unfold IndexedGate.control
      rw [sameRead p t w d h ok,if_pos yes]
    · rfl

-- Audit predicates only. The evaluator does not recompute the merge.
def attempted (p : Plan) (t : Task) (w : World) (d : Packet) :=
  (closed d).isSome && checkEnd p t w d && FrontGate.within d && p.shareLive

def hit (p : Plan) (t : Task) (w : World) (d : Packet) :=
  attempted p t w d && guard t d.last

end GroupReuse
