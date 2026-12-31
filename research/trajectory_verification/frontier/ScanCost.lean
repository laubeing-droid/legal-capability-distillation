import FrontGate

namespace ScanCost
open CutScan CutBill FrontGate TaskBridge BookClosure ActionBank
open Frontier17 (World)
open DispatchBook (Line)
open CheckCost (Tariff)
open RawReply (Proof)

-- Execution prices are separate from TaskBridge.cost. The two sides may
-- charge different rates for the very same row, cut and forward visit.
structure Quotes where
  common : Nat
  oldOther : Nat
  newOther : Nat
  before : Price Line
  after : Price Line
  guard : Line → Nat
  first : Nat
  second : Nat
  single : Nat
  retention : Nat

-- A guard reads through and including the first offending serial.
def guardFee (p : Line → Nat) (last : Nat) : List Line → Nat
  | [] => 0
  | l::ls => p l + if l.serial < last then guardFee p last ls else 0

theorem guardBound (p : Line → Nat) (last : Nat) (ls : List Line) :
    guardFee p last ls ≤ WorkUnion.bill p ls ∧
    (ls.all (fun l => decide (l.serial < last)) = true →
      guardFee p last ls = WorkUnion.bill p ls) := by
  induction ls with
  | nil => simp [guardFee,WorkUnion.bill]
  | cons l ls ih =>
    by_cases h : l.serial < last <;> simp [h,WorkUnion.bill,guardFee] at * <;> omega

-- The unchanged declared intake, call charges and outside verification
-- are retained even on rejection. Unreconciled amounts are not certified.
def base (p : Quotes) (d : Packet) := outstanding d + p.common

-- Operate after the shared release prelude. This is a replay meter.
-- The actual optimized Boolean loop neither builds its log nor runs
-- the old alternative. Extra charges include all unmetered work.
def stage (fast : Bool) (p : Quotes) (t : Task) (w : World) (d : Packet)
    (ps : List Proof) (c : Tariff) (xs : List Event) :
    Option (List Event) × Nat :=
  let outside := base p d + (if fast then p.newOther else p.oldOther)
  let control := if fast then guardFee p.guard d.last d.statement else 0
  if fast && !within d then (none,outside + control)
  else
    let q := query t w
    let pay := if fast then p.after else p.before
    let bill := outside + control + CutBill.invoice pay (log q fast 0 d.statement)
    if (if fast then run q 0 d.statement else baseline q d.statement) then
      let z := OneVisit.metered fast t w d ps c xs p.first p.second p.single p.retention
      (z.1,bill + z.2.2)
    else (none,bill)

-- Charge for the exact stopping branch, including a passing scan followed
-- by a book refusal, a visit failure or an insufficient business budget.
def endFees (p : Quotes) (t : Task) (w : World) (d : Packet)
    (ps : List Proof) (xs : List Event) :=
  if baseline (query t w) d.statement then
    OneVisit.fees (OneVisit.gate t w d ps xs) (CheckCost.visit ps xs).1
      p.first p.second p.single p.retention
  else (0,0)

theorem alignment (p : Quotes) (t : Task) (w : World) (d : Packet)
    (ps : List Proof) (c : Tariff) (xs : List Event)
    (order : closed d = some xs) (pre : prior t w d = true) (fast : Bool) :
    (stage fast p t w d ps c xs).1 = release t w d ps c := by
  have a := OneVisit.ledger t w d ps c xs p.first p.second p.single p.retention
  have h : Ready (query t w).read 0 := by intro j m; omega
  cases fast
  · have old : checkpoint t w d = baseline (query t w) d.statement := by
      rw [← equivalent,pre,identical _ _ _ h,Bool.true_and]
    simp only [stage,release,order,bind,Option.bind,old,Bool.false_and,
      Bool.false_eq_true,if_false,a.1,OneVisit.finish_eq]
    cases b : baseline (query t w) d.statement <;> rfl
  · rw [← same]
    simp only [stage,issue,order,bind,Option.bind,pre,Bool.true_and,if_true,a.2.1]
    cases g : within d <;> cases b : run (query t w) 0 d.statement <;> rfl

-- First price all retained calls at their original rates. Compare with
-- their new rates only after removing exactly the duplicated work.
def net (p : Quotes) (t : Task) (w : World) (d : Packet)
    (ps : List Proof) (xs : List Event) : Prop :=
  let q := query t w
  let keep := log q true 0 d.statement
  let post := endFees p t w d ps xs
  let charge := p.newOther + guardFee p.guard d.last d.statement
  let ref := p.oldOther + CutBill.invoice p.before keep +
    omitted p.before 0 (demands q d.statement) + post.1
  (if within d then charge + CutBill.invoice p.after keep + post.2 else charge) < ref

theorem saving (p : Quotes) (t : Task) (w : World) (d : Packet)
    (ps : List Proof) (c : Tariff) (xs : List Event) :
    (stage true p t w d ps c xs).2 < (stage false p t w d ps c xs).2 ↔ net p t w d ps xs := by
  have a := OneVisit.ledger t w d ps c xs p.first p.second p.single p.retention
  have h : Ready (query t w).read 0 := by intro j m; omega
  have price := partition p.before (demands (query t w) d.statement) 0
  rw [← recorded _ _ true 0 h,← recorded _ _ false 0 h] at price
  simp only [stage,net,endFees,identical _ _ _ h,Bool.true_and,Bool.false_and,
    Bool.false_eq_true,if_true,if_false]
  cases u : within d <;> cases b : baseline (query t w) d.statement <;>
    simp only [a.1,a.2.1,Bool.not_true,Bool.not_false,Bool.false_eq_true,
      if_true,if_false] <;> omega

-- Lookup or closure failure and refusal by the common prelude incur
-- no cut queries. They retain the claim and both actual routing costs.
def locate (s : EndWitness.Seal) (t : Task) (g i : Nat) (d : Packet) :
    Option (World × List Event) := do
  if s = EndWitness.tag t g i d then
    let ws ← (RiskValue.groups t.original.task.job.c)[g]?
    let w ← ws[i]?
    let xs ← closed d
    if prior t w d then some (w,xs) else none
  else none

def meter (fast : Bool) (p : Quotes) (s : EndWitness.Seal) (t : Task)
    (g i : Nat) (d : Packet) (ps : List Proof) (c : Tariff) :=
  match locate s t g i d with
  | none => (none,base p d + if fast then p.newOther else p.oldOther)
  | some (w,xs) => stage fast p t w d ps c xs

theorem replay (fast : Bool) (p : Quotes) (s : EndWitness.Seal) (t : Task)
    (g i : Nat) (d : Packet) (ps : List Proof) (c : Tariff) :
    (meter fast p s t g i d ps c).1 = FrontGate.execute s t g i d ps c := by
  unfold meter locate FrontGate.execute
  by_cases b : s = EndWitness.tag t g i d
  · rw [if_pos b,if_pos b]
    cases u : (RiskValue.groups t.original.task.job.c)[g]? with
    | none => rfl
    | some ws =>
      simp only [bind,Option.bind]
      cases r : ws[i]? with
      | none => rfl
      | some w =>
        cases o : closed d with
        | none => simp [issue,o]
        | some xs =>
          cases a : prior t w d with
          | false => simp [issue,o,a]
          | true =>
            simp only [a,if_true]
            exact (alignment p t w d ps c xs o a fast).trans (same t w d ps c).symm
  · simp [b]

def win (p : Quotes) (s : EndWitness.Seal) (t : Task)
    (g i : Nat) (d : Packet) (ps : List Proof) :=
  match locate s t g i d with
  | none => p.newOther < p.oldOther
  | some (w,xs) => net p t w d ps xs

theorem cheaper (p : Quotes) (s : EndWitness.Seal) (t : Task)
    (g i : Nat) (d : Packet) (ps : List Proof) (c : Tariff) :
    (meter true p s t g i d ps c).2 < (meter false p s t g i d ps c).2 ↔
      win p s t g i d ps := by
  unfold meter win
  cases locate s t g i d with
  | none => simp
  | some pair => exact saving _ _ _ _ _ _ _

end ScanCost
