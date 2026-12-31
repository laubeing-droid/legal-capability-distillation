import EchoFold
import GroupReuse

namespace RelayGate
open ActionBank BookClosure TaskBridge
open EndWitness (Seal tag)
open IndexedGate (Plan merge)
open RawReply (Proof)
open CheckCost (Tariff)
open Frontier17 (World)

-- Route on the bound endpoint and the first demand, never on which
-- implementation would return a cheaper or more favorable answer.
structure Rule where
  receiptAt : Option Nat
  groupAt : Option Nat

def automatic : Rule := ⟨some 8,some 3⟩
def ordinary : Rule := ⟨none,none⟩

def fold (r : Rule) (d : Packet) :=
  r.receiptAt.any (fun n => decide (n ≤ d.last))

def share (r : Rule) (p : Plan) (d : Packet) :=
  p.shareLive && r.groupAt.any (fun n =>
    d.statement.head?.any (fun l => decide (n ≤ l.serial+1)))

def original (p : Plan) (t : Task) (w : World) (d : Packet) :=
  IndexedGate.checkEnd p t w d && FrontGate.within d &&
    CutScan.run (IndexedGate.control p t w) 0 d.statement

def authorization (r : Rule) (p : Plan) (t : Task) (w : World) (d : Packet) :=
  if share r p d then GroupReuse.scan p t w d else original p t w d

theorem authorized (r : Rule) (p : Plan) (t : Task) (w : World) (d : Packet) :
    authorization r p t w d = original p t w d := by
  simp [authorization,original,GroupReuse.equivalent]

-- The external proof inventory, forward verification, purchase amounts
-- and business cap are all retained, including after a fast receipt scan.
def finish (r : Rule) (t : Task) (w : World) (d : Packet) (ps : List Proof) (c : Tariff)
    (xs : List Event) : Option (List Event) :=
  if fold r d then
    if EchoFold.check (target t w) d xs && CheckCost.inventory ps xs then
      let z := CheckCost.visit ps xs
      if z.1 then
        if filing t w d.last + (total d xs + z.2 + CheckCost.extra c d) ≤ t.budget then
          some xs
        else none
      else none
    else none
  else OneVisit.finish t w d ps c xs

theorem finish_eq (r : Rule) (t : Task) (w : World) (d : Packet) (ps : List Proof)
    (c : Tariff) (xs : List Event) :
    finish r t w d ps c xs = OneVisit.finish t w d ps c xs := by
  unfold finish
  rw [EchoFold.equivalent]
  split <;> rfl

def accept (r : Rule) (p : Plan) (t : Task) (w : World) (d : Packet)
    (ps : List Proof) (c : Tariff) : Option (List Event) := do
  let xs ← merge p d
  if authorization r p t w d then finish r t w d ps c xs else none

def execute (r : Rule) (p : Plan) (s : Seal) (t : Task) (g i : Nat) (d : Packet)
    (ps : List Proof) (c : Tariff) : Option (List Event) := do
  let w ← CallPlan.resolve s t g i d
  accept r p t w d ps c

theorem replacement (r : Rule) (p : Plan) (s : Seal) (t : Task) (g i : Nat) (d : Packet)
    (ps : List Proof) (c : Tariff) :
    execute r p s t g i d ps c = IndexedGate.execute p s t g i d ps c := by
  simp only [execute,CallPlan.resolve,accept,authorized,finish_eq,original,IndexedGate.execute,
    IndexedGate.accept]
  split
  · cases h : (RiskValue.groups t.original.task.job.c)[g]? <;> rfl
  · rfl

theorem fallback (p : Plan) (d : Packet) :
    (fold ordinary d = false ∧ share ordinary p d = false) ∧
    (d.last < 8 → fold automatic d = false) ∧
    (d.statement = [] → share automatic p d = false) := by
  simp [fold,share,ordinary,automatic]
  grind

theorem binding (r : Rule) (p : Plan) (s : Seal) (t : Task) (g i : Nat) (d : Packet)
    (ps : List Proof) (c : Tariff) (xs : List Event) :
    execute r p s t g i d ps c = some xs ↔
      s = tag t g i d ∧ indexed t g i d ps c = some xs ∧
      EventOrder.Covers s.limit d.left d.right ∧ xs.map Event.serial = List.range s.limit := by
  rw [replacement,IndexedGate.replacement,FrontGate.replacement,EndWitness.binding]

end RelayGate
