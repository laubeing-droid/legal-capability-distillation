import SlotMeter
import LiveOnce

namespace IndexedGate
open TaskBridge BookClosure ActionBank
open Frontier17 (World)
open EndWitness (Seal tag)
open RawReply (Proof)
open CheckCost (Tariff)

-- Choose from the input shape and a caller-supplied allocation allowance.
-- No candidate result, future receipt or inferred end enters this decision.
structure Plan where
  minRows : Nat
  maxCells : Nat
  shareLive : Bool
  deriving DecidableEq

inductive Route where
  | gap | small | space | indexed
  deriving DecidableEq

def route (p : Plan) (d : Packet) :=
  let count := d.left.length + d.right.length
  if d.last > count then Route.gap
  else if count < p.minRows then .small
  else if d.last > p.maxCells then .space
  else .indexed

def merge (p : Plan) (d : Packet) : Option (List Event) :=
  match route p d with
  | .gap => none
  | .small | .space => closed d
  | .indexed => SlotOrder.close d.last d.left d.right

theorem allowance (p : Plan) (d : Packet) :
    route p d = .indexed ↔
      d.last ≤ d.left.length+d.right.length ∧ p.minRows ≤ d.left.length+d.right.length ∧
      d.last ≤ p.maxCells := by
  simp only [route]
  grind

theorem ordered (p : Plan) (d : Packet) : merge p d = closed d := by
  have z : route p d = .gap → closed d = none := by
    intro h
    have b : d.left.length+d.right.length < d.last := by
      simp only [route] at h
      grind
    cases a : closed d with
    | none => rfl
    | some xs => have := SlotOrder.capacity _ _ _ _ a; omega
  unfold merge
  cases e : route p d with
  | gap => exact (z e).symm
  | small | space => rfl
  | indexed => exact SlotOrder.equivalent _ _ _

def control (p : Plan) (t : Task) (w : World) :=
  if p.shareLive then
    {FrontGate.query t w with read := LiveOnce.live t w}
  else FrontGate.query t w

def checkEnd (p : Plan) (t : Task) (w : World) (d : Packet) :=
  originalOK t && if p.shareLive then LiveOnce.tested t w d.last else tested t w d.last

theorem sameControls (p : Plan) (t : Task) (w : World) (d : Packet) :
    control p t w = FrontGate.query t w ∧ checkEnd p t w d = FrontGate.prior t w d := by
  have e : LiveOnce.live t w = live t w := funext (LiveOnce.identical t w)
  cases h : p.shareLive <;>
    simp [control,checkEnd,FrontGate.prior,FrontGate.query,h,LiveOnce.tested_eq,e]

def accept (p : Plan) (t : Task) (w : World) (d : Packet) (ps : List Proof) (c : Tariff) :
    Option (List Event) := do
  let xs ← merge p d
  if checkEnd p t w d && FrontGate.within d && CutScan.run (control p t w) 0 d.statement then
    OneVisit.finish t w d ps c xs
  else none

def execute (p : Plan) (s : Seal) (t : Task) (g i : Nat) (d : Packet)
    (ps : List Proof) (c : Tariff) : Option (List Event) := do
  if s = tag t g i d then
    let ws ← (RiskValue.groups t.original.task.job.c)[g]?
    let w ← ws[i]?
    accept p t w d ps c
  else none

theorem refined (p : Plan) (t : Task) (w : World) (d : Packet)
    (ps : List Proof) (c : Tariff) :
    accept p t w d ps c = FrontGate.issue t w d ps c := by
  obtain ⟨a,b⟩ := sameControls p t w d
  simp only [accept,ordered,b,a,FrontGate.issue]

theorem replacement (p : Plan) (s : Seal) (t : Task) (g i : Nat) (d : Packet)
    (ps : List Proof) (c : Tariff) :
    execute p s t g i d ps c = FrontGate.execute s t g i d ps c := by
  simp only [execute,FrontGate.execute,refined]

end IndexedGate
