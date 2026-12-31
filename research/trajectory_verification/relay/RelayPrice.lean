import Horizon
import GroupBill
import EchoBill

namespace RelayPrice
open RelayGate TaskBridge BookClosure ActionBank
open IndexedGate (Plan merge)
open Frontier17 (World)
open EndWitness (Seal tag)
open CallPlan (resolve)

-- Per-branch reserves cover the residual work after the shared invoice.
-- Charge selected input filters with the selected scans. Group filters
-- are charged separately, so none can also appear in the old feed field.
structure Rate where
  upstream : CallPlan.Tariff
  population : GroupBill.Price
  receipts : EchoBill.Rate
  controlTest : Nat
  receiptTest : Nat
  oldRest : Nat
  newRest : Nat

def retained (x : Rate) : CallPlan.Tariff :=
  {x.upstream with per := fun j => {(x.upstream.per j) with feed := 0}}

structure Work where
  oldGroup : Nat := 0
  newGroup : Nat := 0
  oldHistory : Nat := 0
  newHistory : Nat := 0
  route : Nat := 0
  deriving DecidableEq

def Work.cost (a : Work) (fast : Bool) :=
  if fast then a.newGroup + a.newHistory + a.route else a.oldGroup + a.oldHistory

def group (x : Rate) (r : Rule) (p : Plan) (t : Task) (w : World) (d : Packet) :=
  if share r p d then GroupBill.after x.population p t w d
  else GroupBill.before x.population p t w d

def history (x : Rate) (r : Rule) (d : Packet) (k : Protocol11.Key) (xs : List Event) :=
  if fold r d then EchoBill.fresh x.receipts k xs else EchoBill.old x.receipts k xs

def charge (x : Rate) (r : Rule) (p : Plan) (t : Task) (w : World) (d : Packet)
    (xs : List Event) : Work :=
  let a := GroupBill.before x.population p t w d
  let b := group x r p t w d
  if original p t w d then
    let k := target t w
    ⟨a,b,EchoBill.old x.receipts k xs,history x r d k xs,x.controlTest+x.receiptTest⟩
  else ⟨a,b,0,0,x.controlTest⟩

-- Replay only. Neither ordinary execution nor the optimized gate
-- needs to evaluate both sides, reconstruct a price trace or bill itself.
def audit (x : Rate) (r : Rule) (p : Plan) (s : Seal) (t : Task) (g i : Nat) (d : Packet) :=
  match resolve s t g i d with
  | none => ({} : Work)
  | some w => match merge p d with
    | none => ({} : Work)
    | some xs => charge x r p t w d xs

def total (x : Rate) (r : Rule) (p : Plan) (s : Seal) (t : Task) (g i : Nat)
    (d : Packet) (fast : Bool) :=
  CallPlan.invoice (retained x) p s t g i d true +
    (if fast then x.newRest else x.oldRest) + (audit x r p s t g i d).cost fast

def cheaper (x : Rate) (a : Work) :=
  x.newRest+a.newGroup+a.newHistory+a.route < x.oldRest+a.oldGroup+a.oldHistory

theorem comparison (x : Rate) (r : Rule) (p : Plan) (s : Seal) (t : Task) (g i : Nat)
    (d : Packet) :
    total x r p s t g i d true < total x r p s t g i d false ↔
      cheaper x (audit x r p s t g i d) := by
  simp only [total,Work.cost,cheaper,if_true,Bool.false_eq_true,if_false]
  omega

theorem stopped (x : Rate) (r : Rule) (p : Plan) (s : Seal) (t : Task) (g i : Nat)
    (d : Packet) (h : resolve s t g i d = none ∨ merge p d = none) :
    audit x r p s t g i d = {} ∧
      (total x r p s t g i d true < total x r p s t g i d false ↔ x.newRest < x.oldRest) := by
  have zero : audit x r p s t g i d = {} := by
    rcases h with h|h
    · simp [audit,h]
    · cases z : resolve s t g i d <;> simp [audit,z,h]
  exact ⟨zero,by simp [comparison,zero,cheaper]⟩

theorem denied (x : Rate) (r : Rule) (p : Plan) (t : Task) (w : World)
    (d : Packet) (xs : List Event) (no : authorization r p t w d = false) :
    charge x r p t w d xs =
      ⟨GroupBill.before x.population p t w d,group x r p t w d,0,0,x.controlTest⟩ := by
  rw [authorized] at no
  simp [charge,no]

-- A fall back to the same functions pays for the selectors reached.
theorem bypass (x : Rate) (p : Plan) (s : Seal) (t : Task) (g i : Nat) (d : Packet)
    (h : x.oldRest ≤ x.newRest) :
    total x ordinary p s t g i d false ≤ total x ordinary p s t g i d true := by
  apply Nat.le_of_not_gt
  change ¬total x ordinary p s t g i d true < total x ordinary p s t g i d false
  rw [comparison]
  unfold audit
  split
  · simp [cheaper]; omega
  · split
    · simp [cheaper]; omega
    · simp only [charge]
      split <;> simp [cheaper,group,history,share,fold,ordinary] <;> omega

end RelayPrice
