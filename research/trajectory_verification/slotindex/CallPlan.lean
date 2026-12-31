import RouteCharge
import LivePrice

namespace CallPlan
open ActionBank TaskBridge BookClosure IndexedGate LivePrice
open Frontier17 (World)
open EndWitness (Seal tag)
open WorkUnion (bill)

-- false denotes the one closure check. true denotes a full send-cut
-- check. Never reuse a verdict across these contexts.
abbrev Call := Nat × Bool

def requests (t : Task) (w : World) (d : Packet) : List Call :=
  if originalOK t then
    (d.last,false) :: (if tested t w d.last && FrontGate.within d then
      (CutBill.hits (CutScan.log (FrontGate.query t w) true 0 d.statement)).map
        (fun i => (i,true))
    else [])
  else []

-- A failed closure does no authorization work; it still pays for the
-- actual attempted merge. The audit trace is not run by the candidate.
def calls (t : Task) (w : World) (d : Packet) :=
  if (closed d).isSome then requests t w d else []

theorem stops (t : Task) (w : World) (d : Packet) :
    (calls t w d).length ≤ d.last+1 ∧
    ∀ j ∈ calls t w d,
      after t w j.1 j.2 = before t w j.1 j.2 ∧
      (after t w j.1 j.2).ok =
        if j.2 then TaskBridge.live t w j.1 else TaskBridge.tested t w j.1 := by
  refine ⟨?_,fun j _ => ⟨sameStop _ _ _ _,by rw [sameStop,decision]⟩⟩
  unfold calls requests
  split
  · split
    · split
      · next h =>
        have c := (FrontGate.bounded t w d (Bool.and_eq_true_iff.mp h).2).2.2.2.1
        simpa only [List.length_cons,List.length_map] using Nat.succ_le_succ c
      · simp
    · simp
  · simp

theorem onIssue (t : Task) (w : World) (d : Packet)
    (ps : List RawReply.Proof) (c : CheckCost.Tariff) (xs : List Event)
    (ok : release t w d ps c = some xs) :
    let q := FrontGate.query t w
    calls t w d = (d.last,false) ::
      (List.range (CutBill.high (CutScan.demands q d.statement))).map (fun i => (i,true)) ∧
    ∀ l ∈ d.statement, ∀ j ≤ l.serial, (j,true) ∈ calls t w d := by
  have h := (TaskBridge.criterion _ _ _ _ _ _).mp ok
  have a := ((BookClosure.gate _ _ _).mp h.2.1).1
  have b := h.1
  rw [← FrontGate.equivalent,CutScan.identical _ _ _ (by intro i u; omega)] at b
  obtain ⟨pre,paid⟩ := Bool.and_eq_true_iff.mp b
  obtain ⟨yes,row⟩ := Bool.and_eq_true_iff.mp pre
  have bound := FrontGate.necessary _ _ _ _ _ _ ok
  simp only [calls,a,Option.isSome_some,if_true,requests,yes,row,bound,Bool.true_and]
  refine ⟨by rw [(CutBill.coverage _ _).2.1],?_⟩
  intro l m i hi
  exact List.mem_cons_of_mem _ (List.mem_map.mpr
    ⟨i,FrontResult.included _ _ paid l m i (Nat.lt_succ_of_le hi),rfl⟩)

def resolve (s : Seal) (t : Task) (g i : Nat) (d : Packet) : Option World := do
  if s = tag t g i d then
    let ws ← (RiskValue.groups t.original.task.job.c)[g]?
    ws[i]?
  else none

-- Requests are genuine cuts of this particular registered row.
theorem locate (p : Plan) (s : Seal) (t : Task) (g i : Nat) (d : Packet)
    (ps : List RawReply.Proof) (c : CheckCost.Tariff) (xs : List Event)
    (ok : IndexedGate.execute p s t g i d ps c = some xs) :
    ∃ ws w, (RiskValue.groups t.original.task.job.c)[g]? = some ws ∧
      ws[i]? = some w ∧ resolve s t g i d = some w ∧ release t w d ps c = some xs := by
  unfold IndexedGate.execute at ok
  unfold resolve
  split at ok
  · next h =>
    rw [if_pos h]
    cases a : (RiskValue.groups t.original.task.job.c)[g]? with
    | none => simp [a] at ok
    | some ws =>
      cases b : ws[i]? with
      | none => simp [a,b] at ok
      | some w =>
        exact ⟨ws,w,rfl,b,by simp [b],by simpa [a,b,refined,FrontGate.same] using ok⟩
  · contradiction

-- For different physical rates the common per-cut quote is a lower
-- component; the two independent residuals carry all differences.
structure Tariff where
  merge : RouteCharge.Price
  per : Call → Work
  common : Nat
  oldRest : Nat
  newRest : Nat

def auth (x : Tariff) (t : Task) (w : World) (shared : Bool) (j : Call) :=
  let pair := readings t w j.1 j.2
  charge (x.per j) (if shared then pair.2 else pair.1)

def avoided (x : Tariff) (t : Task) (w : World) (shared : Bool) (j : Call) :=
  if shared then charge (x.per j) (removed (after t w j.1 j.2) j.2 (tally t j.1).2.2)
  else 0

theorem partition (x : Tariff) (t : Task) (w : World) (share : Bool) (js : List Call) :
    bill (auth x t w false) js =
      bill (auth x t w share) js + bill (avoided x t w share) js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    have e : auth x t w false j = auth x t w share j + avoided x t w share j := by
      cases share with
      | false => simp [avoided]
      | true =>
        obtain ⟨a,b,c,d,_⟩ := saved t w j.1 j.2 (x.per j) 0 0
        simp only [auth,avoided,if_true,Bool.false_eq_true,if_false,charge,a,b,c,d,Nat.mul_add]
        omega
    simp only [bill,List.map_cons,List.sum_cons] at *
    omega

def invoice (x : Tariff) (p : Plan) (s : Seal) (t : Task) (g i : Nat) (d : Packet)
    (candidate : Bool) :=
  let fixed := outstanding d + x.common + (if candidate then x.newRest else x.oldRest)
  match resolve s t g i d with
  | none => fixed
  | some w =>
    let join := if candidate then RouteCharge.selected x.merge p d
      else RouteCharge.ordinary x.merge d
    fixed + join + bill (auth x t w (candidate && p.shareLive)) (calls t w d)

def gain (x : Tariff) (p : Plan) (s : Seal) (t : Task) (g i : Nat) (d : Packet) :=
  match resolve s t g i d with
  | none => x.newRest < x.oldRest
  | some w =>
    x.newRest + RouteCharge.selected x.merge p d <
      x.oldRest + RouteCharge.ordinary x.merge d +
        bill (avoided x t w p.shareLive) (calls t w d)

theorem breakEven (x : Tariff) (p : Plan) (s : Seal) (t : Task) (g i : Nat) (d : Packet) :
    invoice x p s t g i d true < invoice x p s t g i d false ↔ gain x p s t g i d := by
  cases a : resolve s t g i d with
  | none => simp [invoice,gain,a]
  | some w =>
    have h := partition x t w p.shareLive (calls t w d)
    simp only [invoice,gain,a,if_true,Bool.false_eq_true,if_false,Bool.true_and,Bool.false_and]
    change outstanding d + x.common + x.newRest + RouteCharge.selected x.merge p d +
      bill (auth x t w p.shareLive) (calls t w d) <
      outstanding d + x.common + x.oldRest + RouteCharge.ordinary x.merge d +
      bill (auth x t w false) (calls t w d) ↔ _
    omega

end CallPlan
