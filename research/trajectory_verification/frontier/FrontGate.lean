import CutBill
import OneVisit
import EndWitness

namespace FrontGate
open ActionBank DispatchBook BookClosure TaskBridge CutScan CutBill
open Frontier17 (World)
open EndWitness (Seal tag pinned)
open RawReply (Proof)
open CheckCost (Tariff)

def query (t : Task) (w : World) : Query Line :=
  ⟨fun l => decide (l.key = target t w), fun l => l.serial+1, live t w⟩

-- A forged serial can be much larger than the event log. This guard
-- runs once on the independent statement, before doing any cut queries.
def within (d : Packet) := d.statement.all fun l => decide (l.serial < d.last)
def prior (t : Task) (w : World) (d : Packet) := originalOK t && tested t w d.last

theorem necessary (t : Task) (w : World) (d : Packet) (ps : List Proof)
    (c : Tariff) (xs : List Event) (ok : release t w d ps c = some xs) :
    within d = true := by
  have a := ((TaskBridge.criterion _ _ _ _ _ _).mp ok).2.1
  have b := ((BookClosure.gate _ _ _).mp a).1
  have cover := (EventOrder.ledger _ _ _ _ b Event.overhead).1
  apply List.all_eq_true.mpr
  intro l m
  obtain ⟨pre,e,post,r,_,eq⟩ := ((allCalls _ _ _ a).2 l).mp m
  have mem : e.serial ∈ xs.map Event.serial := List.mem_map.mpr ⟨e,by rw [r]; simp,rfl⟩
  rw [cover] at mem
  subst l
  exact decide_eq_true (List.mem_range.mp mem)

theorem equivalent (t : Task) (w : World) (d : Packet) :
    (prior t w d && run (query t w) 0 d.statement) = checkpoint t w d := by
  rw [identical _ _ _ (by intro j l; omega)]
  rfl

def issue (t : Task) (w : World) (d : Packet) (ps : List Proof) (c : Tariff) :
    Option (List Event) := do
  let xs ← closed d
  if prior t w d && within d && run (query t w) 0 d.statement then
    OneVisit.finish t w d ps c xs
  else none

theorem same (t : Task) (w : World) (d : Packet) (ps : List Proof) (c : Tariff) :
    issue t w d ps c = release t w d ps c := by
  cases h : within d with
  | false =>
    have no : release t w d ps c = none := by
      cases z : release t w d ps c with
      | none => rfl
      | some xs => rw [necessary _ _ _ _ _ _ z] at h; contradiction
    rw [no]
    cases e : closed d <;> simp [issue,e,h]
  | true =>
    cases e : closed d with
    | none => simp [issue,release,e]
    | some xs =>
      simp only [issue,release,e,bind,Option.bind,h,Bool.and_true,
        equivalent,OneVisit.finish_eq]
      cases a : checkpoint t w d <;> rfl

def execute (s : Seal) (t : Task) (g i : Nat) (d : Packet) (ps : List Proof) (c : Tariff) :
    Option (List Event) := do
  if s = tag t g i d then
    let ws ← (RiskValue.groups t.original.task.job.c)[g]?
    let w ← ws[i]?
    issue t w d ps c
  else none

theorem replacement (s : Seal) (t : Task) (g i : Nat) (d : Packet)
    (ps : List Proof) (c : Tariff) :
    execute s t g i d ps c = pinned s t g i d ps c := by
  simp only [execute,pinned,indexed,same]

-- This applies even when the following checks reject. Before this
-- guard a malformed statement has no successful cut traversal at all.
theorem bounded (t : Task) (w : World) (d : Packet) (h : within d = true) :
    let q := query t w
    let a := log q true 0 d.statement
    let b := log q false 0 d.statement
    a.map Prod.fst = b.map Prod.fst ∧ a.length ≤ d.statement.length ∧
    hits a = List.range (high (demands q d.statement)) ∧
    (hits a).length ≤ d.last ∧ (hits b).length ≤ d.statement.length * d.last ∧
    ∀ j, j ∈ hits b ↔ j ∈ hits a := by
  intro q a b
  have hv : ∀ l ∈ d.statement, q.width l ≤ d.last := fun l m =>
    Nat.succ_le_of_lt (of_decide_eq_true (List.all_eq_true.mp h l m))
  obtain ⟨u,v,y⟩ := work q d.statement d.last hv
  obtain ⟨r,s,k,f⟩ := coverage q d.statement
  refine ⟨r,?_,s,?_,?_,f⟩
  · have ra := rows (demands q d.statement) true 0
    rw [← recorded q _ true 0 (by intro j e; omega)] at ra
    simp only [← List.length_map (f := Prod.fst) (as := a)]
    rw [ra,List.length_map]
    exact u
  · change (hits (log q true 0 d.statement)).length ≤ _
    rwa [s,List.length_range]
  · change (hits (log q false 0 d.statement)).length ≤ _
    rwa [k]

end FrontGate
