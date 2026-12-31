import BatchCases

namespace OneVisit
open ActionBank BookClosure TaskBridge
open Frontier17 (World)
open RawReply (Proof)
open CheckCost (Tariff visit inventory)

-- The parent has already closed the packet and checked the temporal prefix.
def gate (t : Task) (w : World) (d : Packet) (ps : List Proof) (xs : List Event) :=
  check [target t w] d xs && inventory ps xs

private def settle (t : Task) (w : World) (d : Packet) (c : Tariff)
    (xs : List Event) (charge : Nat) : Option (List Event) :=
  if filing t w d.last + (total d xs + charge + CheckCost.extra c d) ≤ t.budget then
    some xs
  else none

-- Bind both projections to this traversal, only after the ledger and inventory pass.
def finish (t : Task) (w : World) (d : Packet) (ps : List Proof) (c : Tariff)
    (xs : List Event) : Option (List Event) :=
  if gate t w d ps xs then
    let r := visit ps xs
    if r.1 then settle t w d c xs r.2 else none
  else none

theorem finish_eq (t : Task) (w : World) (d : Packet) (ps : List Proof) (c : Tariff)
    (xs : List Event) :
    finish t w d ps c xs =
      if CheckCost.verify [target t w] d xs ps true && decide (cost t w d xs ps c ≤ t.budget)
      then some xs else none := by
  have h : CheckCost.verify [target t w] d xs ps true =
      (gate t w d ps xs && (visit ps xs).1) := rfl
  cases a : gate t w d ps xs <;> cases b : (visit ps xs).1 <;>
    simp [finish,settle,h,a,b,cost,CheckCost.shared]

-- One forward pass. The unit part reserves probes and message positions.
-- The reverse inventory and the ledger check are still separate work.
theorem bound (ps : List Proof) (xs : List Event) :
    (visit ps xs).2 ≤
      (xs.filter RawReply.req).length * WorkUnion.bill (fun p => 1+p.msgs.length) ps := by
  induction xs with
  | nil => simp [visit]
  | cons x xs ih =>
    cases h : RawReply.req x with
    | false => simpa [visit,h]
    | true =>
      have lim := (CheckCost.exactSeek x ps).2
      simp only [visit,h,if_true,List.filter_cons,List.length_cons,Nat.succ_mul]
      omega

-- Left component is the old schedule, right component binds both projections.
def scans (ready pass : Bool) : Nat × Nat :=
  if ready then (if pass then 2 else 1, 1) else (0, 0)

-- Quotes are per traversal, not necessarily equal. Overhead includes
-- every extra charge incurred after entry, including a guard rejection.
def fees (ready pass : Bool) (initial second cached overhead : Nat) : Nat × Nat :=
  if ready then (initial + (if pass then second else 0), overhead + cached)
  else (0, overhead)

private def scan (ps : List Proof) (xs : List Event) (quote : Nat) (prior : Nat × Nat) :=
  (visit ps xs, prior.1 + 1, prior.2 + quote)

-- Instrument the two demand schedules. Each scan returns both the record
-- verdict and its tariff units, and advances an independent execution meter.
def metered (reuse : Bool) (t : Task) (w : World) (d : Packet) (ps : List Proof)
    (c : Tariff) (xs : List Event) (initial second cached overhead : Nat) :=
  let start := (0, if reuse then overhead else 0)
  if gate t w d ps xs then
    let v := scan ps xs (if reuse then cached else initial) start
    if v.1.1 then
      let z := if reuse then v else scan ps xs second v.2
      (settle t w d c xs z.1.2, z.2)
    else (none, v.2)
  else (none, start)

theorem ledger (t : Task) (w : World) (d : Packet) (ps : List Proof) (c : Tariff)
    (xs : List Event) (initial second cached overhead : Nat) :
    let ready := gate t w d ps xs
    let pass := (visit ps xs).1
    let calls := scans ready pass
    let price := fees ready pass initial second cached overhead
    let a := finish t w d ps c xs
    metered false t w d ps c xs initial second cached overhead = (a, calls.1, price.1) ∧
    metered true t w d ps c xs initial second cached overhead = (a, calls.2, price.2) ∧
    (calls.2 < calls.1 ↔ CheckCost.verify [target t w] d xs ps true = true) ∧
    (price.2 < price.1 ↔ ready = true ∧
       overhead + cached < initial + (if pass then second else 0)) := by
  have h : CheckCost.verify [target t w] d xs ps true =
      (gate t w d ps xs && (visit ps xs).1) := rfl
  cases a : gate t w d ps xs <;> cases b : (visit ps xs).1 <;>
    simp [metered,scan,finish,scans,fees,h,a,b]

open BatchCases (business packet proofs tariff events)

-- Eight rows with fixed record tariff, and distinct execution quotes.
-- A failed inventory performs no forward pass. A missing proof can pass
-- inventory but fail in the forward pass. A budget miss is later still.
theorem stress :
    let run := fun b t ps fee => metered b t (fun _ => true) packet ps tariff events
      24 22 25 fee
    let low := {business with budget := 271}
    let half := proofs.take 1
    let short := fun b => metered b business (fun _ => true) packet half tariff events
      14 12 15 3
    visit proofs events = (true,16) ∧ visit half events = (false,6) ∧
    run false business proofs 3 = (some events,2,46) ∧
    run true business proofs 3 = (some events,1,28) ∧
    run true business proofs 22 = (some events,1,47) ∧
    run false low proofs 3 = (none,2,46) ∧ run true low proofs 3 = (none,1,28) ∧
    short false = (none,1,14) ∧ short true = (none,1,18) ∧
    run false business (proofs ++ proofs) 3 = (none,0,0) ∧
    run true business (proofs ++ proofs) 3 = (none,0,3) := by
  decide +kernel

end OneVisit
