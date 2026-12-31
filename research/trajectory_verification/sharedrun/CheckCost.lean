import Finality

namespace CheckCost
open ActionBank RawReply
open BookClosure (Packet)
open WorkUnion (bill repeated)

-- Test the envelopes in order, stopping at the first match. A probe
-- costs one and reserves one unit per message of each matching envelope
-- on which the full proof predicate is invoked. These are record units.
def envelope (e : Event) (p : Proof) :=
  decide (p.key = e.key ∧ p.gen = e.gen ∧ p.uid < p.received ∧ p.received ≤ e.serial) &&
    match e.op with
    | .clear u | .confirm u => decide (p.uid = u)
    | _ => false

def seek (e : Event) : List Proof → Bool × Nat
  | [] => (false,0)
  | p::ps =>
    let cost := 1 + if envelope e p then p.msgs.length else 0
    if matchProof e p then (true,cost)
    else let suffix := seek e ps
         (suffix.1,cost + suffix.2)

theorem exactSeek (e : Event) (ps : List Proof) :
    (seek e ps).1 = ps.any (matchProof e) ∧
    (seek e ps).2 ≤ bill (fun p => 1+p.msgs.length) ps := by
  induction ps with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons p ps ih =>
    simp only [seek,List.any_cons,bill,List.map_cons,List.sum_cons] at *
    cases a : matchProof e p <;> cases h : envelope e p <;> simp [ih.1] <;> omega

def units (ps : List Proof) (e : Event) :=
  if req e then (seek e ps).2 else 0

-- Force one check per requested row (both failing and passing rows)
-- in the accounting traversal. The aggregate flag does not truncate it.
def visit (ps : List Proof) : List Event → Bool × Nat
  | [] => (true,0)
  | e::es =>
    let r := if req e then seek e ps else (true,0)
    let suffix := visit ps es
    (r.1 && suffix.1, r.2 + suffix.2)

def verifies (ps : List Proof) (e : Event) := !req e || ps.any (matchProof e)

theorem exactVisit (ps : List Proof) (xs : List Event) :
    visit ps xs = (xs.all (verifies ps), bill (units ps) xs) := by
  induction xs with
  | nil => rfl
  | cons e es ih =>
    cases h : req e <;> simp [visit,ih,verifies,units,h,bill,(exactSeek e ps).1]

def inventory (ps : List Proof) (xs : List Event) :=
  decide (ps.map Proof.uid).Nodup &&
    ps.all (fun p => xs.any (fun e => matchProof e p))

theorem recompute (ps : List Proof) (xs : List Event) :
    (inventory ps xs && (visit ps xs).1) = attest xs ps := by
  rw [exactVisit]
  unfold inventory attest verifies
  rw [Bool.and_assoc,Bool.and_assoc,Bool.and_comm (ps.all _)]

-- Same common obligations for both strategies, including full sorting,
-- retry charges, reverse proof inventory, and all copy intake charges.
structure Tariff where
  setup : Nat
  perRow : Nat

def extra (c : Tariff) (d : Packet) :=
  c.setup + c.perRow * (d.left.length + d.right.length)

def separate (ps : List Proof) (d : Packet) (xs : List Event) :=
  BookClosure.total d xs + (visit ps d.left).2 + (visit ps d.right).2

def shared (ps : List Proof) (d : Packet) (xs : List Event) (c : Tariff) :=
  BookClosure.total d xs + (visit ps xs).2 + extra c d

def saved (ps : List Proof) (d : Packet) :=
  bill (units ps) (repeated Event.serial (d.left ++ d.right))

theorem comparison (ps : List Proof) (d : Packet) (xs : List Event) (c : Tariff)
    (ok : BookClosure.closed d = some xs) :
    (visit ps xs).1 = ((visit ps d.left).1 && (visit ps d.right).1) ∧
    shared ps d xs c + saved ps d = separate ps d xs + extra c d ∧
    (shared ps d xs c < separate ps d xs ↔ extra c d < saved ps d) := by
  have w := EventOrder.ledger _ _ _ _ ok (units ps)
  have eq := w.2.2.2
  constructor
  · rw [exactVisit,exactVisit,exactVisit]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,Bool.and_eq_true,w.2.2.1]
    grind
  · simp only [shared,separate,saved,exactVisit]
    omega

-- All other decisions use the same ordered trace and independent bill.
def verify (ks : List Protocol11.Key) (d : Packet) (xs : List Event) (ps : List Proof)
    (onceOnly : Bool) :=
  BookClosure.check ks d xs && inventory ps xs &&
    if onceOnly then (visit ps xs).1
    else (visit ps d.left).1 && (visit ps d.right).1

theorem sameVerdict (ks : List Protocol11.Key) (ps : List Proof) (d : Packet)
    (xs : List Event) (ok : BookClosure.closed d = some xs) (mode : Bool) :
    verify ks d xs ps mode = true ↔
      BookClosure.clear ks d = some xs ∧ attest xs ps = true := by
  rw [BookClosure.gate,← recompute]
  simp only [ok,true_and,Bool.and_eq_true,verify,(comparison ps d xs ⟨0,0⟩ ok).1]
  cases mode <;> simp <;> grind

end CheckCost
