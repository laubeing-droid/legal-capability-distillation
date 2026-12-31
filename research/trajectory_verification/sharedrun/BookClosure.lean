import DispatchBook

namespace BookClosure
open ActionBank DispatchBook
open WorkUnion (bill repeated)
open Protocol11 (Key)

-- Payload is frozen by the roster for each authorized action version.
def address (k : Key) := (k.tenant,k.action,k.item,k.seq)
def roster (ks : List Key) (xs : List Event) :=
  decide (ks ≠ [] ∧ (ks.map address).Nodup) &&
    xs.all fun e => decide (e.key ∈ ks)

structure Packet where
  last : Nat
  left : List Event
  right : List Event
  statement : List Line
  verify : Nat

def closed (d : Packet) := EventOrder.close d.last d.left d.right

-- Quoted external call amounts must match the independent statement.
-- Include one intake unit per copy plus external verification work.
def outstanding (d : Packet) :=
  d.left.length + d.right.length + d.verify + bill Line.paid d.statement

def total (d : Packet) (xs : List Event) := outstanding d + bill Event.overhead xs

def done (ks : List Key) (xs : List Event) :=
  ks.all fun k => decide ((picks k .success {} xs).length = 1)

def check (ks : List Key) (d : Packet) (xs : List Event) :=
  roster ks xs && ReceiptGate.inspect [] xs && agrees ks xs d.statement && done ks xs

def clear (ks : List Key) (d : Packet) : Option (List Event) := do
  let xs ← closed d
  if check ks d xs then some xs else none

theorem gate (ks : List Key) (d : Packet) (xs : List Event) :
    clear ks d = some xs ↔ closed d = some xs ∧ check ks d xs = true := by
  cases h : closed d <;> simp [clear,h] <;> grind

private theorem distinct (ks : List Key) (h : (ks.map address).Nodup) : ks.Nodup := by
  rw [List.Nodup,List.pairwise_map] at h
  exact h.imp (fun _ eq => by subst_vars; contradiction)

theorem complete (ks : List Key) (xs : List Event) (v : Protocol11.Service) :
    done ks xs = true ↔
      ∀ k ∈ ks, Scope17.release v .effect [k] (SlotProtocol.wire k {} xs) = true := by
  simp only [done,List.all_eq_true,decide_eq_true_eq,ReceiptGate.release]

theorem consistent (ks : List Key) (d : Packet) (xs : List Event) (ok : clear ks d = some xs) :
    ks ≠ [] ∧ ks.Nodup ∧ (ks.map address).Nodup ∧
    (∀ e ∈ xs, e.key ∈ ks) ∧ ReceiptGate.inspect [] xs = true ∧
    agrees ks xs d.statement = true ∧ done ks xs = true := by
  have h := ((gate _ _ _).mp ok).2
  simp only [check,roster,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact ⟨h.1.1.1.1.1,distinct _ h.1.1.1.1.2,h.1.1.1.1.2,h.1.1.1.2,h.1.1.2,h.1.2,h.2⟩

-- No membership premise for the caller to use to omit a second action.
theorem allCalls (ks : List Key) (d : Packet) (xs : List Event) (ok : clear ks d = some xs) :
    (d.statement.map Line.serial).Nodup ∧
    ∀ l, l ∈ d.statement ↔ ∃ pre e post, xs = pre ++ e::post ∧
      decideStep e.key (stop e.key {} pre) e = .send ∧ line e = l := by
  obtain ⟨_,nd,_,cover,_,c,_⟩ := consistent _ _ _ ok
  have n := (EventOrder.ledger _ _ _ _ ((gate _ _ _).mp ok).1 Event.overhead).2.1
  obtain ⟨no,_,r⟩ := reconcile _ _ _ nd n c
  refine ⟨no,fun l => ?_⟩
  rw [r]
  constructor
  · rintro ⟨e,a,_,pre,post,f,t⟩
    exact ⟨pre,e,post,f,t,a⟩
  · rintro ⟨pre,e,post,f,t,a⟩
    exact ⟨e,a,cover e (by rw [f]; simp),pre,post,f,t⟩

def Certified (k : Key) (xs : List Event) :=
  let sent := picks k .send {} xs
  let lost := picks k .failed {} xs
  (sent.map Event.gen).Pairwise (· < ·) ∧
  sent.length = lost.length + 1 ∧
  (picks k .success {} xs).length = 1 ∧
  ∀ v : Protocol11.Service,
    let ms := SlotProtocol.wire k {} xs
    let x := Protocol11.run v k ms
    Scope17.release v .effect [k] ms = true ∧ x.pending = 0 ∧
    x.writes = 1 ∧ (k,.effective) ∈ x.reports

theorem outcomes (ks : List Key) (d : Packet) (xs : List Event) (ok : clear ks d = some xs) :
    ∀ k ∈ ks, Certified k xs := by
  intro k mem
  have doneAll := (consistent _ _ _ ok).2.2.2.2.2.2
  have count := of_decide_eq_true (List.all_eq_true.mp doneAll k mem)
  have q : opened (stop k {} xs) = 0 := by
    have a : paid (stop k {} xs) = 1 := by
      rw [(counts _ _ _).2.2,count]
      rfl
    unfold paid at a
    unfold opened
    cases z : (stop k {} xs).mode <;> simp [z] at a ⊢
  refine ⟨generations _ _ _,by rw [(balance _ _).1,count,q,Nat.add_zero],count,?_⟩
  intro v ms x
  have a := SlotProtocol.correspondence v k xs
  exact ⟨(complete _ _ _).mp doneAll k mem,a.1.2.1.trans q,a.2.1.trans count,
    a.2.2.2.2 (a.2.2.2.1.mpr count)⟩

def Accurate (ks : List Key) (d : Packet) (xs : List Event) :=
  xs.map Event.serial = List.range d.last ∧ (xs.map Event.serial).Nodup ∧
  (∀ e, e ∈ xs ↔ e ∈ d.left ∨ e ∈ d.right) ∧
  bill Line.paid d.statement = bill amount (sends ks xs) ∧
  total d xs + bill Event.overhead (repeated Event.serial (d.left++d.right)) =
    d.left.length + d.right.length + d.verify + bill amount (sends ks xs) +
      (bill Event.overhead d.left + bill Event.overhead d.right)

theorem account (ks : List Key) (d : Packet) (xs : List Event) (ok : clear ks d = some xs) :
    Accurate ks d xs := by
  obtain ⟨eq,n,seen,b⟩ := EventOrder.ledger _ _ _ _ ((gate _ _ _).mp ok).1 Event.overhead
  obtain ⟨_,nd,_,_,_,a,_⟩ := consistent _ _ _ ok
  have v := (reconcile _ _ _ nd n a).2.1
  refine ⟨eq,n,seen,v,?_⟩
  rw [total,outstanding,v,b,Nat.add_assoc]

-- Rejection cannot be settled as zero. The statement and the input
-- records are retained; no claim that a rejected statement is complete.
inductive Verdict where
  | hold (raw : Packet)
  | reconciled (rows : List Event) (cost : Nat)

def decideBook (ks : List Key) (d : Packet) :=
  match clear ks d with
  | none => Verdict.hold d
  | some xs => .reconciled xs (total d xs)

theorem held (ks : List Key) (d : Packet) :
    decideBook ks d = .hold d ↔
      (¬(WorkUnion.Clean Event.serial (d.left++d.right) ∧ EventOrder.Covers d.last d.left d.right))
      ∨ ∃ xs, closed d = some xs ∧ check ks d xs = false := by
  rw [← EventOrder.criterion]
  change _ ↔ (¬ ∃ xs, closed d = some xs) ∨ _
  cases e : closed d with
  | none => simp [decideBook,clear,e]
  | some xs =>
    cases c : check ks d xs <;> simp [decideBook,clear,e,c]

end BookClosure
