import SlotJoint

namespace EchoFold
open ActionBank
open Protocol11 (Key)
open BookClosure (roster Packet)

structure Cache where
  slot : Slot := {}
  log : Array (Mark × Op) := #[]

def settled (m : Mark) := m = .failed ∨ m = .success
instance (m : Mark) : Decidable (settled m) := by unfold settled; infer_instance

def change (s : Slot) (e : Event) : Mark → Slot
  | .skip => s
  | .send => ⟨s.gen,.waiting e.serial⟩
  | .failed => ⟨s.gen+1,.free⟩
  | .success => ⟨s.gen,.sealed e.serial⟩

def step (t : Cache) (e : Event) (m : Mark) : Cache :=
  ⟨change t.slot e m, if settled m then t.log.push (m,e.op) else t.log⟩

def claim (e : Event) : Option Mark :=
  match e.op with
  | .clear _ => some .failed
  | .confirm _ => some .success
  | _ => none

def allow (t : Cache) (e : Event) (m : Mark) :=
  match claim e with
  | none => true
  | some a => decide (m = a) ||
      (e.valid && decide (t.log[e.gen]? = some (a,e.op)))

def scan (k : Key) (t : Cache) : List Event → Bool
  | [] => true
  | e::xs =>
    let m := decideStep k t.slot e
    if allow t e m then scan k (step t e m) xs else false

def inspect (k : Key) (xs : List Event) := scan k {} xs

def check (k : Key) (d : Packet) (xs : List Event) :=
  roster [k] xs && inspect k xs && DispatchBook.agrees [k] xs d.statement &&
    BookClosure.done [k] xs

-- The prefix is a proof index. It is not supplied to inspect.
def Exact (k : Key) (pre : List Event) (t : Cache) :=
  t.slot = stop k {} pre ∧ t.log.size = t.slot.gen + paid t.slot ∧
  ∀ m g op, t.log[g]? = some (m,op) ↔
    settled m ∧ ∃ b ∈ picks k m {} pre, b.gen = g ∧ b.op = op

private theorem init (k : Key) : Exact k [] {} := by
  refine ⟨rfl,rfl,fun _ _ _ => ?_⟩
  simp [picks]

private theorem size (k : Key) (s : Slot) (e : Event) :
    let m := decideStep k s e
    let u := change s e m
    (settled m → e.gen = s.gen + paid s) ∧
    s.gen + paid s + (if settled m then 1 else 0) = u.gen + paid u := by
  cases z : decideStep k s e with
  | skip => simp [settled,change]
  | send =>
    have a := ((dispatch _ _ _).mp z).2.2.2.1
    simp [paid,a,settled,change]
  | failed =>
    obtain ⟨_,g,_,_,a,_⟩ := (settle _ _ _).1.mp z
    simp [paid,a,settled,change,g]
  | success =>
    obtain ⟨_,g,_,_,a,_⟩ := (settle _ _ _).2.mp z
    simp [paid,a,settled,change,g]

private theorem push (t : Array (Mark × Op)) (u : Mark × Op) (g : Nat) (v : Mark × Op) :
    (t.push u)[g]? = some v ↔ t[g]? = some v ∨ (t.size = g ∧ u = v) := by
  rw [Array.getElem?_push]
  by_cases h : g = t.size
  · simp [h]
  · simp [h,Ne.symm h]

private theorem occurred (k : Key) (pre : List Event) (e : Event) (m : Mark)
    (g : Nat) (op : Op) :
    (∃ b ∈ picks k m {} (pre ++ [e]), b.gen = g ∧ b.op = op) ↔
    (∃ b ∈ picks k m {} pre, b.gen = g ∧ b.op = op) ∨
    (decideStep k (stop k {} pre) e = m ∧ e.gen = g ∧ e.op = op) := by
  rw [(ActionBank.append k m {} pre [e]).2]
  simp only [picks]
  split <;> simp_all only [List.append_nil,List.mem_append,List.mem_singleton] <;> grind

theorem advance (k : Key) (pre : List Event) (t : Cache) (e : Event)
    (h : Exact k pre t) :
    Exact k (pre ++ [e]) (step t e (decideStep k t.slot e)) := by
  obtain ⟨a,b,c⟩ := h
  obtain ⟨d,f⟩ := size k t.slot e
  refine ⟨?_,?_,fun m g op => ?_⟩
  · rw [(ActionBank.append k .skip {} pre [e]).1,step,a]
    rfl
  · simp only [step]
    split <;> simp_all only [Array.size_push,if_true,if_false,Nat.add_zero]
  · rw [occurred,← a]
    simp only [step]
    split
    · next q =>
      rw [push,c,b,← d q,Prod.mk.injEq]
      grind
    · rw [c]
      grind

private theorem test (k : Key) (pre : List Event) (t : Cache) (e : Event)
    (h : Exact k pre t) (hk : e.key = k) (m : Mark) (p : settled m) :
    (decide (decideStep k t.slot e = m) ||
      (e.valid && decide (t.log[e.gen]? = some (m,e.op)))) = ReceiptGate.known pre e m := by
  rw [Bool.eq_iff_iff]
  simp [ReceiptGate.known,ReceiptGate.echoes,hk,h.1,h.2.2,p,List.any_eq_true]

theorem valid (k : Key) (pre : List Event) (t : Cache) (e : Event)
    (h : Exact k pre t) (hk : e.key = k) :
    allow t e (decideStep k t.slot e) = ReceiptGate.accept pre e := by
  cases z : e.op with
  | clear => simpa only [allow,claim,z,ReceiptGate.accept] using test k pre t e h hk .failed (Or.inl rfl)
  | confirm => simpa only [allow,claim,z,ReceiptGate.accept] using test k pre t e h hk .success (Or.inr rfl)
  | _ => simp [allow,claim,z,ReceiptGate.accept]

theorem resume (k : Key) (xs pre : List Event) (t : Cache)
    (h : Exact k pre t) (keys : ∀ e ∈ xs, e.key = k) :
    scan k t xs = ReceiptGate.inspect pre xs := by
  induction xs generalizing pre t with
  | nil => rfl
  | cons e xs ih =>
    rw [scan,ReceiptGate.inspect,valid _ _ _ _ h (keys e (.head _))]
    have r := ih _ _ (advance _ _ _ e h) (fun a m => keys a (.tail _ m))
    cases z : ReceiptGate.accept pre e <;> simp [r]

theorem same (k : Key) (xs : List Event) (h : roster [k] xs = true) :
    inspect k xs = ReceiptGate.inspect [] xs := by
  apply resume _ _ _ _ (init k)
  simpa [roster,List.all_eq_true] using h

theorem equivalent (k : Key) (d : Packet) (xs : List Event) :
    check k d xs = BookClosure.check [k] d xs := by
  cases h : roster [k] xs with
  | false => simp [check,BookClosure.check,h]
  | true => simp [check,BookClosure.check,same _ _ h]

theorem space (k : Key) (pre : List Event) (t : Cache) (h : Exact k pre t) :
    t.log.size = (picks k .failed {} pre).length + (picks k .success {} pre).length ∧
    t.log.size ≤ pre.length := by
  have a := counts k {} pre
  have b := (balance k pre).1
  have c := (DispatchBook.issued k {} pre).1.length_le
  have d := h.2.1
  rw [h.1] at d
  change (stop k {} pre).gen = 0 + _ ∧ _ ∧ paid (stop k {} pre) = 0 + _ at a
  omega

open BatchCases (k j events revoke echo packet firstTry)
-- A stale clear is still a valid echo after restart and final success.
-- A key change exposes why inspect alone may not bypass the roster.
theorem examples :
    let late := {revoke with serial := 8}
    let alien := events ++ [{echo with serial := 8,key := j}]
    inspect k (events ++ [late]) = true ∧
    inspect k (events ++ [{late with valid := false}]) = false ∧
    inspect k (events ++ [{late with gen := 1}]) = false ∧
    inspect k (events ++ [{late with op := .clear 5}]) = false ∧
    inspect k (events ++ [{late with op := .confirm 0}]) = false ∧
    inspect k alien = true ∧ ReceiptGate.inspect [] alien = false ∧
    check k packet alien = false ∧
    ReceiptGate.inspect [firstTry] [revoke] = true ∧ inspect k [revoke] = false := by
  decide +kernel

end EchoFold
