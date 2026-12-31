import BatchCases

namespace EndWitness
open ActionBank BookClosure TaskBridge RawReply

-- The caller holds a frozen task and a separate observation of its boundary.
-- These finite coordinates do not authenticate the task or the observation.
structure Seal where
  tenant : Nat
  matter : Nat
  version : Nat
  group : Nat
  row : Nat
  limit : Nat
  deriving DecidableEq

def tag (t : Task) (g i : Nat) (d : Packet) : Seal :=
  ⟨t.scope.tenant,t.scope.matter,t.scope.version,g,i,d.last⟩

def pinned (s : Seal) (t : Task) (g i : Nat) (d : Packet) (ps : List Proof)
    (c : CheckCost.Tariff) :=
  if s = tag t g i d then indexed t g i d ps c else none

-- The boundary must cover the raw replicas, not just the canonical result.
theorem binding (s : Seal) (t : Task) (g i : Nat) (d : Packet) (ps : List Proof)
    (c : CheckCost.Tariff) (xs : List Event) :
    pinned s t g i d ps c = some xs ↔
      s = tag t g i d ∧ indexed t g i d ps c = some xs ∧
      EventOrder.Covers s.limit d.left d.right ∧ xs.map Event.serial = List.range s.limit := by
  unfold pinned
  split
  · next h =>
      constructor
      · intro ok
        obtain ⟨_,_,w,_,issued,_⟩ := registered _ _ _ _ _ _ _ ok
        have cert := (TaskBridge.criterion t w d ps c xs).mp issued
        have valid := ((BookClosure.gate _ _ _).mp cert.2.1).1
        subst s
        exact ⟨rfl,ok,((EventOrder.criterion _ _ _).mp ⟨xs,valid⟩).2,
          (EventOrder.ledger _ _ _ _ valid Event.overhead).1⟩
      · exact fun a => a.2.1
  · next h => simp [h]

theorem gap (s : Seal) (t : Task) (g i : Nat) (d : Packet) (ps : List Proof)
    (c : CheckCost.Tariff) (j : Nat) (inside : j < s.limit)
    (absent : ∀ e ∈ d.left ++ d.right, e.serial ≠ j) :
    pinned s t g i d ps c = none := by
  cases h : pinned s t g i d ps c with
  | none => rfl
  | some xs =>
    have cover := ((binding _ _ _ _ _ _ _ _).mp h).2.2.1
    obtain ⟨e,m,eq⟩ := (cover j).mp inside
    exact False.elim (absent _ (List.mem_append.mpr m) eq)

open BatchCases

-- The high point read from the copies themselves. This is the unreliable
-- alternative in the counterexample, not a source of independent evidence.
def inferred (a b : List Event) : Nat :=
  (a ++ b).foldl (fun n e => max n (e.serial + 1)) 0

def xs7 := events.take 7
def d8 : Packet := {packet with left := xs7, right := copies.take 3}
def d7 : Packet := {d8 with last := inferred d8.left d8.right}

theorem lostTail :
    indexed business 0 3 d7 proofs tariff = some xs7 ∧
    indexed business 0 3 d8 proofs tariff = none := by
  have a : closed d7 = some xs7 := ordered _ _ (by decide +kernel) (by decide +kernel)
  have b : closed d8 = none := by
    cases u : closed d8 with
    | none => rfl
    | some xs =>
      have cover := ((EventOrder.criterion _ _ _).mp ⟨xs,u⟩).2
      have missing : 7 ∉ (d8.left ++ d8.right).map Event.serial := by decide +kernel
      obtain ⟨e,m,eq⟩ := (cover 7).mp (by decide +kernel)
      exact False.elim (missing (List.mem_map.mpr ⟨e,List.mem_append.mpr m,eq⟩))
  simp only [indexed,release,a,b]
  decide +kernel

theorem reversal :
    d7.last = 7 ∧ d8.last = 8 ∧ d7.statement = packet.statement ∧
    d7.verify = packet.verify ∧ yes5 ∈ d7.left ∧ yes5 ∈ d7.right ∧
    picks k .success {} xs7 = [yes5] ∧ attest xs7 proofs = true ∧
    CheckCost.shared proofs packet events tariff < CheckCost.separate proofs packet events ∧
    CheckCost.shared proofs d7 xs7 tariff = 167 ∧ CheckCost.separate proofs d7 xs7 = 166 ∧
    pinned (tag business 0 3 packet) business 0 3 d7 proofs tariff = none := by
  decide +kernel

-- A deterministic judge may inspect every other packet field, together
-- with the same frozen task, proofs, row and prices. Erase only the limit.
def eraseLimit (d : Packet) := {d with last := 0}

theorem blind (judge : Packet → Option (List Event)) :
    ¬ ∀ d, judge (eraseLimit d) = indexed business 0 3 d proofs tariff := by
  intro h
  have same : indexed business 0 3 d7 proofs tariff = indexed business 0 3 d8 proofs tariff :=
    (h d7).symm.trans (h d8)
  rw [lostTail.1,lostTail.2] at same
  contradiction

end EndWitness
