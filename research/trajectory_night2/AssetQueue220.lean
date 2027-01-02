import Std
namespace AssetQueue220

structure Entry where
  asset : Nat
  creditor : Nat
  registryStart : Nat
  registryEnd : Nat
  applicationSent : Bool
  effectiveReceipt : Bool
deriving DecidableEq

def valid (asset now : Nat) (e : Entry) : Bool :=
  e.effectiveReceipt && decide (e.asset = asset ∧ e.registryStart ≤ now ∧ now < e.registryEnd)

def first (asset now : Nat) (queue : List Entry) : Option Entry :=
  queue.find? (valid asset now)

theorem valid_iff (asset now : Nat) (e : Entry) :
    valid asset now e = true ↔ e.effectiveReceipt = true ∧ e.asset = asset ∧
      e.registryStart ≤ now ∧ now < e.registryEnd := by
  simp [valid,Bool.and_eq_true]

theorem application_is_not_receipt (asset now : Nat) (e : Entry)
    (h : e.effectiveReceipt = false) : valid asset now e = false := by simp [valid,h]

theorem expired_no_head (asset now : Nat) (e : Entry) (h : e.registryEnd ≤ now) :
    valid asset now e = false := by
  cases hv : valid asset now e
  · rfl
  · have a := (valid_iff asset now e).mp hv
    omega

theorem head_witness (a t : Nat) (q : List Entry) (e : Entry)
    (h : first a t q = some e) :
    e ∈ q ∧ e.effectiveReceipt = true ∧ e.asset = a ∧ e.registryStart ≤ t ∧ t < e.registryEnd := by
  exact ⟨List.mem_of_find?_eq_some h,(valid_iff a t e).mp (List.find?_some h)⟩

theorem valid_head_preserved (a t : Nat) (q : List Entry) (old : Entry)
    (h : valid a t old = true) : first a t (old::q) = some old := by
  simp [first,List.find?,h]

theorem promote_first_valid (a t : Nat) (earlier tail : List Entry) (next : Entry)
    (older : ∀ e ∈ earlier, valid a t e = false) (ready : valid a t next = true) :
    first a t (earlier ++ next::tail) = some next := by
  induction earlier with
  | nil => simp [first,ready]
  | cons e es ih =>
    have he := older e (by simp)
    have ht : ∀ x ∈ es, valid a t x = false := by
      intro x hx; exact older x (by simp [hx])
    simpa [first,List.find?,he] using ih ht

theorem different_asset_ignored (a t : Nat) (q : List Entry) :
    first a t q = first a t (q.filter fun e => decide (e.asset = a)) := by
  induction q with
  | nil => rfl
  | cons e es ih =>
    by_cases h : e.asset = a
    · simp only [List.filter_cons,decide_eq_true h,if_true]
      unfold first at *
      simp [List.find?,ih]
    · have hv : valid a t e = false := by simp [valid,h]
      simp [h,first,List.find?,hv] at *
      exact ih

-- A transfer of disposition authority requires an independent receipt;
-- substantive priority never decides this event by itself.
structure Transfer where
  asset : Nat
  fromCourt : Nat
  toCourt : Nat
  authorityReceipt : Bool
  ownPriorityVerified : Bool
deriving DecidableEq

def transferAllowed (a origin target : Nat) (x : Transfer) : Bool :=
  x.authorityReceipt && decide (x.asset = a ∧ x.fromCourt = origin ∧ x.toCourt = target)

theorem priority_cannot_supply_transfer (x : Transfer) (a origin target : Nat)
    (h : x.authorityReceipt = false) : transferAllowed a origin target x = false := by
  simp [transferAllowed,h]

theorem promotion_receipt_example :
    let original : Entry := ⟨1,101,1,5,true,true⟩
    let pending : Entry := ⟨1,101,4,10,true,false⟩
    let other : Entry := ⟨2,103,2,10,true,true⟩
    let waiting : Entry := ⟨1,102,2,10,true,true⟩
    first 1 4 [original,pending,other,waiting] = some original ∧
    first 1 5 [original,pending,other,waiting] = some waiting ∧
    first 2 5 [original,pending,other,waiting] = some other := by decide
end AssetQueue220
