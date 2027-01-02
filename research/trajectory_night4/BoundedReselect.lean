import OriginCertificate
import Std

namespace BoundedReselect
open OriginCertificate

inductive Transform where
  | copy | addNat (n : Nat) | scaleNat (n : Nat)
  deriving DecidableEq, Repr

def transform (f : Transform) (v : Nat) : Nat :=
  match f with
  | .copy => v
  | .addNat n => v+n
  | .scaleNat n => v*n

structure Signature where
  tool : Nat
  args : List Nat
  deriving DecidableEq, Repr

inductive FailCode where
  | noEffect | revoked
  deriving DecidableEq, Repr

structure Rule where
  slot : Nat
  previous : Option (Signature × FailCode)
  origin : Key
  operation : Transform
  tool : Nat
  scope : List Nat
  epoch : Nat
  deriving DecidableEq, Repr

def signature (r : Rule) : Signature := ⟨r.tool,[transform r.operation r.origin.value]⟩

structure Slot where
  id : Nat
  query : Query
  training : List PointerConsistency.Row
  positions : List Nat
  input : List Nat
  sources : List OriginCertificate.Record

inductive Status where
  | verified | terminalNoEffect | revokedTerminalNoEffect | unresolved
  deriving DecidableEq, Repr

-- Only the previously proved protocol clearance/idempotency contract may
-- deliver a terminalNoEffect status. Unknown/no reply is unresolved.
structure Packet where
  uid : Nat
  sig : Signature
  status : Status
  bytes : Nat
  billed : Nat
  deriving DecidableEq, Repr

structure Bill where
  small : Nat
  jc : Nat
  verification : Nat
  query : Nat
  repair : Nat
  fallback : Nat
  deriving DecidableEq, Repr

def Bill.add (a b : Bill) : Bill :=
  ⟨a.small+b.small,a.jc+b.jc,a.verification+b.verification,
    a.query+b.query,a.repair+b.repair,a.fallback+b.fallback⟩

def Bill.total (b : Bill) : Nat :=
  b.small + b.jc + b.verification + b.query + b.repair + b.fallback

def tally : List Bill → Bill
  | [] => ⟨0,0,0,0,0,0⟩
  | b::bs => b.add (tally bs)

structure Dispatch where
  uid : Nat
  sig : Signature
  scope : List Nat
  packet : Packet
  deriving DecidableEq, Repr

-- All rates, including oracle billed amounts, use a single declared currency/unit.
-- A rate is a declared accounting tariff, not a claim of measured CPU runtime.
structure Rates where
  controlStep : Nat
  preparationUnit : Nat
  sourceRead : Nat
  sourceRecord : Nat
  ruleInspection : Nat
  receiptCheck : Nat
  receiptByte : Nat
  deriving DecidableEq, Repr

structure State where
  rates : Rates
  grants : List Nat
  epoch : Nat
  tried : List Signature
  revoked : List Nat
  log : List Dispatch
  charges : List Bill
  deriving DecidableEq, Repr

def sourceMeter (s : State) (slot : Slot) : Option Key × Nat :=
  meteredSource slot.query s.grants slot.training slot.positions slot.input slot.sources

def verifiedSource (s : State) (slot : Slot) : Option Key := (sourceMeter s slot).1

theorem sourceMeter_correct (s : State) (slot : Slot) :
    verifiedSource s slot =
      certify (possible slot.query s.grants slot.training slot.positions slot.input slot.sources) := by
  exact metered_certificate_exact _ _ _ _ _ _

def canUseWith (whitelist : List Transform) (s : State) (slot : Slot)
    (prev : Option (Signature × FailCode)) (cert : Option Key) (r : Rule) : Bool :=
  decide (r.slot = slot.id ∧ r.previous = prev ∧ cert = some r.origin ∧
    r.operation ∈ whitelist ∧ r.epoch = s.epoch ∧ r.scope ≠ [] ∧ signature r ∉ s.tried) &&
    r.scope.all (fun p => s.grants.contains p && !(s.revoked.contains p))

def canUse (whitelist : List Transform) (s : State) (slot : Slot)
    (prev : Option (Signature × FailCode)) (r : Rule) : Bool :=
  canUseWith whitelist s slot prev (verifiedSource s slot) r

-- Inspect and meter actual rules up to the first legal candidate.
def pick (allowed : Rule → Bool) : List Rule → Option Rule × Nat
  | [] => (none,0)
  | r::rs => if allowed r then (some r,1) else
      let tail := pick allowed rs
      (tail.1,tail.2+1)

theorem picked_sound (allowed : Rule → Bool) (rs : List Rule) (r : Rule)
    (h : (pick allowed rs).1 = some r) : r ∈ rs ∧ allowed r = true := by
  induction rs with
  | nil => simp [pick] at h
  | cons x xs ih =>
      by_cases hx : allowed x = true
      · simp [pick,hx] at h
        subst x
        exact ⟨by simp,hx⟩
      · have he : (pick allowed xs).1 = some r := by simpa [pick,hx] using h
        exact ⟨List.mem_cons_of_mem _ (ih he).1,(ih he).2⟩

theorem pick_inspections_bound (allowed : Rule → Bool) (rs : List Rule) :
    (pick allowed rs).2 ≤ rs.length := by
  induction rs with
  | nil => simp [pick]
  | cons x xs ih =>
      by_cases hx : allowed x = true <;> simp [pick,hx,ih]

theorem picked_rule_binding (ws : List Transform) (s : State) (slot : Slot)
    (pr : Option (Signature × FailCode)) (rs : List Rule) (r : Rule)
    (h : (pick (canUse ws s slot pr) rs).1 = some r) :
    r ∈ rs ∧ r.slot = slot.id ∧ r.previous = pr ∧
    verifiedSource s slot = some r.origin ∧ r.operation ∈ ws ∧
    r.epoch = s.epoch ∧ signature r ∉ s.tried ∧
    ∀ p ∈ r.scope, p ∈ s.grants ∧ p ∉ s.revoked := by
  obtain ⟨hm,hc⟩ := picked_sound _ _ _ h
  simp [canUse,canUseWith,List.all_eq_true,and_assoc] at hc
  exact ⟨hm,hc.1,hc.2.1,hc.2.2.1,hc.2.2.2.1,hc.2.2.2.2.1,
    hc.2.2.2.2.2.2.1,hc.2.2.2.2.2.2.2⟩

inductive Next where
  | retry (previous : Signature × FailCode)
  | solved
  | halt
  deriving DecidableEq, Repr

structure Tick where
  st : State
  next : Next

-- One materialized source scan per attempt; charge visited pointer cells,
-- source-record examination, and rule inspection separately. A check's
-- tariff must cover actual predicate work (not a wall-clock estimate).
-- Preparation is billed by an explicit size-scaled tariff: deduplicating positions,
-- checking each candidate against each training row, and comparing record keys.
-- The rate is a stated tariff for the expression, not a universal step-time bound.
def preparationSize (slot : Slot) : Nat :=
  slot.positions.length*slot.positions.length +
    slot.positions.length*(slot.training.map (fun row => row.input.length+1)).sum +
    slot.sources.length*(slot.positions.length + slot.sources.length + 1)

def jcCharge (s : State) (slot : Slot) (reads inspected : Nat) : Nat :=
  preparationSize slot*s.rates.preparationUnit +
    reads*s.rates.sourceRead + slot.sources.length*s.rates.sourceRecord +
    inspected*s.rates.ruleInspection

def packetCharge (s : State) (p : Packet) : Nat :=
  s.rates.receiptCheck + p.bytes*s.rates.receiptByte
def attempt (ws : List Transform) (rules : List Rule) (s : State) (slot : Slot)
    (prev : Option (Signature × FailCode))
    (oracle : Nat → Signature → Packet) : Tick :=
  let src := sourceMeter s slot
  let r := pick (canUseWith ws s slot prev src.1) rules
  let jc := jcCharge s slot src.2 r.2
  match r.1 with
  | none =>
      ⟨{s with charges := ⟨s.rates.controlStep,jc,0,0,0,0⟩::s.charges},.halt⟩
  | some a =>
      let sig := signature a
      let uid := s.log.length
      let receipt := oracle uid sig
      let bill : Bill := ⟨s.rates.controlStep,jc,packetCharge s receipt,
        if prev.isNone then receipt.billed else 0,
        if prev.isSome then receipt.billed else 0,0⟩
      let base : State := {s with
        tried := sig::s.tried, log := ⟨uid,sig,a.scope,receipt⟩::s.log,
        charges := bill::s.charges}
      if receipt.uid = uid ∧ receipt.sig = sig then
        match receipt.status with
        | .verified => ⟨base,.solved⟩
        | .terminalNoEffect => ⟨base,.retry (sig,.noEffect)⟩
        | .revokedTerminalNoEffect =>
            ⟨{base with revoked := a.scope ++ s.revoked}, .retry (sig,.revoked)⟩
        | .unresolved => ⟨base,.halt⟩
      else ⟨base,.halt⟩

structure SlotResult where
  st : State
  completed : Bool

def slotLoop (ws : List Transform) (rules : List Rule) (slot : Slot)
    (oracle : Nat → Signature → Packet) :
    Nat → State → Option (Signature × FailCode) → SlotResult
  | 0,s,_ => ⟨s,false⟩
  | n+1,s,prev =>
      let a := attempt ws rules s slot prev oracle
      match a.next with
      | .halt => ⟨a.st,false⟩
      | .solved => ⟨a.st,true⟩
      | .retry next => slotLoop ws rules slot oracle n a.st (some next)

structure BatchResult where
  st : State
  remaining : List Slot

def execute (ws : List Transform) (rules : List Rule) (K : Nat)
    (oracle : Nat → Signature → Packet) (s : State) : List Slot → BatchResult
  | [] => ⟨s,[]⟩
  | slot::ss =>
      let f := slotLoop ws rules slot oracle (K+1) s none
      if f.completed then execute ws rules K oracle f.st ss
      else ⟨f.st,slot::ss⟩

theorem attempt_one_dispatch (ws : List Transform) (rules : List Rule) (s : State)
    (slot : Slot) (prev : Option (Signature × FailCode)) (oracle : Nat → Signature → Packet) :
    (attempt ws rules s slot prev oracle).st.log.length ≤ s.log.length+1 := by
  cases hp : (pick (canUse ws s slot prev) rules).1 with
  | none => change (pick (canUseWith ws s slot prev (sourceMeter s slot).1) rules).1 = _ at hp; simp [attempt,hp]
  | some r =>
      change (pick (canUseWith ws s slot prev (sourceMeter s slot).1) rules).1 = _ at hp
      simp only [attempt,hp]
      split
      · split <;> simp
      · simp

theorem slot_call_bound (ws : List Transform) (rules : List Rule) (slot : Slot)
    (oracle : Nat → Signature → Packet) (fuel : Nat) (s : State)
    (prev : Option (Signature × FailCode)) :
    (slotLoop ws rules slot oracle fuel s prev).st.log.length ≤ s.log.length + fuel := by
  induction fuel generalizing s prev with
  | zero => simp [slotLoop]
  | succ n ih =>
      have h := attempt_one_dispatch ws rules s slot prev oracle
      simp only [slotLoop]
      cases hn : (attempt ws rules s slot prev oracle).next with
      | halt => simp only [hn]; omega
      | solved => simp only [hn]; omega
      | retry p =>
          simp only [hn]
          have hi := ih (attempt ws rules s slot prev oracle).st (some p)
          omega

theorem global_call_bound (ws : List Transform) (rules : List Rule) (K : Nat)
    (oracle : Nat → Signature → Packet) (s : State) (slots : List Slot) :
    (execute ws rules K oracle s slots).st.log.length ≤ s.log.length + slots.length*(K+1) := by
  induction slots generalizing s with
  | nil => simp [execute]
  | cons slot ss ih =>
      have h := slot_call_bound ws rules slot oracle (K+1) s none
      simp only [execute,List.length_cons]
      split
      · have hi := ih (slotLoop ws rules slot oracle (K+1) s none).st
        rw [Nat.succ_mul]
        omega
      · simp only; rw [Nat.succ_mul]; omega

theorem admitted_rule_never_retries_revoked_or_tried (ws : List Transform) (rules : List Rule) (s : State)
    (slot : Slot) (prev : Option (Signature × FailCode)) (r : Rule)
    (h : (pick (canUse ws s slot prev) rules).1 = some r) :
    signature r ∉ s.tried ∧ ∀ p ∈ r.scope, p ∉ s.revoked := by
  have hb := picked_rule_binding _ _ _ _ _ _ h
  exact ⟨hb.2.2.2.2.2.2.1,fun p hp => (hb.2.2.2.2.2.2.2 p hp).2⟩

theorem attempt_preserves_tried_and_revoked (ws : List Transform) (rules : List Rule) (s : State)
    (slot : Slot) (prev : Option (Signature × FailCode)) (oracle : Nat → Signature → Packet) :
    (∀ call ∈ s.tried, call ∈ (attempt ws rules s slot prev oracle).st.tried) ∧
    (∀ p ∈ s.revoked, p ∈ (attempt ws rules s slot prev oracle).st.revoked) := by
  cases hp : (pick (canUse ws s slot prev) rules).1 with
  | none => change (pick (canUseWith ws s slot prev (sourceMeter s slot).1) rules).1 = _ at hp; simp [attempt,hp]
  | some r =>
      change (pick (canUseWith ws s slot prev (sourceMeter s slot).1) rules).1 = _ at hp
      simp only [attempt,hp]
      split
      · split <;> simp <;> grind
      · simp <;> grind

theorem attempt_no_duplicate_preserves (ws : List Transform) (rules : List Rule) (s : State)
    (slot : Slot) (prev : Option (Signature × FailCode)) (oracle : Nat → Signature → Packet)
    (h : s.tried.Nodup) : (attempt ws rules s slot prev oracle).st.tried.Nodup := by
  cases hp : (pick (canUse ws s slot prev) rules).1 with
  | none =>
      change (pick (canUseWith ws s slot prev (sourceMeter s slot).1) rules).1 = _ at hp
      simpa [attempt,hp] using h
  | some r =>
      have hn := (admitted_rule_never_retries_revoked_or_tried _ _ _ _ _ _ hp).1
      change (pick (canUseWith ws s slot prev (sourceMeter s slot).1) rules).1 = _ at hp
      simp only [attempt,hp]
      split
      · split <;> simp [hn,h]
      · simp [hn,h]

theorem slot_no_repeat (ws : List Transform) (rules : List Rule) (slot : Slot)
    (oracle : Nat → Signature → Packet) (fuel : Nat) (s : State)
    (prev : Option (Signature × FailCode)) (h : s.tried.Nodup) :
    (slotLoop ws rules slot oracle fuel s prev).st.tried.Nodup := by
  induction fuel generalizing s prev with
  | zero => exact h
  | succ n ih =>
      have he := attempt_no_duplicate_preserves ws rules s slot prev oracle h
      simp only [slotLoop]
      cases hn : (attempt ws rules s slot prev oracle).next with
      | halt => simpa only [hn] using he
      | solved => simpa only [hn] using he
      | retry p => simpa only [hn] using ih _ _ he

theorem global_no_repeat (ws : List Transform) (rules : List Rule) (K : Nat)
    (oracle : Nat → Signature → Packet) (s : State) (slots : List Slot)
    (h : s.tried.Nodup) : (execute ws rules K oracle s slots).st.tried.Nodup := by
  induction slots generalizing s with
  | nil => exact h
  | cons slot ss ih =>
      have he := slot_no_repeat ws rules slot oracle (K+1) s none h
      simp only [execute]
      split
      · exact ih _ he
      · exact he

theorem no_source_no_dispatch (ws : List Transform) (rules : List Rule) (s : State)
    (slot : Slot) (prev : Option (Signature × FailCode)) (oracle : Nat → Signature → Packet)
    (h : verifiedSource s slot = none) :
    (attempt ws rules s slot prev oracle).next = .halt ∧
    (attempt ws rules s slot prev oracle).st.log = s.log := by
  have hn : (pick (canUse ws s slot prev) rules).1 = none := by
    cases hp : (pick (canUse ws s slot prev) rules).1 with
    | none => rfl
    | some r =>
        have hv := (picked_rule_binding _ _ _ _ _ _ hp).2.2.2.1
        simp [h] at hv
  change (pick (canUseWith ws s slot prev (sourceMeter s slot).1) rules).1 = none at hn
  simp [attempt,hn]

theorem bill_sum_total (xs : List Bill) :
    (tally xs).total = (xs.map Bill.total).sum := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
      cases b
      simp [tally,Bill.add,Bill.total] at ih ⊢
      omega

theorem five_category_view (xs : List Bill) :
    (tally xs).total = (tally xs).small + ((tally xs).jc+(tally xs).verification) +
      (tally xs).query + (tally xs).repair + (tally xs).fallback := by
  simp [Bill.total,Nat.add_assoc]

theorem append_actual_fallback (xs : List Bill) (billed : Nat) :
    (tally (⟨0,0,0,0,0,billed⟩::xs)).total = (tally xs).total+billed := by
  simp [tally,Bill.add,Bill.total]; omega

theorem selected_receipt_mismatch_halts (ws : List Transform) (rules : List Rule) (s : State)
    (slot : Slot) (prev : Option (Signature × FailCode)) (oracle : Nat → Signature → Packet)
    (r : Rule) (hp : (pick (canUse ws s slot prev) rules).1 = some r)
    (bad : ¬((oracle s.log.length (signature r)).uid = s.log.length ∧
              (oracle s.log.length (signature r)).sig = signature r)) :
    (attempt ws rules s slot prev oracle).next = .halt := by
  change (pick (canUseWith ws s slot prev (sourceMeter s slot).1) rules).1 = some r at hp
  simp [attempt,hp,bad]

theorem solved_has_matched_verified (ws : List Transform) (rules : List Rule) (s : State)
    (slot : Slot) (prev : Option (Signature × FailCode)) (oracle : Nat → Signature → Packet)
    (h : (attempt ws rules s slot prev oracle).next = .solved) :
    ∃ r, (pick (canUse ws s slot prev) rules).1 = some r ∧
      (oracle s.log.length (signature r)).uid = s.log.length ∧
      (oracle s.log.length (signature r)).sig = signature r ∧
      (oracle s.log.length (signature r)).status = .verified := by
  cases hp : (pick (canUse ws s slot prev) rules).1 with
  | none =>
      change (pick (canUseWith ws s slot prev (sourceMeter s slot).1) rules).1 = none at hp
      simp [attempt,hp] at h
  | some r =>
      refine ⟨r,rfl,?_⟩
      change (pick (canUseWith ws s slot prev (sourceMeter s slot).1) rules).1 = some r at hp
      by_cases hb : (oracle s.log.length (signature r)).uid = s.log.length ∧
                    (oracle s.log.length (signature r)).sig = signature r
      · refine ⟨hb.1,hb.2,?_⟩
        cases hs : (oracle s.log.length (signature r)).status <;> simp_all [attempt]
      · simp [attempt,hp,hb] at h

theorem revoked_retained_slot (ws : List Transform) (rules : List Rule) (slot : Slot)
    (oracle : Nat → Signature → Packet) (fuel : Nat) (s : State)
    (prev : Option (Signature × FailCode)) (p : Nat) (hp : p ∈ s.revoked) :
    p ∈ (slotLoop ws rules slot oracle fuel s prev).st.revoked := by
  induction fuel generalizing s prev with
  | zero => exact hp
  | succ n ih =>
      have hr := (attempt_preserves_tried_and_revoked ws rules s slot prev oracle).2 p hp
      simp only [slotLoop]
      cases hn : (attempt ws rules s slot prev oracle).next with
      | halt => simpa only [hn] using hr
      | solved => simpa only [hn] using hr
      | retry p' => simpa only [hn] using ih _ _ hr

theorem revoked_retained_batch (ws : List Transform) (rules : List Rule) (K : Nat)
    (oracle : Nat → Signature → Packet) (s : State) (slots : List Slot)
    (p : Nat) (hp : p ∈ s.revoked) :
    p ∈ (execute ws rules K oracle s slots).st.revoked := by
  induction slots generalizing s with
  | nil => exact hp
  | cons slot ss ih =>
      have he := revoked_retained_slot ws rules slot oracle (K+1) s none p hp
      simp only [execute]
      split
      · exact ih _ he
      · exact he

def expectedBill (ws : List Transform) (rules : List Rule) (s : State)
    (slot : Slot) (prev : Option (Signature × FailCode)) (oracle : Nat → Signature → Packet) : Bill :=
  let source := sourceMeter s slot
  let r := pick (canUseWith ws s slot prev source.1) rules
  let jc := jcCharge s slot source.2 r.2
  match r.1 with
  | none => ⟨s.rates.controlStep,jc,0,0,0,0⟩
  | some a =>
      let receipt := oracle s.log.length (signature a)
      ⟨s.rates.controlStep,jc,packetCharge s receipt,
        if prev.isNone then receipt.billed else 0, if prev.isSome then receipt.billed else 0,0⟩

theorem attempt_charge_log_exact (ws : List Transform) (rules : List Rule) (s : State)
    (slot : Slot) (prev : Option (Signature × FailCode)) (oracle : Nat → Signature → Packet) :
    (attempt ws rules s slot prev oracle).st.charges =
      expectedBill ws rules s slot prev oracle :: s.charges := by
  cases hp : (pick (canUseWith ws s slot prev (sourceMeter s slot).1) rules).1 with
  | none => simp [attempt,expectedBill,hp]
  | some r =>
      simp only [attempt,expectedBill,hp]
      split
      · split <;> rfl
      · rfl

theorem packet_charge_once (p : Packet) (prev : Option (Signature × FailCode)) :
    (if prev.isNone then p.billed else 0) + (if prev.isSome then p.billed else 0) = p.billed := by
  cases prev <;> simp

theorem jc_inspection_read_cost_upper (ws : List Transform) (rules : List Rule) (s : State)
    (slot : Slot) (prev : Option (Signature × FailCode)) :
    jcCharge s slot (sourceMeter s slot).2 (pick (canUse ws s slot prev) rules).2 ≤
      preparationSize slot*s.rates.preparationUnit +
      (slot.sources.length*slot.input.length)*s.rates.sourceRead +
        slot.sources.length*s.rates.sourceRecord + rules.length*s.rates.ruleInspection := by
  have hread : (sourceMeter s slot).2 ≤ slot.sources.length*slot.input.length := by
    exact scan_reads_upper _ _ _ _ _
  have hmr := Nat.mul_le_mul_right s.rates.sourceRead hread
  have hmi := Nat.mul_le_mul_right s.rates.ruleInspection
    (pick_inspections_bound (canUse ws s slot prev) rules)
  unfold jcCharge
  omega

theorem slot_charge_count_bound (ws : List Transform) (rules : List Rule) (slot : Slot)
    (oracle : Nat → Signature → Packet) (fuel : Nat) (s : State)
    (prev : Option (Signature × FailCode)) :
    (slotLoop ws rules slot oracle fuel s prev).st.charges.length ≤ s.charges.length+fuel := by
  induction fuel generalizing s prev with
  | zero => simp [slotLoop]
  | succ n ih =>
      have h := congrArg List.length (attempt_charge_log_exact ws rules s slot prev oracle)
      simp only [List.length_cons] at h
      simp only [slotLoop]
      cases hn : (attempt ws rules s slot prev oracle).next with
      | halt => simp only [hn]; omega
      | solved => simp only [hn]; omega
      | retry p =>
          simp only [hn]
          have hi := ih (attempt ws rules s slot prev oracle).st (some p)
          omega

theorem batch_charge_count_bound (ws : List Transform) (rules : List Rule) (K : Nat)
    (oracle : Nat → Signature → Packet) (s : State) (slots : List Slot) :
    (execute ws rules K oracle s slots).st.charges.length ≤ s.charges.length+slots.length*(K+1) := by
  induction slots generalizing s with
  | nil => simp [execute]
  | cons slot ss ih =>
      have h := slot_charge_count_bound ws rules slot oracle (K+1) s none
      simp only [execute,List.length_cons]
      split
      · have hi := ih (slotLoop ws rules slot oracle (K+1) s none).st
        rw [Nat.succ_mul]
        omega
      · simp only; rw [Nat.succ_mul]; omega

end BoundedReselect
