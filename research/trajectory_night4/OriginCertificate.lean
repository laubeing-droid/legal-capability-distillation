import PointerConsistency

namespace OriginCertificate

structure Key where
  source : Nat
  role : Nat
  version : Nat
  permission : Nat
  value : Nat
  attempt : Nat
  deriving DecidableEq, Repr

structure Record where
  position : Nat
  key : Key
  deriving DecidableEq, Repr

-- Independently provided source metadata may only narrow candidates.
-- Numerical equality alone has no authority to identify source or role.
structure Query where
  source : Option Nat
  role : Option Nat
  version : Option Nat
  permission : Option Nat
  attempt : Option Nat

def optionalMatch (expected : Option Nat) (actual : Nat) : Bool :=
  match expected with
  | none => true
  | some v => v == actual

def compatible (q : Query) (grants : List Nat) (train : List PointerConsistency.Row)
    (positions input : List Nat) (r : Record) : Bool :=
  (PointerConsistency.retained train positions).contains r.position &&
    decide (PointerConsistency.readAt input r.position = some r.key.value) &&
    grants.contains r.key.permission &&
    optionalMatch q.source r.key.source && optionalMatch q.role r.key.role &&
    optionalMatch q.version r.key.version && optionalMatch q.permission r.key.permission &&
    optionalMatch q.attempt r.key.attempt

def possible (q : Query) (grants : List Nat) (train : List PointerConsistency.Row)
    (positions input : List Nat) (rs : List Record) : List Key :=
  ((rs.filter (compatible q grants train positions input)).map Record.key).eraseDups

def certify (keys : List Key) : Option Key :=
  match keys with
  | [] => none
  | k::ks => if ks.all (· == k) then some k else none

theorem exact_possible_source (q : Query) (grants : List Nat)
    (train : List PointerConsistency.Row) (positions input : List Nat) (rs : List Record) (k : Key) :
    k ∈ possible q grants train positions input rs ↔
      ∃ r ∈ rs, r.key = k ∧ compatible q grants train positions input r = true := by
  simp [possible,List.mem_map,List.mem_filter,and_assoc,and_comm,and_left_comm]

theorem certify_exact_unique (keys : List Key) (k : Key) :
    certify keys = some k ↔ k ∈ keys ∧ ∀ r ∈ keys, r = k := by
  cases keys with
  | nil => simp [certify]
  | cons x xs =>
      by_cases h : xs.all (· == x) = true
      · constructor
        · intro he
          simp [certify,h] at he
          subst k
          refine ⟨by simp,?_⟩
          intro r hr
          rcases List.mem_cons.mp hr with rfl|hr
          · rfl
          · exact eq_of_beq ((List.all_eq_true.mp h) r hr)
        · rintro ⟨_,hu⟩
          have hx : x = k := hu _ (by simp)
          simpa [certify,h] using hx
      · constructor
        · simp [certify,h]
        · rintro ⟨_,hall⟩
          apply False.elim
          apply h
          have hx := hall x (by simp)
          apply List.all_eq_true.mpr
          intro r hr
          exact beq_iff_eq.mpr ((hall r (List.mem_cons_of_mem _ hr)).trans hx.symm)

theorem compatible_actual_value (q : Query) (grants : List Nat)
    (train : List PointerConsistency.Row) (positions input : List Nat) (r : Record)
    (h : compatible q grants train positions input r = true) :
    r.position ∈ PointerConsistency.retained train positions ∧
      PointerConsistency.readAt input r.position = some r.key.value ∧
      r.key.permission ∈ grants := by
  simp [compatible,Bool.and_eq_true] at h
  exact ⟨h.1.1.1.1.1.1.1,h.1.1.1.1.1.1.2,h.1.1.1.1.1.2⟩

theorem identifiable_requires_real_candidate (q : Query) (grants : List Nat)
    (train : List PointerConsistency.Row) (positions input : List Nat) (rs : List Record) (k : Key)
    (h : certify (possible q grants train positions input rs) = some k) :
    ∃ r ∈ rs, r.key = k ∧ PointerConsistency.readAt input r.position = some k.value ∧
       k.permission ∈ grants := by
  obtain ⟨r,hr,he,hc⟩ := (exact_possible_source _ _ _ _ _ _ _).mp ((certify_exact_unique _ _).mp h).1
  have hv := (compatible_actual_value _ _ _ _ _ _ hc).2
  exact ⟨r,hr,he,he ▸ hv.1,he ▸ hv.2⟩

theorem distinct_candidates_force_unknown (keys : List Key) (a b : Key)
    (ha : a ∈ keys) (hb : b ∈ keys) (hne : a ≠ b) :
    certify keys = none := by
  cases h : certify keys with
  | none => rfl
  | some k =>
      have hall := ((certify_exact_unique _ _).mp h).2
      exact False.elim (hne ((hall _ ha).trans (hall _ hb).symm))

-- Runtime source scan reads cells explicitly; a list pointer is not a
-- constant-time operation. One visited list cell is one counted read.
def readMeasured : List Nat → Nat → Option Nat × Nat
  | [],_ => (none,0)
  | x::_,0 => (some x,1)
  | _::xs,n+1 =>
      let r := readMeasured xs n
      (r.1,r.2+1)

theorem measured_value_exact (xs : List Nat) (i : Nat) :
    (readMeasured xs i).1 = PointerConsistency.readAt xs i := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => cases i <;> simp [readMeasured,ih]

theorem measured_reads_exact (xs : List Nat) (i : Nat) :
    (readMeasured xs i).2 = min (i+1) xs.length := by
  induction xs generalizing i with
  | nil => simp [readMeasured]
  | cons x xs ih =>
      cases i with
      | zero => simp [readMeasured]
      | succ n => simp only [readMeasured,ih,List.length_cons]; omega

def compatibleRead (q : Query) (grants frozen : List Nat) (r : Record) (v : Option Nat) : Bool :=
  frozen.contains r.position && decide (v = some r.key.value) &&
    grants.contains r.key.permission && optionalMatch q.source r.key.source &&
    optionalMatch q.role r.key.role && optionalMatch q.version r.key.version &&
    optionalMatch q.permission r.key.permission && optionalMatch q.attempt r.key.attempt

def scan (q : Query) (grants frozen input : List Nat) :
    List Record → List Key × Nat
  | [] => ([],0)
  | r::rs =>
      let value := readMeasured input r.position
      let tail := scan q grants frozen input rs
      ((if compatibleRead q grants frozen r value.1 then r.key::tail.1 else tail.1), value.2+tail.2)

theorem scan_exact (q : Query) (grants : List Nat) (tr : List PointerConsistency.Row)
    (positions input : List Nat) (rs : List Record) :
    (scan q grants (PointerConsistency.retained tr positions) input rs).1 =
      (rs.filter (compatible q grants tr positions input)).map Record.key := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
      simp only [scan,measured_value_exact]
      have he : compatibleRead q grants (PointerConsistency.retained tr positions) r
          (PointerConsistency.readAt input r.position) = compatible q grants tr positions input r := rfl
      cases h : compatible q grants tr positions input r <;> simp [he,ih,List.filter_cons,h]

theorem scan_reads_exact (q : Query) (grants frozen input : List Nat) (rs : List Record) :
    (scan q grants frozen input rs).2 =
      (rs.map fun r => min (r.position+1) input.length).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [scan,measured_reads_exact,ih]

theorem scan_reads_upper (q : Query) (grants frozen input : List Nat) (rs : List Record) :
    (scan q grants frozen input rs).2 ≤ rs.length*input.length := by
  induction rs with
  | nil => simp [scan]
  | cons r rs ih =>
      simp only [scan,measured_reads_exact,List.length_cons,Nat.succ_mul]
      have hm : min (r.position+1) input.length ≤ input.length := Nat.min_le_right _ _
      omega

def meteredSource (q : Query) (grants : List Nat) (tr : List PointerConsistency.Row)
    (positions input : List Nat) (rs : List Record) : Option Key × Nat :=
  let run := scan q grants (PointerConsistency.retained tr positions) input rs
  (certify run.1.eraseDups,run.2)

theorem metered_certificate_exact (q : Query) (grants : List Nat) (tr : List PointerConsistency.Row)
    (positions input : List Nat) (rs : List Record) :
    (meteredSource q grants tr positions input rs).1 =
      certify (possible q grants tr positions input rs) := by
  simp [meteredSource,possible,scan_exact]

def pay : Key := ⟨1,10,3,7,4,0⟩
def paid : Key := ⟨2,11,3,7,4,0⟩
def measured : List Record := [⟨0,pay⟩,⟨1,paid⟩]
def train : List PointerConsistency.Row := [⟨[4,4],4⟩]
def unknownQuery : Query := ⟨none,none,none,none,none⟩
def paidQuery : Query := ⟨none,some 11,none,none,none⟩

theorem equal_values_distinct_origin :
    PointerConsistency.answer train [0,1] [4,4] = some 4 ∧
    certify (possible unknownQuery [7] train [0,1] [4,4] measured) = none ∧
    certify (possible paidQuery [7] train [0,1] [4,4] measured) = some paid := by decide

theorem failed_attempt_identity_is_not_source_equivalence :
    let stale : Key := {paid with attempt := 1}
    certify [paid,stale] = none := by decide

end OriginCertificate
