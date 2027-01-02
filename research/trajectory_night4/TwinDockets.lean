import Std

namespace TwinDockets

inductive Kind where
  | receiptA
  | receiptB
  | material (adopted : Bool)
  | version (number : Nat) (validFrom : Nat) (validUntil : Nat) (referenced : Bool)

structure Event where
  time : Nat
  kind : Kind

def mkA (time : Nat) : Event :=
  { time := time, kind := Kind.receiptA }

def mkB (time : Nat) : Event :=
  { time := time, kind := Kind.receiptB }

def mkC (time : Nat) (adopted : Bool) : Event :=
  { time := time, kind := Kind.material adopted }

def mkD (time : Nat) (number : Nat) (validFrom : Nat) (validUntil : Nat)
    (referenced : Bool) : Event :=
  { time := time
    kind := Kind.version number validFrom validUntil referenced }

def rowsA : List Event → List Event
  | [] => []
  | e :: es =>
      match e.kind with
      | Kind.receiptA => e :: rowsA es
      | _ => rowsA es

def rowsB : List Event → List Event
  | [] => []
  | e :: es =>
      match e.kind with
      | Kind.receiptB => e :: rowsB es
      | _ => rowsB es

def rowsC : List Event → List Event
  | [] => []
  | e :: es =>
      match e.kind with
      | Kind.material _ => e :: rowsC es
      | _ => rowsC es

def rowsD : List Event → List Event
  | [] => []
  | e :: es =>
      match e.kind with
      | Kind.version _ _ _ _ => e :: rowsD es
      | _ => rowsD es

def firstTime? : List Event → Option Nat
  | [] => none
  | e :: _ => some e.time

def addLimit (limit : Nat) : Option Nat → Option Nat
  | none => none
  | some t => some (t + limit)

def deadlineOf (limit : Nat) (rows : List Event) : Option Nat :=
  addLimit limit (firstTime? rows)

def deadlineA (limit : Nat) (es : List Event) : Option Nat :=
  deadlineOf limit (rowsA es)

def deadlineB (limit : Nat) (es : List Event) : Option Nat :=
  deadlineOf limit (rowsB es)

def acceptedMaterial (tau : Nat) (e : Event) : Bool :=
  match e.kind with
  | Kind.material adopted => adopted && decide (e.time ≤ tau)
  | _ => false

def acceptedVersion (tau : Nat) (e : Event) : Bool :=
  match e.kind with
  | Kind.version _ validFrom validUntil referenced =>
      referenced && decide (validFrom ≤ tau ∧ tau < validUntil)
  | _ => false

structure Summary where
  cutoffA : Option Nat
  cutoffB : Option Nat
  materials : List Event
  versions : List Event

def tableSummary (limitA limitB tau : Nat) (es : List Event) : Summary :=
  { cutoffA := deadlineA limitA es
    cutoffB := deadlineB limitB es
    materials := (rowsC es).filter (acceptedMaterial tau)
    versions := (rowsD es).filter (acceptedVersion tau) }

def emptySummary : Summary :=
  { cutoffA := none
    cutoffB := none
    materials := []
    versions := [] }

def addEvent (limitA limitB tau : Nat) (rest : Summary) (e : Event) : Summary :=
  { cutoffA :=
      match e.kind with
      | Kind.receiptA => some (e.time + limitA)
      | _ => rest.cutoffA
    cutoffB :=
      match e.kind with
      | Kind.receiptB => some (e.time + limitB)
      | _ => rest.cutoffB
    materials :=
      match acceptedMaterial tau e with
      | true => e :: rest.materials
      | false => rest.materials
    versions :=
      match acceptedVersion tau e with
      | true => e :: rest.versions
      | false => rest.versions }

def scan (limitA limitB tau : Nat) : List Event → Summary
  | [] => emptySummary
  | e :: es => addEvent limitA limitB tau (scan limitA limitB tau es) e

theorem scan_nil (limitA limitB tau : Nat) :
    scan limitA limitB tau [] = emptySummary := rfl

theorem scan_cons (limitA limitB tau : Nat) (e : Event) (es : List Event) :
    scan limitA limitB tau (e :: es) =
      addEvent limitA limitB tau (scan limitA limitB tau es) e := rfl

theorem deadlineOf_nil (limit : Nat) :
    deadlineOf limit [] = none := rfl

theorem deadlineOf_cons (limit : Nat) (e : Event) (rest : List Event) :
    deadlineOf limit (e :: rest) = some (e.time + limit) := rfl

theorem deadlineA_none_iff (limit : Nat) (es : List Event) :
    deadlineA limit es = none ↔ rowsA es = [] := by
  unfold deadlineA
  cases hrows : rowsA es with
  | nil => simp [deadlineOf_nil]
  | cons e rest => simp [deadlineOf_cons]

theorem deadlineB_none_iff (limit : Nat) (es : List Event) :
    deadlineB limit es = none ↔ rowsB es = [] := by
  unfold deadlineB
  cases hrows : rowsB es with
  | nil => simp [deadlineOf_nil]
  | cons e rest => simp [deadlineOf_cons]

theorem deadlineA_eq_of_rowsA_cons (limit : Nat) (es : List Event)
    (f : Event) (rest : List Event) (h : rowsA es = f :: rest) :
    deadlineA limit es = some (f.time + limit) := by
  unfold deadlineA
  rw [h]
  exact deadlineOf_cons limit f rest

theorem deadlineB_eq_of_rowsB_cons (limit : Nat) (es : List Event)
    (f : Event) (rest : List Event) (h : rowsB es = f :: rest) :
    deadlineB limit es = some (f.time + limit) := by
  unfold deadlineB
  rw [h]
  exact deadlineOf_cons limit f rest

theorem scan_cutoffA_eq (limitA limitB tau : Nat) (es : List Event) :
    (scan limitA limitB tau es).cutoffA = deadlineA limitA es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases hk : e.kind <;>
        simp [scan_cons, addEvent, rowsA, deadlineA, deadlineOf, firstTime?,
          addLimit, hk, ih]

theorem scan_cutoffB_eq (limitA limitB tau : Nat) (es : List Event) :
    (scan limitA limitB tau es).cutoffB = deadlineB limitB es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases hk : e.kind <;>
        simp [scan_cons, addEvent, rowsB, deadlineB, deadlineOf, firstTime?,
          addLimit, hk, ih]

theorem scan_materials_eq_filter (limitA limitB tau : Nat) (es : List Event) :
    (scan limitA limitB tau es).materials =
      es.filter (acceptedMaterial tau) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases h : acceptedMaterial tau e <;>
        simp [scan_cons, addEvent, h, ih, List.filter]

theorem scan_versions_eq_filter (limitA limitB tau : Nat) (es : List Event) :
    (scan limitA limitB tau es).versions =
      es.filter (acceptedVersion tau) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases h : acceptedVersion tau e <;>
        simp [scan_cons, addEvent, h, ih, List.filter]

theorem filter_material_rowsC (tau : Nat) (es : List Event) :
    (rowsC es).filter (acceptedMaterial tau) =
      es.filter (acceptedMaterial tau) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases hk : e.kind <;>
        simp [rowsC, acceptedMaterial, hk, ih, List.filter]

theorem filter_version_rowsD (tau : Nat) (es : List Event) :
    (rowsD es).filter (acceptedVersion tau) =
      es.filter (acceptedVersion tau) := by
  induction es with
  | nil => rfl
  | cons e es ih =>
      cases hk : e.kind <;>
        simp [rowsD, acceptedVersion, hk, ih, List.filter]

theorem scan_materials_eq_table (limitA limitB tau : Nat) (es : List Event) :
    (scan limitA limitB tau es).materials =
      (rowsC es).filter (acceptedMaterial tau) := by
  rw [scan_materials_eq_filter limitA limitB tau es]
  exact (filter_material_rowsC tau es).symm

theorem scan_versions_eq_table (limitA limitB tau : Nat) (es : List Event) :
    (scan limitA limitB tau es).versions =
      (rowsD es).filter (acceptedVersion tau) := by
  rw [scan_versions_eq_filter limitA limitB tau es]
  exact (filter_version_rowsD tau es).symm

theorem summary_ext {a b : Summary}
    (hA : a.cutoffA = b.cutoffA)
    (hB : a.cutoffB = b.cutoffB)
    (hC : a.materials = b.materials)
    (hD : a.versions = b.versions) :
    a = b := by
  cases a with
  | mk aA aB aC aD =>
    cases b with
    | mk bA bB bC bD =>
      simp_all

theorem scan_eq_table (limitA limitB tau : Nat) (es : List Event) :
    scan limitA limitB tau es = tableSummary limitA limitB tau es := by
  apply summary_ext
  · simpa [tableSummary] using scan_cutoffA_eq limitA limitB tau es
  · simpa [tableSummary] using scan_cutoffB_eq limitA limitB tau es
  · simpa [tableSummary] using scan_materials_eq_table limitA limitB tau es
  · simpa [tableSummary] using scan_versions_eq_table limitA limitB tau es

structure SameLabelOrder (xs ys : List Event) : Prop where
  hA : rowsA xs = rowsA ys
  hB : rowsB xs = rowsB ys
  hC : rowsC xs = rowsC ys
  hD : rowsD xs = rowsD ys

theorem tableSummary_congr_of_sameLabelOrder
    (limitA limitB tau : Nat) {xs ys : List Event}
    (h : SameLabelOrder xs ys) :
    tableSummary limitA limitB tau xs =
      tableSummary limitA limitB tau ys := by
  apply summary_ext
  · simp [tableSummary, deadlineA, h.hA]
  · simp [tableSummary, deadlineB, h.hB]
  · simp [tableSummary, h.hC]
  · simp [tableSummary, h.hD]

theorem scan_interleaving_invariant
    (limitA limitB tau : Nat) {xs ys : List Event}
    (h : SameLabelOrder xs ys) :
    scan limitA limitB tau xs = scan limitA limitB tau ys := by
  rw [scan_eq_table limitA limitB tau xs]
  rw [scan_eq_table limitA limitB tau ys]
  exact tableSummary_congr_of_sameLabelOrder limitA limitB tau h

def lateOf (cutoff : Option Nat) (t : Nat) : Bool :=
  match cutoff with
  | none => false
  | some d => decide (d < t)

theorem lateOf_some_true_iff (d t : Nat) :
    lateOf (some d) t = true ↔ d < t := by
  simp [lateOf]

theorem not_late_at_cutoff (d : Nat) :
    ¬ (lateOf (some d) d = true) := by
  rw [lateOf_some_true_iff d d]
  omega

def isLateReceipt (limitA limitB : Nat) (es : List Event) (e : Event) : Bool :=
  match e.kind with
  | Kind.receiptA => lateOf (deadlineA limitA es) e.time
  | Kind.receiptB => lateOf (deadlineB limitB es) e.time
  | _ => false

def lateReceipts (limitA limitB : Nat) (es : List Event) : List Event :=
  es.filter (fun e => isLateReceipt limitA limitB es e)

theorem lateA_iff_cutoff_lt (limit : Nat) (es : List Event)
    (f : Event) (rest : List Event) (h : rowsA es = f :: rest) (t : Nat) :
    lateOf (deadlineA limit es) t = true ↔ f.time + limit < t := by
  rw [deadlineA_eq_of_rowsA_cons limit es f rest h]
  exact lateOf_some_true_iff (f.time + limit) t

theorem lateB_iff_cutoff_lt (limit : Nat) (es : List Event)
    (f : Event) (rest : List Event) (h : rowsB es = f :: rest) (t : Nat) :
    lateOf (deadlineB limit es) t = true ↔ f.time + limit < t := by
  rw [deadlineB_eq_of_rowsB_cons limit es f rest h]
  exact lateOf_some_true_iff (f.time + limit) t

theorem firstA_not_late (limit : Nat) (es : List Event)
    (f : Event) (rest : List Event) (h : rowsA es = f :: rest) :
    ¬ (lateOf (deadlineA limit es) f.time = true) := by
  rw [deadlineA_eq_of_rowsA_cons limit es f rest h]
  rw [lateOf_some_true_iff (f.time + limit) f.time]
  omega

theorem firstB_not_late (limit : Nat) (es : List Event)
    (f : Event) (rest : List Event) (h : rowsB es = f :: rest) :
    ¬ (lateOf (deadlineB limit es) f.time = true) := by
  rw [deadlineB_eq_of_rowsB_cons limit es f rest h]
  rw [lateOf_some_true_iff (f.time + limit) f.time]
  omega

structure Seen where
  seenA : Bool
  seenB : Bool

def collectDuplicates : Seen → List Event → List Event
  | _, [] => []
  | seen, e :: es =>
      match e.kind with
      | Kind.receiptA =>
          match seen.seenA with
          | false => collectDuplicates { seen with seenA := true } es
          | true => e :: collectDuplicates seen es
      | Kind.receiptB =>
          match seen.seenB with
          | false => collectDuplicates { seen with seenB := true } es
          | true => e :: collectDuplicates seen es
      | _ => collectDuplicates seen es

def duplicateReceipts (es : List Event) : List Event :=
  collectDuplicates { seenA := false, seenB := false } es

theorem duplicate_single_A (t : Nat) :
    duplicateReceipts [mkA t] = [] := rfl

theorem duplicate_pair_A (t : Nat) :
    duplicateReceipts [mkA t, mkA t] = [mkA t] := rfl

theorem duplicate_pair_B (t : Nat) :
    duplicateReceipts [mkB t, mkB t] = [mkB t] := rfl

theorem duplicate_two_lanes_first (ta tb : Nat) :
    duplicateReceipts [mkA ta, mkB tb] = [] := rfl

def sampleReceipts : List Event :=
  [mkA 10, mkA 12, mkA 16, mkB 20]

theorem sample_cutoffA :
    deadlineA 5 sampleReceipts = some 15 := by
  decide

theorem sample_cutoffB :
    deadlineB 3 sampleReceipts = some 23 := by
  decide

theorem sample_duplicate_count :
    (duplicateReceipts sampleReceipts).length = 2 := by
  decide

theorem sample_late_count :
    (lateReceipts 5 3 sampleReceipts).length = 1 := by
  decide

theorem material_check :
    acceptedMaterial 7 (mkC 7 true) = true ∧
    acceptedMaterial 7 (mkC 8 true) = false ∧
    acceptedMaterial 7 (mkC 6 false) = false := by
  decide

theorem version_half_open_check :
    acceptedVersion 7 (mkD 0 1 4 8 true) = true ∧
    acceptedVersion 7 (mkD 0 2 4 7 true) = false ∧
    acceptedVersion 7 (mkD 0 3 7 9 false) = false ∧
    acceptedVersion 7 (mkD 0 4 7 9 true) = true := by
  decide

end TwinDockets
