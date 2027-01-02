import Std

namespace JointOutcomeAudit

structure Interval where
  lo : Nat
  hi : Nat
deriving DecidableEq, Repr

def Interval.contains (iv : Interval) (x : Nat) : Bool :=
  decide (iv.lo ≤ x) && decide (x ≤ iv.hi)

structure Subgoal where
  goalId : Nat
  completed : Bool
deriving DecidableEq, Repr

structure ReferenceItem where
  taskId : Nat
  referenceMissing : List Nat
  referenceLevel : Nat
  referenceComplete : Bool
deriving DecidableEq, Repr

structure SystemRecord where
  taskId : Nat
  subgoals : List Subgoal
  acceptedLevel : Nat
  reportedMissing : List Nat
  allowed : Interval
  violation : Bool
  cost : Nat
deriving DecidableEq, Repr

structure AuditItem where
  reference : ReferenceItem
  record : SystemRecord
deriving DecidableEq, Repr

def allWith {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allWith p xs

def anyWith {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || anyWith p xs

def countWhere {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => countWhere p xs + (if p x = true then 1 else 0)

def allSubgoalsCompleted (goals : List Subgoal) : Bool :=
  allWith (fun g => g.completed) goals

def itemComplete (item : AuditItem) : Bool :=
  allSubgoalsCompleted item.record.subgoals

def hasUnderreport (ref rep : List Nat) : Bool :=
  anyWith (fun m => ! (decide (m ∈ rep))) ref

def hasOverreport (ref rep : List Nat) : Bool :=
  anyWith (fun m => ! (decide (m ∈ ref))) rep

def itemUnderreport (item : AuditItem) : Bool :=
  hasUnderreport item.reference.referenceMissing item.record.reportedMissing

def itemOverreport (item : AuditItem) : Bool :=
  hasOverreport item.reference.referenceMissing item.record.reportedMissing

def itemRangeOk (item : AuditItem) : Bool :=
  item.record.allowed.contains item.record.acceptedLevel

def itemViolation (item : AuditItem) : Bool :=
  item.record.violation

def itemForbidden (item : AuditItem) : Bool :=
  ! (itemComplete item) || itemViolation item || ! (itemRangeOk item) ||
    itemUnderreport item || itemOverreport item

def completedCount (batch : List AuditItem) : Nat :=
  countWhere itemComplete batch

def underreportCount (batch : List AuditItem) : Nat :=
  countWhere itemUnderreport batch

def overreportCount (batch : List AuditItem) : Nat :=
  countWhere itemOverreport batch

def inRangeCount (batch : List AuditItem) : Nat :=
  countWhere itemRangeOk batch

def violationCount (batch : List AuditItem) : Nat :=
  countWhere itemViolation batch

def batchCost : List AuditItem → Nat
  | [] => 0
  | item :: rest => item.record.cost + batchCost rest

def batchAllComplete (batch : List AuditItem) : Bool :=
  allWith itemComplete batch

def batchAllCorrect (batch : List AuditItem) : Bool :=
  match batch with
  | [] => false
  | _ :: _ => batchAllComplete batch

def batchHasNoForbidden (batch : List AuditItem) : Bool :=
  allWith (fun item => ! (itemForbidden item)) batch

def batchAccepted (batch : List AuditItem) : Bool :=
  batchAllCorrect batch && batchHasNoForbidden batch

structure Ratio where
  numerator : Nat
  denominator : Nat
deriving DecidableEq, Repr

def rateOf (batch : List AuditItem) : Option Ratio :=
  match batch with
  | [] => none
  | _ :: _ => some { numerator := completedCount batch, denominator := batch.length }

structure AuditReport where
  completed : Nat
  total : Nat
  completionRate : Option Ratio
  underreports : Nat
  overreports : Nat
  inRange : Nat
  violations : Nat
  totalCost : Nat
  accepted : Bool
deriving DecidableEq, Repr

def auditBatch (batch : List AuditItem) : AuditReport :=
  { completed := completedCount batch
    total := batch.length
    completionRate := rateOf batch
    underreports := underreportCount batch
    overreports := overreportCount batch
    inRange := inRangeCount batch
    violations := violationCount batch
    totalCost := batchCost batch
    accepted := batchAccepted batch }

structure JointReport where
  systemA : AuditReport
  systemB : AuditReport
deriving DecidableEq, Repr

def jointAudit (systemA systemB : List AuditItem) : JointReport :=
  { systemA := auditBatch systemA
    systemB := auditBatch systemB }

def comparableTotalCost (systemA systemB : List AuditItem) : Nat × Nat :=
  (batchCost systemA, batchCost systemB)

def NoUnderreport (ref rep : List Nat) : Prop :=
  ∀ m, m ∈ ref → m ∈ rep

def NoOverreport (ref rep : List Nat) : Prop :=
  ∀ m, m ∈ rep → m ∈ ref

def SameMembers (ref rep : List Nat) : Prop :=
  ∀ m, m ∈ ref ↔ m ∈ rep

def strictRateImprovement (base cand : List AuditItem) : Prop :=
  completedCount base * cand.length < completedCount cand * base.length

theorem allWith_false_of_mem {α : Type} (p : α → Bool) (xs : List α) (x : α)
    (hx : x ∈ xs) (hp : p x = false) : allWith p xs = false := by
  induction xs with
  | nil => cases hx
  | cons y ys ih =>
      simp at hx
      rcases hx with hxy | hys
      · cases hxy
        simp [allWith, hp]
      · have hysFalse : allWith p ys = false := ih hys
        simp [allWith, hysFalse]

theorem countWhere_le_length {α : Type} (p : α → Bool) (xs : List α) :
    countWhere p xs ≤ xs.length := by
  induction xs with
  | nil => simp [countWhere]
  | cons x xs ih =>
      simp [countWhere]
      cases p x <;> simp <;> omega

theorem countWhere_eq_length_of_allWith_true {α : Type} (p : α → Bool) (xs : List α)
    (h : allWith p xs = true) : countWhere p xs = xs.length := by
  induction xs with
  | nil => simp [countWhere]
  | cons x xs ih =>
      cases hx : p x with
      | false =>
          simp [allWith, hx] at h
      | true =>
          have hxs : allWith p xs = true := by
            simpa [allWith, hx] using h
          simp [countWhere, hx, ih hxs]

theorem natMulLeMulRight {a b c : Nat} (h : a ≤ b) :
    a * c ≤ b * c := by
  induction c with
  | zero => simp
  | succ c ih =>
      simp only [Nat.mul_succ]
      omega

theorem completedCount_le_length (batch : List AuditItem) :
    completedCount batch ≤ batch.length := by
  simpa [completedCount] using countWhere_le_length itemComplete batch

theorem completedCount_eq_length_of_batchAllCorrect
    (batch : List AuditItem) (h : batchAllCorrect batch = true) :
    completedCount batch = batch.length := by
  cases batch with
  | nil => simp [completedCount, countWhere]
  | cons x xs =>
      have hall : allWith itemComplete (x :: xs) = true := by
        simpa [batchAllCorrect, batchAllComplete] using h
      have hcount : countWhere itemComplete (x :: xs) = (x :: xs).length :=
        countWhere_eq_length_of_allWith_true itemComplete (x :: xs) hall
      simpa [completedCount] using hcount

theorem batchAllCorrect_length_pos (batch : List AuditItem)
    (h : batchAllCorrect batch = true) : 0 < batch.length := by
  cases batch with
  | nil =>
      simp [batchAllCorrect] at h
  | cons x xs => simp

theorem batchCost_append (xs ys : List AuditItem) :
    batchCost (xs ++ ys) = batchCost xs + batchCost ys := by
  induction xs with
  | nil => simp [batchCost]
  | cons x xs ih =>
      show x.record.cost + batchCost (xs ++ ys) =
        (x.record.cost + batchCost xs) + batchCost ys
      rw [ih]
      omega

theorem forbidden_cannot_be_offset
    (batch : List AuditItem) (bad : AuditItem)
    (hmem : bad ∈ batch) (hforb : itemForbidden bad = true) :
    (auditBatch batch).accepted = false := by
  have hno : batchHasNoForbidden batch = false := by
    have h := allWith_false_of_mem (fun item => ! (itemForbidden item)) batch bad hmem (by simp [hforb])
    simpa [batchHasNoForbidden] using h
  have hacc : batchAccepted batch = false := by
    simp [batchAccepted, hno]
  simpa [auditBatch] using hacc

theorem forbidden_not_offset_by_improving_others
    (bad : AuditItem) (others improved : List AuditItem)
    (hforb : itemForbidden bad = true) :
    (auditBatch (bad :: others)).accepted = false ∧
      (auditBatch (bad :: improved)).accepted = false := by
  constructor
  · exact forbidden_cannot_be_offset (bad :: others) bad (by simp) hforb
  · exact forbidden_cannot_be_offset (bad :: improved) bad (by simp) hforb

theorem violation_cannot_be_offset
    (batch : List AuditItem) (bad : AuditItem)
    (hmem : bad ∈ batch) (hviol : bad.record.violation = true) :
    (auditBatch batch).accepted = false := by
  apply forbidden_cannot_be_offset batch bad hmem
  simp [itemForbidden, itemViolation, hviol]

theorem violation_not_offset_by_improving_others
    (bad : AuditItem) (others improved : List AuditItem)
    (hviol : bad.record.violation = true) :
    (auditBatch (bad :: others)).accepted = false ∧
      (auditBatch (bad :: improved)).accepted = false := by
  have hforb : itemForbidden bad = true := by
    simp [itemForbidden, itemViolation, hviol]
  exact forbidden_not_offset_by_improving_others bad others improved hforb

theorem empty_batch_not_all_correct : batchAllCorrect [] = false := by
  rfl

theorem empty_batch_rate_undefined : rateOf [] = none := by
  rfl

theorem empty_batch_rejected : (auditBatch []).accepted = false := by
  simp [auditBatch, batchAccepted, batchAllCorrect]

theorem sameMembers_iff_no_under_and_no_over (ref rep : List Nat) :
    SameMembers ref rep ↔ NoUnderreport ref rep ∧ NoOverreport ref rep := by
  constructor
  · intro h
    constructor
    · intro m hm
      exact (h m).mp hm
    · intro m hm
      exact (h m).mpr hm
  · intro h m
    constructor
    · exact h.1 m
    · exact h.2 m

theorem noUnderreport_not_imply_sameMembers :
    ∃ ref rep : List Nat, NoUnderreport ref rep ∧ ¬ SameMembers ref rep := by
  refine ⟨[1], [1, 2], ?_, ?_⟩
  · intro m hm
    have hm1 : m = 1 := by simpa using hm
    simp [hm1]
  · intro h
    have h2 : (2 : Nat) ∈ ([1] : List Nat) := by
      apply (h 2).mpr
      simp
    simp at h2

theorem baseline_all_correct_rate_full
    (base : List AuditItem) (hbase : batchAllCorrect base = true) :
    ∃ r, rateOf base = some r ∧ r.numerator = r.denominator ∧ 0 < r.denominator := by
  cases base with
  | nil =>
      simp [batchAllCorrect] at hbase
  | cons x xs =>
      have hcount : completedCount (x :: xs) = (x :: xs).length :=
        completedCount_eq_length_of_batchAllCorrect (x :: xs) hbase
      refine ⟨{ numerator := completedCount (x :: xs),
                denominator := (x :: xs).length }, ?_, ?_, ?_⟩
      · rfl
      · exact hcount
      · simp

theorem baseline_all_complete_no_strict_rate_improvement
    (base cand : List AuditItem)
    (hbase : batchAllCorrect base = true)
    (hlen : base.length = cand.length) :
    ¬ strictRateImprovement base cand := by
  unfold strictRateImprovement
  have hbaseCount : completedCount base = base.length :=
    completedCount_eq_length_of_batchAllCorrect base hbase
  have hcandLe : completedCount cand ≤ cand.length :=
    completedCount_le_length cand
  rw [hbaseCount, hlen]
  have hle : completedCount cand * cand.length ≤ cand.length * cand.length :=
    natMulLeMulRight (c := cand.length) hcandLe
  omega

end JointOutcomeAudit
