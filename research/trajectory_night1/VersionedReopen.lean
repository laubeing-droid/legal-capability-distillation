import ReopenedBudget

namespace VersionedReopen
open ReopenedBudget

structure Scope where
  matter : Nat
  procedure : Nat
  remedy : Nat
  deriving DecidableEq, Repr

structure Occurrence where
  nodes : List Nat
  precedences : List (Nat × Nat)
  deriving DecidableEq, Repr

inductive Finality where
  | openPath | closedPath
  deriving DecidableEq, Repr

inductive UpdateKind where
  | lateEvidence | authorizedRemedy
  deriving DecidableEq, Repr

structure Query where
  scope : Scope
  occurs : Occurrence
  acquired : Nat
  asOf : Nat
  version : Nat
  finality : Finality
  deriving DecidableEq, Repr

structure Snap where
  query : Query
  pending : List Nat
  outputBytes : List UInt8
  deriving DecidableEq, Repr

-- Source registry is supplied by independently validated update authorities.
-- One immutable source receipt can add obligations at most once.
structure Voucher where
  id : Nat
  scope : Scope
  oldVersion : Nat
  newVersion : Nat
  acquired : Nat
  asOf : Nat
  added : List Nat
  kind : UpdateKind
  deriving DecidableEq, Repr

structure State where
  q : Query
  pending : List Nat
  examined : List Nat
  archive : List Snap
  reopenCredit : Nat
  ticks : Nat
  deriving DecidableEq, Repr

def read (q : Query) : List Snap → Option (List Nat × List UInt8)
  | [] => none
  | x :: xs => if x.query = q then some (x.pending,x.outputBytes) else read q xs

inductive Input where
  | reopen (v : Voucher)
  | perform (item : Nat)
  | freeze (outputBytes : List UInt8)
  | wait
  | rejected
  deriving DecidableEq, Repr

structure Transition where
  st : State
  projected : List ReopenedBudget.Event

def allowed (registry : List Voucher) (s : State) (v : Voucher) : Prop :=
  v ∈ registry ∧ v.scope = s.q.scope ∧ v.id ∉ s.examined ∧
  v.oldVersion = s.q.version ∧ s.q.version < v.newVersion ∧
  s.q.acquired ≤ v.acquired ∧ s.q.asOf ≤ v.asOf ∧
  (s.q.finality = .openPath ∨ v.kind = .authorizedRemedy) ∧
  v.added.length ≤ s.reopenCredit

instance (registry : List Voucher) (s : State) (v : Voucher) :
    Decidable (allowed registry s v) := inferInstanceAs (Decidable (_ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _ ∧ _))

def core (registry : List Voucher) (s : State) : Input → Transition
  | .reopen v =>
      if allowed registry s v then
        let q' := {s.q with acquired := v.acquired, asOf := v.asOf, version := v.newVersion, finality := .openPath}
        ⟨⟨q', s.pending ++ v.added, v.id :: s.examined, s.archive,
          s.reopenCredit - v.added.length, s.ticks⟩, [.add v.added]⟩
      else ⟨s,[]⟩
  | .perform x =>
      match ReopenedBudget.step s.pending (.use x) with
      | some p => ⟨{s with pending := p}, [.use x]⟩
      | none => ⟨s,[]⟩
  | .freeze bytes =>
      if (read s.q s.archive).isNone then
        ⟨{s with archive := ⟨s.q,s.pending,bytes⟩ :: s.archive},[]⟩
      else ⟨s,[]⟩
  | .wait | .rejected => ⟨s,[]⟩

def transition (registry : List Voucher) (s : State) (a : Input) : Transition :=
  let t := core registry s a
  { t with st := {t.st with ticks := s.ticks - 1} }

theorem already_examined_blocks_reopen (registry : List Voucher) (s : State) (v : Voucher)
    (h : v.id ∈ s.examined) : (core registry s (.reopen v)).projected = [] := by
  simp [core,allowed,h]

theorem reopen_accepted_records_exact_source (registry : List Voucher) (s : State) (v : Voucher)
    (h : (core registry s (.reopen v)).projected ≠ []) :
    allowed registry s v ∧
    v.id ∈ (core registry s (.reopen v)).st.examined ∧
    (core registry s (.reopen v)).st.q.scope = s.q.scope ∧
    (core registry s (.reopen v)).st.q.occurs = s.q.occurs ∧
    (core registry s (.reopen v)).st.q.version = v.newVersion ∧
    (core registry s (.reopen v)).st.q.acquired = v.acquired ∧
    (core registry s (.reopen v)).st.q.asOf = v.asOf ∧
    (core registry s (.reopen v)).st.archive = s.archive := by
  by_cases ha : allowed registry s v
  · simp [core,ha]
  · simp [core,ha] at h

theorem cross_scope_reopen_blocked (registry : List Voucher) (s : State) (v : Voucher)
    (h : v.scope ≠ s.q.scope) : (core registry s (.reopen v)).st = s := by
  simp [core,allowed,h]

theorem late_evidence_cannot_reopen_finality (registry : List Voucher) (s : State) (v : Voucher)
    (h : s.q.finality = .closedPath) (hv : v.kind = .lateEvidence) :
    (core registry s (.reopen v)).st = s := by
  simp [core,allowed,h,hv]

theorem versioned_relief_reopens_only_the_bound_path (registry : List Voucher) (s : State)
    (v : Voucher) (h : allowed registry s v) :
    (core registry s (.reopen v)).st.q.scope = v.scope ∧
    (core registry s (.reopen v)).st.q.finality = .openPath := by
  simp [core,h,h.2.1]

theorem first_freeze_returns_original (registry : List Voucher) (s : State) (bytes : List UInt8) :
    read s.q ((core registry s (.freeze bytes)).st.archive) =
      (read s.q s.archive).or (some (s.pending,bytes)) := by
  cases hr : read s.q s.archive <;> simp [core,hr,read]

theorem old_snapshot_core (registry : List Voucher) (s : State) (a : Input) (q : Query)
    (v : List Nat × List UInt8) (h : read q s.archive = some v) :
    read q (core registry s a).st.archive = some v := by
  cases a with
  | reopen w => by_cases hw : allowed registry s w <;> simp [core,hw,h]
  | perform x =>
      simp only [core]
      cases ReopenedBudget.step s.pending (.use x) <;> exact h
  | freeze bytes =>
      simp only [core]
      by_cases hs : (read s.q s.archive).isNone = true
      · have hn : s.q ≠ q := by
          intro he
          simp [he,h] at hs
        simp [hs,read,hn,h]
      · simp [hs,h]
  | wait => exact h
  | rejected => exact h

theorem old_snapshot_transition (registry : List Voucher) (s : State) (a : Input)
    (q : Query) (v : List Nat × List UInt8) (h : read q s.archive = some v) :
    read q (transition registry s a).st.archive = some v :=
  old_snapshot_core registry s a q v h

theorem examined_retained (registry : List Voucher) (s : State) (a : Input)
    (id : Nat) (h : id ∈ s.examined) : id ∈ (transition registry s a).st.examined := by
  cases a with
  | reopen w =>
      by_cases hw : allowed registry s w <;> simp [transition,core,hw,h]
  | perform x =>
      simp only [transition,core]
      cases ReopenedBudget.step s.pending (.use x) <;> exact h
  | freeze bytes =>
      by_cases hf : (read s.q s.archive).isNone = true <;> simp [transition,core,hf,h]
  | wait => exact h
  | rejected => exact h

theorem transition_refines (registry : List Voucher) (s : State) (a : Input) :
    ReopenedBudget.run s.pending (transition registry s a).projected =
      some (transition registry s a).st.pending := by
  cases a with
  | reopen w =>
      by_cases hw : allowed registry s w <;> simp [transition,core,hw,ReopenedBudget.run,ReopenedBudget.step]
  | perform x =>
      cases hx : ReopenedBudget.step s.pending (.use x) <;>
        simp [transition,core,hx,ReopenedBudget.run]
  | freeze bytes =>
      by_cases hf : (read s.q s.archive).isNone = true <;>
        simp [transition,core,hf,ReopenedBudget.run]
  | wait => rfl
  | rejected => rfl

theorem transition_reopen_credit (registry : List Voucher) (s : State) (a : Input) :
    (transition registry s a).st.reopenCredit +
      totalAdded (transition registry s a).projected = s.reopenCredit := by
  cases a with
  | reopen w =>
      by_cases hw : allowed registry s w
      · have hb := hw.2.2.2.2.2.2.2.2
        simp [transition,core,hw,totalAdded,addedAmountInEvent]
        omega
      · simp [transition,core,hw,totalAdded]
  | perform x =>
      cases hx : ReopenedBudget.step s.pending (.use x) <;>
        simp [transition,core,hx,totalAdded,addedAmountInEvent]
  | freeze bytes =>
      by_cases hf : (read s.q s.archive).isNone = true <;>
        simp [transition,core,hf,totalAdded]
  | wait => rfl
  | rejected => rfl

structure Report where
  final : State
  projected : List ReopenedBudget.Event
  consumed : Nat
  remaining : List Input

def execute (registry : List Voucher) (s : State) : List Input → Report
  | [] => ⟨s,[],0,[]⟩
  | a::as =>
      if s.ticks = 0 then ⟨s,[],0,a::as⟩ else
        let t := transition registry s a
        let f := execute registry t.st as
        ⟨f.final,t.projected ++ f.projected,f.consumed+1,f.remaining⟩

private theorem oldRunAppend (pending : List Nat) (p q : List ReopenedBudget.Event) (next : List Nat)
    (h : ReopenedBudget.run pending p = some next) :
    ReopenedBudget.run pending (p ++ q) = ReopenedBudget.run next q := by
  induction p generalizing pending with
  | nil =>
      simp [ReopenedBudget.run] at h
      subst next
      rfl
  | cons a p ih =>
      cases hs : ReopenedBudget.step pending a with
      | none => simp [ReopenedBudget.run,hs] at h
      | some mid =>
          simp [ReopenedBudget.run,hs] at h ⊢
          exact ih mid h

theorem projected_execution_exact (registry : List Voucher) (s : State) (as : List Input) :
    ReopenedBudget.run s.pending (execute registry s as).projected =
      some (execute registry s as).final.pending := by
  induction as generalizing s with
  | nil => rfl
  | cons a as ih =>
      by_cases h : s.ticks = 0
      · simp [execute,h,ReopenedBudget.run]
      · simp only [execute,if_neg h]
        rw [oldRunAppend _ _ _ _ (transition_refines registry s a)]
        exact ih _

theorem actual_added_credit_exact (registry : List Voucher) (s : State) (as : List Input) :
    (execute registry s as).final.reopenCredit +
        totalAdded (execute registry s as).projected = s.reopenCredit := by
  induction as generalizing s with
  | nil => simp [execute,totalAdded]
  | cons a as ih =>
      by_cases h : s.ticks = 0
      · simp [execute,h,totalAdded]
      · simp only [execute,if_neg h,totalAdded_append]
        have ht := transition_reopen_credit registry s a
        have hf := ih (transition registry s a).st
        omega

theorem successful_processing_bound (registry : List Voucher) (s : State) (as : List Input) :
    totalProcessed (execute registry s as).projected ≤ s.pending.length + s.reopenCredit := by
  have h := run_total _ _ _ (projected_execution_exact registry s as)
  have hc := actual_added_credit_exact registry s as
  omega

theorem old_snapshot_execute (registry : List Voucher) (s : State) (as : List Input)
    (q : Query) (v : List Nat × List UInt8) (h : read q s.archive = some v) :
    read q (execute registry s as).final.archive = some v := by
  induction as generalizing s with
  | nil => exact h
  | cons a as ih =>
      by_cases hz : s.ticks = 0
      · simpa [execute,hz] using h
      · simpa only [execute,if_neg hz] using ih _ (old_snapshot_transition registry s a q v h)

theorem examined_execute (registry : List Voucher) (s : State) (as : List Input)
    (id : Nat) (h : id ∈ s.examined) : id ∈ (execute registry s as).final.examined := by
  induction as generalizing s with
  | nil => exact h
  | cons a as ih =>
      by_cases hz : s.ticks = 0
      · simpa [execute,hz] using h
      · simpa only [execute,if_neg hz] using ih _ (examined_retained registry s a id h)

theorem no_duplicate_after_arbitrary_rounds (registry : List Voucher) (s : State) (as : List Input)
    (v : Voucher) (h : v.id ∈ s.examined) :
    (core registry (execute registry s as).final (.reopen v)).projected = [] :=
  already_examined_blocks_reopen _ _ _ (examined_execute _ _ _ _ h)

theorem exact_progress_credit (registry : List Voucher) (s : State) (as : List Input) :
    (execute registry s as).consumed + (execute registry s as).final.ticks = s.ticks ∧
    (execute registry s as).consumed + (execute registry s as).remaining.length = as.length ∧
    ((execute registry s as).remaining ≠ [] → (execute registry s as).final.ticks = 0) := by
  induction as generalizing s with
  | nil => simp [execute]
  | cons a as ih =>
      by_cases hz : s.ticks = 0
      · simp [execute,hz]
      · simp only [execute,if_neg hz]
        obtain ⟨h₁,h₂,h₃⟩ := ih (transition registry s a).st
        have ht : (transition registry s a).st.ticks = s.ticks-1 := rfl
        refine ⟨by omega,by simp only [List.length_cons]; omega,h₃⟩

theorem every_attempt_is_charged (registry : List Voucher) (s : State) (as : List Input) :
    (execute registry s as).consumed ≤ s.ticks :=
  Nat.le_of_add_right_le (Nat.le_of_eq (exact_progress_credit _ _ _).1)

-- Old ledger counts no newly added obligations for an empty add, but admits
-- every such waiting event; only explicit work fuel gives an event bound.
theorem arbitrary_empty_reopens (pending : List Nat) (n : Nat) :
    ReopenedBudget.run pending (List.replicate n (.add [])) = some pending ∧
    totalAdded (List.replicate n (.add [])) = 0 ∧
    totalProcessed (List.replicate n (.add [])) = 0 := by
  induction n with
  | zero => simp [ReopenedBudget.run,totalAdded,totalProcessed]
  | succ n ih =>
      simp [List.replicate_succ,ReopenedBudget.run,ReopenedBudget.step,
        totalAdded,totalProcessed,addedAmountInEvent,processedAmountInEvent,ih]

def sampleScope : Scope := ⟨1,2,3⟩
def sampleQuery : Query := ⟨sampleScope, ⟨[1,2],[(1,2)]⟩, 2, 2, 1,.openPath⟩
def sampleInitial : State := ⟨sampleQuery,[3],[],[],4,5⟩
def sampleVoucher : Voucher := ⟨99,sampleScope,1,2,4,4,[7,8],.lateEvidence⟩

theorem late_evidence_preserves_old_query_and_rejects_repeat :
    let f := execute [sampleVoucher] sampleInitial [.freeze [7,11],.reopen sampleVoucher,.reopen sampleVoucher,.wait,.rejected,.perform 7]
    read sampleQuery f.final.archive = some ([3],[7,11]) ∧
    f.final.q.version = 2 ∧ f.final.q.acquired = 4 ∧
    f.final.pending = [3,7,8] ∧ f.consumed = 5 ∧
    f.remaining.length = 1 ∧ f.final.reopenCredit = 2 := by decide

end VersionedReopen
