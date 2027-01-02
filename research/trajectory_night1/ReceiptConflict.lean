import RetiredAttemptFence

namespace ReceiptConflict
open RetiredAttemptFence

inductive Result where
  | effect | noEffect
  deriving DecidableEq, Repr
structure Receipt where
  round : Nat
  reportRound : Nat
  outcome : Result
  deriving DecidableEq, Repr

-- Input to this layer is a verified receipt bearing the exact command key and
-- generation. A negative query snapshot is not such a receipt.
inductive Observation where
  | unknown | absentSnapshot | committed | terminalNoEffect
  deriving DecidableEq, Repr

def terminal : Observation → Option Result
  | .unknown | .absentSnapshot => none
  | .committed => some .effect
  | .terminalNoEffect => some .noEffect

def resultBit : Result → Bool
  | .effect => true
  | .noEffect => false

structure Journal where
  core : State
  issued : List Nat
  receipts : List Receipt
  deriving Repr

def conflicting (rs : List Receipt) : Bool :=
  rs.any (fun x => rs.any (fun y => x.round == y.round &&
    x.outcome == .effect && y.outcome == .noEffect))

inductive Event where
  | issue (k : CommandKey) (r : Nat)
  | timeout (k : CommandKey) (r : Nat)
  | revoke (k : CommandKey)
  | grant (k : CommandKey)
  | observe (k : CommandKey) (r : Nat) (reportRound : Nat) (o : Observation)

def addReceipt (s : Journal) (k : CommandKey) (r reportRound : Nat) (o : Result) : Journal :=
  if k = s.core.key ∧ r ∈ s.issued then
    { s with core := (RetiredAttemptFence.step s.core (.confirm k r (resultBit o))).getD s.core,
             receipts := ⟨r,reportRound,o⟩ :: s.receipts }
  else s

def step (s : Journal) : Event → Journal
  | .issue k r =>
      if conflicting s.receipts then s else
      match RetiredAttemptFence.step s.core (.issue k r) with
      | none => s
      | some core => { s with core := core, issued := r :: s.issued }
  | .timeout k r => { s with core := (RetiredAttemptFence.step s.core (.timeout k r)).getD s.core }
  | .revoke k => { s with core := (RetiredAttemptFence.step s.core (.revoke k)).getD s.core }
  | .grant k => { s with core := (RetiredAttemptFence.step s.core (.grant k)).getD s.core }
  | .observe k r reportRound o =>
      match terminal o with
      | none => s
      | some b => addReceipt s k r reportRound b

def run (s : Journal) : List Event → Journal
  | [] => s
  | e :: es => run (step s e) es

theorem conflict_iff (rs : List Receipt) :
    conflicting rs = true ↔
      ∃ x ∈ rs, ∃ y ∈ rs, x.round = y.round ∧
        x.outcome = Result.effect ∧ y.outcome = Result.noEffect := by
  simp [conflicting, List.any_eq_true, and_assoc]

theorem matching_receipt_recorded (s : Journal) (k : CommandKey) (r reportRound : Nat) (b : Result)
    (hk : k = s.core.key) (hr : r ∈ s.issued) :
    (addReceipt s k r reportRound b).receipts = ⟨r,reportRound,b⟩ :: s.receipts := by
  simp [addReceipt, hk, hr]

theorem unrelated_receipt_ignored (s : Journal) (k : CommandKey) (r reportRound : Nat) (b : Result)
    (h : k ≠ s.core.key ∨ r ∉ s.issued) :
    addReceipt s k r reportRound b = s := by
  rcases h with h|h <;> simp [addReceipt,h]

theorem receipt_retained_step (s : Journal) (e : Event) (x : Receipt)
    (h : x ∈ s.receipts) : x ∈ (step s e).receipts := by
  cases e with
  | issue k r =>
      simp only [step]
      by_cases hc : conflicting s.receipts = true
      · simp [hc,h]
      · simp [hc]
        cases RetiredAttemptFence.step s.core (.issue k r) <;> exact h
  | timeout k r => exact h
  | revoke k => exact h
  | grant k => exact h
  | observe k r reportRound o =>
      cases o <;> simp only [step, terminal]
      · exact h
      · exact h
      · by_cases hk : k = s.core.key ∧ r ∈ s.issued
        · simp [addReceipt,hk,h]
        · simpa [addReceipt,hk] using h
      · by_cases hk : k = s.core.key ∧ r ∈ s.issued
        · simp [addReceipt,hk,h]
        · simpa [addReceipt,hk] using h

theorem receipt_retained_run (s : Journal) (es : List Event) (x : Receipt)
    (h : x ∈ s.receipts) : x ∈ (run s es).receipts := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (receipt_retained_step s e x h)

theorem persistent_conflict (s : Journal) (es : List Event)
    (h : conflicting s.receipts = true) : conflicting (run s es).receipts = true := by
  rcases (conflict_iff _).mp h with ⟨x,hx,y,hy,he,hxe,hye⟩
  exact (conflict_iff _).mpr ⟨x,receipt_retained_run s es x hx,
    y,receipt_retained_run s es y hy,he,hxe,hye⟩

theorem conflicting_journal_blocks_issue (s : Journal) (k : CommandKey) (r : Nat)
    (h : conflicting s.receipts = true) : step s (.issue k r) = s := by
  simp [step,h]

theorem conflict_blocks_future_issues (s : Journal) (es : List Event) (k : CommandKey) (r : Nat)
    (h : conflicting s.receipts = true) :
    step (run s es) (.issue k r) = run s es :=
  conflicting_journal_blocks_issue _ _ _ (persistent_conflict _ _ h)

theorem observed_terminal_conflict (s : Journal) (r reportRound : Nat) (b : Result)
    (hr : r ∈ s.issued)
    (h : ∃ x ∈ s.receipts, x.round = r ∧ x.outcome ≠ b) :
    conflicting (addReceipt s s.core.key r reportRound b).receipts = true := by
  rcases h with ⟨x,hx,hrx,hne⟩
  rw [matching_receipt_recorded s s.core.key r reportRound b rfl hr]
  cases b with
  | effect =>
      have hx' : x.outcome = .noEffect := by cases he : x.outcome <;> simp_all
      apply (conflict_iff _).mpr
      exact ⟨⟨r,reportRound,.effect⟩, by simp, x, by simp [hx], hrx.symm, rfl, hx'⟩
  | noEffect =>
      have hx' : x.outcome = .effect := by cases he : x.outcome <;> simp_all
      apply (conflict_iff _).mpr
      exact ⟨x, by simp [hx], ⟨r,reportRound,.noEffect⟩, by simp, hrx, hx', rfl⟩

theorem issue_matches_old_gate (s : Journal) (k : CommandKey) (r : Nat) (core : State)
    (hc : conflicting s.receipts = false)
    (hs : RetiredAttemptFence.step s.core (.issue k r) = some core) :
    step s (.issue k r) = { s with core := core, issued := r :: s.issued } := by
  simp [step,hc,hs]

theorem negative_snapshot_never_confirms (s : Journal) (k : CommandKey) (r reportRound : Nat) :
    step s (.observe k r reportRound .absentSnapshot) = s := rfl

theorem unknown_never_confirms (s : Journal) (k : CommandKey) (r reportRound : Nat) :
    step s (.observe k r reportRound .unknown) = s := rfl

theorem revoke_or_grant_does_not_reset_conflict (s : Journal) (k : CommandKey) :
    (step s (.revoke k)).receipts = s.receipts ∧
    (step s (.grant k)).receipts = s.receipts := by
  exact ⟨rfl,rfl⟩

theorem stale_terminal_logged_without_old_confirmation (s : Journal) (r reportRound : Nat) (o : Result)
    (hr : r ∈ s.issued) (hd : r ≠ s.core.round) :
    (addReceipt s s.core.key r reportRound o).core = s.core ∧
    (addReceipt s s.core.key r reportRound o).receipts = ⟨r,reportRound,o⟩ :: s.receipts := by
  have hc := confirm_rejected_unless_matching s.core s.core.key r (resultBit o)
    (fun h => hd h.1.2)
  simp [addReceipt,hr,hc]

def init : Journal := ⟨RetiredAttemptFence.demoInitial, [], []⟩
def key := RetiredAttemptFence.demoKey
def afterFirst := run init [.issue key 1, .observe key 1 1 .terminalNoEffect]
def afterSecond := step afterFirst (.issue key 2)
def later := step afterSecond (.observe key 1 2 .committed)

theorem no_conflict_retry_allowed :
    afterSecond.core.round = 2 ∧ afterSecond.core.phase = .waiting ∧
      conflicting afterSecond.receipts = false := by decide

theorem late_conflict_retained :
    (⟨1,2,.effect⟩ : Receipt) ∈ later.receipts ∧
    (⟨1,1,.noEffect⟩ : Receipt) ∈ later.receipts ∧
    conflicting later.receipts = true ∧ later.core.round = 2 ∧
    later.core.phase = .waiting := by decide

-- Legitimate final no-effect for round 1 and success of round 2 are not a contradiction.
theorem distinct_target_rounds_compatible :
    let s := step afterSecond (.observe key 2 2 .committed)
    (⟨1,1,.noEffect⟩ : Receipt) ∈ s.receipts ∧ (⟨2,2,.effect⟩ : Receipt) ∈ s.receipts ∧
      conflicting s.receipts = false := by decide

end ReceiptConflict
