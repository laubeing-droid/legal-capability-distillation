import Std

namespace RetiredAttemptFence

structure CommandKey where
  number : Nat
  params : Nat
  authVersion : Nat
  deriving DecidableEq, Repr

inductive Phase where
  | idle
  | waiting
  | timedOut
  | confirmedOk
  | confirmedNoEffect
  deriving DecidableEq, Repr

structure State where
  key : CommandKey
  round : Nat
  authorized : Bool
  phase : Phase
  deriving DecidableEq, Repr

inductive Event where
  | issue (k : CommandKey) (r : Nat)
  | confirm (k : CommandKey) (r : Nat) (ok : Bool)
  | timeout (k : CommandKey) (r : Nat)
  | revoke (k : CommandKey)
  | grant (k : CommandKey)
  deriving DecidableEq, Repr

abbrev inFlight (s : State) : Prop :=
  s.phase = Phase.waiting ∨ s.phase = Phase.timedOut

abbrev canIssue (s : State) : Prop :=
  s.authorized = true ∧
    (s.phase = Phase.idle ∨ s.phase = Phase.confirmedNoEffect)

def step (s : State) : Event → Option State
  | Event.issue k r =>
      if ((canIssue s ∧ k = s.key) ∧ s.round < r) then
        some { s with round := r, phase := Phase.waiting }
      else
        none
  | Event.confirm k r ok =>
      if ((k = s.key ∧ r = s.round) ∧ inFlight s) then
        some { s with phase := (if ok then Phase.confirmedOk else Phase.confirmedNoEffect) }
      else
        none
  | Event.timeout k r =>
      if ((k = s.key ∧ r = s.round) ∧ inFlight s) then
        some { s with phase := Phase.timedOut }
      else
        none
  | Event.revoke k =>
      if k = s.key then
        some { s with authorized := false }
      else
        none
  | Event.grant k =>
      if k = s.key then
        some { s with authorized := true }
      else
        none

theorem issue_requires_authorized_fresh_gate
    (s : State) (k : CommandKey) (r : Nat) (s' : State)
    (h : step s (Event.issue k r) = some s') :
    s.authorized = true ∧
      (s.phase = Phase.idle ∨ s.phase = Phase.confirmedNoEffect) ∧
      k = s.key ∧ s.round < r ∧
      s'.key = s.key ∧ s'.round = r ∧ s'.authorized = s.authorized ∧
      s'.phase = Phase.waiting := by
  change (if ((canIssue s ∧ k = s.key) ∧ s.round < r) then
      some { s with round := r, phase := Phase.waiting }
    else none) = some s' at h
  split at h
  · rename_i hc
    injection h with hEq
    cases hEq
    have hCan : s.authorized = true ∧
        (s.phase = Phase.idle ∨ s.phase = Phase.confirmedNoEffect) := hc.1.1
    have hk : k = s.key := hc.1.2
    have hLt : s.round < r := hc.2
    exact ⟨hCan.1, hCan.2, hk, hLt, rfl, rfl, rfl, rfl⟩
  · contradiction

theorem confirm_requires_matching_inflight
    (s : State) (k : CommandKey) (r : Nat) (ok : Bool) (s' : State)
    (h : step s (Event.confirm k r ok) = some s') :
    k = s.key ∧ r = s.round ∧ inFlight s ∧
      s'.key = s.key ∧ s'.round = s.round ∧ s'.authorized = s.authorized ∧
      s'.phase = (if ok then Phase.confirmedOk else Phase.confirmedNoEffect) := by
  change (if ((k = s.key ∧ r = s.round) ∧ inFlight s) then
      some { s with phase := (if ok then Phase.confirmedOk else Phase.confirmedNoEffect) }
    else none) = some s' at h
  split at h
  · rename_i hc
    injection h with hEq
    cases hEq
    have hk : k = s.key := hc.1.1
    have hr : r = s.round := hc.1.2
    have hinf : inFlight s := hc.2
    exact ⟨hk, hr, hinf, rfl, rfl, rfl, rfl⟩
  · contradiction

theorem confirm_rejected_unless_matching
    (s : State) (k : CommandKey) (r : Nat) (ok : Bool)
    (hbad : ¬ ((k = s.key ∧ r = s.round) ∧ inFlight s)) :
    step s (Event.confirm k r ok) = none := by
  change (if ((k = s.key ∧ r = s.round) ∧ inFlight s) then
      some { s with phase := (if ok then Phase.confirmedOk else Phase.confirmedNoEffect) }
    else none) = none
  exact if_neg hbad

theorem timeout_is_pending_and_blocks_issue
    (s : State) (k : CommandKey) (r : Nat) (s' : State)
    (h : step s (Event.timeout k r) = some s') :
    s'.phase = Phase.timedOut ∧
      s'.key = s.key ∧ s'.round = s.round ∧
      s'.authorized = s.authorized ∧
      ∀ (k2 : CommandKey) (r2 : Nat),
        step s' (Event.issue k2 r2) = none := by
  change (if ((k = s.key ∧ r = s.round) ∧ inFlight s) then
      some { s with phase := Phase.timedOut }
    else none) = some s' at h
  split at h
  · rename_i hc
    injection h with hEq
    cases hEq
    refine ⟨rfl, rfl, rfl, rfl, ?_⟩
    intro k2 r2
    cases hstep : step { s with phase := Phase.timedOut } (Event.issue k2 r2) with
    | none => first | rfl | exact hstep
    | some s'' =>
        have hphase : ({ s with phase := Phase.timedOut } : State).phase = Phase.idle ∨
            ({ s with phase := Phase.timedOut } : State).phase = Phase.confirmedNoEffect :=
          (issue_requires_authorized_fresh_gate
            { s with phase := Phase.timedOut } k2 r2 s'' hstep).2.1
        change Phase.timedOut = Phase.idle ∨
            Phase.timedOut = Phase.confirmedNoEffect at hphase
        cases hphase with
        | inl h1 => cases h1
        | inr h2 => cases h2
  · contradiction

theorem revoke_preserves_inflight
    (s : State) (k : CommandKey) (s' : State)
    (h : step s (Event.revoke k) = some s') :
    k = s.key ∧ s'.key = s.key ∧ s'.round = s.round ∧
      s'.authorized = false ∧ s'.phase = s.phase ∧
      (inFlight s → inFlight s') := by
  change (if k = s.key then some { s with authorized := false } else none) = some s' at h
  split at h
  · rename_i hk
    injection h with hEq
    cases hEq
    exact ⟨hk, rfl, rfl, rfl, rfl, fun hinf => hinf⟩
  · contradiction

theorem revoke_blocks_new_issue
    (s : State) (k : CommandKey) (s' : State)
    (h : step s (Event.revoke k) = some s') :
    ∀ (k2 : CommandKey) (r2 : Nat),
      step s' (Event.issue k2 r2) = none := by
  have hrev := revoke_preserves_inflight s k s' h
  have hAuth : s'.authorized = false := hrev.2.2.2.1
  intro k2 r2
  cases hstep : step s' (Event.issue k2 r2) with
  | none => first | rfl | exact hstep
  | some s'' =>
      have hAuthTrue : s'.authorized = true :=
        (issue_requires_authorized_fresh_gate s' k2 r2 s'' hstep).1
      rw [hAuth] at hAuthTrue
      cases hAuthTrue

theorem confirm_still_accepted_after_revoke
    (s : State) (k : CommandKey) (ok : Bool) (s' : State)
    (hr : step s (Event.revoke k) = some s')
    (hinf : inFlight s) :
    step s' (Event.confirm s'.key s'.round ok) =
      some { s' with phase := (if ok then Phase.confirmedOk else Phase.confirmedNoEffect) } := by
  have hrev := revoke_preserves_inflight s k s' hr
  have hpres : inFlight s → inFlight s' := hrev.2.2.2.2.2
  have hinf' : inFlight s' := hpres hinf
  have hcond : ((s'.key = s'.key ∧ s'.round = s'.round) ∧ inFlight s') :=
    ⟨⟨rfl, rfl⟩, hinf'⟩
  change (if ((s'.key = s'.key ∧ s'.round = s'.round) ∧ inFlight s') then
      some { s' with phase := (if ok then Phase.confirmedOk else Phase.confirmedNoEffect) }
    else none) =
    some { s' with phase := (if ok then Phase.confirmedOk else Phase.confirmedNoEffect) }
  exact if_pos hcond

def demoKey : CommandKey :=
  { number := 7, params := 42, authVersion := 3 }

def demoInitial : State :=
  { key := demoKey, round := 0, authorized := true, phase := Phase.idle }

def demoAfterFirstIssue : State :=
  { key := demoKey, round := 1, authorized := true, phase := Phase.waiting }

def demoAfterFirstNoEffect : State :=
  { key := demoKey, round := 1, authorized := true, phase := Phase.confirmedNoEffect }

def demoAfterSecondIssue : State :=
  { key := demoKey, round := 2, authorized := true, phase := Phase.waiting }

theorem demo_trace_reaches_second_attempt :
    step demoInitial (Event.issue demoKey 1) = some demoAfterFirstIssue ∧
    step demoAfterFirstIssue (Event.confirm demoKey 1 false) = some demoAfterFirstNoEffect ∧
    step demoAfterFirstNoEffect (Event.issue demoKey 2) = some demoAfterSecondIssue := by
  decide

theorem stale_confirm_rejected_by_round_fence :
    step demoAfterSecondIssue (Event.confirm demoKey 1 true) = none := by
  decide

def confirmIgnoringRound (s : State) (k : CommandKey) (ok : Bool) : Option State :=
  if (k = s.key ∧ inFlight s) then
    some { s with phase := (if ok then Phase.confirmedOk else Phase.confirmedNoEffect) }
  else
    none

theorem ignoring_round_misaccepts_stale_confirm :
    confirmIgnoringRound demoAfterSecondIssue demoKey true =
      some { demoAfterSecondIssue with phase := Phase.confirmedOk } := by
  decide

theorem ignored_round_bug
    : step demoAfterSecondIssue (Event.confirm demoKey 1 true) = none ∧
      confirmIgnoringRound demoAfterSecondIssue demoKey true =
        some { demoAfterSecondIssue with phase := Phase.confirmedOk } := by
  decide

end RetiredAttemptFence
