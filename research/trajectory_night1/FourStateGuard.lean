import ReceiptConflict
import Protocol11
import LiveGapTransitions

namespace FourStateGuard
open ReceiptConflict

-- Map only an actual verified transition; an absent snapshot never means
-- terminal no-effect. The physical message and identity are host inputs.
def queryView (service : Protocol11.Service) (key : Protocol11.Key)
    (before : Protocol11.State) (m : Protocol11.Msg) : Observation :=
  let after := Protocol11.step service key before m
  match m.body with
  | .absent => .absentSnapshot
  | .cleared =>
      if before.q ≠ .draft ∧ after.q = .draft then .terminalNoEffect else .unknown
  | .notice _ =>
      if after.reports ≠ before.reports ∧ after.writes = 1 then .committed else .unknown
  | _ => .unknown

theorem no_effect_requires_actual_clearance (service : Protocol11.Service)
    (key : Protocol11.Key) (before : Protocol11.State) (m : Protocol11.Msg)
    (h : queryView service key before m = .terminalNoEffect) :
    m.key = key ∧ m.permit = true ∧ m.body = .cleared ∧
      before.pending = 0 ∧ before.writes = 0 := by
  cases hb : m.body <;> simp [queryView,hb] at h
  · simpa [hb] using (Protocol11.resetNeedsSilence service key before m h.1 h.2)
  · split at h <;> contradiction

theorem committed_requires_actual_write_and_report (service : Protocol11.Service)
    (key : Protocol11.Key) (before : Protocol11.State) (m : Protocol11.Msg)
    (h : queryView service key before m = .committed) :
    (Protocol11.step service key before m).writes = 1 ∧
    (Protocol11.step service key before m).reports ≠ before.reports := by
  cases hb : m.body <;> simp [queryView,hb] at h
  · split at h <;> contradiction
  · exact ⟨h.2,h.1⟩

theorem cleared_or_snapshot (service : Protocol11.Service)
    (key : Protocol11.Key) (before : Protocol11.State) (m : Protocol11.Msg)
    (h : m.body = .absent) :
    queryView service key before m = .absentSnapshot ∧
      Protocol11.step service key before m = before := by
  simp [queryView,h,Protocol11.step,Protocol11.act]

structure Binding where
  client : RetiredAttemptFence.CommandKey
  server : Protocol11.Key
  service : Protocol11.Service

structure System where
  journal : Journal
  trace : List Protocol11.Msg

def remote (b : Binding) (s : System) : Protocol11.State :=
  Protocol11.run b.service b.server s.trace

inductive Input where
  | propose (round copies : Nat) (grant : Protocol11.Grant) (epoch : Nat)
  -- External arrival, expiry, notice, query etc; never a learned dispatch.
  | external (target reportRound : Nat) (message : Protocol11.Msg)
  -- An externally authenticated historical terminal receipt; its read does
  -- not create any new actual write.
  | historical (key : RetiredAttemptFence.CommandKey) (target reportRound : Nat) (o : Observation)
  | revoke
  | grant

def advance (b : Binding) (s : System) : Input → System
  | .propose r n g epoch =>
      let old := remote b s
      let nextJournal := ReceiptConflict.step s.journal (.issue b.client r)
      let msg : Protocol11.Msg := ⟨g.key, g.valid && decide (g.epoch = epoch), .dispatch n⟩
      if r ∈ nextJournal.issued ∧ r ∉ s.journal.issued ∧
          (Protocol11.submit b.service b.server epoch n old g).q ≠ old.q then
        ⟨nextJournal, s.trace ++ [msg]⟩
      else s
  | .external target r m =>
      if target = s.journal.core.round ∧ target ∈ s.journal.issued then
        match m.body with
        | .dispatch _ => s
        | _ =>
            let old := remote b s
            let view := queryView b.service b.server old m
            ⟨ReceiptConflict.step s.journal (.observe b.client target r view),
              s.trace ++ [m]⟩
      else s
  | .historical k target report o =>
      ⟨ReceiptConflict.step s.journal (.observe k target report o), s.trace⟩
  | .revoke => ⟨ReceiptConflict.step s.journal (.revoke b.client),s.trace⟩
  | .grant => ⟨ReceiptConflict.step s.journal (.grant b.client),s.trace⟩

def execute (b : Binding) (s : System) : List Input → System
  | [] => s
  | a::as => execute b (advance b s a) as

theorem remote_protocol_safe (b : Binding) (s : System) (events : List Input) :
    Protocol11.Safe b.service b.server (remote b (execute b s events)) :=
  Protocol11.singleEffect b.service b.server _

theorem stale_remote_message_cannot_confirm_current (b : Binding) (s : System)
    (target reportRound : Nat) (m : Protocol11.Msg)
    (h : target ≠ s.journal.core.round) :
    advance b s (.external target reportRound m) = s := by
  simp [advance,h]

theorem historical_never_writes (b : Binding) (s : System)
    (k : RetiredAttemptFence.CommandKey) (t r : Nat) (o : Observation) :
    remote b (advance b s (.historical k t r o)) = remote b s := rfl

theorem conflicted_blocks_learned_proposal (b : Binding) (s : System)
    (r n e : Nat) (g : Protocol11.Grant)
    (hc : conflicting s.journal.receipts = true) :
    advance b s (.propose r n g e) = s := by
  simp [advance,ReceiptConflict.conflicting_journal_blocks_issue _ _ _ hc]
  intro hm hnot
  exact False.elim (hnot hm)

theorem proposal_emits_only_live_old_grant (b : Binding) (s : System)
    (r n e : Nat) (g : Protocol11.Grant)
    (h : (advance b s (.propose r n g e)).trace ≠ s.trace) :
    g.key = b.server ∧ g.valid = true ∧ g.epoch = e ∧
    (remote b s).q = .draft := by
  simp only [advance] at h
  split at h
  · rename_i hg
    have hn : Protocol11.submit b.service b.server e n (remote b s) g ≠ remote b s :=
      fun he => hg.2.2 (congrArg Protocol11.State.q he)
    exact Protocol11.liveGrant _ _ _ _ _ _ hn
  · exact False.elim (h rfl)

-- Receipts survive every proposal, external observation, revoke/regrant,
-- or historical read; only exact-target conflicts are irreversible.
theorem actual_step_retains_receipt (b : Binding) (s : System) (a : Input)
    (x : ReceiptConflict.Receipt) (h : x ∈ s.journal.receipts) :
    x ∈ (advance b s a).journal.receipts := by
  cases a with
  | propose r n g e =>
      simp only [advance]
      split
      · exact receipt_retained_step _ _ _ h
      · exact h
  | external target r m =>
      simp only [advance]
      split
      · cases m.body <;> simp only
        · exact h
        all_goals exact receipt_retained_step _ _ _ h
      · exact h
  | historical k t r o => exact receipt_retained_step _ _ _ h
  | revoke => exact receipt_retained_step _ _ _ h
  | grant => exact receipt_retained_step _ _ _ h

theorem actual_run_retains_receipt (b : Binding) (s : System) (es : List Input)
    (x : ReceiptConflict.Receipt) (h : x ∈ s.journal.receipts) :
    x ∈ (execute b s es).journal.receipts := by
  induction es generalizing s with
  | nil => exact h
  | cons a as ih => exact ih _ (actual_step_retains_receipt _ _ _ _ h)

theorem conflict_survives_actual_run (b : Binding) (s : System) (es : List Input)
    (h : conflicting s.journal.receipts = true) :
    conflicting (execute b s es).journal.receipts = true := by
  obtain ⟨x,hx,y,hy,he,hxe,hye⟩ := (conflict_iff _).mp h
  exact (conflict_iff _).mpr ⟨x,actual_run_retains_receipt _ _ _ _ hx,
    y,actual_run_retains_receipt _ _ _ _ hy, he,hxe,hye⟩

theorem after_conflict_no_future_learned_proposal (b : Binding) (s : System) (es : List Input)
    (r n e : Nat) (g : Protocol11.Grant)
    (hc : conflicting s.journal.receipts = true) :
    advance b (execute b s es) (.propose r n g e) = execute b s es :=
  conflicted_blocks_learned_proposal _ _ _ _ _ _ (conflict_survives_actual_run _ _ _ hc)

-- Arbitrary learned suggestions can neither choose an external receipt nor
-- bypass the exact action registry or the existing positive-budget gate.
namespace Suggestion
open LiveGapTransitions

def checked (registry : List Action) (oracle : State → Action → LiveGapTransitions.Receipt)
    (s : State) : List Action → State × List (Action × LiveGapTransitions.Receipt)
  | [] => (s,[])
  | a::as =>
      if a ∈ registry ∧ Safe s a then
        let r := oracle s a
        let next := apply s a r
        let tail := checked registry oracle next as
        (tail.1, (a,r)::tail.2)
      else checked registry oracle s as

theorem checked_trace (registry : List Action) (oracle : State → Action → LiveGapTransitions.Receipt)
    (s : State) (suggestions : List Action) :
    Trace registry s (checked registry oracle s suggestions).2
      (checked registry oracle s suggestions).1 := by
  induction suggestions generalizing s with
  | nil => exact Trace.stop s
  | cons a as ih =>
      by_cases hs : a ∈ registry ∧ Safe s a
      · simp only [checked, if_pos hs]
        exact Trace.next s _ _ a (oracle s a) _
            ((registered_accept _ _ _ _ _).mpr ⟨hs.1,hs.2,rfl⟩) (ih _)
      · simpa [checked,hs] using ih s

theorem checked_cost_and_receipts (registry : List Action) (oracle : State → Action → LiveGapTransitions.Receipt)
    (s : State) (suggestions : List Action) :
    let f := checked registry oracle s suggestions
    f.1.budget + costOf (f.2.map Prod.fst) = s.budget ∧
      f.2.length ≤ s.budget ∧ f.1.log.length = s.log.length + f.2.length := by
  have h := checked_trace registry oracle s suggestions
  exact ⟨(trace_account _ _ _ _ h).1, (trace_budget_bound _ _ _ _ h).2,
     (trace_account _ _ _ _ h).2.2⟩

theorem rejected_suggestion_never_changes_state (registry : List Action)
    (oracle : State → Action → LiveGapTransitions.Receipt) (s : State) (a : Action)
    (h : a ∉ registry ∨ ¬ Safe s a) :
    checked registry oracle s [a] = (s,[]) := by
  rcases h with h|h <;> simp [checked,h]

end Suggestion
end FourStateGuard
