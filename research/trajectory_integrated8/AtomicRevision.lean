import GroupF19
import StaleWrites
import ChunkedRunCommit

namespace AtomicRevision
open Spine19 GroupF19

structure Published where
  version : Nat
  graph : MultiDAG19
  deriving DecidableEq

-- An independently issued verification row binds exact candidate node
-- contents, version, attempt, and the required downstream index.
structure Receipt where
  ticket : Nat
  version : Nat
  idx : Nat
  node : MultiNode19
  approved : Bool
  deriving DecidableEq

structure Proposal where
  base : Nat
  version : Nat
  graph : MultiDAG19
  unaffected : List Bool
  binding : StaleWrites.Binding 1
  gate : RevisionGateSpec19
  chunks : ChunkedRunCommit.State

structure Prepared where
  ticket : Nat
  proposal : Proposal
  returns : List Receipt

structure State where
  current : Published
  archive : List Published
  draft : Option Prepared
  nextTicket : Nat
  world : StaleWrites.Snapshot
  externalEffects : List Nat

def initial (base : Published) (world : StaleWrites.Snapshot) : State :=
  ⟨base,[],none,0,world,[]⟩

def affected (p : Proposal) : List Nat :=
  (List.range p.graph.length).filter (fun idx => decide (p.unaffected[idx]? ≠ some true))

def coneAt (old : MultiDAG19) (p : Proposal) (i : Nat) : Bool :=
  if p.unaffected[i]? = some true then
    match old[i]? with
    | none => false
    | some n =>
      decide (p.graph[i]? = some n) &&
      n.parents.all (fun q => decide (q < i ∧ p.unaffected[q]? = some true))
  else true

def coneCheck (old : MultiDAG19) (p : Proposal) : Bool :=
  decide (old.length = p.unaffected.length ∧ p.graph.length = p.unaffected.length) &&
    (List.range old.length).all (coneAt old p)

theorem cone_check_sound (old : MultiDAG19) (p : Proposal)
    (h : coneCheck old p = true) : ActiveConeAgreement19 old p.graph p.unaffected := by
  simp only [coneCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  refine ⟨h.1.1,h.1.2,?_⟩
  intro v node hm hn
  have hl : v < old.length := List.getElem?_eq_some_iff.mp hn |>.elim fun hi _ => hi
  have hc := List.all_eq_true.mp h.2 v (List.mem_range.mpr hl)
  simp [coneAt,hm,hn,List.all_eq_true] at hc
  exact hc

theorem affected_includes_changed (old : MultiDAG19) (p : Proposal) (i : Nat)
    (h : coneCheck old p = true) (hi : i < p.graph.length)
    (hc : old[i]? ≠ p.graph[i]?) : i ∈ affected p := by
  have hh := cone_check_sound old p h
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hi,decide_eq_true ?_⟩
  intro hm
  have ho : i < old.length := by rw [hh.1,← hh.2.1]; exact hi
  have he : old[i]? = some old[i] := List.getElem?_eq_getElem ho
  exact hc (he.trans (hh.2.2 i old[i] hm he).1.symm)

theorem affected_closed_successor (old : MultiDAG19) (p : Proposal) (i j : Nat)
    (h : coneCheck old p = true) (nj : MultiNode19)
    (hi : i ∈ affected p) (hj : p.graph[j]? = some nj) (hp : i ∈ nj.parents) :
    j ∈ affected p := by
  have hc := cone_check_sound old p h
  have hlj := (List.getElem?_eq_some_iff.mp hj).elim fun v _ => v
  have hli : j < old.length := by rw [hc.1,← hc.2.1]; exact hlj
  apply List.mem_filter.mpr
  refine ⟨List.mem_range.mpr hlj,decide_eq_true ?_⟩
  intro hm
  have he : old[j]? = some old[j] := List.getElem?_eq_getElem hli
  obtain ⟨hnode,hparents⟩ := hc.2.2 j old[j] hm he
  have heq : old[j] = nj := Option.some.inj (hnode.symm.trans hj)
  have hq := hparents i (heq ▸ hp)
  have hno : p.unaffected[i]? ≠ some true := of_decide_eq_true (List.mem_filter.mp hi).2
  exact hno hq.2

def matching (p : Prepared) (i : Nat) (r : Receipt) : Bool :=
  decide (r.ticket = p.ticket ∧ r.version = p.proposal.version ∧ r.idx = i ∧
    p.proposal.graph[i]? = some r.node) && r.approved

def fullyChecked (p : Prepared) : Bool :=
  (affected p.proposal).all (fun i => p.returns.any (matching p i))

theorem full_check_every_affected (p : Prepared) (h : fullyChecked p = true) (i : Nat)
    (hi : i ∈ affected p.proposal) :
    ∃ r ∈ p.returns, r.ticket = p.ticket ∧ r.version = p.proposal.version ∧
      r.idx = i ∧ p.proposal.graph[i]? = some r.node ∧ r.approved = true := by
  obtain ⟨r,hr,hc⟩ := List.any_eq_true.mp (List.all_eq_true.mp h i hi)
  simp only [matching,Bool.and_eq_true,decide_eq_true_eq] at hc
  exact ⟨r,hr,hc.1.1,hc.1.2.1,hc.1.2.2.1,hc.1.2.2.2,hc.2⟩

def prepare (s : State) (p : Proposal) : State :=
  {s with draft := some ⟨s.nextTicket,p,[]⟩, nextTicket := s.nextTicket+1}

def receive (s : State) (row : Receipt) : State :=
  match s.draft with
  | none => s
  | some p => if matching p row.idx row then
      {s with draft := some {p with returns := row::p.returns}}
    else s

def reject (s : State) : State := {s with draft := none}

def updateWorld (s : State) (w : StaleWrites.Snapshot) : State :=
  {s with world := w}

def observeExternal (s : State) (effect : Nat) : State :=
  {s with externalEffects := effect :: s.externalEffects}

-- B146's actual complete-buffer gate is used. The five words of the
-- serialized revision envelope are version/attempt/snapshot bindings.
def envelope (p : Prepared) : List Nat :=
  [p.proposal.base,p.proposal.version,p.ticket,p.proposal.binding.ruleV,p.proposal.binding.permV]

def byteGate (p : Prepared) : Bool :=
  (ChunkedRunCommit.tryCommit p.proposal.chunks).isSome &&
  decide (ChunkedRunCommit.committedWords p.proposal.chunks = envelope p ∧
    p.proposal.chunks.rid.f1 = p.proposal.base ∧
    p.proposal.chunks.rid.f2 = p.proposal.version ∧
    p.proposal.chunks.rid.f3 = p.ticket)

def gate (s : State) (p : Prepared) : Bool :=
  decide (p.proposal.base = s.current.version ∧
    p.proposal.version = s.current.version+1 ∧ p.proposal.binding.req.input =
      [p.proposal.base,p.proposal.version,p.ticket]) &&
  StaleWrites.valid s.world p.proposal.binding &&
  GroupF19.revisionApproved19 p.proposal.gate &&
  coneCheck s.current.graph p.proposal && fullyChecked p && byteGate p

def publish (s : State) : State × Bool :=
  match s.draft with
  | none => (s,false)
  | some p =>
    if gate s p then
      let nextPublished : Published := ⟨p.proposal.version, GroupF19.selectRevisedDAG19 p.proposal.gate s.current.graph p.proposal.graph⟩
      ({s with current := nextPublished, archive := s.current :: s.archive, draft := none},true)
    else (s,false)

def readVersion (s : State) (version : Nat) : Option Published :=
  if s.current.version = version then some s.current
  else s.archive.find? (fun r => r.version == version)

theorem prepare_hidden (s : State) (p : Proposal) (v : Nat) :
    readVersion (prepare s p) v = readVersion s v := rfl

theorem receive_hidden (s : State) (r : Receipt) (v : Nat) :
    readVersion (receive s r) v = readVersion s v := by
  cases hd : s.draft with
  | none => simp [receive,hd]
  | some p => by_cases h : matching p r.idx r = true <;> simp [receive,hd,h,readVersion]

theorem reject_preserves_readers (s : State) (v : Nat) :
    readVersion (reject s) v = readVersion s v := rfl

theorem denied_changes_nothing (s : State) (p : Prepared) (h : s.draft = some p)
    (hg : gate s p = false) : publish s = (s,false) := by simp [publish,h,hg]

theorem old_ticket_cannot_enter_new_draft (s : State) (p : Prepared) (r : Receipt)
    (hs : s.draft = some p) (ht : r.ticket ≠ p.ticket) : receive s r = s := by
  simp [receive,hs,matching,ht]

theorem late_receipt_cannot_enter_new_prepare (s : State) (p : Proposal) (r : Receipt)
    (ht : r.ticket < s.nextTicket) :
    receive (prepare s p) r = prepare s p := by
  apply old_ticket_cannot_enter_new_draft (prepare s p) ⟨s.nextTicket,p,[]⟩ r rfl
  change r.ticket ≠ s.nextTicket
  omega

theorem fresh_gate_bounds (s : State) (p : Prepared) (h : gate s p = true) :
    p.proposal.base = s.current.version ∧ p.proposal.version = s.current.version+1 ∧
    StaleWrites.valid s.world p.proposal.binding = true ∧
    GroupF19.revisionApproved19 p.proposal.gate = true ∧
    ActiveConeAgreement19 s.current.graph p.proposal.graph p.proposal.unaffected ∧
    fullyChecked p = true ∧ byteGate p = true := by
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq] at h
  have hh := h.1.1.1.1.1
  exact ⟨hh.1,hh.2.1,h.1.1.1.1.2,h.1.1.1.2,
    cone_check_sound _ _ h.1.1.2,h.1.2,h.2⟩

theorem signed_publish_exact (s : State) (p : Prepared) (h : s.draft = some p)
    (hg : gate s p = true) :
    (publish s).2 = true ∧ (publish s).1.current = ⟨p.proposal.version,p.proposal.graph⟩ ∧
      (publish s).1.archive = s.current::s.archive ∧ (publish s).1.draft = none := by
  have hf := fresh_gate_bounds s p hg
  simp [publish,h,hg,GroupF19.selectRevisedDAG19,hf.2.2.2.1]

theorem accepted_publish_preserves_old_reader (s : State) (p : Prepared) (h : s.draft = some p)
    (hg : gate s p = true) :
    readVersion (publish s).1 s.current.version = some s.current ∧
    readVersion (publish s).1 p.proposal.version = some ⟨p.proposal.version,p.proposal.graph⟩ := by
  have hp := signed_publish_exact s p h hg
  have hv := (fresh_gate_bounds s p hg).2.1
  have hn : p.proposal.version ≠ s.current.version := by omega
  simp [readVersion,hp.2.1,hp.2.2.1,hn]

theorem accepted_once_and_late_ignored (s : State) (p : Prepared) (r : Receipt)
    (h : s.draft = some p) (hg : gate s p = true) :
    publish (publish s).1 = ((publish s).1,false) ∧
      receive (publish s).1 r = (publish s).1 := by
  have hp := (signed_publish_exact s p h hg).2.2.2
  generalize (publish s).1 = t at hp ⊢
  simp [publish,receive,hp]

theorem stale_snapshot_cannot_publish (s : State) (p : Prepared)
    (hs : s.draft = some p) (h : p.proposal.binding.epoch < s.world.epoch) :
    publish s = (s,false) := by
  apply denied_changes_nothing _ _ hs
  simp [gate,StaleWrites.aba_rejected _ _ h]

theorem no_signed_authority_no_publish (s : State) (p : Prepared)
    (hs : s.draft = some p) (h : p.proposal.gate.receiptSigned = false) :
    publish s = (s,false) := by
  apply denied_changes_nothing _ _ hs
  simp [gate,GroupF19.revisionApproved19,h]

theorem missing_buffer_no_publish (s : State) (p : Prepared)
    (hs : s.draft = some p) (h : ChunkedRunCommit.full p.proposal.chunks = false) :
    publish s = (s,false) := by
  apply denied_changes_nothing _ _ hs
  simp [gate,byteGate,ChunkedRunCommit.tryCommit_incomplete _ h]

theorem publish_effects_retained (s : State) : (publish s).1.externalEffects = s.externalEffects := by
  cases hs : s.draft with
  | none => simp [publish,hs]
  | some p => by_cases h : gate s p = true <;> simp [publish,hs,h]

theorem reject_effects_retained (s : State) :
    (reject s).externalEffects = s.externalEffects := rfl

theorem external_effect_not_undone_by_local_reject (s : State) (e : Nat) :
    (reject (observeExternal s e)).externalEffects = e::s.externalEffects := rfl

-- Archive invariant rules out reuse/release of a not-yet-committed version.
def archiveOK (s : State) : Prop :=
  ∀ old ∈ s.archive, old.version < s.current.version

theorem future_version_hidden (s : State) (h : archiveOK s) (v : Nat)
    (hv : s.current.version < v) : readVersion s v = none := by
  have hc : s.current.version ≠ v := by omega
  simp only [readVersion,if_neg hc]
  cases hf : s.archive.find? (fun r => r.version == v) with
  | none => rfl
  | some a =>
      have hm := List.mem_of_find?_eq_some hf
      have he := beq_iff_eq.mp (List.find?_some (p := fun r : Published => r.version == v) hf)
      have hh := h a hm
      omega

theorem publish_archive_ok (s : State) (h : archiveOK s) :
    archiveOK (publish s).1 := by
  cases hs : s.draft with
  | none => simpa [publish,hs] using h
  | some p =>
    by_cases hg : gate s p = true
    · have hp := signed_publish_exact s p hs hg
      have hv := (fresh_gate_bounds s p hg).2.1
      intro a ha
      rw [hp.2.2.1] at ha
      rw [hp.2.1]
      rcases List.mem_cons.mp ha with rfl|ha
      · simp; omega
      · have hh := h a ha
        simp; omega
    · simpa [publish,hs,hg] using h

theorem publish_read_immutable (s : State) (h : archiveOK s) (v : Nat) (r : Published)
    (hr : readVersion s v = some r) : readVersion (publish s).1 v = some r := by
  cases hs : s.draft with
  | none => simpa [publish,hs] using hr
  | some p =>
      by_cases hg : gate s p = true
      · have hp := signed_publish_exact s p hs hg
        have hv := (fresh_gate_bounds s p hg).2.1
        by_cases he : s.current.version = v
        · have he' : s.current = r := by simpa [readVersion,he] using hr
          rw [← he,← he']
          exact (accepted_publish_preserves_old_reader s p hs hg).1
        · have ha : s.archive.find? (fun r => r.version == v) = some r := by simpa [readVersion,he] using hr
          have hm := List.mem_of_find?_eq_some ha
          have heq := beq_iff_eq.mp (List.find?_some (p := fun r : Published => r.version == v) ha)
          have hh := h r hm
          have hf : p.proposal.version ≠ v := by omega
          simp [readVersion,hp.2.1,hp.2.2.1,hf,List.find?_cons,he,ha]
      · simpa [publish,hs,hg] using hr

inductive Event where
  | prepare (p : Proposal)
  | receive (r : Receipt)
  | reject
  | publish
  | rule (v : Nat)
  | permission (v : Nat)
  | tick (time : Int)
  | effect (e : Nat)

def step (s : State) : Event → State
  | .prepare p => prepare s p
  | .receive r => receive s r
  | .reject => reject s
  | .publish => (publish s).1
  | .rule v => updateWorld s (StaleWrites.updateRule s.world v)
  | .permission v => updateWorld s (StaleWrites.updatePerm s.world v)
  | .tick t => if s.world.now ≤ t then updateWorld s (StaleWrites.tick s.world t) else s
  | .effect e => observeExternal s e

def run (s : State) : List Event → State
  | [] => s
  | e::es => run (step s e) es

theorem step_archive_ok (s : State) (h : archiveOK s) (e : Event) :
    archiveOK (step s e) := by
  cases e with
  | prepare p => exact h
  | receive r =>
      cases hd : s.draft with
      | none => simpa [step,receive,hd] using h
      | some p => by_cases hm : matching p r.idx r = true <;> simpa [step,receive,hd,hm,archiveOK] using h
  | reject => exact h
  | publish => exact publish_archive_ok s h
  | rule v => exact h
  | permission v => exact h
  | tick t => simp only [step]; split <;> exact h
  | effect e => exact h

theorem step_read_immutable (s : State) (h : archiveOK s) (e : Event) (v : Nat) (r : Published)
    (hr : readVersion s v = some r) : readVersion (step s e) v = some r := by
  cases e with
  | prepare p => exact hr
  | receive receipt => simpa [step,receive_hidden] using hr
  | reject => exact hr
  | publish => exact publish_read_immutable s h v r hr
  | rule v => exact hr
  | permission v => exact hr
  | tick t => simp only [step]; split <;> exact hr
  | effect e => exact hr

theorem run_archive_ok (s : State) (es : List Event) (h : archiveOK s) :
    archiveOK (run s es) := by
  induction es generalizing s with
  | nil => exact h
  | cons e es ih => exact ih _ (step_archive_ok s h e)

theorem run_read_immutable (s : State) (es : List Event) (h : archiveOK s) (v : Nat)
    (r : Published) (hr : readVersion s v = some r) : readVersion (run s es) v = some r := by
  induction es generalizing s with
  | nil => exact hr
  | cons e es ih => exact ih _ (step_archive_ok s h e) (step_read_immutable s h e v r hr)

theorem step_epoch_version_monotone (s : State) (e : Event) :
    s.world.epoch ≤ (step s e).world.epoch ∧
      s.nextTicket ≤ (step s e).nextTicket ∧ s.current.version ≤ (step s e).current.version := by
  cases e with
  | prepare p => simp [step,prepare]
  | receive r =>
      cases hd : s.draft with
      | none => simp [step,receive,hd]
      | some p => by_cases hm : matching p r.idx r = true <;> simp [step,receive,hd,hm]
  | reject => simp [step,reject]
  | publish =>
      cases hs : s.draft with
      | none => simp [step,publish,hs]
      | some p =>
          by_cases hg : gate s p = true
          · have hv := (fresh_gate_bounds s p hg).2.1
            simp [step,publish,hs,hg,hv]
          · simp [step,publish,hs,hg]
  | rule v => simp [step,updateWorld,StaleWrites.updateRule]
  | permission v => simp [step,updateWorld,StaleWrites.updatePerm]
  | tick t => simp only [step]; split <;> simp [updateWorld,StaleWrites.tick]
  | effect e => simp [step,observeExternal]

theorem run_epoch_version_monotone (s : State) (es : List Event) :
    s.world.epoch ≤ (run s es).world.epoch ∧
      s.nextTicket ≤ (run s es).nextTicket ∧ s.current.version ≤ (run s es).current.version := by
  induction es generalizing s with
  | nil => exact ⟨Nat.le_refl _,Nat.le_refl _,Nat.le_refl _⟩
  | cons e es ih =>
      have ha := step_epoch_version_monotone s e
      have hb := ih (step s e)
      exact ⟨Nat.le_trans ha.1 hb.1,Nat.le_trans ha.2.1 hb.2.1,Nat.le_trans ha.2.2 hb.2.2⟩

inductive SuccessorPath (p : Proposal) : Nat → Nat → Prop where
  | refl (i : Nat) : SuccessorPath p i i
  | extend {i j k : Nat} (prev : SuccessorPath p i j) (node : MultiNode19)
      (hn : p.graph[k]? = some node) (hp : j ∈ node.parents) : SuccessorPath p i k

theorem full_descendants_checked (old : MultiDAG19) (p : Prepared)
    (hc : coneCheck old p.proposal = true) (hf : fullyChecked p = true)
    (i j : Nat) (hi : i ∈ affected p.proposal) (path : SuccessorPath p.proposal i j) :
    ∃ r ∈ p.returns, r.ticket = p.ticket ∧ r.version = p.proposal.version ∧
      r.idx = j ∧ p.proposal.graph[j]? = some r.node ∧ r.approved = true := by
  apply full_check_every_affected p hf
  induction path with
  | refl => exact hi
  | extend prev node hn hp ih =>
      exact affected_closed_successor old p.proposal _ _ hc node ih hn hp

theorem publication_has_valid_prepared (s : State) :
    (publish s).2 = true ↔ ∃ p, s.draft = some p ∧ gate s p = true := by
  cases hs : s.draft with
  | none => simp [publish,hs]
  | some p => by_cases hg : gate s p = true <;> simp [publish,hs,hg]

theorem only_publication_changes_version (s : State) (e : Event)
    (h : (step s e).current.version ≠ s.current.version) :
    ∃ p, s.draft = some p ∧ gate s p = true ∧ (step s e).current.version = p.proposal.version := by
  cases e with
  | prepare p => exact False.elim (h rfl)
  | receive r =>
      cases hd : s.draft with
      | none => simp [step,receive,hd] at h
      | some p => by_cases hm : matching p r.idx r = true <;> simp [step,receive,hd,hm] at h
  | reject => exact False.elim (h rfl)
  | publish =>
      cases hs : s.draft with
      | none => simp [step,publish,hs] at h
      | some p =>
          by_cases hg : gate s p = true
          · exact ⟨p,rfl,hg,congrArg Published.version (signed_publish_exact s p hs hg).2.1⟩
          · simp [step,publish,hs,hg] at h
  | rule v => exact False.elim (h rfl)
  | permission v => exact False.elim (h rfl)
  | tick t => simp only [step] at h; split at h <;> exact False.elim (h rfl)
  | effect e => exact False.elim (h rfl)

theorem publish_archive_distinct (s : State) (h : archiveOK s)
    (hn : (s.archive.map Published.version).Nodup) :
    ((publish s).1.archive.map Published.version).Nodup := by
  cases hs : s.draft with
  | none => simpa [publish,hs] using hn
  | some p =>
    by_cases hg : gate s p = true
    · rw [(signed_publish_exact s p hs hg).2.2.1]
      apply List.nodup_cons.mpr
      refine ⟨?_,hn⟩
      intro hm
      obtain ⟨a,ha,he⟩ := List.mem_map.mp hm
      have hh := h a ha
      omega
    · simpa [publish,hs,hg] using hn

end AtomicRevision
