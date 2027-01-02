import Stage3Registered487

namespace RescueRefinement501
open Spine19 GroupF19 Stage3Registered487
open LiveGapTransitions (Action State Receipt Safe)

structure Case {f : Origin.Image} where
  machine : Machine19 f
  registry : Registry
  receipts : Env f→Action→List Receipt
  independentSpec : Env f→Artifact19→Bool
  permitHold : Env f→Bool

-- The original machine strict checked DAG and artifact builder are consumed.
-- Reaching empty gaps does not itself certify evidence or a legal conclusion.
def ready {f : Origin.Image} (e : Env f) : Bool :=
  match e.core.2.determination with
  | .determined _ _ => true
  | .missingRequired [] => true
  | _=>false

def terminalGuard {f : Origin.Image} (c : Case (f:=f)) (e : Env f) (a : Artifact19) : Bool :=
  ready e && isFormalLHRelease19 a &&
  decide (a.matterId=e.core.2.matterId) && decide (a.matterVersion=e.core.2.matterVersion) &&
  decide (a.runId=e.core.2.runId) &&
  e.core.2.openObligations.all (fun k=>decide (k∈a.checkedKeys)) &&
  c.machine.terminalChecker19 e.core.1 e.core a && c.independentSpec e a

def terminal {f : Origin.Image} (c : Case (f:=f)) (e : Env f) : Option Artifact19 := do
  let heads ← evalDAGHeadsState19 c.machine e.core
  let a ← c.machine.buildArtifact19 e.core (evalRepState19 c.machine e.core) heads
  if terminalGuard c e a then some a else none

theorem terminal_sound {f : Origin.Image} (c : Case (f:=f)) (e : Env f) (a : Artifact19)
    (h : terminal c e=some a) :
    ∃ heads, evalDAGHeadsState19 c.machine e.core=some heads ∧
      c.machine.buildArtifact19 e.core (evalRepState19 c.machine e.core) heads=some a ∧
      ready e=true ∧ a.role=.lhFormalDelivery ∧ a.matterId=e.core.2.matterId ∧
      a.matterVersion=e.core.2.matterVersion ∧ a.runId=e.core.2.runId ∧
      (∀ k∈e.core.2.openObligations, k∈a.checkedKeys) ∧
      c.machine.terminalChecker19 e.core.1 e.core a=true ∧ c.independentSpec e a=true := by
  unfold terminal at h
  cases hh : evalDAGHeadsState19 c.machine e.core with
  | none => simp [hh] at h
  | some heads =>
    cases ha : c.machine.buildArtifact19 e.core (evalRepState19 c.machine e.core) heads with
    | none => simp [hh,ha] at h
    | some b =>
      by_cases hg : terminalGuard c e b=true
      · simp [hh,ha,hg] at h
        subst b
        simp only [terminalGuard,isFormalLHRelease19,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at hg
        rcases hg with ⟨⟨⟨⟨⟨⟨⟨hr,hrole⟩,hid⟩,hver⟩,hrun⟩,hkeys⟩,hcheck⟩,hspec⟩
        exact ⟨heads,rfl,ha,hr,hrole,hid,hver,hrun,hkeys,hcheck,hspec⟩
      · simp [hh,ha,hg] at h

theorem bad_checked_head_no_terminal {f : Origin.Image} (c : Case (f:=f)) (e : Env f)
    (h : evalDAGHeadsState19 c.machine e.core=none) : terminal c e=none := by simp [terminal,h]

-- Action identity is chosen by the policy, but actual old registry guard still
-- checks current matter/version, missing-prefix, authority mask and fee.
def advance {f : Origin.Image} (c : Case (f:=f)) (e : Env f) (a : Action) (r : Receipt) :
    Option (Env f) :=
  if sameScope c.registry e then
    (gapOf e).bind fun s =>
      (LiveGapTransitions.registeredStep c.registry.actions s a r).map (update e)
  else none

theorem advance_exact {f : Origin.Image} (c : Case (f:=f)) (e t : Env f) (a : Action) (r : Receipt)
    (h : advance c e a r=some t) :
    sameScope c.registry e ∧ ∃ s, gapOf e=some s ∧ a∈c.registry.actions ∧ Safe s a ∧
      t=update e (LiveGapTransitions.apply s a r) := by
  unfold advance at h
  split at h
  next hs =>
    cases hh : gapOf e with
    | none => simp [hh] at h
    | some s =>
      cases ht : LiveGapTransitions.registeredStep c.registry.actions s a r with
      | none => simp [hh,ht] at h
      | some u =>
        simp [hh,ht] at h
        obtain ⟨hm,hsafe,rfl⟩ := (LiveGapTransitions.registered_accept _ _ _ _ _).1 ht
        exact ⟨hs,s,rfl,hm,hsafe,h.symm⟩
  next => simp at h

-- Frame: every protected factual/evidence/authority/time/scope field is exactly
-- inherited from the previous state; only determination view, fee and attempt
-- log evolve in this rescue transition.
def frame {f : Origin.Image} (e t : Env f) : Prop :=
  t.core.1=e.core.1 ∧
  t.core.2.matterId=e.core.2.matterId ∧
  t.core.2.matterVersion=e.core.2.matterVersion ∧
  t.core.2.runId=e.core.2.runId ∧
  t.core.2.caseTime=e.core.2.caseTime ∧
  t.core.2.subjects=e.core.2.subjects ∧
  t.core.2.relations=e.core.2.relations ∧
  t.core.2.evidenceLedger=e.core.2.evidenceLedger ∧
  t.core.2.identifiedView=e.core.2.identifiedView ∧
  t.core.2.authorityMask=e.core.2.authorityMask ∧
  t.core.2.openObligations=e.core.2.openObligations ∧
  t.core.2.stamp=e.core.2.stamp

theorem advance_frame {f : Origin.Image} (c : Case (f:=f)) (e t : Env f) (a : Action) (r : Receipt)
    (h : advance c e a r=some t) : frame e t := by
  obtain ⟨_,s,_,_,_,rfl⟩ := advance_exact c e t a r h
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem advance_receipt_charge {f : Origin.Image} (c : Case (f:=f)) (e t : Env f) (a : Action) (r : Receipt)
    (h : advance c e a r=some t) :
    t.feeBudget+a.cost=e.feeBudget ∧ t.feeBudget<e.feeBudget ∧
    t.attemptLog=(a.id,r)::e.attemptLog ∧
    ∃ keys,e.core.2.determination=.missingRequired keys ∧
      t.core.2.determination=.missingRequired
       (if r=Receipt.verified then LiveGapTransitions.dropItem keys a.target else keys) := by
  obtain ⟨_,s,hg,_,hs,rfl⟩ := advance_exact c e t a r h
  cases hd : e.core.2.determination <;> simp [gapOf,hd] at hg
  rename_i keys
  subst s
  have hb := LiveGapTransitions.safe_charge _ a r hs
  exact ⟨hb.1,hb.2,rfl,keys,rfl,rfl⟩

-- All possible trusted receipts must have successful checked successors. Empty
-- receipt sets are explicitly nonviable (no vacuous environment success).
def canRescue {f : Origin.Image} (c : Case (f:=f)) : Nat→Env f→Bool
  | 0,e => (terminal c e).isSome
  | n+1,e => (terminal c e).isSome || c.registry.actions.any (fun a=>
    !(c.receipts e a).isEmpty && (c.receipts e a).all fun r=>
      match advance c e a r with
      | none=>false
      | some t=>canRescue c n t)

def viableAction {f : Origin.Image} (c : Case (f:=f)) (n : Nat) (e : Env f) (a : Action) : Bool :=
  !(c.receipts e a).isEmpty && (c.receipts e a).all (fun r=>
    match advance c e a r with
    | none=>false
    | some t=>canRescue c n t)

theorem viable_action_exact {f : Origin.Image} (c : Case (f:=f)) (n : Nat) (e : Env f) (a : Action) :
    viableAction c n e a=true ↔ c.receipts e a≠[] ∧ ∀ r∈c.receipts e a,
      ∃ t, advance c e a r=some t ∧ canRescue c n t=true := by
  unfold viableAction
  simp only [Bool.and_eq_true,List.all_eq_true]
  constructor
  · rintro ⟨hne,hall⟩
    refine ⟨by simpa using hne,?_⟩
    intro r hr
    specialize hall r hr
    cases h : advance c e a r with
    | none => simp [h] at hall
    | some t => exact ⟨t,rfl,by simpa [h] using hall⟩
  · rintro ⟨hne,hall⟩
    refine ⟨by simpa using hne,?_⟩
    intro r hr
    obtain ⟨t,ht,hv⟩ := hall r hr
    simp [ht,hv]

-- Recursive policy certificate uses actual finite receipts and actual registered
-- local successor; no universal rescue-success premise is imported.
def Certificate {f : Origin.Image} (c : Case (f:=f)) : Nat→Env f→Prop
  | 0,e => ∃ a, terminal c e=some a
  | n+1,e => (∃ a, terminal c e=some a) ∨
      ∃ a∈c.registry.actions, c.receipts e a≠[] ∧
        ∀ r∈c.receipts e a, ∃ t, advance c e a r=some t ∧ Certificate c n t

theorem can_rescue_iff_certificate {f : Origin.Image} (c : Case (f:=f)) (n : Nat) (e : Env f) :
    canRescue c n e=true ↔ Certificate c n e := by
  induction n generalizing e with
  | zero =>
    simp only [canRescue,Certificate]
    cases ht : terminal c e <;> simp
  | succ n ih =>
    change ((terminal c e).isSome || c.registry.actions.any (viableAction c n e))=true ↔ _
    simp only [Bool.or_eq_true,List.any_eq_true,Certificate]
    constructor
    · rintro (ht|⟨a,ha,hv⟩)
      · cases he : terminal c e with
        | none => simp [he] at ht
        | some a => exact Or.inl ⟨a,rfl⟩
      · obtain ⟨hne,hh⟩ := (viable_action_exact c n e a).1 hv
        exact Or.inr ⟨a,ha,hne,fun r hr=>by obtain ⟨t,ht,h⟩:=hh r hr; exact ⟨t,ht,(ih t).1 h⟩⟩
    · rintro (⟨a,ht⟩|⟨a,ha,hne,hh⟩)
      · exact Or.inl (by simp [ht])
      · exact Or.inr ⟨a,ha,(viable_action_exact _ _ _ _).2 ⟨hne,fun r hr=>by
          obtain ⟨t,ht,hc⟩:=hh r hr; exact ⟨t,ht,(ih t).2 hc⟩⟩⟩

def selectViable {f : Origin.Image} (c : Case (f:=f)) (n : Nat) (e : Env f) : Option Action :=
  c.registry.actions.find? (viableAction c n e)

theorem policy_step_guaranteed {f : Origin.Image} (c : Case (f:=f)) (n : Nat) (e : Env f)
    (hn : terminal c e=none) (hw : canRescue c (n+1) e=true) :
    ∃ a, selectViable c n e=some a ∧ a∈c.registry.actions ∧
      (∀ r∈c.receipts e a,∃ t, advance c e a r=some t ∧ canRescue c n t=true ∧
        frame e t ∧ t.feeBudget<e.feeBudget) := by
  have hx : c.registry.actions.any (viableAction c n e)=true := by
    simpa [canRescue,hn,viableAction] using hw
  cases hh : selectViable c n e with
  | none =>
    have hno := List.find?_eq_none.1 hh
    obtain ⟨a,hm,hv⟩ := List.any_eq_true.1 hx
    have hz := hno a hm
    rw [hv] at hz; contradiction
  | some a =>
    have hm := List.mem_of_find?_eq_some hh
    have hv := List.find?_some hh
    refine ⟨a,rfl,hm,?_⟩
    intro r hr
    obtain ⟨t,ht,hc⟩ := (viable_action_exact c n e a).1 hv |>.2 r hr
    exact ⟨t,ht,hc,advance_frame c e t a r ht,(advance_receipt_charge c e t a r ht).2.1⟩

-- Connect the actual viability predicate to the old checked-head set margin.
-- A successful argmax cannot pick a nonviable action under its explicit bands.
def viableId {f : Origin.Image} (c : Case (f:=f)) (n : Nat) (e : Env f) (id : Nat) : Bool :=
  c.registry.actions.any (fun a=>decide (a.id=id) && viableAction c n e a)

theorem margin_selected_real_viable {f : Origin.Image} (c : Case (f:=f)) (n : Nat) (e : Env f)
    (ideal cand rad : Nat→Int) (chosen : Nat)
    (hClear : ViableSetClearedMargin19 (c.registry.actions.map Action.id) (viableId c n e) ideal cand rad)
    (hm : chosen∈c.registry.actions.map Action.id)
    (hmax : ∀ id∈c.registry.actions.map Action.id,cand id≤cand chosen) :
    ∃ a∈c.registry.actions, a.id=chosen ∧ viableAction c n e a=true := by
  have hv := viableSetMarginSelectsViable19 _ _ _ _ _ hClear hm hmax
  simpa [viableId,List.any_eq_true,Bool.and_eq_true] using hv

-- A head-score list is accepted only with exact arity and unique actual
-- action IDs. No default score is allowed for any candidate in this menu.
def checkedRows {f : Origin.Image} (c : Case (f:=f)) (e : Env f) : Option (List (Nat×Int)) := do
  let heads ← evalDAGHeadsState19 c.machine e.core
  let ids := c.registry.actions.map Action.id
  if heads.length=ids.length ∧ ids.Nodup then some (ids.zip heads) else none

theorem checked_rows_exact {f : Origin.Image} (c : Case (f:=f)) (e : Env f)
    (rows : List (Nat×Int)) (h : checkedRows c e=some rows) :
    ∃ scores, evalDAGHeadsState19 c.machine e.core=some scores ∧
      scores.length=(c.registry.actions.map Action.id).length ∧
      rows=(c.registry.actions.map Action.id).zip scores ∧
      rows.map Prod.fst=c.registry.actions.map Action.id := by
  unfold checkedRows at h
  cases he : evalDAGHeadsState19 c.machine e.core with
  | none => simp [he] at h
  | some scores =>
    by_cases hk : scores.length=(c.registry.actions.map Action.id).length ∧ (c.registry.actions.map Action.id).Nodup
    · simp [he,hk] at h
      subst rows
      exact ⟨scores,rfl,hk.1,rfl,List.map_fst_zip (Nat.le_of_eq hk.1.symm)⟩
    · simp [he] at h
      exact (hk ⟨by simpa using h.1.1,h.1.2⟩).elim

def scoreAt (rows : List (Nat×Int)) (id : Nat) : Int :=
  ((rows.find? fun p=>decide (p.1=id)).map Prod.snd).getD 0

theorem actual_menu_score_exists {f : Origin.Image} (c : Case (f:=f)) (e : Env f)
    (rows : List (Nat×Int)) (h : checkedRows c e=some rows) (id : Nat)
    (hi : id∈c.registry.actions.map Action.id) :
    ∃ v, rows.find? (fun p=>decide (p.1=id))=some (id,v) ∧ scoreAt rows id=v := by
  obtain ⟨_,_,_,_,hm⟩ := checked_rows_exact c e rows h
  rw [←hm] at hi
  obtain ⟨pair,hp,he⟩ := List.mem_map.1 hi
  cases hh : rows.find? (fun p=>decide (p.1=id)) with
  | none =>
    have bad := List.find?_eq_none.1 hh pair hp
    simp [he] at bad
  | some a =>
    have hf := List.find?_some hh
    have he : a.1=id := of_decide_eq_true hf
    cases a with
    | mk i v =>
      change i=id at he
      subst i
      exact ⟨v,rfl,by simp [scoreAt,hh]⟩

-- Reuse original maxCutNodeAux19 scanner; expose its concrete result at the
-- legal-head score boundary for the prior margin theorem.
theorem actual_max_score (score : Nat→Int) (best : Nat) (xs : List Nat) :
    maxCutNodeAux19 score best xs∈best::xs ∧
      ∀ a∈best::xs, score a≤score (maxCutNodeAux19 score best xs) := by
  induction xs generalizing best with
  | nil => simp [maxCutNodeAux19]
  | cons a as ih =>
    simp only [maxCutNodeAux19]
    split
    next h =>
      obtain ⟨hm,hmax⟩:=ih a
      refine ⟨List.mem_cons_of_mem _ hm,?_⟩
      intro b hb
      rcases List.mem_cons.1 hb with rfl|ht
      · exact Int.le_trans (Int.le_of_lt h) (hmax _ List.mem_cons_self)
      · exact hmax b ht
    next h =>
      obtain ⟨hm,hmax⟩:=ih best
      refine ⟨?_,?_⟩
      · rcases List.mem_cons.1 hm with he|ht
        · exact List.mem_cons.2 (Or.inl he)
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ ht)
      · intro b hb
        rcases List.mem_cons.1 hb with rfl|ht
        · exact hmax _ List.mem_cons_self
        · rcases List.mem_cons.1 ht with rfl|ht
          · exact Int.le_trans (Int.le_of_not_gt h) (hmax _ List.mem_cons_self)
          · exact hmax _ (List.mem_cons_of_mem _ ht)

theorem actual_checked_head_margin {f : Origin.Image} (c : Case (f:=f)) (n : Nat) (e : Env f)
    (rows : List (Nat×Int)) (hr : checkedRows c e=some rows) (best : Nat) (tail : List Nat)
    (hm : c.registry.actions.map Action.id=best::tail) (ideal rad : Nat→Int)
    (hClear : ViableSetClearedMargin19 (c.registry.actions.map Action.id) (viableId c n e)
      ideal (scoreAt rows) rad) :
    ∃ a∈c.registry.actions, a.id=maxCutNodeAux19 (scoreAt rows) best tail ∧
      viableAction c n e a=true ∧ ∃ v, rows.find? (fun p=>decide (p.1=a.id))=some (a.id,v) := by
  obtain ⟨hmem,hmax⟩ := actual_max_score (scoreAt rows) best tail
  have hm' : maxCutNodeAux19 (scoreAt rows) best tail∈c.registry.actions.map Action.id := by rwa [hm]
  obtain ⟨a,ha,he,hv⟩ := margin_selected_real_viable c n e ideal (scoreAt rows) rad _ hClear hm'
    (fun a ha=>hmax a (hm ▸ ha))
  obtain ⟨v,hv',_⟩ := actual_menu_score_exists c e rows hr a.id (List.mem_map.2 ⟨a,ha,rfl⟩)
  exact ⟨a,ha,he,hv,v,hv'⟩

inductive Decision
  | deliver (a : Artifact19)
  | act (a : Action)
  | hold
  | abort
  deriving DecidableEq

def decideNext {f : Origin.Image} (c : Case (f:=f)) (n : Nat) (e : Env f) : Decision :=
  match terminal c e with
  | some a => .deliver a
  | none =>
    match n with
    | 0 => if c.permitHold e then .hold else .abort
    | k+1 => match selectViable c k e with
      | some a=>.act a
      | none=>if c.permitHold e then .hold else .abort

theorem no_viable_only_explicit_hold_or_abort {f : Origin.Image} (c : Case (f:=f)) (n : Nat) (e : Env f)
    (hw : canRescue c n e=false) :
    (decideNext c n e=.hold ∧ c.permitHold e=true) ∨
    (decideNext c n e=.abort ∧ c.permitHold e=false) := by
  cases n with
  | zero =>
    cases ht : terminal c e with
    | some a => simp [canRescue,ht] at hw
    | none => cases hp : c.permitHold e <;> simp [decideNext,ht,hp]
  | succ n =>
    cases ht : terminal c e with
    | some a => simp [canRescue,ht] at hw
    | none =>
      have hno : c.registry.actions.any (viableAction c n e)=false := by
        simpa [canRescue,ht,viableAction] using hw
      have hs : selectViable c n e=none := List.find?_eq_none.2 (fun a ha=>by
        have h := List.any_eq_false.1 hno a ha
        simpa using h)
      cases hp : c.permitHold e <;> simp [decideNext,ht,hs,hp]

end RescueRefinement501
