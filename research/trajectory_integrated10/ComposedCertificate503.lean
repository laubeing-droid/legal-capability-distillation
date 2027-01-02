import Closure19
import SharedPermitDelta
import TraceResources

namespace ComposedCertificate503
open Spine19 GroupF19 GroupE19 Closure19

-- Each finite local field is checked on the actual history, actual DAG output,
-- actual menu and actual independent terminal verifier.
def stepCheck {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (inp : Clocked.Input f) (ts : T) (pubLog : List (Nat×Int)) (remAfter : Nat) : Bool :=
  let cut := derivedCutRepAt19 sys inp pubLog
  let menu := derivedLegalMenuAt19 sys inp ts
  let viable := derivedViableMenuAt19 sys inp ts remAfter
  inBitRange19 cut &&
    (match evalMultiArrayChecked19 sys.sharedDAG19 cut.coords.toArray with
      | none=> false
      | some out =>
        decide (cut.coords.toArray.size=sys.arch.numInputs) &&
        allActionHeadsInBounds19 sys out &&
        menu.all (fun act=>decide (iabs (derivedHeadScore19 sys out act-sys.muArchAtOf inp pubLog act)≤
            GroupB19.layerErrorBudget19 sys.layerSens sys.layerDeltas))) &&
    !menu.isEmpty &&
    menu.all (fun b=>decide (b∈viable) ||
      viable.any (fun a=>decide (sys.deltaMargin≤sys.muStarAtOf inp ts pubLog a-sys.muStarAtOf inp ts pubLog b))) &&
    menu.all (fun act=>decide (iabs (sys.muArchAtOf inp pubLog act-sys.muStarAtOf inp ts pubLog act)≤sys.epsUnreal))

theorem step_check_sound {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (inp : Clocked.Input f) (ts : T) (log : List (Nat×Int)) (remAfter : Nat)
    (h : stepCheck sys inp ts log remAfter=true) :
    StepInBoxMargin19 sys inp ts log remAfter := by
  unfold stepCheck at h
  dsimp only at h
  simp only [Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq,List.any_eq_true] at h
  rcases h with ⟨⟨⟨⟨hb,ha⟩,hm⟩,hsep⟩,hu⟩
  refine ⟨hb,?_,?_,?_,hu⟩
  · cases he : evalMultiArrayChecked19 sys.sharedDAG19 (derivedCutRepAt19 sys inp log).coords.toArray with
    | none => simp [he] at ha
    | some out =>
      simp only [he,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at ha
      exact ⟨out,rfl,ha.1.1,ha.1.2,ha.2⟩
  · simpa using hm
  · intro b hb hn
    rcases hsep b hb with hv|h
    · exact (hn hv).elim
    · exact h

def fallbackCheck {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (w : World19 f) (sInit : State19 f) : List Nat→State19 f→T→Nat→List (Nat×Int)→Bool
  | [],s,ts,_,log =>
    let st := finalizeTerminalState19 s 9 []
    derivedTerminalAccept19 sys sInit st log (stampFormalArtifact19 sInit (sys.buildArtifactOf st ts log #[]))
  | _::rs,s,ts,cur,log =>
    let spec := sys.trueTaskSpecOf sInit.1
    let a := sys.nativeSolver19 sInit.1 ts log
    let r := w.receipts cur
    decide (a∈sInit.2.authorityMask) && spec.stepLegal ts a &&
    GroupF19.receiptBindingValid19 s (sys.authExpiryOf sInit.1) (mkStepIncomingReceipt19 sys s cur r) &&
    fallbackCheck sys w sInit rs (applyObligationStepState19 s rs a r) (spec.transition ts a r)
      (cur+1) (log++[(a,r)])

theorem fallback_check_sound {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (w : World19 f) (sInit : State19 f) (rem : List Nat) (s : State19 f) (ts : T)
    (cur : Nat) (log : List (Nat×Int))
    (h : fallbackCheck sys w sInit rem s ts cur log=true) :
    FallbackStepsSucceed19 sys w sInit rem s ts cur log := by
  induction rem generalizing s ts cur log with
  | nil => exact h
  | cons ob rs ih =>
    simp only [fallbackCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨h.1.1.1,h.1.1.2,h.1.2,ih _ _ _ _ h.2⟩

def primaryCheck {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (w : World19 f) (sInit : State19 f) :
    List Nat→State19 f→T→Nat→List (Nat×Int)→Array Int→Bool
  | [],s,ts,_,log,out =>
    let st:=finalizeTerminalState19 s 9 []
    derivedTerminalAccept19 sys sInit st log (stampFormalArtifact19 sInit (sys.buildArtifactOf st ts log out))
  | _::rs,s,ts,cur,log,_ =>
    let spec := sys.trueTaskSpecOf sInit.1
    let r:=w.receipts cur
    stepCheck sys sInit.1 ts log rs.length &&
    GroupF19.receiptBindingValid19 s (sys.authExpiryOf sInit.1) (mkStepIncomingReceipt19 sys s cur r) &&
    decide (r∈spec.admissibleReceipts) &&
    match derivedCheckedArrayOutAt19 sys sInit.1 log with
    | none=>false
    | some out=>
      (derivedViableMenuAt19 sys sInit.1 ts rs.length).all (fun a=>
        primaryCheck sys w sInit rs (applyObligationStepState19 s rs a r)
          (spec.transition ts a r) (cur+1) (log++[(a,r)]) out)

theorem primary_check_sound {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (w : World19 f) (sInit : State19 f) (rem : List Nat) (s : State19 f) (ts : T)
    (cur : Nat) (log : List (Nat×Int)) (out : Array Int)
    (h : primaryCheck sys w sInit rem s ts cur log out=true) :
    PrimaryStepsSucceed19 sys w sInit rem s ts cur log out := by
  induction rem generalizing s ts cur log out with
  | nil => exact h
  | cons ob rs ih =>
    simp only [primaryCheck,Bool.and_eq_true,decide_eq_true_eq] at h
    refine ⟨step_check_sound _ _ _ _ _ h.1.1.1,h.1.1.2,h.1.2,?_⟩
    intro o ho a ha
    have hc := h.2
    rw [ho] at hc
    exact ih _ _ _ _ _ (List.all_eq_true.1 hc a ha)

def recoveryCheck {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (w : World19 f) (sInit : State19 f) :
    List Nat→State19 f→T→Nat→List (Nat×Int)→Array Int→Bool
  | [],s,ts,cur,log,out =>
    let st:=finalizeTerminalState19 s 9 []
    derivedTerminalAccept19 sys sInit st log (stampFormalArtifact19 sInit (sys.buildArtifactOf st ts log out)) ||
      fallbackCheck sys w sInit [] (latchFallbackState19 s) ts cur log
  | ob::rs,s,ts,cur,log,_ =>
    let spec := sys.trueTaskSpecOf sInit.1
    let r:=w.receipts cur
    match derivedCheckedArrayOutAt19 sys sInit.1 log with
    | none=>fallbackCheck sys w sInit (ob::rs) (latchFallbackState19 s) ts cur log
    | some out =>
      if allActionHeadsInBounds19 sys out then
        match derivedLegalMenuAt19 sys sInit.1 ts with
        | [] => fallbackCheck sys w sInit (ob::rs) (latchFallbackState19 s) ts cur log
        | a0::as =>
          let a:=argmaxMenu19 (derivedHeadScore19 sys out) a0 as
          let sn:=applyObligationStepState19 s rs a r
          let tn:=spec.transition ts a r
          let ln:=log++[(a,r)]
          GroupF19.receiptBindingValid19 s (sys.authExpiryOf sInit.1) (mkStepIncomingReceipt19 sys s cur r) &&
          if decide (r∈spec.admissibleReceipts) then
            recoveryCheck sys w sInit rs sn tn (cur+1) ln out
          else
            let sr:=if 0<sn.2.repairRemaining then consumeRepairBudgetState19 sn else sn
            fallbackCheck sys w sInit rs (latchFallbackState19 sr) tn (cur+1) ln
      else fallbackCheck sys w sInit (ob::rs) (latchFallbackState19 s) ts cur log

theorem recovery_check_sound {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (w : World19 f) (sInit : State19 f) (rem : List Nat) (s : State19 f) (ts : T)
    (cur : Nat) (log : List (Nat×Int)) (out : Array Int)
    (h : recoveryCheck sys w sInit rem s ts cur log out=true) :
    PrimaryOrFallbackSucceeds19 sys w sInit rem s ts cur log out := by
  induction rem generalizing s ts cur log out with
  | nil =>
    simp only [recoveryCheck,Bool.or_eq_true] at h
    rcases h with h|h
    · exact Or.inl h
    · exact Or.inr (fallback_check_sound _ _ _ _ _ _ _ _ h)
  | cons ob rs ih =>
    unfold recoveryCheck at h
    dsimp only at h
    cases he : derivedCheckedArrayOutAt19 sys sInit.1 log with
    | none =>
      exact Or.inl ⟨Or.inl he,fallback_check_sound _ _ _ _ _ _ _ _ (by simpa [he] using h)⟩
    | some arr =>
      by_cases hb : allActionHeadsInBounds19 sys arr=true
      · cases hm : derivedLegalMenuAt19 sys sInit.1 ts with
        | nil =>
          exact Or.inl ⟨Or.inr ⟨arr,he,Or.inr hm⟩,fallback_check_sound _ _ _ _ _ _ _ _ (by simpa [he,hb,hm] using h)⟩
        | cons a0 as =>
          apply Or.inr
          simp only [he,hb,if_true,hm,Bool.and_eq_true] at h
          refine ⟨arr,a0,as,he,hb,hm,h.1,?_⟩
          dsimp only
          by_cases hr : w.receipts cur ∈ (sys.trueTaskSpecOf sInit.1).admissibleReceipts
          · simp [hr] at h
            simp only [decide_eq_true hr,if_true]
            exact ih _ _ _ _ _ h.2
          · simp [hr] at h
            simp only [decide_eq_false hr]
            exact fallback_check_sound _ _ _ _ _ _ _ _ h.2
      · have hf : allActionHeadsInBounds19 sys arr=false := Bool.eq_false_iff.2 hb
        exact Or.inl ⟨Or.inr ⟨arr,he,Or.inl hf⟩,fallback_check_sound _ _ _ _ _ _ _ _ (by simpa [he,hf] using h)⟩

def caseCheck {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T) (w : World19 f) : Bool :=
  match derivedDetStatus19 sys w.xObs with
  | .determined _ _ =>
    let s := derivedInitState19 sys w.xObs
    let rem := s.2.openObligations
    let ts := sys.initTaskStateOf w.xObs
    decide (rem.length≤sys.arch.stepsK) &&
      ((decide (0<rem.length) && primaryCheck sys w s rem s ts 0 [] #[]) ||
        recoveryCheck sys w s rem s ts 0 [] #[])
  | _=>true

theorem case_check_sound {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T) (w : World19 f)
    (h : caseCheck sys w=true) :
    SolvableInBoxCase19 sys w ∨ FallbackRecoverableCase19 sys w ∨ UndeterminedHoldCase19 sys w := by
  cases hd : derivedDetStatus19 sys w.xObs with
  | determined facts claims =>
    simp only [caseCheck,hd,Bool.and_eq_true,decide_eq_true_eq,Bool.or_eq_true] at h
    rcases h with ⟨hlen,hprim|hfb⟩
    · exact Or.inl ⟨⟨facts,claims,hd⟩,hprim.1,hlen,primary_check_sound _ _ _ _ _ _ _ _ _ hprim.2⟩
    · exact Or.inr (Or.inl ⟨⟨facts,claims,hd⟩,hlen,recovery_check_sound _ _ _ _ _ _ _ _ _ hfb⟩)
  | missingRequired keys => exact Or.inr (Or.inr (by intro a b; simp [hd]))
  | conflictUnresolved key a b => exact Or.inr (Or.inr (by intro a b; simp [hd]))
  | openExtensionHold rawCode => exact Or.inr (Or.inr (by intro a b; simp [hd]))
  | temporalInapplicable x y => exact Or.inr (Or.inr (by intro a b; simp [hd]))

-- Actual finite per-resource and structural fields, from old certificate.
def resourceFields {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T) (batch : List (World19 f)) (fbPenaltyTicks holdOverheadTicks : Nat) : Prop :=
  (GroupE19.DAGWeightsAndBoxesFitBitWidth19 sys.arch.candBitWidth sys.arch.fanInBits
        sys.sharedDAG19 = true) ∧
  (GroupE19.TrunkFitsGrammarArch19 sys.arch sys.gTrunk) ∧
  (sys.activeGrammarRows.length = sys.arch.activeRows) ∧
  (sys.grammarParentIds.length = sys.arch.outDim) ∧
  (∀ r ∈ sys.activeGrammarRows, r.2.length = sys.arch.outDim) ∧
  (0 < sys.arch.stepsK) ∧
  (sys.arch.activeRows < sys.arch.vocabTotal) ∧
  (0 < sys.arch.outDim) ∧
  (sys.arch.outDim ≤ 2 ^ sys.arch.fanInBits) ∧
  (sys.arch.outDim ≤ 2 ^ sys.arch.lnDimBits) ∧
  (sys.arch.prunedBodyMAC ≤ sys.arch.bodyMAC) ∧
  (sys.arch.prunedBodyWords ≤ sys.arch.bodyWeightWords) ∧
  (sys.arch.candBitWidth ≤ sys.arch.natBitWidth) ∧
  (0 < sys.arch.candWordBytes) ∧
  (sys.arch.candWordBytes ≤ sys.arch.natWordBytes) ∧
  (0 < sys.band.natBitMin) ∧
  (sys.band.candFastMemMax ≤ sys.band.candDramMemMax) ∧
  (0 < sys.gammaNum) ∧
  (sys.gammaNum ≤ sys.gammaDen) ∧
  (sys.gammaNum * sys.band.candBitMax ≤ sys.gammaDen * sys.band.natBitMin) ∧
  (0 < sys.perItemGain) ∧
  (leCostVec19 sys.primaryCaseCostUB19 (GroupE19.candUBFromGrammarArch19 sys.arch)) ∧
  (let wCandSq := sys.arch.candBitWidth * sys.arch.candBitWidth
      let wNatSq := sys.arch.natBitWidth * sys.arch.natBitWidth
      let retU := GroupE19.retainedStepUnits19 sys.arch
      let elimU := GroupE19.eliminatedStepUnits19 sys.arch
      let addedBits := sys.arch.stepsK * GroupE19.addedStepBitOps19 sys.arch +
        sys.arch.condFallbackBitOps
      let candV := GroupE19.candUBFromGrammarArch19 sys.arch
      let lutUnit := GroupE19.effLutMemUnit19 sys.band.fastCapBytes candV.lutBytes
        sys.band.candFastMemMax sys.band.candDramMemMax
      let sysOverTicks := sys.band.candDramMemMax * candV.memBytes + lutUnit * candV.lutBytes +
        sys.band.certMax * candV.certOps + sys.band.dispatchMax +
        sys.arch.candFallbackRescueCalls * sys.band.rescueMax
      let isaLossTerm := (sys.gammaDen - sys.gammaNum) *
        (sys.band.natBitMin * (sys.arch.stepsK * (retU * wCandSq)))
      isaLossTerm + sys.gammaDen * (sys.band.natBitMin * addedBits) +
        sys.gammaNum * (sysOverTicks + sys.perItemGain) ≤
        sys.gammaNum * (sys.band.natBitMin * (sys.arch.stepsK * (retU * (wNatSq - wCandSq)) +
          sys.arch.stepsK * (elimU * wCandSq)))) ∧
  (costVecCandModelTicksUB19 sys.band sys.primaryCaseCostUB19 + sys.perItemGain ≤
        costVecNatModelTicksLB19 sys.band sys.nativeCaseCostLB19) ∧
  (costVecCandModelTicksUB19 sys.band sys.fallbackFullCaseCostUB19 ≤
        costVecNatModelTicksLB19 sys.band sys.nativeCaseCostLB19 + fbPenaltyTicks) ∧
  (costVecCandModelTicksUB19 sys.band sys.holdInspectionCost19 ≤
        costVecNatModelTicksLB19 sys.band sys.holdInspectionCost19 + holdOverheadTicks) ∧
  (sys.offlineModelTicksUB19 +
        GroupF19.countFb19 (runBatchRecords19 sys batch) * fbPenaltyTicks +
        GroupF19.countHold19 (runBatchRecords19 sys batch) * holdOverheadTicks <
      GroupF19.countPrim19 (runBatchRecords19 sys batch) * sys.perItemGain) ∧
  (sys.arch.buildPeakBytes ≤ sys.ramCapBytes) ∧
  ((GroupE19.candOffFromGrammarArch19 sys.arch).assetBytes +
        (GroupE19.candUBFromGrammarArch19 sys.arch).lutBytes +
        sys.arch.runLiveWords * sys.arch.candWordBytes ≤ sys.ramCapBytes) ∧
  (sys.arch.fastLiveWords * sys.arch.candWordBytes ≤ sys.band.fastCapBytes)

local instance resourceDecidableCost (a b : CostVec19) : Decidable (leCostVec19 a b) := by
  unfold leCostVec19
  infer_instance
local instance resourceDecidableTrunk (a : GrammarDotArch19) (g : MultiDAG19) : Decidable (TrunkFitsGrammarArch19 a g) := by
  unfold TrunkFitsGrammarArch19
  infer_instance

local instance resourceFieldsDecidable {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (batch : List (World19 f)) (fb hold : Nat) : Decidable (resourceFields sys batch fb hold) := by
  unfold resourceFields
  infer_instance

def resourceCheck {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (batch : List (World19 f)) (fb hold : Nat) : Bool := decide (resourceFields sys batch fb hold)

theorem resource_check_sound {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (batch : List (World19 f)) (fb hold : Nat) (h : resourceCheck sys batch fb hold=true) :
    BoundResourcePremises19 sys batch fb hold := by
  have hh : resourceFields sys batch fb hold := of_decide_eq_true h
  unfold resourceFields at hh
  rcases hh with ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29⟩
  exact ⟨h0,h1,h2,h3,h4,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,h16,h17,h18,h19,h20,h21,h22,h23,h24,h25,h26,h27,h28,h29⟩

def boundCheck {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (batch : List (World19 f)) (fb hold : Nat) : Bool :=
  decide (0<batch.length) &&
  decide (2*(sys.epsUnreal+GroupB19.layerErrorBudget19 sys.layerSens sys.layerDeltas)<sys.deltaMargin) &&
  batch.all (caseCheck sys) && resourceCheck sys batch fb hold

theorem actual_composed_certificate {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (batch : List (World19 f)) (fb hold : Nat) (h : boundCheck sys batch fb hold=true) :
    EndToEndBoundCertificate19 sys batch := by
  simp only [boundCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  exact endToEndJoint sys batch fb hold h.1.1.1 h.1.1.2
    (fun w hw=>case_check_sound sys w (h.1.2 w hw)) (resource_check_sound sys batch fb hold h.2)

-- Separate typed concurrency ledger is actually bound to the same case run:
-- executor supplies its action code projection and frozen scope/permit books.
-- No bare theorem of six properties is assumed.
structure LinkedTrace where
  matter : Nat
  version : Nat
  scope : SharedPermitDelta.Scope
  books : SharedPermitDelta.Books
  initial : SharedPermitDelta.Joint
  events : List SharedPermitDelta.Action
  actionCode : SharedPermitDelta.Action→Nat
  charges : SharedPermitDelta.Action→TraceResources.Axis→Nat

def linkedCheck {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (w : World19 f) (l : LinkedTrace) : Bool :=
  let s0:=derivedInitState19 sys w.xObs
  let runRec:=runBoundSystem19 sys w
  decide (l.matter=s0.2.matterId) && decide (l.version=s0.2.matterVersion) &&
  decide (l.initial.remaining=s0.2.repairRemaining) &&
  decide (l.events.map l.actionCode=runRec.executedActions) &&
  (SharedPermitDelta.checkedRun l.scope l.books l.initial l.events).remainingActions.isEmpty

theorem checked_parallel_trace_complete (sc : SharedPermitDelta.Scope) (books : SharedPermitDelta.Books)
    (s : SharedPermitDelta.Joint) (xs : List SharedPermitDelta.Action)
    (h : (SharedPermitDelta.checkedRun sc books s xs).remainingActions=[]) :
    SharedPermitDelta.valid sc books s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons a as ih =>
    by_cases hr : SharedPermitDelta.ready sc books s a
    · exact ⟨hr,ih (SharedPermitDelta.step books s a) (by simpa [SharedPermitDelta.checkedRun,hr] using h)⟩
    · simp [SharedPermitDelta.checkedRun,hr] at h

theorem linked_trace_sound {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (w : World19 f) (l : LinkedTrace) (h : linkedCheck sys w l=true) :
    l.matter=(derivedInitState19 sys w.xObs).2.matterId ∧
    l.version=(derivedInitState19 sys w.xObs).2.matterVersion ∧
    l.events.map l.actionCode=(runBoundSystem19 sys w).executedActions ∧
    SharedPermitDelta.valid l.scope l.books l.initial l.events ∧
    (∀ k,SharedPermitDelta.protect l.scope k→
      (SharedPermitDelta.run l.books l.initial l.events).mem k=l.initial.mem k) ∧
    TraceResources.total .rescues (TraceResources.actionEvents l.charges l.events) +
      (SharedPermitDelta.run l.books l.initial l.events).remaining=
      (derivedInitState19 sys w.xObs).2.repairRemaining := by
  simp only [linkedCheck,Bool.and_eq_true,decide_eq_true_eq,List.isEmpty_iff] at h
  rcases h with ⟨⟨⟨⟨hm,hv⟩,hr⟩,ha⟩,hc⟩
  have hc' : (SharedPermitDelta.checkedRun l.scope l.books l.initial l.events).remainingActions=[] := by simpa using hc
  have hv' := checked_parallel_trace_complete _ _ _ _ hc'
  refine ⟨hm,hv,ha,hv',?_,?_⟩
  · intro k hk
    exact SharedPermitDelta.whole_protected l.scope l.books l.initial l.events k hv' hk
  · rw [←hr]
    exact TraceResources.actual_joint_trace_rescue_bound l.scope l.books l.initial l.events l.charges hv'

def completeCheck {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (batch : List (World19 f)) (fb hold : Nat) (links : World19 f→LinkedTrace) : Bool :=
  boundCheck sys batch fb hold && batch.all (fun w=>linkedCheck sys w (links w))

theorem checked_joint_with_parallel_frame {f : Origin.Image} {T : Type} (sys : BoundUnifiedSystem19 f T)
    (batch : List (World19 f)) (fb hold : Nat) (links : World19 f→LinkedTrace)
    (h : completeCheck sys batch fb hold links=true) :
    EndToEndBoundCertificate19 sys batch ∧
    ∀ w∈batch, let l:=links w
      l.events.map l.actionCode=(runBoundSystem19 sys w).executedActions ∧
      SharedPermitDelta.valid l.scope l.books l.initial l.events ∧
      (∀ k, SharedPermitDelta.protect l.scope k→
        (SharedPermitDelta.run l.books l.initial l.events).mem k=l.initial.mem k) ∧
      TraceResources.total .rescues (TraceResources.actionEvents l.charges l.events) +
        (SharedPermitDelta.run l.books l.initial l.events).remaining=
        (derivedInitState19 sys w.xObs).2.repairRemaining := by
  simp only [completeCheck,Bool.and_eq_true,List.all_eq_true] at h
  exact ⟨actual_composed_certificate sys batch fb hold h.1,fun w hw=>(linked_trace_sound sys w (links w) (h.2 w hw)).2.2⟩

end ComposedCertificate503
