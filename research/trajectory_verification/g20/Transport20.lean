import Closure19

namespace Transport20
open Spine19

/-! ## 1. Operation- & Parameter-Bound Receipt Protocol, Same-Cursor Collision Refutation & Upgraded Transport Obligations -/

/-- Outbound dispatch record binding a unique monotonic `dispatchUid`, the actual authorized
    `actionCode`, and the full integer `paramDigest` to `(matterId, matterVersion, runId, cursorStep)`. -/
structure DispatchRecord20 where
  dispatchUid   : Nat
  actionCode    : Nat
  paramDigest   : List Int
  matterId      : Nat
  matterVersion : Nat
  runId         : Nat
  cursorStep    : Nat
  deriving DecidableEq

/-- Incoming wire receipt carrying explicit cryptographic confirmation of `replyDispatchUid`,
    `confirmedActionCode`, and `confirmedParamDigest` alongside the Stage-7 matter/clock envelope. -/
structure WireBoundReceipt20 where
  replyDispatchUid     : Nat
  confirmedActionCode  : Nat
  confirmedParamDigest : List Int
  matterId             : Nat
  matterVersion        : Nat
  runId                : Nat
  stamp                : Panel.Stamp
  authActive           : Bool
  obsTime              : Int
  payload              : Int
  sigValid             : Bool
  deriving DecidableEq

/-- Forgets operation/parameter/UID confirmation down to the cursor-only `GroupF19.IncomingReceipt19`
    envelope used in `Closure19`. -/
def WireBoundReceipt20.toIncoming19 (r : WireBoundReceipt20) : GroupF19.IncomingReceipt19 where
  matterId      := r.matterId
  matterVersion := r.matterVersion
  runId         := r.runId
  stamp         := r.stamp
  authActive    := r.authActive
  obsTime       := r.obsTime
  payload       := r.payload

/-- Fine-grained verdict of online operation- & parameter-bound receipt verification. -/
inductive ReceiptCheckVerdict20 where
  | accepted (payload : Int)
  | rejectedSignatureInvalid (expectedUid : Nat)
  | rejectedEnvelopeStaleOrMatterMismatch (expectedUid : Nat)
  | rejectedDispatchUidMismatch (expectedUid gotUid : Nat)
  | rejectedOperationMismatch (expectedAct gotAct : Nat)
  | rejectedParamDigestMismatch (expectedParams gotParams : List Int)
  deriving DecidableEq

def ReceiptCheckVerdict20.isAccepted : ReceiptCheckVerdict20 → Bool
  | .accepted _ => true
  | _ => false

/-- Online operation- & parameter-bound receipt verifier:
    1. Enforces physical channel signature validity `rcpt.sigValid = true`;
    2. Enforces `GroupF19.receiptBindingValid19` AND active matter/version/run alignment of `disp`;
    3. Enforces exact 1-to-1 equality on `dispatchUid`, `actionCode`, and `paramDigest`. -/
def verifyOperationBoundReceipt20 {f : Origin.Image}
    (disp : DispatchRecord20) (s : State19 f) (authExpiry : Int)
    (rcpt : WireBoundReceipt20) : ReceiptCheckVerdict20 :=
  if rcpt.sigValid = false then
    .rejectedSignatureInvalid disp.dispatchUid
  else if GroupF19.receiptBindingValid19 s authExpiry rcpt.toIncoming19 = false then
    .rejectedEnvelopeStaleOrMatterMismatch disp.dispatchUid
  else if ¬ (disp.matterId = s.2.matterId ∧
             disp.matterVersion = s.2.matterVersion ∧
             disp.runId = s.2.runId) then
    .rejectedEnvelopeStaleOrMatterMismatch disp.dispatchUid
  else if rcpt.replyDispatchUid ≠ disp.dispatchUid then
    .rejectedDispatchUidMismatch disp.dispatchUid rcpt.replyDispatchUid
  else if rcpt.confirmedActionCode ≠ disp.actionCode then
    .rejectedOperationMismatch disp.actionCode rcpt.confirmedActionCode
  else if rcpt.confirmedParamDigest ≠ disp.paramDigest then
    .rejectedParamDigestMismatch disp.paramDigest rcpt.confirmedParamDigest
  else
    .accepted rcpt.payload

/-- Guarded single-step executor outcome under operation-bound receipt verification:
    advances `(State19 f, TaskState)` if and only if `verifyOperationBoundReceipt20` returns
    `.accepted payload`; on ANY signature, envelope, UID, operation, or parameter mismatch, leaves
    both states un-advanced, withholds formal artifact release (`none`), records `disp` in
    `unverifiedDispatches`, and populates a non-empty human reconciliation `workChecklist`. -/
structure OperationBoundStepOutcome20 (f : Origin.Image) (TaskState : Type) where
  accepted             : Bool
  verdict              : ReceiptCheckVerdict20
  nextState            : State19 f
  nextTaskState        : TaskState
  releasedArtifact     : Option GroupF19.Artifact19
  unverifiedDispatches : List DispatchRecord20
  workChecklist        : List Nat
  deriving DecidableEq

def applyOperationBoundReceiptStep20 {f : Origin.Image} {TaskState : Type}
    (onValidState : State19 f → Int → State19 f)
    (onValidTask : TaskState → Nat → Int → TaskState)
    (disp : DispatchRecord20)
    (s : State19 f) (ts : TaskState) (authExpiry : Int)
    (prevUnverified : List DispatchRecord20) (pendingObligations : List Nat)
    (rcpt : WireBoundReceipt20) : OperationBoundStepOutcome20 f TaskState :=
  let v := verifyOperationBoundReceipt20 disp s authExpiry rcpt
  match v with
  | .accepted payload =>
    { accepted             := true
      verdict              := v
      nextState            := onValidState s payload
      nextTaskState        := onValidTask ts disp.actionCode payload
      releasedArtifact     := none
      unverifiedDispatches := prevUnverified
      workChecklist        := pendingObligations }
  | _ =>
    { accepted             := false
      verdict              := v
      nextState            := s
      nextTaskState        := ts
      releasedArtifact     := none
      unverifiedDispatches := disp :: prevUnverified
      workChecklist        := disp.dispatchUid :: pendingObligations }

/-- Necessary and sufficient (`↔`) soundness characterization for `verifyOperationBoundReceipt20`. -/
theorem verifyOperationBoundReceipt20_accepted_iff {f : Origin.Image}
    (disp : DispatchRecord20) (s : State19 f) (authExpiry : Int)
    (rcpt : WireBoundReceipt20) (payload : Int) :
    verifyOperationBoundReceipt20 disp s authExpiry rcpt = .accepted payload ↔
      (payload = rcpt.payload ∧
       rcpt.sigValid = true ∧
       GroupF19.receiptBindingValid19 s authExpiry rcpt.toIncoming19 = true ∧
       disp.matterId = s.2.matterId ∧
       disp.matterVersion = s.2.matterVersion ∧
       disp.runId = s.2.runId ∧
       rcpt.replyDispatchUid = disp.dispatchUid ∧
       rcpt.confirmedActionCode = disp.actionCode ∧
       rcpt.confirmedParamDigest = disp.paramDigest) := by
  unfold verifyOperationBoundReceipt20
  constructor
  · intro hAcc
    by_cases hSig : rcpt.sigValid = false
    · rw [if_pos hSig] at hAcc; cases hAcc
    · rw [if_neg hSig] at hAcc
      have hSigT : rcpt.sigValid = true := by
        cases hB : rcpt.sigValid
        · exact False.elim (hSig hB)
        · rfl
      by_cases hEnv : GroupF19.receiptBindingValid19 s authExpiry rcpt.toIncoming19 = false
      · rw [if_pos hEnv] at hAcc; cases hAcc
      · rw [if_neg hEnv] at hAcc
        have hEnvT : GroupF19.receiptBindingValid19 s authExpiry rcpt.toIncoming19 = true := by
          cases hB : GroupF19.receiptBindingValid19 s authExpiry rcpt.toIncoming19
          · exact False.elim (hEnv hB)
          · rfl
        by_cases hMat : ¬ (disp.matterId = s.2.matterId ∧
                           disp.matterVersion = s.2.matterVersion ∧
                           disp.runId = s.2.runId)
        · rw [if_pos hMat] at hAcc; cases hAcc
        · rw [if_neg hMat] at hAcc
          have hMatOk : disp.matterId = s.2.matterId ∧
                        disp.matterVersion = s.2.matterVersion ∧
                        disp.runId = s.2.runId := by
            by_cases hm : disp.matterId = s.2.matterId ∧
                          disp.matterVersion = s.2.matterVersion ∧
                          disp.runId = s.2.runId
            · exact hm
            · exact False.elim (hMat hm)
          by_cases hUid : rcpt.replyDispatchUid ≠ disp.dispatchUid
          · rw [if_pos hUid] at hAcc; cases hAcc
          · rw [if_neg hUid] at hAcc
            have hUidEq : rcpt.replyDispatchUid = disp.dispatchUid := by omega
            by_cases hAct : rcpt.confirmedActionCode ≠ disp.actionCode
            · rw [if_pos hAct] at hAcc; cases hAcc
            · rw [if_neg hAct] at hAcc
              have hActEq : rcpt.confirmedActionCode = disp.actionCode := by omega
              by_cases hPar : rcpt.confirmedParamDigest ≠ disp.paramDigest
              · rw [if_pos hPar] at hAcc; cases hAcc
              · rw [if_neg hPar] at hAcc
                have hParEq : rcpt.confirmedParamDigest = disp.paramDigest := by
                  by_cases hp : rcpt.confirmedParamDigest = disp.paramDigest
                  · exact hp
                  · exact False.elim (hPar hp)
                have hPay : rcpt.payload = payload := by
                  cases hAcc; rfl
                exact ⟨hPay.symm, hSigT, hEnvT, hMatOk.1, hMatOk.2.1, hMatOk.2.2,
                       hUidEq, hActEq, hParEq⟩
  · rintro ⟨rfl, hSigT, hEnvT, hM1, hM2, hM3, hUidEq, hActEq, hParEq⟩
    have hSigNotF : ¬ (rcpt.sigValid = false) := by rw [hSigT]; intro h; cases h
    have hEnvNotF : ¬ (GroupF19.receiptBindingValid19 s authExpiry rcpt.toIncoming19 = false) := by
      rw [hEnvT]; intro h; cases h
    have hMatNot : ¬ ¬ (disp.matterId = s.2.matterId ∧
                        disp.matterVersion = s.2.matterVersion ∧
                        disp.runId = s.2.runId) := fun h => h ⟨hM1, hM2, hM3⟩
    have hUidNot : ¬ (rcpt.replyDispatchUid ≠ disp.dispatchUid) := fun h => h hUidEq
    have hActNot : ¬ (rcpt.confirmedActionCode ≠ disp.actionCode) := fun h => h hActEq
    have hParNot : ¬ (rcpt.confirmedParamDigest ≠ disp.paramDigest) := fun h => h hParEq
    rw [if_neg hSigNotF, if_neg hEnvNotF, if_neg hMatNot,
        if_neg hUidNot, if_neg hActNot, if_neg hParNot]

/-- Mismatched `dispatchUid`, `actionCode`, `paramDigest`, or invalid signature is deterministically
    rejected, never advances `State19` or `TaskState`, withholds `releasedArtifact = none`, logs
    `disp` in `unverifiedDispatches`, and flags non-empty human reconciliation `workChecklist`. -/
theorem mismatchedOperationOrParamReceiptRejected20 {f : Origin.Image} {TaskState : Type}
    (onValidState : State19 f → Int → State19 f)
    (onValidTask : TaskState → Nat → Int → TaskState)
    (disp : DispatchRecord20)
    (s : State19 f) (ts : TaskState) (authExpiry : Int)
    (prevUnverified : List DispatchRecord20) (pendingObligations : List Nat)
    (rcpt : WireBoundReceipt20)
    (hMismatch :
      rcpt.sigValid = false ∨
      rcpt.replyDispatchUid ≠ disp.dispatchUid ∨
      rcpt.confirmedActionCode ≠ disp.actionCode ∨
      rcpt.confirmedParamDigest ≠ disp.paramDigest) :
    let out := applyOperationBoundReceiptStep20 onValidState onValidTask disp
      s ts authExpiry prevUnverified pendingObligations rcpt
    (∀ payload : Int, verifyOperationBoundReceipt20 disp s authExpiry rcpt ≠ .accepted payload) ∧
    out.accepted = false ∧
    out.nextState = s ∧
    out.nextTaskState = ts ∧
    out.releasedArtifact = none ∧
    disp ∈ out.unverifiedDispatches ∧
    out.workChecklist ≠ [] := by
  have hNoAcc : ∀ payload : Int,
      verifyOperationBoundReceipt20 disp s authExpiry rcpt ≠ .accepted payload := by
    intro payload hAcc
    have hUnpack := (verifyOperationBoundReceipt20_accepted_iff disp s authExpiry rcpt payload).mp hAcc
    rcases hMismatch with hSigF | hUidNe | hActNe | hParNe
    · rw [hUnpack.2.1] at hSigF; cases hSigF
    · exact hUidNe hUnpack.2.2.2.2.2.2.1
    · exact hActNe hUnpack.2.2.2.2.2.2.2.1
    · exact hParNe hUnpack.2.2.2.2.2.2.2.2
  dsimp only
  refine ⟨hNoAcc, ?_⟩
  unfold applyOperationBoundReceiptStep20
  dsimp only
  cases hV : verifyOperationBoundReceipt20 disp s authExpiry rcpt with
  | accepted payload =>
    exact False.elim (hNoAcc payload hV)
  | rejectedSignatureInvalid _ =>
    exact ⟨rfl, rfl, rfl, rfl, List.mem_cons.mpr (Or.inl rfl), (fun h => by cases h)⟩
  | rejectedEnvelopeStaleOrMatterMismatch _ =>
    exact ⟨rfl, rfl, rfl, rfl, List.mem_cons.mpr (Or.inl rfl), (fun h => by cases h)⟩
  | rejectedDispatchUidMismatch _ _ =>
    exact ⟨rfl, rfl, rfl, rfl, List.mem_cons.mpr (Or.inl rfl), (fun h => by cases h)⟩
  | rejectedOperationMismatch _ _ =>
    exact ⟨rfl, rfl, rfl, rfl, List.mem_cons.mpr (Or.inl rfl), (fun h => by cases h)⟩
  | rejectedParamDigestMismatch _ _ =>
    exact ⟨rfl, rfl, rfl, rfl, List.mem_cons.mpr (Or.inl rfl), (fun h => by cases h)⟩

/-- General structural blindness theorem on `Closure19.ExternalReceiptTransportObligations19`:
    any two bound systems `sysA, sysB` sharing `matterIdOf`, `matterVersionOf`, `receiptMetaOf`,
    initial `runId`, and cursor count `receiptsConsumed` satisfy the exact same `Closure19`
    transport obligations on every `trAudit` — even when `sysA` and `sysB` dispatch completely
    different operations and parameters at the same cursor! -/
theorem externalReceiptTransport19_blind_to_operation20 {f : Origin.Image} {TaskState : Type}
    (sysA sysB : Closure19.BoundUnifiedSystem19 f TaskState)
    (batch : List (World19 f))
    (hMatter : ∀ w ∈ batch, sysA.matterIdOf w.xObs = sysB.matterIdOf w.xObs)
    (hVer : ∀ w ∈ batch, sysA.matterVersionOf w.xObs = sysB.matterVersionOf w.xObs)
    (hMeta : ∀ w ∈ batch, ∀ curT : Nat,
      sysA.receiptMetaOf w.xObs curT (w.receipts curT) =
        sysB.receiptMetaOf w.xObs curT (w.receipts curT))
    (hRunId : ∀ w ∈ batch,
      (Closure19.derivedInitState19 sysA w.xObs).2.runId =
        (Closure19.derivedInitState19 sysB w.xObs).2.runId)
    (hConsumed : ∀ w ∈ batch,
      (Closure19.runBoundSystem19 sysA w).receiptsConsumed =
        (Closure19.runBoundSystem19 sysB w).receiptsConsumed) :
    ∀ trAudit : Closure19.ReceiptTransportAudit19 f,
      Closure19.ExternalReceiptTransportObligations19 sysA batch trAudit ↔
        Closure19.ExternalReceiptTransportObligations19 sysB batch trAudit := by
  intro trAudit
  constructor
  · intro hA
    refine
      { empiricalTransportLayerTagged := hA.empiricalTransportLayerTagged
        allBatchInputsOriginAuthenticated := hA.allBatchInputsOriginAuthenticated
        consumedEnvelopesOriginAuthenticated := ?_
        authenticatedEnvelopeBindsActiveMatter := ?_ }
    · intro w hw
      rw [← hConsumed w hw]
      exact hA.consumedEnvelopesOriginAuthenticated w hw
    · intro w hw curT hLt hPass
      rw [← hConsumed w hw] at hLt
      have hBind := hA.authenticatedEnvelopeBindsActiveMatter w hw curT hLt hPass
      rw [← hMeta w hw curT, ← hMatter w hw, ← hVer w hw, ← hRunId w hw]
      exact hBind
  · intro hB
    refine
      { empiricalTransportLayerTagged := hB.empiricalTransportLayerTagged
        allBatchInputsOriginAuthenticated := hB.allBatchInputsOriginAuthenticated
        consumedEnvelopesOriginAuthenticated := ?_
        authenticatedEnvelopeBindsActiveMatter := ?_ }
    · intro w hw
      rw [hConsumed w hw]
      exact hB.consumedEnvelopesOriginAuthenticated w hw
    · intro w hw curT hLt hPass
      rw [hConsumed w hw] at hLt
      have hBind := hB.authenticatedEnvelopeBindsActiveMatter w hw curT hLt hPass
      rw [hMeta w hw curT, hMatter w hw, hVer w hw, hRunId w hw]
      exact hBind

/-- Second concrete statutory operation task spec (`actB = 1`: auxiliary registry inquiry with
    parameters `[160, 1]`, distinct from `actA = 0`: deposit disbursement `[57200, 1400]`) under
    the exact same `(matterId = 160, matterVersion = 1, runId = 1, stamp, curT = 0)`. -/
def collidingDepositTaskSpec20 : GroupA19.TrueTaskSpec19 Bool Nat Int where
  admissibleReceipts := [0, 1]
  stepLegal          := fun _ act => decide (act = 0 ∨ act = 1)
  transition         := fun _ act _ => decide (act = 1)
  terminalGoal       := fun s => s

/-- Concrete colliding `Closure19.BoundUnifiedSystem19` sharing `matterId = 160`, `matterVersion = 1`,
    `runId = 1`, `stamp = depositWitnessStamp19`, and `receiptMetaOf = depositReceiptMetaOf19`
    with `Closure19.concreteDepositSystem19`, while swapping output heads so step `curT = 0`
    dispatches operation `1` instead of operation `0`. -/
def collidingDepositSystem20 : Closure19.BoundUnifiedSystem19 GroupA19.sampleImg19 Bool :=
  { Closure19.concreteDepositSystem19 with
    headNodeOfAction       := fun act => if act = 0 then 4 else 2
    trueTaskSpecOf         := fun _ => collidingDepositTaskSpec20
    muStarAtOf             := fun _ _ _ act => if act = 1 then 57200 else -57200
    muArchAtOf             := fun _ _ act => if act = 1 then 57200 else -57200
    nativeSolver19         := fun _ _ _ => 1
    domainStatutoryCheck19 := fun _ art => decide (art.matterId = 160 ∧ art.matterVersion = 1) }

private theorem runPrimarySteps19_nil_log_and_cursor {f : Origin.Image} {TaskState : Type}
    (sys : Closure19.BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit s : State19 f) (ts : TaskState)
    (curT : Nat) (pubLog : List (Nat × Int)) (outArr : Array Int) :
    (Closure19.runPrimarySteps19 sys w sInit [] s ts curT pubLog outArr).executedLog = pubLog ∧
    (Closure19.runPrimarySteps19 sys w sInit [] s ts curT pubLog outArr).receiptsConsumed = curT := by
  unfold Closure19.runPrimarySteps19
  dsimp only
  split
  · exact ⟨rfl, rfl⟩
  · unfold Closure19.addStepCost19 Closure19.latchPreDispatchFallback19
      Closure19.prependTraceEvent19 Closure19.runFallbackSteps19
    dsimp only
    split
    · exact ⟨rfl, rfl⟩
    · exact ⟨rfl, rfl⟩

def collisionInitState20 : State19 GroupA19.sampleImg19 :=
  Closure19.derivedInitState19 Closure19.concreteDepositSystem19
    Closure19.solvableDepositWorld19.xObs

def sampleDispatchActA20 : DispatchRecord20 where
  dispatchUid   := 1000
  actionCode    := 0
  paramDigest   := [57200, 1400]
  matterId      := 160
  matterVersion := 1
  runId         := 1
  cursorStep    := 0

def sampleDispatchActB20 : DispatchRecord20 where
  dispatchUid   := 1000
  actionCode    := 1
  paramDigest   := [160, 1]
  matterId      := 160
  matterVersion := 1
  runId         := 1
  cursorStep    := 0

def sampleWireReceiptActB20 : WireBoundReceipt20 where
  replyDispatchUid     := 1000
  confirmedActionCode  := 1
  confirmedParamDigest := [160, 1]
  matterId             := 160
  matterVersion        := 1
  runId                := 1
  stamp                := Closure19.depositWitnessStamp19
  authActive           := true
  obsTime              := 20260115
  payload              := 0
  sigValid             := true

private theorem runBoundSystem19_eq_of_det20 {f : Origin.Image} {TaskState : Type}
    (sys : Closure19.BoundUnifiedSystem19 f TaskState) (w : World19 f)
    (s0 : State19 f) (obls : List Nat) (ts0 : TaskState)
    (facts : List (Nat × Int)) (claims : List ClaimDebt19)
    (hs0 : Closure19.derivedInitState19 sys w.xObs = s0)
    (hDet : s0.2.determination = .determined facts claims)
    (hObls : s0.2.openObligations = obls)
    (hTs0 : sys.initTaskStateOf w.xObs = ts0) :
    Closure19.runBoundSystem19 sys w =
      Closure19.addStepCost19
        (CostVec19.add sys.baseSharedCaseCost19 sys.intakeAndDetStepCost19)
        (Closure19.runPrimarySteps19 sys w s0 obls s0 ts0 0 [] #[]) := by
  unfold Closure19.runBoundSystem19
  dsimp only
  rw [hs0, hDet, hObls, hTs0]
  rfl

private theorem runPrimarySteps19_cons_ok20 {f : Origin.Image} {TaskState : Type}
    (sys : Closure19.BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) (ob : Nat) (obRest : List Nat) (ts : TaskState)
    (outArr : Array Int) (a0 : Nat) (aRest : List Nat) (aCand : Nat) (r0 : Int)
    (hChk : Closure19.derivedCheckedArrayOutAt19 sys sInit.1 [] = some outArr)
    (hHeads : Closure19.allActionHeadsInBounds19 sys outArr = true)
    (hMenu : Closure19.derivedLegalMenuAt19 sys sInit.1 ts = a0 :: aRest)
    (hArg : Closure19.argmaxMenu19 (Closure19.derivedHeadScore19 sys outArr) a0 aRest = aCand)
    (hW0 : w.receipts 0 = r0)
    (hBind : GroupF19.receiptBindingValid19 sInit (sys.authExpiryOf sInit.1)
      (Closure19.mkStepIncomingReceipt19 sys sInit 0 r0) = true)
    (hAdm : decide ((Closure19.mkStepIncomingReceipt19 sys sInit 0 r0).payload ∈
      (sys.trueTaskSpecOf sInit.1).admissibleReceipts) = true) :
    Closure19.runPrimarySteps19 sys w sInit (List.cons ob obRest) sInit ts 0 [] #[] =
      Closure19.addStepCost19 sys.primarySingleStepFullUB19
        (Closure19.prependTraceEvent19
          (GroupF19.StepEvent19.obligationStep (sys.actionRegOf aCand)
            (Closure19.mkStepIncomingReceipt19 sys sInit 0 r0).payload)
          (Closure19.runPrimarySteps19 sys w sInit obRest
            (Closure19.applyObligationStepState19 sInit obRest aCand
              (Closure19.mkStepIncomingReceipt19 sys sInit 0 r0).payload)
            ((sys.trueTaskSpecOf sInit.1).transition ts aCand
              (Closure19.mkStepIncomingReceipt19 sys sInit 0 r0).payload)
            1 [(aCand, (Closure19.mkStepIncomingReceipt19 sys sInit 0 r0).payload)] outArr)) := by
  rw [Closure19.runPrimarySteps19]
  rw [hChk]
  dsimp only
  rw [if_pos hHeads, hMenu]
  dsimp only
  rw [hArg, hW0]
  unfold GroupF19.processIncomingReceipt19
  rw [if_pos hBind]
  dsimp only
  rw [if_pos hAdm]
  rfl

private theorem concreteAndCollidingDeposit_step0_runs :
    (Closure19.runBoundSystem19 Closure19.concreteDepositSystem19
      Closure19.solvableDepositWorld19).executedLog = [(0, 0)] ∧
    (Closure19.runBoundSystem19 Closure19.concreteDepositSystem19
      Closure19.solvableDepositWorld19).receiptsConsumed = 1 ∧
    (Closure19.runBoundSystem19 collidingDepositSystem20
      Closure19.solvableDepositWorld19).executedLog = [(1, 0)] ∧
    (Closure19.runBoundSystem19 collidingDepositSystem20
      Closure19.solvableDepositWorld19).receiptsConsumed = 1 := by
  have hs0A : Closure19.derivedInitState19 Closure19.concreteDepositSystem19
      Closure19.solvableDepositWorld19.xObs = collisionInitState20 := rfl
  have hs0B : Closure19.derivedInitState19 collidingDepositSystem20
      Closure19.solvableDepositWorld19.xObs = collisionInitState20 := rfl
  obtain ⟨outArr, hChkOutA, hOutList⟩ := Closure19.nonVacuousConcreteInstance.2.2.2.1
  have hLogA : (Closure19.runBoundSystem19 Closure19.concreteDepositSystem19
      Closure19.solvableDepositWorld19).executedLog = [(0, 0)] :=
    Closure19.nonVacuousConcreteInstance.2.2.2.2.1
  have hChk0A : Closure19.derivedCheckedArrayOutAt19 Closure19.concreteDepositSystem19
      collisionInitState20.1 [] = some outArr := hChkOutA
  have hChk0B : Closure19.derivedCheckedArrayOutAt19 collidingDepositSystem20
      collisionInitState20.1 [] = some outArr := hChkOutA
  have hOutSize : outArr.size = 5 := by
    change outArr.toList.length = 5
    rw [hOutList]
    rfl
  have hHeadsA : Closure19.allActionHeadsInBounds19 Closure19.concreteDepositSystem19 outArr = true := by
    unfold Closure19.allActionHeadsInBounds19
    rw [hOutSize]
    decide
  have hHeadsB : Closure19.allActionHeadsInBounds19 collidingDepositSystem20 outArr = true := by
    unfold Closure19.allActionHeadsInBounds19
    rw [hOutSize]
    decide
  have hAt2 : outArr[2]? = some 57200 := by
    have h : outArr[2]? = outArr.toList[2]? := by simp
    rw [h, hOutList]
    rfl
  have hAt4 : outArr[4]? = some (-57200) := by
    have h : outArr[4]? = outArr.toList[4]? := by simp
    rw [h, hOutList]
    rfl
  have hArgA : Closure19.argmaxMenu19
      (Closure19.derivedHeadScore19 Closure19.concreteDepositSystem19 outArr) 0 [1] = 0 := by
    have hS0 : Closure19.derivedHeadScore19 Closure19.concreteDepositSystem19 outArr 0 = 57200 := by
      unfold Closure19.derivedHeadScore19
      have hH : Closure19.concreteDepositSystem19.headNodeOfAction 0 = 2 := rfl
      rw [hH, hAt2]
    have hS1 : Closure19.derivedHeadScore19 Closure19.concreteDepositSystem19 outArr 1 = -57200 := by
      unfold Closure19.derivedHeadScore19
      have hH : Closure19.concreteDepositSystem19.headNodeOfAction 1 = 4 := rfl
      rw [hH, hAt4]
    unfold Closure19.argmaxMenu19
    rw [hS0, hS1]
    rfl
  have hArgB : Closure19.argmaxMenu19
      (Closure19.derivedHeadScore19 collidingDepositSystem20 outArr) 0 [1] = 1 := by
    have hS0 : Closure19.derivedHeadScore19 collidingDepositSystem20 outArr 0 = -57200 := by
      unfold Closure19.derivedHeadScore19
      have hH : collidingDepositSystem20.headNodeOfAction 0 = 4 := rfl
      rw [hH, hAt4]
    have hS1 : Closure19.derivedHeadScore19 collidingDepositSystem20 outArr 1 = 57200 := by
      unfold Closure19.derivedHeadScore19
      have hH : collidingDepositSystem20.headNodeOfAction 1 = 2 := rfl
      rw [hH, hAt2]
    unfold Closure19.argmaxMenu19
    rw [hS0, hS1]
    rfl
  have hDet : collisionInitState20.2.determination =
      .determined [(1, 28600), (2, 30000)] Closure19.depositWitnessRawClaims19 := by
    decide
  have hObls : collisionInitState20.2.openObligations = [1] := rfl
  have hTs0A : Closure19.concreteDepositSystem19.initTaskStateOf
      Closure19.solvableDepositWorld19.xObs = false := rfl
  have hTs0B : collidingDepositSystem20.initTaskStateOf
      Closure19.solvableDepositWorld19.xObs = false := rfl
  have hW0 : Closure19.solvableDepositWorld19.receipts 0 = 0 := rfl
  have hMenuA : Closure19.derivedLegalMenuAt19 Closure19.concreteDepositSystem19
      collisionInitState20.1 false = [0, 1] := by decide
  have hMenuB : Closure19.derivedLegalMenuAt19 collidingDepositSystem20
      collisionInitState20.1 false = [0, 1] := by decide
  have hRcptOk : GroupF19.receiptBindingValid19 collisionInitState20 20260131
      (Closure19.mkStepIncomingReceipt19 Closure19.concreteDepositSystem19
        collisionInitState20 0 0) = true := by decide
  have hExpA : Closure19.concreteDepositSystem19.authExpiryOf collisionInitState20.1 =
      20260131 := rfl
  have hPayA : (Closure19.mkStepIncomingReceipt19 Closure19.concreteDepositSystem19
      collisionInitState20 0 0).payload = 0 := rfl
  have hSpecA : (Closure19.concreteDepositSystem19.trueTaskSpecOf
      collisionInitState20.1).admissibleReceipts = [0, 1] := rfl
  have hBindA : GroupF19.receiptBindingValid19 collisionInitState20
      (Closure19.concreteDepositSystem19.authExpiryOf collisionInitState20.1)
      (Closure19.mkStepIncomingReceipt19 Closure19.concreteDepositSystem19
        collisionInitState20 0 0) = true := by
    rw [hExpA]
    exact hRcptOk
  have hAdmA : decide ((Closure19.mkStepIncomingReceipt19 Closure19.concreteDepositSystem19
      collisionInitState20 0 0).payload ∈
      (Closure19.concreteDepositSystem19.trueTaskSpecOf
        collisionInitState20.1).admissibleReceipts) = true := by
    rw [hPayA, hSpecA]
    decide
  have hEqRunA := runBoundSystem19_eq_of_det20 Closure19.concreteDepositSystem19
    Closure19.solvableDepositWorld19 collisionInitState20 [1] false
    [(1, 28600), (2, 30000)] Closure19.depositWitnessRawClaims19 hs0A hDet hObls hTs0A
  have hEqStepA := runPrimarySteps19_cons_ok20 Closure19.concreteDepositSystem19
    Closure19.solvableDepositWorld19 collisionInitState20 1 [] false outArr 0 [1] 0 0
    hChk0A hHeadsA hMenuA hArgA hW0 hBindA hAdmA
  rw [hPayA] at hEqStepA
  have hCurA : (Closure19.runBoundSystem19 Closure19.concreteDepositSystem19
      Closure19.solvableDepositWorld19).receiptsConsumed = 1 := by
    rw [hEqRunA, hEqStepA]
    dsimp only [Closure19.addStepCost19, Closure19.prependTraceEvent19]
    exact (runPrimarySteps19_nil_log_and_cursor Closure19.concreteDepositSystem19
      Closure19.solvableDepositWorld19 collisionInitState20
      (Closure19.applyObligationStepState19 collisionInitState20 [] 0 0)
      ((Closure19.concreteDepositSystem19.trueTaskSpecOf collisionInitState20.1).transition
        false 0 0)
      1 [(0, 0)] outArr).2
  have hExpB : collidingDepositSystem20.authExpiryOf collisionInitState20.1 = 20260131 := rfl
  have hEnvEq : Closure19.mkStepIncomingReceipt19 collidingDepositSystem20
      collisionInitState20 0 0 =
      Closure19.mkStepIncomingReceipt19 Closure19.concreteDepositSystem19
        collisionInitState20 0 0 := rfl
  have hPayB : (Closure19.mkStepIncomingReceipt19 collidingDepositSystem20
      collisionInitState20 0 0).payload = 0 := rfl
  have hSpecB : (collidingDepositSystem20.trueTaskSpecOf
      collisionInitState20.1).admissibleReceipts = [0, 1] := rfl
  have hBindB : GroupF19.receiptBindingValid19 collisionInitState20
      (collidingDepositSystem20.authExpiryOf collisionInitState20.1)
      (Closure19.mkStepIncomingReceipt19 collidingDepositSystem20
        collisionInitState20 0 0) = true := by
    rw [hExpB, hEnvEq]
    exact hRcptOk
  have hAdmB : decide ((Closure19.mkStepIncomingReceipt19 collidingDepositSystem20
      collisionInitState20 0 0).payload ∈
      (collidingDepositSystem20.trueTaskSpecOf
        collisionInitState20.1).admissibleReceipts) = true := by
    rw [hPayB, hSpecB]
    decide
  have hEqRunB := runBoundSystem19_eq_of_det20 collidingDepositSystem20
    Closure19.solvableDepositWorld19 collisionInitState20 [1] false
    [(1, 28600), (2, 30000)] Closure19.depositWitnessRawClaims19 hs0B hDet hObls hTs0B
  have hEqStepB := runPrimarySteps19_cons_ok20 collidingDepositSystem20
    Closure19.solvableDepositWorld19 collisionInitState20 1 [] false outArr 0 [1] 1 0
    hChk0B hHeadsB hMenuB hArgB hW0 hBindB hAdmB
  rw [hPayB] at hEqStepB
  have hRunB :
      (Closure19.runBoundSystem19 collidingDepositSystem20
        Closure19.solvableDepositWorld19).executedLog = [(1, 0)] ∧
      (Closure19.runBoundSystem19 collidingDepositSystem20
        Closure19.solvableDepositWorld19).receiptsConsumed = 1 := by
    rw [hEqRunB, hEqStepB]
    dsimp only [Closure19.addStepCost19, Closure19.prependTraceEvent19]
    exact runPrimarySteps19_nil_log_and_cursor collidingDepositSystem20
      Closure19.solvableDepositWorld19 collisionInitState20
      (Closure19.applyObligationStepState19 collisionInitState20 [] 1 0)
      ((collidingDepositSystem20.trueTaskSpecOf collisionInitState20.1).transition false 1 0)
      1 [(1, 0)] outArr
  exact ⟨hLogA, hCurA, hRunB.1, hRunB.2⟩

/-- **Same-Cursor Cross-Operation Receipt Collision Counterexample (`sameCursorCrossOperationCollisionCounterexample20`)**:
    Under the exact same `(matterId = 160, matterVersion = 1, runId = 1, stamp, cursorStep = 0)`:
    1. `sampleDispatchActA20` (`actionCode = 0`, `paramDigest = [57200, 1400]`) and
       `sampleDispatchActB20` (`actionCode = 1`, `paramDigest = [160, 1]`) are distinct authorized
       operations (`(actA, paramA) != (actB, paramB)`);
    2. `Closure19.concreteDepositSystem19` executes `[0]` while `collidingDepositSystem20` executes `[1]`,
       yet `Closure19.ExternalReceiptTransportObligations19` is **completely equivalent** (`↔`) on
       both systems for EVERY `trAudit` (unable to distinguish `actA` from `actB` at cursor `0`);
    3. `GroupF19.processIncomingReceipt19` accepts `sampleWireReceiptActB20.toIncoming19` during
       `sampleDispatchActA20` and wrongly advances `collisionInitState20`;
    4. `verifyOperationBoundReceipt20` catches the cross-operation injection with
       `.rejectedOperationMismatch 0 1`, and `applyOperationBoundReceiptStep20` blocks state advance,
       logs `sampleDispatchActA20` into `unverifiedDispatches`, and raises non-empty `workChecklist`! -/
theorem sameCursorCrossOperationCollisionCounterexample20 :
    let onValidState := fun st payload => Closure19.applyObligationStepState19 st [] 0 payload
    let onValidTask := fun (_ : Bool) act (_ : Int) => decide (act = 0)
    let guardedOut := applyOperationBoundReceiptStep20 onValidState onValidTask
      sampleDispatchActA20 collisionInitState20 false 20260131 [] [1] sampleWireReceiptActB20
    (sampleDispatchActA20.actionCode, sampleDispatchActA20.paramDigest) ≠
      (sampleDispatchActB20.actionCode, sampleDispatchActB20.paramDigest) ∧
    (sampleDispatchActA20.matterId, sampleDispatchActA20.matterVersion,
     sampleDispatchActA20.runId, sampleDispatchActA20.cursorStep) =
      (sampleDispatchActB20.matterId, sampleDispatchActB20.matterVersion,
       sampleDispatchActB20.runId, sampleDispatchActB20.cursorStep) ∧
    (Closure19.runBoundSystem19 Closure19.concreteDepositSystem19
      Closure19.solvableDepositWorld19).executedActions = [0] ∧
    (Closure19.runBoundSystem19 collidingDepositSystem20
      Closure19.solvableDepositWorld19).executedActions = [1] ∧
    (∀ trAudit : Closure19.ReceiptTransportAudit19 GroupA19.sampleImg19,
      Closure19.ExternalReceiptTransportObligations19 Closure19.concreteDepositSystem19
        [Closure19.solvableDepositWorld19] trAudit ↔
      Closure19.ExternalReceiptTransportObligations19 collidingDepositSystem20
        [Closure19.solvableDepositWorld19] trAudit) ∧
    (GroupF19.processIncomingReceipt19 onValidState collisionInitState20 20260131
      sampleWireReceiptActB20.toIncoming19).1 = true ∧
    (GroupF19.processIncomingReceipt19 onValidState collisionInitState20 20260131
      sampleWireReceiptActB20.toIncoming19).2 =
      onValidState collisionInitState20 sampleWireReceiptActB20.payload ∧
    verifyOperationBoundReceipt20 sampleDispatchActA20 collisionInitState20 20260131
      sampleWireReceiptActB20 = .rejectedOperationMismatch 0 1 ∧
    guardedOut.accepted = false ∧
    guardedOut.nextState = collisionInitState20 ∧
    guardedOut.nextTaskState = false ∧
    guardedOut.releasedArtifact = none ∧
    sampleDispatchActA20 ∈ guardedOut.unverifiedDispatches ∧
    guardedOut.workChecklist ≠ [] := by
  obtain ⟨hLogA, hCurA, hLogB, hCurB⟩ := concreteAndCollidingDeposit_step0_runs
  have hActsA : (Closure19.runBoundSystem19 Closure19.concreteDepositSystem19
      Closure19.solvableDepositWorld19).executedActions = [0] := by
    unfold Closure19.BoundCaseRun19.executedActions
    rw [hLogA]
    rfl
  have hActsB : (Closure19.runBoundSystem19 collidingDepositSystem20
      Closure19.solvableDepositWorld19).executedActions = [1] := by
    unfold Closure19.BoundCaseRun19.executedActions
    rw [hLogB]
    rfl
  have hBlind : ∀ trAudit : Closure19.ReceiptTransportAudit19 GroupA19.sampleImg19,
      Closure19.ExternalReceiptTransportObligations19 Closure19.concreteDepositSystem19
        [Closure19.solvableDepositWorld19] trAudit ↔
      Closure19.ExternalReceiptTransportObligations19 collidingDepositSystem20
        [Closure19.solvableDepositWorld19] trAudit := by
    apply externalReceiptTransport19_blind_to_operation20 Closure19.concreteDepositSystem19
      collidingDepositSystem20 [Closure19.solvableDepositWorld19]
    · intro u _; rfl
    · intro u _; rfl
    · intro u _ _; rfl
    · intro u _; rfl
    · intro u hu
      rcases List.mem_cons.mp hu with rfl | hNil
      · rw [hCurA, hCurB]
      · cases hNil
  have hBindOld : GroupF19.receiptBindingValid19 collisionInitState20 20260131
      sampleWireReceiptActB20.toIncoming19 = true := by
    decide
  have hOld1 : (GroupF19.processIncomingReceipt19
      (fun st payload => Closure19.applyObligationStepState19 st [] 0 payload)
      collisionInitState20 20260131 sampleWireReceiptActB20.toIncoming19).1 = true := by
    unfold GroupF19.processIncomingReceipt19
    rw [if_pos hBindOld]
  have hOld2 : (GroupF19.processIncomingReceipt19
      (fun st payload => Closure19.applyObligationStepState19 st [] 0 payload)
      collisionInitState20 20260131 sampleWireReceiptActB20.toIncoming19).2 =
      Closure19.applyObligationStepState19 collisionInitState20 [] 0
        sampleWireReceiptActB20.payload := by
    unfold GroupF19.processIncomingReceipt19
    rw [if_pos hBindOld]
    rfl
  have hVerRej : verifyOperationBoundReceipt20 sampleDispatchActA20 collisionInitState20 20260131
      sampleWireReceiptActB20 = .rejectedOperationMismatch 0 1 := by
    decide
  have hGuard := mismatchedOperationOrParamReceiptRejected20
    (fun st payload => Closure19.applyObligationStepState19 st [] 0 payload)
    (fun (_ : Bool) act (_ : Int) => decide (act = 0))
    sampleDispatchActA20 collisionInitState20 false 20260131 [] [1] sampleWireReceiptActB20
    (Or.inr (Or.inr (Or.inl (by decide))))
  exact ⟨by decide, rfl, hActsA, hActsB, hBlind, hOld1, hOld2, hVerRej,
         hGuard.2.1, hGuard.2.2.1, hGuard.2.2.2.1, hGuard.2.2.2.2.1,
         hGuard.2.2.2.2.2.1, hGuard.2.2.2.2.2.2⟩

/-- Extended transport channel audit carrier explicitly recording emitted `DispatchRecord20`
    and incoming `WireBoundReceipt20` at every step (kept strictly uninstantiated in proofs,
    discharged only by authenticated physical gateway telemetry in deployment). -/
structure OperationTransportAudit20 (f : Origin.Image) where
  layerTag                   : ConclusionLayer19
  authenticatedInputCount    : Nat
  expectedBatchCount         : Nat
  authenticatedEnvelopeSteps : World19 f → Nat
  trustedChannelVerifyPassed : World19 f → Nat → Bool
  emittedDispatchAt          : World19 f → Nat → DispatchRecord20
  wireReceiptAt              : World19 f → Nat → WireBoundReceipt20

/-- Projects `OperationTransportAudit20` onto `Closure19.ReceiptTransportAudit19`. -/
def OperationTransportAudit20.toAudit19 {f : Origin.Image}
    (tr : OperationTransportAudit20 f) : Closure19.ReceiptTransportAudit19 f where
  layerTag                   := tr.layerTag
  authenticatedInputCount    := tr.authenticatedInputCount
  expectedBatchCount         := tr.expectedBatchCount
  authenticatedEnvelopeSteps := tr.authenticatedEnvelopeSteps
  trustedChannelVerifyPassed := tr.trustedChannelVerifyPassed

/-- Upgraded `: Prop` external transport obligation (`StrictOperationBoundTransport20`):
    closes the cursor-only gap in `Closure19.ExternalReceiptTransportObligations19` by explicitly
    quantifying injective `dispatchUid`, `actionCode` matching the actually executed step action,
    `paramDigest` matching the emitted parameters, and cryptographic wire confirmation of all three. -/
structure StrictOperationBoundTransport20 {f : Origin.Image} {TaskState : Type}
    (sys : Closure19.BoundUnifiedSystem19 f TaskState)
    (paramDigestOf : Clocked.Input f → Nat → Nat → List Int)
    (batch : List (World19 f))
    (tr : OperationTransportAudit20 f) : Prop where
  empiricalTransportLayerTagged :
    tr.layerTag = .engineeringEmpirical
  allBatchInputsOriginAuthenticated :
    batch.length ≤ tr.authenticatedInputCount ∧
    tr.expectedBatchCount = batch.length
  consumedEnvelopesOriginAuthenticated :
    ∀ w ∈ batch,
      (Closure19.runBoundSystem19 sys w).receiptsConsumed ≤ tr.authenticatedEnvelopeSteps w ∧
      ∀ curT : Nat, curT < (Closure19.runBoundSystem19 sys w).receiptsConsumed →
        tr.trustedChannelVerifyPassed w curT = true
  dispatchUidInjectiveAcrossSteps :
    ∀ w ∈ batch, ∀ t1 t2 : Nat,
      t1 < (Closure19.runBoundSystem19 sys w).receiptsConsumed →
      t2 < (Closure19.runBoundSystem19 sys w).receiptsConsumed →
      (tr.emittedDispatchAt w t1).dispatchUid = (tr.emittedDispatchAt w t2).dispatchUid →
      t1 = t2
  emittedDispatchMatchesExecutedActionAndParams :
    ∀ w ∈ batch, ∀ curT : Nat,
      curT < (Closure19.runBoundSystem19 sys w).receiptsConsumed →
      let d := tr.emittedDispatchAt w curT
      d.cursorStep = curT ∧
      d.matterId = sys.matterIdOf w.xObs ∧
      d.matterVersion = sys.matterVersionOf w.xObs ∧
      d.runId = (Closure19.derivedInitState19 sys w.xObs).2.runId ∧
      ((Closure19.runBoundSystem19 sys w).executedLog[curT]?).map Prod.fst = some d.actionCode ∧
      d.paramDigest = paramDigestOf w.xObs curT d.actionCode
  wireReceiptConfirmsUidActionAndParams :
    ∀ w ∈ batch, ∀ curT : Nat,
      curT < (Closure19.runBoundSystem19 sys w).receiptsConsumed →
      tr.trustedChannelVerifyPassed w curT = true →
      let d := tr.emittedDispatchAt w curT
      let r := tr.wireReceiptAt w curT
      r.sigValid = true ∧
      r.replyDispatchUid = d.dispatchUid ∧
      r.confirmedActionCode = d.actionCode ∧
      r.confirmedParamDigest = d.paramDigest ∧
      r.matterId = d.matterId ∧
      r.matterVersion = d.matterVersion ∧
      r.runId = d.runId ∧
      r.payload = w.receipts curT ∧
      r.toIncoming19 =
        Closure19.mkStepIncomingReceipt19 sys (Closure19.derivedInitState19 sys w.xObs)
          curT (w.receipts curT)

/-- Downward compatibility & anti-replay theorem (`strictTransportImpliesClosure19Transport20`):
    `StrictOperationBoundTransport20` strictly implies `Closure19.ExternalReceiptTransportObligations19`
    on `tr.toAudit19` AND additionally guarantees step-exact `(dispatchUid, actionCode, paramDigest)`
    confirmation plus deterministic rejection of any cross-step receipt replay (`t1 != t2`). -/
theorem strictTransportImpliesClosure19Transport20 {f : Origin.Image} {TaskState : Type}
    (sys : Closure19.BoundUnifiedSystem19 f TaskState)
    (paramDigestOf : Clocked.Input f → Nat → Nat → List Int)
    (batch : List (World19 f))
    (tr : OperationTransportAudit20 f)
    (hStrict : StrictOperationBoundTransport20 sys paramDigestOf batch tr) :
    Closure19.ExternalReceiptTransportObligations19 sys batch tr.toAudit19 ∧
    (∀ w ∈ batch, ∀ curT : Nat,
      curT < (Closure19.runBoundSystem19 sys w).receiptsConsumed →
      let d := tr.emittedDispatchAt w curT
      let r := tr.wireReceiptAt w curT
      r.sigValid = true ∧
      r.replyDispatchUid = d.dispatchUid ∧
      r.confirmedActionCode = d.actionCode ∧
      r.confirmedParamDigest = paramDigestOf w.xObs curT d.actionCode ∧
      ((Closure19.runBoundSystem19 sys w).executedLog[curT]?).map Prod.fst =
        some r.confirmedActionCode) ∧
    (∀ w ∈ batch, ∀ (s : State19 f) (authExpiry : Int) (t1 t2 : Nat),
      t1 < (Closure19.runBoundSystem19 sys w).receiptsConsumed →
      t2 < (Closure19.runBoundSystem19 sys w).receiptsConsumed →
      t1 ≠ t2 →
      ∀ payload : Int,
        verifyOperationBoundReceipt20 (tr.emittedDispatchAt w t1) s authExpiry
          (tr.wireReceiptAt w t2) ≠ .accepted payload) := by
  refine ⟨?_, ?_, ?_⟩
  · refine
      { empiricalTransportLayerTagged := hStrict.empiricalTransportLayerTagged
        allBatchInputsOriginAuthenticated := hStrict.allBatchInputsOriginAuthenticated
        consumedEnvelopesOriginAuthenticated := hStrict.consumedEnvelopesOriginAuthenticated
        authenticatedEnvelopeBindsActiveMatter := ?_ }
    intro w hw curT hLt hPass
    have hDisp := hStrict.emittedDispatchMatchesExecutedActionAndParams w hw curT hLt
    have hWire := hStrict.wireReceiptConfirmsUidActionAndParams w hw curT hLt hPass
    dsimp only at hDisp hWire
    have hInc := hWire.2.2.2.2.2.2.2.2
    have hMetaM : (sys.receiptMetaOf w.xObs curT (w.receipts curT)).matterId =
        (tr.wireReceiptAt w curT).matterId :=
      (congrArg GroupF19.IncomingReceipt19.matterId hInc).symm
    have hMetaV : (sys.receiptMetaOf w.xObs curT (w.receipts curT)).matterVersion =
        (tr.wireReceiptAt w curT).matterVersion :=
      (congrArg GroupF19.IncomingReceipt19.matterVersion hInc).symm
    have hMetaR : (sys.receiptMetaOf w.xObs curT (w.receipts curT)).runId =
        (tr.wireReceiptAt w curT).runId :=
      (congrArg GroupF19.IncomingReceipt19.runId hInc).symm
    refine ⟨?_, ?_, ?_⟩
    · rw [hMetaM, hWire.2.2.2.2.1, hDisp.2.1]
    · rw [hMetaV, hWire.2.2.2.2.2.1, hDisp.2.2.1]
    · rw [hMetaR, hWire.2.2.2.2.2.2.1, hDisp.2.2.2.1]
  · intro w hw curT hLt
    have hPass : tr.trustedChannelVerifyPassed w curT = true :=
      (hStrict.consumedEnvelopesOriginAuthenticated w hw).2 curT hLt
    have hDisp := hStrict.emittedDispatchMatchesExecutedActionAndParams w hw curT hLt
    have hWire := hStrict.wireReceiptConfirmsUidActionAndParams w hw curT hLt hPass
    dsimp only at hDisp hWire ⊢
    refine ⟨hWire.1, hWire.2.1, hWire.2.2.1, ?_, ?_⟩
    · rw [hWire.2.2.2.1, hDisp.2.2.2.2.2]
    · rw [hWire.2.2.1, hDisp.2.2.2.2.1]
  · intro w hw s authExpiry t1 t2 ht1 ht2 hNe payload hAcc
    have hPass2 : tr.trustedChannelVerifyPassed w t2 = true :=
      (hStrict.consumedEnvelopesOriginAuthenticated w hw).2 t2 ht2
    have hWire2 := hStrict.wireReceiptConfirmsUidActionAndParams w hw t2 ht2 hPass2
    dsimp only at hWire2
    have hUnpack :=
      (verifyOperationBoundReceipt20_accepted_iff
        (tr.emittedDispatchAt w t1) s authExpiry (tr.wireReceiptAt w t2) payload).mp hAcc
    have hUidEq : (tr.emittedDispatchAt w t2).dispatchUid =
        (tr.emittedDispatchAt w t1).dispatchUid := by
      rw [← hWire2.2.1, hUnpack.2.2.2.2.2.2.1]
    have hStepEq : t1 = t2 :=
      (hStrict.dispatchUidInjectiveAcrossSteps w hw t2 t1 ht2 ht1 hUidEq).symm
    exact hNe hStepEq

/-- Synthetic model carrier for mathematical schema-consistency verification of
    operation-bound transport constraints (strictly tagged `.syntheticModelWitness`,
    zero `.engineeringEmpirical` fabrication!). -/
structure SyntheticTransportModel20 where
  witnessKind   : Closure19.WitnessEpistemicKind19
  dispatches    : List DispatchRecord20
  receipts      : List WireBoundReceipt20
  deriving DecidableEq

def SyntheticTransportSchemaConsistent20 (m : SyntheticTransportModel20) : Prop :=
  m.witnessKind = .syntheticModelWitness ∧
  m.dispatches.length = m.receipts.length ∧
  0 < m.dispatches.length ∧
  (∀ i j : Nat, ∀ d1 d2 : DispatchRecord20,
    m.dispatches[i]? = some d1 → m.dispatches[j]? = some d2 →
    d1.dispatchUid = d2.dispatchUid → i = j) ∧
  (∀ k : Nat, ∀ d : DispatchRecord20, ∀ r : WireBoundReceipt20,
    m.dispatches[k]? = some d → m.receipts[k]? = some r →
    r.sigValid = true ∧
    r.replyDispatchUid = d.dispatchUid ∧
    r.confirmedActionCode = d.actionCode ∧
    r.confirmedParamDigest = d.paramDigest)

theorem syntheticTransportSchemaConsistent20 :
    let d0 : DispatchRecord20 := ⟨2001, 0, [57200, 1400], 160, 1, 1, 0⟩
    let d1 : DispatchRecord20 := ⟨2002, 1, [160, 1], 160, 1, 1, 1⟩
    let r0 : WireBoundReceipt20 :=
      ⟨2001, 0, [57200, 1400], 160, 1, 1, Closure19.depositWitnessStamp19, true, 20260115, 0, true⟩
    let r1Ok : WireBoundReceipt20 :=
      ⟨2002, 1, [160, 1], 160, 1, 1, Closure19.depositWitnessStamp19, true, 20260116, 0, true⟩
    let r1TamperedParam : WireBoundReceipt20 :=
      ⟨2002, 1, [99999, 1], 160, 1, 1, Closure19.depositWitnessStamp19, true, 20260116, 0, true⟩
    SyntheticTransportSchemaConsistent20 ⟨.syntheticModelWitness, [d0, d1], [r0, r1Ok]⟩ ∧
    ¬ SyntheticTransportSchemaConsistent20 ⟨.syntheticModelWitness, [d0, d1], [r0, r1TamperedParam]⟩ := by
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, rfl, by decide, ?_, ?_⟩
    · intro i j d1 d2 hi hj hUid
      cases i with
      | zero =>
        have hd1 : d1 = ⟨2001, 0, [57200, 1400], 160, 1, 1, 0⟩ := (Option.some.inj hi).symm
        cases j with
        | zero => rfl
        | succ j1 =>
          cases j1 with
          | zero =>
            have hd2 : d2 = ⟨2002, 1, [160, 1], 160, 1, 1, 1⟩ := (Option.some.inj hj).symm
            rw [hd1, hd2] at hUid
            cases hUid
          | succ _ => cases hj
      | succ i1 =>
        cases i1 with
        | zero =>
          have hd1 : d1 = ⟨2002, 1, [160, 1], 160, 1, 1, 1⟩ := (Option.some.inj hi).symm
          cases j with
          | zero =>
            have hd2 : d2 = ⟨2001, 0, [57200, 1400], 160, 1, 1, 0⟩ := (Option.some.inj hj).symm
            rw [hd1, hd2] at hUid
            cases hUid
          | succ j1 =>
            cases j1 with
            | zero => rfl
            | succ _ => cases hj
        | succ _ => cases hi
    · intro k d r hd hr
      cases k with
      | zero =>
        have hd0 : d = ⟨2001, 0, [57200, 1400], 160, 1, 1, 0⟩ := (Option.some.inj hd).symm
        have hr0 : r = ⟨2001, 0, [57200, 1400], 160, 1, 1, Closure19.depositWitnessStamp19,
          true, 20260115, 0, true⟩ := (Option.some.inj hr).symm
        rw [hd0, hr0]
        exact ⟨rfl, rfl, rfl, rfl⟩
      | succ k1 =>
        cases k1 with
        | zero =>
          have hd1 : d = ⟨2002, 1, [160, 1], 160, 1, 1, 1⟩ := (Option.some.inj hd).symm
          have hr1 : r = ⟨2002, 1, [160, 1], 160, 1, 1, Closure19.depositWitnessStamp19,
            true, 20260116, 0, true⟩ := (Option.some.inj hr).symm
          rw [hd1, hr1]
          exact ⟨rfl, rfl, rfl, rfl⟩
        | succ _ => cases hd
  · intro hBad
    have hAt1 := hBad.2.2.2.2 1
      ⟨2002, 1, [160, 1], 160, 1, 1, 1⟩
      ⟨2002, 1, [99999, 1], 160, 1, 1, Closure19.depositWitnessStamp19, true, 20260116, 0, true⟩
      rfl rfl
    have hParEq : ([99999, 1] : List Int) = [160, 1] := hAt1.2.2.2
    cases hParEq

/-! ## 2. Normatively Guarded Student Strictly Exceeds Imperfect Teacher on True Legal Task -/

/-- Exact count of batch cases on which policy `policy` satisfies independent `GroupA19.TrueTaskSpec19`
    across all admissible external receipts (`match` form avoids `Decidable` `ite` wrapper friction). -/
def trueSuccessCount20 {X State Action Receipt : Type}
    (specOf : X → GroupA19.TrueTaskSpec19 State Action Receipt)
    (initOf : X → State)
    (policy : X → List Action) : List X → Nat
  | [] => 0
  | x :: xs =>
    (match GroupA19.SatisfiesTrueTask19 (specOf x) (initOf x) (policy x) with
     | true => 1
     | false => 0) + trueSuccessCount20 specOf initOf policy xs

/-- Non-inferiority theorem (`studentAtLeastTeacherTrueSuccess20`):
    whenever the controlled student succeeds on every batch input where the teacher succeeds,
    `trueSuccessCount20 ... teacherPol batch ≤ trueSuccessCount20 ... studentPol batch`. -/
theorem studentAtLeastTeacherTrueSuccess20 {X State Action Receipt : Type}
    (specOf : X → GroupA19.TrueTaskSpec19 State Action Receipt)
    (initOf : X → State)
    (teacherPol studentPol : X → List Action)
    (batch : List X)
    (hPreserves : ∀ x ∈ batch,
      GroupA19.SatisfiesTrueTask19 (specOf x) (initOf x) (teacherPol x) = true →
        GroupA19.SatisfiesTrueTask19 (specOf x) (initOf x) (studentPol x) = true) :
    trueSuccessCount20 specOf initOf teacherPol batch ≤
      trueSuccessCount20 specOf initOf studentPol batch := by
  induction batch with
  | nil =>
    exact Nat.le_refl 0
  | cons x xs ih =>
    unfold trueSuccessCount20
    have hTail : trueSuccessCount20 specOf initOf teacherPol xs ≤
        trueSuccessCount20 specOf initOf studentPol xs :=
      ih (fun y hy => hPreserves y (List.mem_cons.mpr (Or.inr hy)))
    cases hT : GroupA19.SatisfiesTrueTask19 (specOf x) (initOf x) (teacherPol x) with
    | false =>
      cases GroupA19.SatisfiesTrueTask19 (specOf x) (initOf x) (studentPol x) <;>
        (dsimp only; omega)
    | true =>
      have hS : GroupA19.SatisfiesTrueTask19 (specOf x) (initOf x) (studentPol x) = true :=
        hPreserves x (List.mem_cons.mpr (Or.inl rfl)) hT
      rw [hS]
      dsimp only
      omega

private theorem batchPerCaseSavingSum20 {X : Type}
    (candCost natCost : X → Nat) (perCaseSaved : Nat) (batch : List X)
    (hPerCase : ∀ x ∈ batch, candCost x + perCaseSaved ≤ natCost x) :
    GroupE19.batchCaseCostSum19 candCost batch + batch.length * perCaseSaved ≤
      GroupE19.batchCaseCostSum19 natCost batch := by
  induction batch with
  | nil =>
    unfold GroupE19.batchCaseCostSum19
    simp
  | cons x xs ih =>
    unfold GroupE19.batchCaseCostSum19
    have hHead : candCost x + perCaseSaved ≤ natCost x :=
      hPerCase x (List.mem_cons.mpr (Or.inl rfl))
    have hTail : GroupE19.batchCaseCostSum19 candCost xs + xs.length * perCaseSaved ≤
        GroupE19.batchCaseCostSum19 natCost xs :=
      ih (fun y hy => hPerCase y (List.mem_cons.mpr (Or.inr hy)))
    have hMul : (x :: xs).length * perCaseSaved = perCaseSaved + xs.length * perCaseSaved := by
      simp only [List.length_cons, Nat.add_mul, Nat.one_mul]
      omega
    rw [hMul]
    omega

/-- Normatively guarded student policy driven by `GroupA19.determine19`:
    executes fast primary trajectory `fastPrimaryPol x` when `determine19` reaches `.determined`;
    whenever `determine19` flags missing/revoked provenance or unresolved conflict (where an
    unguarded teacher commits normative errors), routes to `normativeRecoveryPol x`. -/
def determine19GuardedStudentPolicy20 {X Action : Type}
    (detOf : X → DetStatus19)
    (fastPrimaryPol normativeRecoveryPol : X → List Action)
    (x : X) : List Action :=
  match detOf x with
  | .determined _ _ => fastPrimaryPol x
  | _ => normativeRecoveryPol x

/-- **Student Strictly Exceeds Imperfect Teacher on True Legal Task + Same-Batch Resource Saving
    (`studentExceedsImperfectTeacherOnTrueTask20`)**:
    When `teacherPol` violates `GroupA19.TrueTaskSpec19` on at least one normative-defect case
    `xErr ∈ batch` (`detOf xErr != .determined`) while `determine19GuardedStudentPolicy20` preserves
    valid primary completions AND recovers normative compliance on `xErr`, the controlled student:
    1. Achieves **strictly higher** true-task completion count than the teacher (`<`);
    2. Necessarily disagrees with the teacher on `xErr` (`studentPol xErr != teacherPol xErr`);
    3. Simultaneously achieves **strictly lower** amortized batch model ticks (`offlineBuild + sum cand < sum nat`). -/
theorem studentExceedsImperfectTeacherOnTrueTask20 {X State Action Receipt : Type}
    (specOf : X → GroupA19.TrueTaskSpec19 State Action Receipt)
    (initOf : X → State)
    (detOf : X → DetStatus19)
    (teacherPol fastPrimaryPol normativeRecoveryPol : X → List Action)
    (candCaseTicks natTeacherCaseTicks : X → Nat)
    (perCaseSaved offlineBuildTicks : Nat)
    (batch : List X)
    (xErr : X)
    (hMemErr : xErr ∈ batch)
    (hPreserves : ∀ x ∈ batch,
      GroupA19.SatisfiesTrueTask19 (specOf x) (initOf x) (teacherPol x) = true →
        GroupA19.SatisfiesTrueTask19 (specOf x) (initOf x)
          (determine19GuardedStudentPolicy20 detOf fastPrimaryPol normativeRecoveryPol x) = true)
    (hDetBlockedAtErr : ∀ facts claims, detOf xErr ≠ .determined facts claims)
    (hTeacherFailsAtErr :
      GroupA19.SatisfiesTrueTask19 (specOf xErr) (initOf xErr) (teacherPol xErr) = false)
    (hRecoveryPassesAtErr :
      GroupA19.SatisfiesTrueTask19 (specOf xErr) (initOf xErr) (normativeRecoveryPol xErr) = true)
    (hPerCaseSave : ∀ x ∈ batch, candCaseTicks x + perCaseSaved ≤ natTeacherCaseTicks x)
    (hAmortized : offlineBuildTicks < batch.length * perCaseSaved) :
    let studentPol := determine19GuardedStudentPolicy20 detOf fastPrimaryPol normativeRecoveryPol
    studentPol xErr = normativeRecoveryPol xErr ∧
    studentPol xErr ≠ teacherPol xErr ∧
    trueSuccessCount20 specOf initOf teacherPol batch <
      trueSuccessCount20 specOf initOf studentPol batch ∧
    offlineBuildTicks + GroupE19.batchCaseCostSum19 candCaseTicks batch <
      GroupE19.batchCaseCostSum19 natTeacherCaseTicks batch := by
  let studentPol := determine19GuardedStudentPolicy20 detOf fastPrimaryPol normativeRecoveryPol
  have hRouteErr : studentPol xErr = normativeRecoveryPol xErr := by
    dsimp only [studentPol, determine19GuardedStudentPolicy20]
    cases hD : detOf xErr with
    | determined facts claims =>
      exact False.elim (hDetBlockedAtErr facts claims hD)
    | conflictUnresolved _ _ _ => rfl
    | missingRequired _ => rfl
    | openExtensionHold _ => rfl
    | temporalInapplicable _ _ => rfl
  have hStudPassErr :
      GroupA19.SatisfiesTrueTask19 (specOf xErr) (initOf xErr) (studentPol xErr) = true := by
    rw [hRouteErr]
    exact hRecoveryPassesAtErr
  have hDisagree : studentPol xErr ≠ teacherPol xErr := by
    intro hEq
    have hBad : true = false := by
      rw [← hStudPassErr, hEq, hTeacherFailsAtErr]
    cases hBad
  have hStrictCount :
      trueSuccessCount20 specOf initOf teacherPol batch <
        trueSuccessCount20 specOf initOf studentPol batch := by
    clear hPerCaseSave hAmortized
    induction batch with
    | nil =>
      cases hMemErr
    | cons x xs ih =>
      unfold trueSuccessCount20
      rcases List.mem_cons.mp hMemErr with hHead | hInTail
      · subst hHead
        have hTailLe := studentAtLeastTeacherTrueSuccess20 specOf initOf teacherPol studentPol xs
          (fun y hy => hPreserves y (List.mem_cons.mpr (Or.inr hy)))
        rw [hTeacherFailsAtErr]
        change 0 + trueSuccessCount20 specOf initOf teacherPol xs <
          (match GroupA19.SatisfiesTrueTask19 (specOf xErr) (initOf xErr) (studentPol xErr) with
           | true => 1 | false => 0) + trueSuccessCount20 specOf initOf studentPol xs
        rw [hStudPassErr]
        dsimp only
        omega
      · have hTailLt := ih hInTail (fun y hy => hPreserves y (List.mem_cons.mpr (Or.inr hy)))
        cases hTx : GroupA19.SatisfiesTrueTask19 (specOf x) (initOf x) (teacherPol x) with
        | false =>
          cases GroupA19.SatisfiesTrueTask19 (specOf x) (initOf x) (studentPol x) <;>
            (dsimp only; omega)
        | true =>
          have hSx : GroupA19.SatisfiesTrueTask19 (specOf x) (initOf x) (studentPol x) = true :=
            hPreserves x (List.mem_cons.mpr (Or.inl rfl)) hTx
          change 1 + trueSuccessCount20 specOf initOf teacherPol xs <
            (match GroupA19.SatisfiesTrueTask19 (specOf x) (initOf x) (studentPol x) with
             | true => 1 | false => 0) + trueSuccessCount20 specOf initOf studentPol xs
          rw [hSx]
          dsimp only
          omega
  have hCostSum := batchPerCaseSavingSum20 candCaseTicks natTeacherCaseTicks perCaseSaved batch hPerCaseSave
  have hCostStrict :
      offlineBuildTicks + GroupE19.batchCaseCostSum19 candCaseTicks batch <
        GroupE19.batchCaseCostSum19 natTeacherCaseTicks batch := by
    omega
  exact ⟨hRouteErr, hDisagree, hStrictCount, hCostStrict⟩

/-- Concrete 16-case statutory provenance batch (`12` valid ancestor-provenance cases + `4`
    parent-revoked cases, tagged `.syntheticModelWitness`):
    - Imperfect teacher blindly emits `.fastIssueOnRevoked` everywhere, succeeding on `12/16`
      and failing `GroupA19.provenanceTaskSpec19` on all `4` revoked-parent cases;
    - Controlled student guarded by `GroupA19.determine19` (`ruleId = 586, reqKeys = [1]`)
      uses fast `.fastIssueOnRevoked` when `.determined` (`12` cases, `64` ticks/case) and
      routes `.missingRequired [1]` to `.recheckAndRebind` (`4` cases, `192` ticks/case including
      re-verification), achieving **`16/16 > 12/16` true-task completions** AND **`2536 < 8192`
      total batch model ticks** (including `1000` offline compilation ticks vs `512` ticks/case
      for the unsliced `V = 512` teacher)! -/
def concreteProvenanceDetOf20 (parentValid : Bool) : DetStatus19 :=
  let stampOk : Panel.Stamp := ⟨1001, 1, 586, 1, 1, 0⟩
  let stampStale : Panel.Stamp := ⟨1001, 0, 586, 1, 1, 0⟩
  let evParent : EvidenceItem19 :=
    { evId := 1, sourceHash := 11, parentId := none,
      validStamp := if parentValid then stampOk else stampStale,
      eventTime := 20260110, authRank := 5, claimKey := 0, claimVal := 1, acknowledged := true }
  let evChild : EvidenceItem19 :=
    { evId := 2, sourceHash := 22, parentId := some 1,
      validStamp := stampOk,
      eventTime := 20260110, authRank := 5, claimKey := 1, claimVal := 57200, acknowledged := true }
  let view : GroupA19.IdentifiedView19 := ⟨[], .known 1, [evParent, evChild], [], []⟩
  let rule : StatuteRule19 := ⟨586, 20210101, 20991231, 5, [1]⟩
  GroupA19.determine19 view rule 20260115 20260120 stampOk [] [] []

def concreteProvenanceBatch16_20 : List Bool :=
  List.replicate 12 true ++ List.replicate 4 false

theorem concreteStudentExceedsTeacherBatchWitness20 :
    let witnessKind : Closure19.WitnessEpistemicKind19 := .syntheticModelWitness
    let specOf : Bool → GroupA19.TrueTaskSpec19 Bool GroupA19.ProvenanceAction19 Int :=
      fun _ => GroupA19.provenanceTaskSpec19
    let teacherPol : Bool → List GroupA19.ProvenanceAction19 :=
      fun _ => [.fastIssueOnRevoked]
    let studentPol : Bool → List GroupA19.ProvenanceAction19 :=
      determine19GuardedStudentPolicy20 concreteProvenanceDetOf20
        (fun _ => [.fastIssueOnRevoked])
        (fun _ => [.recheckAndRebind])
    let candTicks : Bool → Nat := fun pv => if pv then 64 else 192
    let natTicks : Bool → Nat := fun _ => 512
    let offlineBuildTicks : Nat := 1000
    witnessKind = .syntheticModelWitness ∧
    concreteProvenanceBatch16_20.length = 16 ∧
    concreteProvenanceDetOf20 true = .determined [(1, 57200)] [] ∧
    concreteProvenanceDetOf20 false = .missingRequired [1] ∧
    trueSuccessCount20 specOf id teacherPol concreteProvenanceBatch16_20 = 12 ∧
    trueSuccessCount20 specOf id studentPol concreteProvenanceBatch16_20 = 16 ∧
    trueSuccessCount20 specOf id teacherPol concreteProvenanceBatch16_20 <
      trueSuccessCount20 specOf id studentPol concreteProvenanceBatch16_20 ∧
    offlineBuildTicks + GroupE19.batchCaseCostSum19 candTicks concreteProvenanceBatch16_20 = 2536 ∧
    GroupE19.batchCaseCostSum19 natTicks concreteProvenanceBatch16_20 = 8192 ∧
    offlineBuildTicks + GroupE19.batchCaseCostSum19 candTicks concreteProvenanceBatch16_20 <
      GroupE19.batchCaseCostSum19 natTicks concreteProvenanceBatch16_20 := by
  dsimp only
  decide

/-! ## 3. Pigeonhole Task-Quotient Lower Bounds & Information-Conservation Separation -/

/-- **Pigeonhole Legal Task Failure Lower Bound (`pigeonholeInsufficientCodesFailsLegalTask20`)**:
    when a bounded legal task on `X` has `M` pairwise action-disjoint equivalence class
    representatives `rep : Fin M → X` (`∀ i != j, viable(rep i) ∩ viable(rep j) = ∅`),
    ANY compressed representation `enc : X → Fin K` with `K < M` distinguishable codes and ANY
    decoder `dec : Fin K → Action` collides on two distinct classes `i != j` and **necessarily
    fails the legal task** (`dec (enc (rep idx)) ∉ viable (rep idx)`) on at least one of them! -/
theorem pigeonholeInsufficientCodesFailsLegalTask20 {X Action : Type}
    {M K : Nat} (hInsufficient : K < M)
    (rep : Fin M → X)
    (viable : X → List Action)
    (hPairwiseDisjoint : ∀ i j : Fin M, i ≠ j →
      ∀ a : Action, ¬ (a ∈ viable (rep i) ∧ a ∈ viable (rep j)))
    (enc : X → Fin K) (dec : Fin K → Action) :
    ∃ i j : Fin M,
      i ≠ j ∧
      enc (rep i) = enc (rep j) ∧
      (dec (enc (rep i)) ∉ viable (rep i) ∨ dec (enc (rep j)) ∉ viable (rep j)) := by
  obtain ⟨i, j, hNe, hColl⟩ :=
    GroupB19.finitePigeonholeCollision19 hInsufficient (fun idx => enc (rep idx))
  refine ⟨i, j, hNe, hColl, ?_⟩
  by_cases hInI : dec (enc (rep i)) ∈ viable (rep i)
  · right
    intro hInJ
    rw [← hColl] at hInJ
    exact hPairwiseDisjoint i j hNe (dec (enc (rep i))) ⟨hInI, hInJ⟩
  · left
    exact hInI

/-- Positive-scaled action-tariff family zero-excess worst-case decision loss predicate:
    encodes that for every positive scale `0 < scale` and every action tariff `tariff : Action → Int`,
    some decoder `dec : Z → Action` achieves legal-menu membership and zero excess worst-case loss
    across all inputs `x : X`. -/
def AchievesTariffFamilyZeroExcess20 {X Z Action : Type}
    (legal : X → List Action) (wcLoss : X → Action → Int) (enc : X → Z) : Prop :=
  ∀ (scale : Nat), 0 < scale → ∀ (tariff : Action → Int),
    ∃ dec : Z → Action, ∀ x : X,
      dec (enc x) ∈ legal x ∧
      ∀ b ∈ legal x,
        (scale : Int) * wcLoss x (dec (enc x)) + tariff (dec (enc x)) ≤
          (scale : Int) * wcLoss x b + tariff b

/-- **Task-Equivalence Quotient Tariff-Family Lower Bound (`pigeonholeInsufficientCodesFailsTaskEquivFamily20`)**:
    if `M` legal cases `rep : Fin M → X` lie in distinct `GroupA19.TaskEquiv19` equivalence classes,
    no `K`-code representation with `K < M` can achieve zero-excess worst-case decision loss across
    all positive-scaled action-tariff objectives `(scale, tariff)`. -/
theorem pigeonholeInsufficientCodesFailsTaskEquivFamily20 {X Action : Type} [DecidableEq Action]
    {M K : Nat} (hInsufficient : K < M)
    (legal : X → List Action) (hNonempty : ∀ x : X, legal x ≠ [])
    (wcLoss : X → Action → Int)
    (defaultAct : Action)
    (rep : Fin M → X)
    (hDistinctClasses : ∀ i j : Fin M, i ≠ j → ¬ GroupA19.TaskEquiv19 legal wcLoss (rep i) (rep j))
    (enc : X → Fin K) :
    ¬ AchievesTariffFamilyZeroExcess20 legal wcLoss enc := by
  intro hAllZeroExcess
  have hFibEquiv :=
    (GroupA19.worstCase_family_zeroExcess_iff_taskEquiv legal hNonempty wcLoss enc defaultAct).mp
      hAllZeroExcess
  obtain ⟨i, j, hNe, hColl⟩ :=
    GroupB19.finitePigeonholeCollision19 hInsufficient (fun idx => enc (rep idx))
  exact hDistinctClasses i j hNe (hFibEquiv (rep i) (rep j) hColl)

private theorem pow2_pos20 (k : Nat) : 0 < 2 ^ k := by
  induction k with
  | zero => decide
  | succ n ih =>
    rw [Nat.pow_succ]
    omega

private theorem pow2_lt_succ20 (k : Nat) : 2 ^ k < 2 ^ (k + 1) := by
  have hPos := pow2_pos20 k
  rw [Nat.pow_succ]
  omega

theorem pow2_strict_mono20 {r N : Nat} (hLt : r < N) : 2 ^ r < 2 ^ N := by
  induction N with
  | zero =>
    omega
  | succ n ih =>
    by_cases hr : r = n
    · subst hr
      exact pow2_lt_succ20 r
    · have h1 : r < n := by omega
      have h2 := ih h1
      have h3 := pow2_lt_succ20 n
      omega

/-- Duplicate-free enumeration of `Fin n` for exact finite cardinality & unrecoverable-corpus counting. -/
def enumFin20 : (n : Nat) → List (Fin n)
  | 0 => []
  | n + 1 =>
    ⟨0, by omega⟩ :: (enumFin20 n).map (fun i => ⟨i.val + 1, by have h := i.isLt; omega⟩)

private theorem enumFin20_length (n : Nat) : (enumFin20 n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp [enumFin20, ih]

private theorem mem_enumFin20 (n : Nat) (x : Fin n) : x ∈ enumFin20 n := by
  induction n with
  | zero => exact Fin.elim0 x
  | succ n ih =>
    cases hx : x.val with
    | zero =>
      have hEq : x = ⟨0, by omega⟩ := Fin.ext hx
      rw [hEq]
      exact List.mem_cons.mpr (Or.inl rfl)
    | succ k =>
      let prev : Fin n := ⟨k, by have h := x.isLt; omega⟩
      have hIn : prev ∈ enumFin20 n := ih prev
      have hSuccLt : prev.val + 1 < n + 1 := by
        have h := prev.isLt
        omega
      have hMapEq : (⟨prev.val + 1, hSuccLt⟩ : Fin (n + 1)) = x :=
        Fin.ext (by dsimp only [prev]; omega)
      apply List.mem_cons.mpr
      right
      exact List.mem_map.mpr ⟨prev, hIn, hMapEq⟩

private inductive NoDupList20 {α : Type} : List α → Prop where
  | nil : NoDupList20 []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDupList20 xs → NoDupList20 (x :: xs)

private theorem noDupList20_filter {α : Type} (p : α → Bool) :
    ∀ {xs : List α}, NoDupList20 xs → NoDupList20 (xs.filter p)
  | [], .nil => .nil
  | x :: xs, .cons hNotMem hTail => by
    unfold List.filter
    cases p x with
    | false =>
      exact noDupList20_filter p hTail
    | true =>
      refine .cons ?_ (noDupList20_filter p hTail)
      intro hInFilt
      exact hNotMem (List.mem_filter.mp hInFilt).1

private theorem enumFin20_noDup (n : Nat) : NoDupList20 (enumFin20 n) := by
  induction n with
  | zero => exact .nil
  | succ n ih =>
    unfold enumFin20
    refine .cons ?_ ?_
    · intro hIn
      obtain ⟨j, _, hEq⟩ := List.mem_map.mp hIn
      have hv : j.val + 1 = 0 := congrArg Fin.val hEq
      omega
    · generalize enumFin20 n = xs at ih
      induction ih with
      | nil => exact .nil
      | @cons a tl hNotIn _ ihMap =>
        simp only [List.map]
        refine .cons ?_ ihMap
        intro hInTl
        obtain ⟨b, hbIn, hEq⟩ := List.mem_map.mp hInTl
        have hv : b.val + 1 = a.val + 1 := congrArg Fin.val hEq
        have hba : b = a := Fin.ext (by omega)
        rw [hba] at hbIn
        exact hNotIn hbIn

private def listGetFin20 {α : Type} : (xs : List α) → Fin xs.length → α
  | [], i => Fin.elim0 i
  | x :: _, ⟨0, _⟩ => x
  | _ :: xs, ⟨k + 1, hk⟩ => listGetFin20 xs ⟨k, by simp at hk; omega⟩

private theorem listGetFin20_mem {α : Type} :
    ∀ (xs : List α) (i : Fin xs.length), listGetFin20 xs i ∈ xs
  | [], i => Fin.elim0 i
  | x :: xs, ⟨0, _⟩ => List.mem_cons.mpr (Or.inl rfl)
  | x :: xs, ⟨k + 1, hk⟩ =>
    List.mem_cons.mpr (Or.inr (listGetFin20_mem xs ⟨k, by simp at hk; omega⟩))

private theorem listGetFin20_inj_of_noDup {α : Type} :
    ∀ {xs : List α}, NoDupList20 xs →
      ∀ (i j : Fin xs.length), listGetFin20 xs i = listGetFin20 xs j → i = j
  | [], .nil, i, _, _ => Fin.elim0 i
  | x :: xs, .cons hNotMem hTail, ⟨0, _⟩, ⟨0, _⟩, _ => Fin.ext rfl
  | x :: xs, .cons hNotMem _, ⟨0, _⟩, ⟨k2 + 1, hk2⟩, hEq => by
    dsimp only [listGetFin20] at hEq
    have hMem : listGetFin20 xs ⟨k2, by simp at hk2; omega⟩ ∈ xs :=
      listGetFin20_mem xs ⟨k2, by simp at hk2; omega⟩
    rw [← hEq] at hMem
    exact False.elim (hNotMem hMem)
  | x :: xs, .cons hNotMem _, ⟨k1 + 1, hk1⟩, ⟨0, _⟩, hEq => by
    dsimp only [listGetFin20] at hEq
    have hMem : listGetFin20 xs ⟨k1, by simp at hk1; omega⟩ ∈ xs :=
      listGetFin20_mem xs ⟨k1, by simp at hk1; omega⟩
    rw [hEq] at hMem
    exact False.elim (hNotMem hMem)
  | x :: xs, .cons _ hTail, ⟨k1 + 1, hk1⟩, ⟨k2 + 1, hk2⟩, hEq => by
    dsimp only [listGetFin20] at hEq
    have hSub := listGetFin20_inj_of_noDup hTail
      ⟨k1, by simp at hk1; omega⟩ ⟨k2, by simp at hk2; omega⟩ hEq
    have hv : k1 = k2 := congrArg Fin.val hSub
    exact Fin.ext (by dsimp only; omega)

private theorem decide_false_of_not20 {p : Prop} [Decidable p] (h : ¬ p) :
    decide p = false :=
  Bool.eq_false_iff.mpr (fun ht => h (of_decide_eq_true ht))

private theorem filter_complement_length_sum20 {α : Type} (xs : List α)
    (p : α → Prop) [DecidablePred p] :
    (xs.filter (fun x => decide (p x))).length +
      (xs.filter (fun x => decide (¬ p x))).length = xs.length := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    by_cases hp : p hd
    · have h1 : decide (p hd) = true := decide_eq_true_eq.mpr hp
      have h2 : decide (¬ p hd) = false := decide_false_of_not20 (fun hn => hn hp)
      simp only [List.filter, h1, h2, List.length_cons]
      omega
    · have h1 : decide (p hd) = false := decide_false_of_not20 hp
      have h2 : decide (¬ p hd) = true := decide_eq_true_eq.mpr hp
      simp only [List.filter, h1, h2, List.length_cons]
      omega

/-- Exact count of `N`-bit raw documents recoverable by `(enc, recon)`. -/
def countRecoveredRawDocs20 {N r : Nat}
    (enc : Fin (2 ^ N) → Fin (2 ^ r))
    (recon : Fin (2 ^ r) → Fin (2 ^ N)) : Nat :=
  ((enumFin20 (2 ^ N)).filter (fun x => decide (recon (enc x) = x))).length

/-- Exact count of `N`-bit raw documents that CANNOT be recovered by `(enc, recon)`. -/
def countUnrecoverableRawDocs20 {N r : Nat}
    (enc : Fin (2 ^ N) → Fin (2 ^ r))
    (recon : Fin (2 ^ r) → Fin (2 ^ N)) : Nat :=
  ((enumFin20 (2 ^ N)).filter (fun x => decide (recon (enc x) ≠ x))).length

/-- Explicit computable `r`-bit legal task quotient encoder (`M ≤ 2^r`). -/
def encodeLegalTaskQuotient20 {N r M : Nat}
    (classOf : Fin (2 ^ N) → Fin M) (hMLe : M ≤ 2 ^ r)
    (x : Fin (2 ^ N)) : Fin (2 ^ r) :=
  ⟨(classOf x).val, by have h := (classOf x).isLt; omega⟩

/-- Explicit computable `r`-bit legal task quotient decoder (`0 < M`). -/
def decodeLegalTaskAction20 {r M : Nat} {Action : Type}
    (classAct : Fin M → Action) (hMPos : 0 < M)
    (z : Fin (2 ^ r)) : Action :=
  if hz : z.val < M then
    classAct ⟨z.val, hz⟩
  else
    classAct ⟨0, hMPos⟩

/-- **Information Conservation vs Bounded Legal Task Sufficiency Separation Theorem
    (`informationConservationTaskQuotientSeparation20`)**:
    On raw text/token space `Fin (2^N)` (`|X_raw| = 2^N`) with `r < N` controlled cutset bits
    and a bounded legal task quotient `classOf : Fin (2^N) → Fin M` of size `0 < M ≤ 2^r`:
    1. **Information Conservation (No Lossless Raw-Corpus Recovery & No Universal Compression)**:
       For EVERY `r`-bit encoder `enc` and EVERY reconstruction decoder `recon`:
       - `enc` collides on distinct raw texts (`∃ x1 != x2, enc x1 = enc x2`);
       - At most `2^r` raw texts are recoverable (`countRecoveredRawDocs20 enc recon ≤ 2^r`),
         and at least `2^N - 2^r > 0` raw texts are strictly unrecoverable
         (`2^N - 2^r ≤ countUnrecoverableRawDocs20 enc recon`, `∃ x, recon (enc x) != x`);
       - On the raw-identity loss `rawLoss a x = (0 if a = x else 1)`, EVERY `r`-bit `(enc, dec)`
         suffers worst-case loss `≥ 1` on some raw input.
    2. **Bounded Legal Task Sufficiency (`M ≤ 2^r`)**:
       The computable `r`-bit quotient `(encodeLegalTaskQuotient20, decodeLegalTaskAction20)`
       maps equal codes to `GroupA19.TaskEquiv19`-equivalent cases and achieves **exact zero excess
       legal-task decision loss across ALL `2^N` raw documents**! -/
theorem informationConservationTaskQuotientSeparation20 {Action : Type}
    {N r M : Nat}
    (hBitStrict : r < N)
    (hMPos : 0 < M)
    (hMLe : M ≤ 2 ^ r)
    (classOf : Fin (2 ^ N) → Fin M)
    (legal : Fin (2 ^ N) → List Action)
    (wcLoss : Fin (2 ^ N) → Action → Int)
    (classAct : Fin M → Action)
    (hClassEquiv : ∀ x1 x2 : Fin (2 ^ N),
      classOf x1 = classOf x2 → GroupA19.TaskEquiv19 legal wcLoss x1 x2)
    (hClassOpt : ∀ x : Fin (2 ^ N),
      classAct (classOf x) ∈ legal x ∧
      ∀ b ∈ legal x, wcLoss x (classAct (classOf x)) ≤ wcLoss x b) :
    let encTask := encodeLegalTaskQuotient20 classOf hMLe
    let decTask := decodeLegalTaskAction20 classAct hMPos
    let rawLoss : Fin (2 ^ N) → Fin (2 ^ N) → Int := fun a x => if a = x then 0 else 1
    (2 ^ r < 2 ^ N) ∧
    (∀ enc : Fin (2 ^ N) → Fin (2 ^ r),
      ∃ x1 x2 : Fin (2 ^ N), x1 ≠ x2 ∧ enc x1 = enc x2) ∧
    (∀ (enc : Fin (2 ^ N) → Fin (2 ^ r)) (recon : Fin (2 ^ r) → Fin (2 ^ N)),
      countRecoveredRawDocs20 enc recon + countUnrecoverableRawDocs20 enc recon = 2 ^ N ∧
      countRecoveredRawDocs20 enc recon ≤ 2 ^ r ∧
      2 ^ N - 2 ^ r ≤ countUnrecoverableRawDocs20 enc recon ∧
      0 < countUnrecoverableRawDocs20 enc recon ∧
      ∃ x : Fin (2 ^ N), recon (enc x) ≠ x ∧ 1 ≤ rawLoss (recon (enc x)) x) ∧
    (∀ x1 x2 : Fin (2 ^ N), encTask x1 = encTask x2 →
      GroupA19.TaskEquiv19 legal wcLoss x1 x2) ∧
    (∀ x : Fin (2 ^ N),
      decTask (encTask x) ∈ legal x ∧
      ∀ b ∈ legal x, wcLoss x (decTask (encTask x)) ≤ wcLoss x b) := by
  have hPowLt : 2 ^ r < 2 ^ N := pow2_strict_mono20 hBitStrict
  refine ⟨hPowLt, ?_, ?_, ?_, ?_⟩
  · intro enc
    exact GroupB19.finitePigeonholeCollision19 hPowLt enc
  · intro enc recon
    have hPart :
        countRecoveredRawDocs20 enc recon + countUnrecoverableRawDocs20 enc recon = 2 ^ N := by
      unfold countRecoveredRawDocs20 countUnrecoverableRawDocs20
      have hSum := filter_complement_length_sum20 (enumFin20 (2 ^ N))
        (fun x => recon (enc x) = x)
      rw [enumFin20_length] at hSum
      exact hSum
    let recList := (enumFin20 (2 ^ N)).filter (fun x => decide (recon (enc x) = x))
    have hNoDupRec : NoDupList20 recList :=
      noDupList20_filter (fun x => decide (recon (enc x) = x)) (enumFin20_noDup (2 ^ N))
    let injFn : Fin recList.length → Fin (2 ^ r) := fun i => enc (listGetFin20 recList i)
    have hInj : ∀ i j : Fin recList.length, injFn i = injFn j → i = j := by
      intro i j hCodeEq
      have hMemI : listGetFin20 recList i ∈ recList := listGetFin20_mem recList i
      have hMemJ : listGetFin20 recList j ∈ recList := listGetFin20_mem recList j
      have hRecI : recon (enc (listGetFin20 recList i)) = listGetFin20 recList i :=
        of_decide_eq_true (List.mem_filter.mp hMemI).2
      have hRecJ : recon (enc (listGetFin20 recList j)) = listGetFin20 recList j :=
        of_decide_eq_true (List.mem_filter.mp hMemJ).2
      have hDocEq : listGetFin20 recList i = listGetFin20 recList j := by
        dsimp only [injFn] at hCodeEq
        rw [← hRecI, hCodeEq, hRecJ]
      exact listGetFin20_inj_of_noDup hNoDupRec i j hDocEq
    have hRecLe : countRecoveredRawDocs20 enc recon ≤ 2 ^ r :=
      GroupB19.finiteInjectionBound19 injFn hInj
    have hUnrecGe : 2 ^ N - 2 ^ r ≤ countUnrecoverableRawDocs20 enc recon := by omega
    have hUnrecPos : 0 < countUnrecoverableRawDocs20 enc recon := by omega
    let unrecList := (enumFin20 (2 ^ N)).filter (fun x => decide (recon (enc x) ≠ x))
    have hWitness : ∃ x : Fin (2 ^ N),
        recon (enc x) ≠ x ∧ 1 ≤ (if recon (enc x) = x then (0 : Int) else 1) := by
      cases hU : unrecList with
      | nil =>
        have hLen0 : countUnrecoverableRawDocs20 enc recon = 0 := by
          change unrecList.length = 0
          rw [hU]
          rfl
        omega
      | cons xBad _ =>
        have hInU : xBad ∈ unrecList := by rw [hU]; exact List.mem_cons.mpr (Or.inl rfl)
        have hNeBad : recon (enc xBad) ≠ xBad :=
          of_decide_eq_true (List.mem_filter.mp hInU).2
        refine ⟨xBad, hNeBad, ?_⟩
        rw [if_neg hNeBad]
        exact Int.le_refl 1
    exact ⟨hPart, hRecLe, hUnrecGe, hUnrecPos, hWitness⟩
  · intro x1 x2 hEncEq
    have hv : (classOf x1).val = (classOf x2).val := congrArg (fun z : Fin (2 ^ r) => z.val) hEncEq
    exact hClassEquiv x1 x2 (Fin.ext hv)
  · intro x
    have hLtM : (encodeLegalTaskQuotient20 classOf hMLe x).val < M := (classOf x).isLt
    have hDecEq :
        decodeLegalTaskAction20 classAct hMPos (encodeLegalTaskQuotient20 classOf hMLe x) =
          classAct (classOf x) := by
      unfold decodeLegalTaskAction20
      rw [dif_pos hLtM]
      have hFinEq : (⟨(encodeLegalTaskQuotient20 classOf hMLe x).val, hLtM⟩ : Fin M) =
          classOf x := Fin.ext rfl
      rw [hFinEq]
    rw [hDecEq]
    exact hClassOpt x

private theorem twelve_le_two_pow_four20 : 12 ≤ 2 ^ 4 := by decide

set_option exponentiation.threshold 1024 in
/-- Concrete quantitative separation witness (`N = 1024` raw document bits = `2^1024` open texts
    vs `r = 4` controlled cutset bits = `16` codes for `M = 12` statutory deposit equivalence classes):
    every `4`-bit controlled representation leaves `≥ 2^1024 - 16` raw documents unrecoverable
    (honoring information conservation and non-memorization of raw corpus text), while achieving
    **exact zero excess legal-task loss** across all `2^1024` documents! -/
theorem concreteCorpusVsLegalQuotientWitness20 :
    let N : Nat := 1024
    let r : Nat := 4
    let M : Nat := 12
    let classOf : Fin (2 ^ N) → Fin M := fun x => ⟨x.val % 12, by omega⟩
    let legal : Fin (2 ^ N) → List Nat := fun _ => [0, 1]
    let wcLoss : Fin (2 ^ N) → Nat → Int :=
      fun x a => if a = (x.val % 12) % 2 then 0 else 10
    let classAct : Fin M → Nat := fun c => c.val % 2
    let encTask := encodeLegalTaskQuotient20 classOf twelve_le_two_pow_four20
    let decTask := decodeLegalTaskAction20 classAct (by omega : 0 < 12)
    (∀ (enc : Fin (2 ^ N) → Fin (2 ^ r)) (recon : Fin (2 ^ r) → Fin (2 ^ N)),
      countRecoveredRawDocs20 enc recon ≤ 16 ∧
      2 ^ 1024 - 16 ≤ countUnrecoverableRawDocs20 enc recon ∧
      ∃ x : Fin (2 ^ N), recon (enc x) ≠ x) ∧
    (∀ x : Fin (2 ^ N),
      decTask (encTask x) ∈ legal x ∧
      ∀ b ∈ legal x, wcLoss x (decTask (encTask x)) ≤ wcLoss x b ∧
        wcLoss x (decTask (encTask x)) = 0) := by
  let classOf : Fin (2 ^ 1024) → Fin 12 := fun x => ⟨x.val % 12, by omega⟩
  let legal : Fin (2 ^ 1024) → List Nat := fun _ => [0, 1]
  let wcLoss : Fin (2 ^ 1024) → Nat → Int :=
    fun x a => if a = (x.val % 12) % 2 then 0 else 10
  let classAct : Fin 12 → Nat := fun c => c.val % 2
  have h16 : (2 ^ 4 : Nat) = 16 := by decide
  have hClassEquiv : ∀ x1 x2 : Fin (2 ^ 1024),
      classOf x1 = classOf x2 → GroupA19.TaskEquiv19 legal wcLoss x1 x2 := by
    intro x1 x2 hEq
    have hv : x1.val % 12 = x2.val % 12 := congrArg Fin.val hEq
    refine ⟨fun _ => Iff.rfl, ?_⟩
    intro a _ b _
    dsimp only [wcLoss]
    rw [hv]
  have hClassOpt : ∀ x : Fin (2 ^ 1024),
      classAct (classOf x) ∈ legal x ∧
      ∀ b ∈ legal x, wcLoss x (classAct (classOf x)) ≤ wcLoss x b := by
    intro x
    have hMem : (x.val % 12) % 2 ∈ ([0, 1] : List Nat) := by
      by_cases h0 : (x.val % 12) % 2 = 0
      · rw [h0]; exact List.mem_cons.mpr (Or.inl rfl)
      · have h1 : (x.val % 12) % 2 = 1 := by omega
        rw [h1]; exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))
    refine ⟨hMem, ?_⟩
    intro b _
    dsimp only [wcLoss, classAct, classOf]
    rw [if_pos rfl]
    split <;> omega
  have hMain := informationConservationTaskQuotientSeparation20
    (by omega : 4 < 1024) (by omega : 0 < 12) twelve_le_two_pow_four20
    classOf legal wcLoss classAct hClassEquiv hClassOpt
  refine ⟨?_, ?_⟩
  · intro enc recon
    have hInfo := hMain.2.2.1 enc recon
    have hRec16 : countRecoveredRawDocs20 enc recon ≤ 16 := by
      have hr := hInfo.2.1
      rw [h16] at hr
      exact hr
    have hUnrec16 : 2 ^ 1024 - 16 ≤ countUnrecoverableRawDocs20 enc recon := by
      have hu := hInfo.2.2.1
      rw [h16] at hu
      exact hu
    obtain ⟨xBad, hNeBad, _⟩ := hInfo.2.2.2.2
    exact ⟨hRec16, hUnrec16, ⟨xBad, hNeBad⟩⟩
  · intro x
    have hOptX := hMain.2.2.2.2 x
    refine ⟨hOptX.1, ?_⟩
    intro b hb
    refine ⟨hOptX.2 b hb, ?_⟩
    have hLtM : (encodeLegalTaskQuotient20 classOf twelve_le_two_pow_four20 x).val < 12 :=
      (classOf x).isLt
    unfold decodeLegalTaskAction20
    rw [dif_pos hLtM]
    dsimp only [wcLoss, classAct, encodeLegalTaskQuotient20, classOf]
    rw [if_pos rfl]

end Transport20
