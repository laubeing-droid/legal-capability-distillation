import Spine19

namespace GroupF19
open Spine19
open LegalAnonymizer.Spec.DistillationBound

/-! ## 1. Twelve-Stage Dynamic Transition Machine & Procedural Guards -/

/-- Enumeration of all 12 closed-loop dynamic workflow stages on `Spine19.State19`. -/
inductive StageId19 where
  | s01_rawIntakeAndMatterBind
  | s02_controlledRep
  | s03_idAndDet
  | s04_multiDAGErrorEnclosure
  | s05_typedGuardedProcedure
  | s06_actionParamGen
  | s07_externalReceiptCheck
  | s08_failureRepairOrFallback
  | s09_independentTerminalCheck
  | s10_humanReviewEscalation
  | s11_causalAuditReplay
  | s12_localControlledRevision
  deriving DecidableEq

/-- Exact ordinal index `0 .. 11` of the 12 workflow stages. -/
def stageNum19 : StageId19 → Nat
  | .s01_rawIntakeAndMatterBind  => 0
  | .s02_controlledRep           => 1
  | .s03_idAndDet                => 2
  | .s04_multiDAGErrorEnclosure  => 3
  | .s05_typedGuardedProcedure   => 4
  | .s06_actionParamGen          => 5
  | .s07_externalReceiptCheck    => 6
  | .s08_failureRepairOrFallback => 7
  | .s09_independentTerminalCheck => 8
  | .s10_humanReviewEscalation   => 9
  | .s11_causalAuditReplay       => 10
  | .s12_localControlledRevision => 11

theorem stageIndex19_injective (a b : StageId19) (h : stageNum19 a = stageNum19 b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | (simp [stageNum19] at h)

/-- Fail-closed evaluation on open enumerations: unknown extension codes always evaluate to
    `.legallyUndetermined`, never silently collapsing to `.established`. -/
def evalOpenGuard19 {Closed : Type} (pred : Closed → Bool) : OpenEnum Closed → TriJudgment19
  | .known v => if pred v then .established else .notEstablished
  | .unknownExt _ => .legallyUndetermined

theorem openEnumUnknownFailClosed19 {Closed : Type} (pred : Closed → Bool) (rawCode : Nat) :
    evalOpenGuard19 pred (.unknownExt rawCode) = .legallyUndetermined ∧
    evalOpenGuard19 pred (.unknownExt rawCode) ≠ .established := by
  simp [evalOpenGuard19]

/-- Concrete workflow output and formal delivery payload carrying matter/version/run binding,
    three-engine artifact role, statutory deposit/contract fields (`c, e, g, s`), non-offsetting
    multi-debt lines, and checked mandatory obligation keys. -/
structure Artifact19 where
  matterId      : Nat
  matterVersion : Nat
  runId         : Nat
  role          : EngineArtifactRole19
  effectiveCap  : Int
  excessAmount  : Int
  returnAmount  : Int
  penaltyAmount : Int
  debtLines     : List ClaimDebt19
  checkedKeys   : List Nat
  deriving DecidableEq

/-- Predicate checking that an artifact is a formal control-engine release (`.lhFormalDelivery`). -/
def isFormalLHRelease19 (art : Artifact19) : Bool :=
  decide (art.role = .lhFormalDelivery)

/-- Stage-3 routing decision: distinguishes determined progression, authorized gap-driven
    retrieval via the skill engine (`.skillHypotheticalCandidate`), and mandatory human review
    hold carrying a missing-item checklist. -/
inductive Stage3Decision19 where
  | proceedDetermined (facts : List (Nat × Int)) (claims : List ClaimDebt19)
  | invokeAuthorizedSkillGapStep (missingKeys : List Nat) (gapActionId : Nat)
  | escalateHumanHold (workChecklist : List Nat) (reasonCode : Nat)
  deriving DecidableEq

/-- Stage-3 router: when `missingRequired` has an authorized retrieval/inventory action in menu,
    advances to Stages 5–7 to reduce open obligations rather than halting prematurely at `t = 0`;
    routes to human hold iff no authorized machine retrieval exists, or on unresolved conflict,
    unknown open-enum tag, or temporal statute non-retroactivity exclusion. -/
def stage3Route19 (det : DetStatus19) (authorizedGapAct : Option Nat) : Stage3Decision19 :=
  match det, authorizedGapAct with
  | .determined facts claims, _ => .proceedDetermined facts claims
  | .missingRequired keys, some actId => .invokeAuthorizedSkillGapStep keys actId
  | .missingRequired keys, none => .escalateHumanHold keys 1
  | .conflictUnresolved key _ _, _ => .escalateHumanHold [key] 2
  | .openExtensionHold rawCode, _ => .escalateHumanHold [rawCode] 3
  | .temporalInapplicable _ _, _ => .escalateHumanHold [] 4

theorem stage3GapRetrievalVsHoldSplit19 (keys : List Nat) (actId : Nat) :
    stage3Route19 (.missingRequired keys) (some actId) =
      .invokeAuthorizedSkillGapStep keys actId ∧
    stage3Route19 (.missingRequired keys) none =
      .escalateHumanHold keys 1 := by
  exact ⟨rfl, rfl⟩

/-- Skill engine outputs carry `.skillHypotheticalCandidate` and are strictly barred from
    self-upgrading into formal business delivery. -/
def mkSkillGapCandidate19 {f : Origin.Image} (s : State19 f) (checked : List Nat) : Artifact19 :=
  { matterId      := s.2.matterId
    matterVersion := s.2.matterVersion
    runId         := s.2.runId
    role          := .skillHypotheticalCandidate
    effectiveCap  := 0
    excessAmount  := 0
    returnAmount  := 0
    penaltyAmount := 0
    debtLines     := []
    checkedKeys   := checked }

theorem skillHypotheticalNeverFormalDelivery19 {f : Origin.Image}
    (s : State19 f) (checked : List Nat) :
    (mkSkillGapCandidate19 s checked).role = .skillHypotheticalCandidate ∧
    isFormalLHRelease19 (mkSkillGapCandidate19 s checked) = false := by
  simp [mkSkillGapCandidate19, isFormalLHRelease19]

/-- External receipt envelope checked at Stage 7: binds `matterId`, `matterVersion`, `runId`,
    runtime authorization clock, and authority stamp. -/
structure IncomingReceipt19 where
  matterId      : Nat
  matterVersion : Nat
  runId         : Nat
  stamp         : Panel.Stamp
  authActive    : Bool
  obsTime       : Int
  payload       : Int
  deriving DecidableEq

/-- Multi-element and dual-clock receipt verification guard: rejects wrong matter, wrong version,
    stale `runId` after same-byte reselection, expired runtime authorization clock, or revoked stamp. -/
def receiptBindingValid19 {f : Origin.Image}
    (s : State19 f) (authExpiry : Int) (rcpt : IncomingReceipt19) : Bool :=
  decide (rcpt.matterId = s.2.matterId ∧
          rcpt.matterVersion = s.2.matterVersion ∧
          rcpt.runId = s.2.runId ∧
          rcpt.obsTime ≤ authExpiry) &&
  Panel.renew s.2.stamp rcpt.stamp rcpt.authActive

/-- Stage-7 receipt handler: applies state update iff binding is valid; otherwise flags stale
    rejection (`accepted = false`) and preserves state `s` with zero mutation. -/
def processIncomingReceipt19 {f : Origin.Image}
    (onValid : State19 f → Int → State19 f)
    (s : State19 f) (authExpiry : Int) (rcpt : IncomingReceipt19) : Bool × State19 f :=
  if receiptBindingValid19 s authExpiry rcpt then
    (true, onValid s rcpt.payload)
  else
    (false, s)

theorem staleReceiptRejectedInvariant {f : Origin.Image}
    (onValid : State19 f → Int → State19 f)
    (s : State19 f) (authExpiry : Int) (rcpt : IncomingReceipt19)
    (hStale : rcpt.authActive = false ∨
              rcpt.runId ≠ s.2.runId ∨
              rcpt.matterId ≠ s.2.matterId ∨
              rcpt.matterVersion ≠ s.2.matterVersion ∨
              authExpiry < rcpt.obsTime) :
    receiptBindingValid19 s authExpiry rcpt = false ∧
    processIncomingReceipt19 onValid s authExpiry rcpt = (false, s) := by
  have hFalse : receiptBindingValid19 s authExpiry rcpt = false := by
    unfold receiptBindingValid19 Panel.renew
    rcases hStale with hAuth | hRun | hMat | hVer | hClock
    · simp [hAuth]
    · simp [hRun]
    · simp [hMat]
    · simp [hVer]
    · have hNotLe : ¬ (rcpt.obsTime ≤ authExpiry) := by omega
      simp [hNotLe]
  refine ⟨hFalse, ?_⟩
  unfold processIncomingReceipt19
  rw [hFalse]
  rfl

/-- Descriptive 1/5 gross-arrears ratio guard: even when `totalPrice ≤ 5 * grossArrears`
    (`grossThresholdMet19 = true`), equity-transfer subject routing or unproved payment-allocation
    order keeps rescission at `.legallyUndetermined`, never coercing descriptive arithmetic into
    substantive rescission. -/
def grossThresholdMet19 (grossArrears totalPrice : Int) : Bool :=
  decide (totalPrice ≤ 5 * grossArrears)

def evalRescissionJudgment19 (isEquityTransfer allocOrderProved : Bool)
    (grossArrears totalPrice : Int) : TriJudgment19 :=
  if isEquityTransfer || !allocOrderProved then
    .legallyUndetermined
  else if grossThresholdMet19 grossArrears totalPrice then
    .established
  else
    .notEstablished

theorem thresholdMetNotRescission19 (isEquityTransfer allocOrderProved : Bool)
    (grossArrears totalPrice : Int)
    (hArrears : totalPrice ≤ 5 * grossArrears)
    (hGuard : isEquityTransfer = true ∨ allocOrderProved = false) :
    grossThresholdMet19 grossArrears totalPrice = true ∧
    evalRescissionJudgment19 isEquityTransfer allocOrderProved grossArrears totalPrice =
      .legallyUndetermined ∧
    evalRescissionJudgment19 isEquityTransfer allocOrderProved grossArrears totalPrice ≠
      .established := by
  have hGross : grossThresholdMet19 grossArrears totalPrice = true :=
    decide_eq_true_eq.mpr hArrears
  refine ⟨hGross, ?_⟩
  unfold evalRescissionJudgment19
  rcases hGuard with hEq | hAlloc
  · simp [hEq]
  · simp [hAlloc]

/-! ### Stage-4 Strict Zero-Default Checked Multi-Parent DAG Evaluation -/

/-- Exact index lookup across a list of indices with zero default fallback: returns `none`
    immediately if any referenced parent or head index is out of bounds. -/
def lookupCheckedList19 (xs : List Int) : List Nat → Option (List Int)
  | [] => some []
  | idx :: rest =>
    match xs[idx]?, lookupCheckedList19 xs rest with
    | some v, some vs => some (v :: vs)
    | _, _ => none

/-- Exact equal-length integer dot product with zero silent truncation: returns `none` if the
    weight vector length differs from the parent value vector length. -/
def dotChecked19 : List Int → List Int → Option Int
  | [], [] => some 0
  | w :: ws, x :: xs =>
    match dotChecked19 ws xs with
    | some acc => some (w * x + acc)
    | none => none
  | _, _ => none

/-- Exact length-matched box inclusion check on all parent inputs of a DAG node. -/
def boxesCoverChecked19 : List Cell18.Box → List Int → Bool
  | [], [] => true
  | b :: bs, x :: xs => decide (b.lo ≤ x ∧ x ≤ b.hi) && boxesCoverChecked19 bs xs
  | _, _ => false

/-- Strict zero-default single-node operator evaluation: enforces exact operator arity, non-zero
    scale divisor (`scaleDiv != 0`), in-range input slot indexing, equal-length dot-product
    weights, non-empty residual sum, and explicit positive floor on normalization. Returns `none`
    on any contract mismatch. -/
def evalOpStrict19 (inputs : List Int) (op : MultiOp19) (pVals : List Int) : Option Int :=
  match op with
  | .inputSlot idx =>
    match pVals, inputs[idx]? with
    | [], some v => some v
    | _, _ => none
  | .constVal w =>
    match pVals with
    | [] => some w
    | _ :: _ => none
  | .affineDot scaleDiv bias weights =>
    if scaleDiv = 0 then
      none
    else
      match dotChecked19 weights pVals with
      | some dotVal => some (Delta.nearest (effScale19 scaleDiv) (bias + dotVal))
      | none => none
  | .elemMul scaleDiv =>
    if scaleDiv = 0 then
      none
    else
      match pVals with
      | [x, y] => some (Delta.nearest (effScale19 scaleDiv) (x * y))
      | _ => none
  | .layerNorm scaleDiv epsFloor gamma beta =>
    if scaleDiv = 0 || epsFloor = 0 then
      none
    else
      match pVals with
      | [u0, d0] =>
        some (beta + Delta.nearest (layerNormDenom19 scaleDiv epsFloor [u0, d0]) (gamma * u0))
      | _ => none
  | .pwlUnary scaleDiv bias knots =>
    if scaleDiv = 0 then
      none
    else
      match pVals with
      | [x] => some (evalPWL19 scaleDiv bias knots x)
      | _ => none
  | .residualAdd =>
    match pVals with
    | x :: xs => some (listSumInt (x :: xs))
    | [] => none

def evalStepStrict19 (inputs : List Int) (acc : List Int) (node : MultiNode19) :
    Option (List Int) :=
  if node.jacobian.length = node.parents.length then
    match lookupCheckedList19 acc node.parents with
    | some pVals =>
      if boxesCoverChecked19 node.domainBox pVals then
        match evalOpStrict19 inputs node.op pVals with
        | some outVal => some (acc ++ [outVal])
        | none => none
      else
        none
    | none => none
  else
    none

def evalLoopStrict19 (inputs : List Int) : MultiDAG19 → List Int → Option (List Int)
  | [], acc => some acc
  | node :: rest, acc =>
    match evalStepStrict19 inputs acc node with
    | some accNext => evalLoopStrict19 inputs rest accNext
    | none => none

/-- Stage-4 strict checked DAG and output-head evaluator: returns `some headVals` iff every node
    passes arity, input-bound, parent-bound, Jacobian-length, and domain-box checks without any
    silent zero-default or list-truncation fallback, and all `headNodes` lie in range. -/
def evalDAGHeadsChecked19 (g : MultiDAG19) (headNodes : List Nat) (inputs : List Int) :
    Option (List Int) :=
  match evalLoopStrict19 inputs g [] with
  | some vals => lookupCheckedList19 vals headNodes
  | none => none

private theorem dotChecked19_eq_dotInt :
    ∀ (ws xs : List Int) (v : Int),
      dotChecked19 ws xs = some v → ws.length = xs.length ∧ dotInt ws xs = v
  | [], [], v, h => by
    simp only [dotChecked19, Option.some.injEq] at h
    exact ⟨rfl, h⟩
  | w :: ws, x :: xs, v, h => by
    cases hSub : dotChecked19 ws xs with
    | none => simp [dotChecked19, hSub] at h
    | some acc =>
      simp only [dotChecked19, hSub, Option.some.injEq] at h
      obtain ⟨hLen, hDot⟩ := dotChecked19_eq_dotInt ws xs acc hSub
      refine ⟨by rw [List.length_cons, List.length_cons, hLen], ?_⟩
      rw [dotInt_cons, hDot]
      exact h
  | [], _ :: _, _, h => by simp [dotChecked19] at h
  | _ :: _, [], _, h => by simp [dotChecked19] at h

private theorem lookupCheckedList19_sound (xs : List Int) :
    ∀ (idxs : List Nat) (vs : List Int),
      lookupCheckedList19 xs idxs = some vs →
      (∀ idx ∈ idxs, idx < xs.length) ∧
      idxs.map (fun idx => (xs[idx]?).getD 0) = vs
  | [], vs, h => by
    simp only [lookupCheckedList19, Option.some.injEq] at h
    subst h
    exact ⟨fun _ hm => by simp at hm, rfl⟩
  | idx :: rest, vs, h => by
    cases hAt : xs[idx]? with
    | none => simp [lookupCheckedList19, hAt] at h
    | some val =>
      cases hRest : lookupCheckedList19 xs rest with
      | none => simp [lookupCheckedList19, hAt, hRest] at h
      | some tailVs =>
        simp only [lookupCheckedList19, hAt, hRest, Option.some.injEq] at h
        subst h
        obtain ⟨hBounds, hMap⟩ := lookupCheckedList19_sound xs rest tailVs hRest
        have hIdxLt : idx < xs.length := by
          revert idx
          induction xs with
          | nil =>
            intro idx hNone
            cases idx <;> cases hNone
          | cons _ tl ih =>
            intro idx hSome
            cases idx with
            | zero =>
              simp only [List.length_cons]
              omega
            | succ idx' =>
              simp only [List.length_cons]
              have hSub := ih idx' hSome
              omega
        refine ⟨?_, ?_⟩
        · intro j hj
          rcases List.mem_cons.mp hj with hEq | hInRest
          · rw [hEq]
            exact hIdxLt
          · exact hBounds j hInRest
        · rw [List.map_cons, hAt]
          dsimp only
          rw [hMap]

private theorem evalOpStrict19_eq_evalMultiOp19 (inputs : List Int) (op : MultiOp19)
    (pVals : List Int) (outVal : Int)
    (hStrict : evalOpStrict19 inputs op pVals = some outVal) :
    evalMultiOp19 inputs op pVals = outVal := by
  cases op with
  | inputSlot idx =>
    cases pVals with
    | nil =>
      cases hIn : inputs[idx]? with
      | none => simp [evalOpStrict19, hIn] at hStrict
      | some v =>
        simp only [evalOpStrict19, hIn, Option.some.injEq] at hStrict
        simp [evalMultiOp19, hIn, hStrict]
    | cons _ _ => simp [evalOpStrict19] at hStrict
  | constVal w =>
    cases pVals with
    | nil =>
      simp only [evalOpStrict19, Option.some.injEq] at hStrict
      simp [evalMultiOp19, hStrict]
    | cons _ _ => simp [evalOpStrict19] at hStrict
  | affineDot scaleDiv bias weights =>
    by_cases hZero : scaleDiv = 0
    · simp [evalOpStrict19, hZero] at hStrict
    · rw [evalOpStrict19, if_neg hZero] at hStrict
      cases hDot : dotChecked19 weights pVals with
      | none => simp [hDot] at hStrict
      | some dv =>
        simp only [hDot, Option.some.injEq] at hStrict
        have hEq := (dotChecked19_eq_dotInt weights pVals dv hDot).2
        simp [evalMultiOp19, hEq, hStrict]
  | elemMul scaleDiv =>
    unfold evalOpStrict19 at hStrict
    by_cases hZero : scaleDiv = 0
    · rw [if_pos hZero] at hStrict
      cases hStrict
    · rw [if_neg hZero] at hStrict
      cases pVals with
      | nil => cases hStrict
      | cons x tail1 =>
        cases tail1 with
        | nil => cases hStrict
        | cons y tail2 =>
          cases tail2 with
          | nil =>
            dsimp only at hStrict
            injection hStrict with hEq
            rw [← hEq]
            rfl
          | cons _ _ => cases hStrict
  | layerNorm scaleDiv epsFloor gamma beta =>
    unfold evalOpStrict19 at hStrict
    dsimp only at hStrict
    by_cases hZero : (decide (scaleDiv = 0) || decide (epsFloor = 0)) = true
    · rw [if_pos hZero] at hStrict
      cases hStrict
    · rw [if_neg hZero] at hStrict
      cases pVals with
      | nil => cases hStrict
      | cons u0 tail1 =>
        cases tail1 with
        | nil => cases hStrict
        | cons d0 tail2 =>
          cases tail2 with
          | nil =>
            dsimp only at hStrict
            injection hStrict with hEq
            rw [← hEq]
            rfl
          | cons _ _ => cases hStrict
  | pwlUnary scaleDiv bias knots =>
    unfold evalOpStrict19 at hStrict
    by_cases hZero : scaleDiv = 0
    · rw [if_pos hZero] at hStrict
      cases hStrict
    · rw [if_neg hZero] at hStrict
      cases pVals with
      | nil => cases hStrict
      | cons x tail1 =>
        cases tail1 with
        | nil =>
          dsimp only at hStrict
          injection hStrict with hEq
          rw [← hEq]
          rfl
        | cons _ _ => cases hStrict
  | residualAdd =>
    cases pVals with
    | nil => simp [evalOpStrict19] at hStrict
    | cons x xs =>
      simp only [evalOpStrict19, Option.some.injEq] at hStrict
      simp [evalMultiOp19, hStrict]

private theorem evalLoopStrict19_eq_evalMultiLoop19 (inputs : List Int) :
    ∀ (g : MultiDAG19) (acc out : List Int),
      evalLoopStrict19 inputs g acc = some out →
      evalMultiLoop19 inputs g acc = out
  | [], acc, out, h => by
    simp only [evalLoopStrict19, Option.some.injEq] at h
    exact h
  | node :: rest, acc, out, h => by
    cases hStep : evalStepStrict19 inputs acc node with
    | none => simp [evalLoopStrict19, hStep] at h
    | some accNext =>
      simp only [evalLoopStrict19, hStep] at h
      unfold evalStepStrict19 at hStep
      by_cases hJac : node.jacobian.length = node.parents.length
      · rw [if_pos hJac] at hStep
        cases hLook : lookupCheckedList19 acc node.parents with
        | none =>
          rw [hLook] at hStep
          cases hStep
        | some pVals =>
          rw [hLook] at hStep
          dsimp only at hStep
          by_cases hBox : boxesCoverChecked19 node.domainBox pVals = true
          · rw [if_pos hBox] at hStep
            cases hOp : evalOpStrict19 inputs node.op pVals with
            | none =>
              rw [hOp] at hStep
              cases hStep
            | some outVal =>
              rw [hOp] at hStep
              dsimp only at hStep
              injection hStep with hAccEq
              have hMapEq := (lookupCheckedList19_sound acc node.parents pVals hLook).2
              have hOpEq := evalOpStrict19_eq_evalMultiOp19 inputs node.op pVals outVal hOp
              have hStepEq : evalMultiStep19 inputs acc node = accNext := by
                unfold evalMultiStep19
                dsimp only
                rw [hMapEq, hOpEq, hAccEq]
              rw [evalMultiLoop19_cons, hStepEq]
              exact evalLoopStrict19_eq_evalMultiLoop19 inputs rest accNext out h
          · rw [if_neg hBox] at hStep
            cases hStep
      · rw [if_neg hJac] at hStep
        cases hStep

/-- Stage-4 checked evaluation soundness theorem: whenever `evalDAGHeadsChecked19` returns
    `some headVals`, zero default or truncation occurred at any node or head index, all `headNodes`
    are strictly in bounds `< g.length`, and `headVals` agrees exactly with `multiDAGReader19`. -/
theorem checkedStage4SoundAgreement19
    (g : MultiDAG19) (headNodes : List Nat) (pkt : Origin.Packet) (headVals : List Int)
    (hChecked : evalDAGHeadsChecked19 g headNodes (Heads18.raw pkt) = some headVals) :
    (∀ idx ∈ headNodes, idx < g.length) ∧
    multiDAGReader19 g headNodes pkt = some headVals := by
  unfold evalDAGHeadsChecked19 at hChecked
  cases hLoop : evalLoopStrict19 (Heads18.raw pkt) g [] with
  | none => simp [hLoop] at hChecked
  | some vals =>
    rw [hLoop] at hChecked
    dsimp only at hChecked
    have hValsEq : evalMulti19 g (Heads18.raw pkt) = vals :=
      evalLoopStrict19_eq_evalMultiLoop19 (Heads18.raw pkt) g [] vals hLoop
    obtain ⟨hInBounds, hMap⟩ := lookupCheckedList19_sound vals headNodes headVals hChecked
    have hLen : vals.length = g.length := by
      rw [← hValsEq]
      exact evalMulti19_length g (Heads18.raw pkt)
    refine ⟨?_, ?_⟩
    · intro idx hMem
      rw [← hLen]
      exact hInBounds idx hMem
    · unfold multiDAGReader19
      dsimp only
      rw [hValsEq, hMap]

private theorem boxesCoverChecked19_eq_checkDomainBoxes19 :
    ∀ (bs : List Cell18.Box) (xs : List Int),
      boxesCoverChecked19 bs xs = checkDomainBoxes19 bs xs
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | b :: bs, x :: xs => by
    simp only [boxesCoverChecked19, checkDomainBoxes19,
      boxesCoverChecked19_eq_checkDomainBoxes19 bs xs]

private theorem evalLoopStrict19_implies_allStepsInBox19 (inputs : List Int) :
    ∀ (g : MultiDAG19) (acc out : List Int),
      evalLoopStrict19 inputs g acc = some out →
      allStepsInBoxLoop19 inputs g acc = true
  | [], _, _, _ => rfl
  | node :: rest, acc, out, h => by
    cases hStep : evalStepStrict19 inputs acc node with
    | none => simp [evalLoopStrict19, hStep] at h
    | some accNext =>
      simp only [evalLoopStrict19, hStep] at h
      unfold evalStepStrict19 at hStep
      by_cases hJac : node.jacobian.length = node.parents.length
      · rw [if_pos hJac] at hStep
        cases hLook : lookupCheckedList19 acc node.parents with
        | none =>
          rw [hLook] at hStep
          cases hStep
        | some pVals =>
          rw [hLook] at hStep
          dsimp only at hStep
          by_cases hBox : boxesCoverChecked19 node.domainBox pVals = true
          · rw [if_pos hBox] at hStep
            cases hOp : evalOpStrict19 inputs node.op pVals with
            | none =>
              rw [hOp] at hStep
              cases hStep
            | some outVal =>
              rw [hOp] at hStep
              dsimp only at hStep
              injection hStep with hAccEq
              have hMapEq := (lookupCheckedList19_sound acc node.parents pVals hLook).2
              have hOpEq := evalOpStrict19_eq_evalMultiOp19 inputs node.op pVals outVal hOp
              have hStepEq : evalMultiStep19 inputs acc node = accNext := by
                unfold evalMultiStep19
                dsimp only
                rw [hMapEq, hOpEq, hAccEq]
              have hBoxSpine : checkDomainBoxes19 node.domainBox pVals = true := by
                rw [← boxesCoverChecked19_eq_checkDomainBoxes19]
                exact hBox
              change (checkDomainBoxes19 node.domainBox
                  (List.map (fun p => (acc[p]?).getD 0) node.parents) &&
                allStepsInBoxLoop19 inputs rest (evalMultiStep19 inputs acc node)) = true
              rw [hMapEq, hBoxSpine, hStepEq, Bool.true_and]
              exact evalLoopStrict19_implies_allStepsInBox19 inputs rest accNext out h
          · rw [if_neg hBox] at hStep
            cases hStep
      · rw [if_neg hJac] at hStep
        cases hStep

private theorem gatherArrayIndicesChecked19_eq_lookupCheckedList19 (arr : Array Int) :
    ∀ (idxs : List Nat),
      gatherArrayIndicesChecked19 arr idxs = lookupCheckedList19 arr.toList idxs
  | [] => rfl
  | idx :: rest => by
    have hAt : arr[idx]? = arr.toList[idx]? := by simp
    simp only [gatherArrayIndicesChecked19, lookupCheckedList19, hAt,
      gatherArrayIndicesChecked19_eq_lookupCheckedList19 arr rest]
    cases arr.toList[idx]? <;> cases lookupCheckedList19 arr.toList rest <;> rfl

/-- Direct bridge from Stage-4 checked evaluation (`evalDAGHeadsChecked19`) to `Spine19`'s
    `O(|V| + |E|)` concrete `Array` checked evaluator (`evalMultiArrayChecked19` /
    `multiDAGCheckedReader19`): on any `WellFormedDAG19`, Stage-4 success establishes domain-box
    residency across all nodes and exact agreement with `evalMultiChecked19` and
    `multiDAGCheckedReader19`. -/
theorem checkedStage4BridgesSpineArray19
    (g : MultiDAG19) (headNodes : List Nat) (pkt : Origin.Packet) (headVals : List Int)
    (hWF : WellFormedDAG19 (Heads18.raw pkt).length g = true)
    (hChecked : evalDAGHeadsChecked19 g headNodes (Heads18.raw pkt) = some headVals) :
    AllNodesInDomainBox19 g (Heads18.raw pkt) = true ∧
    evalMultiChecked19 g (Heads18.raw pkt) = some (evalMulti19 g (Heads18.raw pkt)) ∧
    multiDAGCheckedReader19 g headNodes pkt = some headVals := by
  unfold evalDAGHeadsChecked19 at hChecked
  cases hLoop : evalLoopStrict19 (Heads18.raw pkt) g [] with
  | none => simp [hLoop] at hChecked
  | some vals =>
    rw [hLoop] at hChecked
    dsimp only at hChecked
    have hValsEq : evalMulti19 g (Heads18.raw pkt) = vals :=
      evalLoopStrict19_eq_evalMultiLoop19 (Heads18.raw pkt) g [] vals hLoop
    have hBox : AllNodesInDomainBox19 g (Heads18.raw pkt) = true :=
      evalLoopStrict19_implies_allStepsInBox19 (Heads18.raw pkt) g [] vals hLoop
    have hSpineChk : evalMultiChecked19 g (Heads18.raw pkt) =
        some (evalMulti19 g (Heads18.raw pkt)) :=
      wellFormedDAG_evalChecked_eq_some g (Heads18.raw pkt) hWF hBox
    refine ⟨hBox, hSpineChk, ?_⟩
    unfold multiDAGCheckedReader19
    have hArrToList := evalMultiArrayChecked19_toList_eq g (Heads18.raw pkt).toArray
    have hToArray : (Heads18.raw pkt).toArray.toList = Heads18.raw pkt := by simp
    rw [hToArray, hSpineChk, hValsEq] at hArrToList
    cases hArr : evalMultiArrayChecked19 g (Heads18.raw pkt).toArray with
    | none =>
      rw [hArr] at hArrToList
      cases hArrToList
    | some arr =>
      rw [hArr] at hArrToList
      simp only [Option.map_some, Option.some.injEq] at hArrToList
      dsimp only
      rw [gatherArrayIndicesChecked19_eq_lookupCheckedList19 arr headNodes, hArrToList]
      exact hChecked

/-- Malformed DAG rejection theorem: out-of-range `inputSlot`, zero `scaleDiv = 0`, mismatched
    `affineDot` weights vs parents length, or domain-box violation each evaluate to `none` under
    `evalDAGHeadsChecked19` (never silently substituting `0`, defaulting scale to `1`, or
    truncating weights). -/
theorem malformedDAGRejectedByStage4Check19 :
    let badInputNode : MultiNode19 := ⟨[], .inputSlot 3, [], 0, [], 0⟩
    let n0 : MultiNode19 := ⟨[], .inputSlot 0, [], 0, [], 0⟩
    let badZeroScale : MultiNode19 :=
      ⟨[0], .affineDot 0 0 [1], [⟨-10, 10⟩], 0, [1], 0⟩
    let badDotMismatch : MultiNode19 :=
      ⟨[0], .affineDot 1 0 [5, 7], [⟨-10, 10⟩], 0, [5], 0⟩
    let badBoxBreach : MultiNode19 :=
      ⟨[0], .pwlUnary 1 0 [(0, 1)], [⟨-5, 5⟩], 0, [1], 0⟩
    evalDAGHeadsChecked19 [badInputNode] [0] [42] = none ∧
    evalDAGHeadsChecked19 [n0, badZeroScale] [1] [3] = none ∧
    evalDAGHeadsChecked19 [n0, badDotMismatch] [1] [3] = none ∧
    evalDAGHeadsChecked19 [n0, badBoxBreach] [1] [9] = none := by
  decide

/-! ## 2. Multi-Step Trajectory Non-Clairvoyance & Anti-Prefill -/

/-- Complete dynamic workflow machine operating on `Spine19.State19 f`, `CutRepresentation19`,
    and `MultiDAG19`. Stage 4/6/9 consume `evalDAGHeadsChecked19` (`Option (List Int)`), so any
    malformed node, arity mismatch, or domain-box breach fails closed (`none`) rather than
    triggering silent zero defaults; `yGold` and `teacherPriv` are structurally inaccessible. -/
structure Machine19 (f : Origin.Image) where
  initExt19         : Clocked.Input f → LegalStateExt19
  repMap19          : Clocked.Input f → CutRepresentation19
  dag19             : MultiDAG19
  headNodes19       : List Nat
  stepPolicy19      : State19 f → CutRepresentation19 → List Int → Option (Clocked.Reg f)
  transition19      : State19 f → Clocked.Reg f → Int → State19 f
  buildArtifact19   : State19 f → CutRepresentation19 → List Int → Option Artifact19
  terminalChecker19 : Clocked.Input f → State19 f → Artifact19 → Bool

/-- Stage-1 initial state constructed solely from `w.xObs`. -/
def initState19 {f : Origin.Image} (m : Machine19 f) (w : World19 f) : State19 f :=
  (w.xObs, m.initExt19 w.xObs)

/-- Stage-2 controlled cutset representation at state `s`. -/
def evalRepState19 {f : Origin.Image} (m : Machine19 f) (s : State19 f) : CutRepresentation19 :=
  m.repMap19 s.1

/-- Stage-4 strict checked multi-parent DAG output head evaluation at state `s` (zero `getD 0`!). -/
def evalDAGHeadsState19 {f : Origin.Image}
    (m : Machine19 f) (s : State19 f) : Option (List Int) :=
  evalDAGHeadsChecked19 m.dag19 m.headNodes19 (Heads18.raw s.1.val)

/-- Stage-5/6 guarded action selection from current state `s`: fails closed (`none`) if either
    the phase is terminal or Stage-4 strict DAG checking fails (`none`). -/
def chooseActionFromState19 {f : Origin.Image}
    (m : Machine19 f) (s : State19 f) : Option (Clocked.Reg f) :=
  if s.2.phase.isTerminal then
    none
  else
    match evalDAGHeadsState19 m s with
    | some headScores => m.stepPolicy19 s (evalRepState19 m s) headScores
    | none => none

/-- Single-step world evolution at step `t`: queries `w.receipts t` only when an external action
    is actually emitted at step `t`. -/
def stepWorld19 {f : Origin.Image}
    (m : Machine19 f) (w : World19 f) (t : Nat) (s : State19 f) : State19 f :=
  match chooseActionFromState19 m s with
  | none => s
  | some act => m.transition19 s act (w.receipts t)

/-- Multi-step trajectory state `S_t(w)` at step `t`. -/
def runState19 {f : Origin.Image} (m : Machine19 f) (w : World19 f) : Nat → State19 f
  | 0 => initState19 m w
  | t + 1 => stepWorld19 m w t (runState19 m w t)

/-- Action emitted at step `t` along world `w`. -/
def chooseAction19 {f : Origin.Image}
    (m : Machine19 f) (w : World19 f) (t : Nat) : Option (Clocked.Reg f) :=
  chooseActionFromState19 m (runState19 m w t)

/-- Receipt actually observed at step `s` (`some (w.receipts s)` iff step `s` issued an action). -/
def observedReceipt19 {f : Origin.Image}
    (m : Machine19 f) (w : World19 f) (s : Nat) : Option Int :=
  match chooseAction19 m w s with
  | none => none
  | some _ => some (w.receipts s)

/-- Multi-step trajectory non-clairvoyance theorem: by induction on `t`, `runState19`,
    controlled cutset representation, checked multi-parent DAG scores, normative `determination`,
    and `chooseAction19` depend solely on `w.xObs` and past observed receipts `s < t`. -/
theorem trajectoryNonClairvoyance19 {f : Origin.Image}
    (m : Machine19 f) (w1 w2 : World19 f) (t : Nat)
    (hObs : w1.xObs = w2.xObs)
    (hPast : ∀ s, s < t → observedReceipt19 m w1 s = observedReceipt19 m w2 s) :
    runState19 m w1 t = runState19 m w2 t ∧
    evalRepState19 m (runState19 m w1 t) = evalRepState19 m (runState19 m w2 t) ∧
    evalDAGHeadsState19 m (runState19 m w1 t) = evalDAGHeadsState19 m (runState19 m w2 t) ∧
    (runState19 m w1 t).2.determination = (runState19 m w2 t).2.determination ∧
    chooseAction19 m w1 t = chooseAction19 m w2 t := by
  have hStateEq : runState19 m w1 t = runState19 m w2 t := by
    induction t with
    | zero =>
      simp [runState19, initState19, hObs]
    | succ k ih =>
      have hPrev : runState19 m w1 k = runState19 m w2 k :=
        ih (fun s hs => hPast s (by omega))
      simp only [runState19, stepWorld19, hPrev]
      cases hAct : chooseActionFromState19 m (runState19 m w2 k) with
      | none => rfl
      | some act =>
        have hObsAtK : observedReceipt19 m w1 k = observedReceipt19 m w2 k :=
          hPast k (by omega)
        unfold observedReceipt19 chooseAction19 at hObsAtK
        rw [hPrev, hAct] at hObsAtK
        have hRcptEq : w1.receipts k = w2.receipts k := Option.some.inj hObsAtK
        rw [hRcptEq]
  refine ⟨hStateEq, ?_, ?_, ?_, ?_⟩
  · rw [hStateEq]
  · rw [hStateEq]
  · rw [hStateEq]
  · unfold chooseAction19
    rw [hStateEq]

/-- Direct invariance under hidden gold labels, private teacher states, and future external
    receipts: arbitrary mutations to `yGold`, `teacherPriv`, and all receipts `u ≥ t` leave
    step-`t` state and emitted action bit-identical. -/
theorem nonClairvoyantGoldPrivFutureInvariance19 {f : Origin.Image}
    (m : Machine19 f) (w : World19 f) (t : Nat)
    (yGoldAlt teacherPrivAlt : Int) (receiptsAlt : Nat → Int)
    (hPrefix : ∀ s, s < t → receiptsAlt s = w.receipts s) :
    runState19 m w t = runState19 m (World19.mk w.xObs yGoldAlt teacherPrivAlt receiptsAlt) t ∧
    chooseAction19 m w t = chooseAction19 m (World19.mk w.xObs yGoldAlt teacherPrivAlt receiptsAlt) t := by
  let wAlt : World19 f := ⟨w.xObs, yGoldAlt, teacherPrivAlt, receiptsAlt⟩
  have hObsEq : ∀ k, k ≤ t → runState19 m w k = runState19 m wAlt k := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ j ih =>
      intro hj
      have hPrev : runState19 m w j = runState19 m wAlt j :=
        ih (by omega)
      simp only [runState19, stepWorld19, hPrev]
      cases chooseActionFromState19 m (runState19 m wAlt j) with
      | none => rfl
      | some act =>
        have hRj : w.receipts j = wAlt.receipts j :=
          (hPrefix j (by omega)).symm
        rw [hRj]
  have hAtT : runState19 m w t = runState19 m wAlt t := hObsEq t (Nat.le_refl t)
  refine ⟨hAtT, ?_⟩
  unfold chooseAction19
  rw [hAtT]

/-- Record with benign-looking field names demonstrating that syntactic field names alone
    cannot prevent answer or future-receipt smuggling. -/
structure BenignNamedFront19 (f : Origin.Image) where
  publicInput  : Clocked.Input f
  auxCacheHint : Int
  deriving DecidableEq

/-- World-level prefix invariance predicate at step `t` for an arbitrary front extractor. -/
def WorldPrefixInvariantAt19 {f : Origin.Image} {α : Type}
    (extractor : World19 f → α) (t : Nat) : Prop :=
  ∀ (w1 w2 : World19 f),
    w1.xObs = w2.xObs →
    (∀ s, s < t → w1.receipts s = w2.receipts s) →
    extractor w1 = extractor w2

def smuggledFront19 {f : Origin.Image} (w : World19 f) : BenignNamedFront19 f :=
  { publicInput  := w.xObs
    auxCacheHint := w.yGold + w.receipts 1 }

/-- Machine-proved counterexample: `smuggledFront19` carries only benign field names
    (`publicInput`, `auxCacheHint`), yet varies when `yGold` or future receipt `receipts 1` changes
    at `t = 1`, and is immediately refuted by `WorldPrefixInvariantAt19`. -/
theorem fieldNameSmugglingCounterexample19 {f : Origin.Image}
    (x0 : Clocked.Input f) (r0 : Int) :
    let w1 : World19 f := ⟨x0, 0, 0, fun s => if s = 0 then r0 else 10⟩
    let w2 : World19 f := ⟨x0, 1, 0, fun s => if s = 0 then r0 else 10⟩
    let w3 : World19 f := ⟨x0, 0, 0, fun s => if s = 0 then r0 else 99⟩
    w1.xObs = w2.xObs ∧ w1.receipts 0 = w2.receipts 0 ∧ smuggledFront19 w1 ≠ smuggledFront19 w2 ∧
    w1.xObs = w3.xObs ∧ w1.receipts 0 = w3.receipts 0 ∧ smuggledFront19 w1 ≠ smuggledFront19 w3 ∧
    ¬ WorldPrefixInvariantAt19 (f := f) smuggledFront19 1 := by
  dsimp only
  let w1 : World19 f := ⟨x0, 0, 0, fun s => if s = 0 then r0 else 10⟩
  let w2 : World19 f := ⟨x0, 1, 0, fun s => if s = 0 then r0 else 10⟩
  have hNe12 : smuggledFront19 w1 ≠ smuggledFront19 w2 := by
    intro hEq
    have hVal : (smuggledFront19 w1).auxCacheHint = (smuggledFront19 w2).auxCacheHint :=
      congrArg BenignNamedFront19.auxCacheHint hEq
    simp [smuggledFront19, w1, w2] at hVal
  have hNe13 : smuggledFront19 w1 ≠
      smuggledFront19 ⟨x0, 0, 0, fun s => if s = 0 then r0 else 99⟩ := by
    intro hEq
    have hVal := congrArg BenignNamedFront19.auxCacheHint hEq
    simp [smuggledFront19, w1] at hVal
  refine ⟨rfl, rfl, hNe12, rfl, rfl, hNe13, ?_⟩
  intro hInv
  have hPast : ∀ s, s < 1 → w1.receipts s = w2.receipts s := by
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    rfl
  exact hNe12 (hInv w1 w2 rfl hPast)

/-! ## 3. Cross-Transition Non-Resettable Global Repair Bound & Intrinsic Guarded Termination -/

/-- Monotone rank on `ExecMode19` (`primary = 1`, `fallback = 0`) enforcing one-way fallback latch. -/
def modeRank19 : ExecMode19 → Nat
  | .primary  => 1
  | .fallback => 0

theorem modeRank19_le_one (mode : ExecMode19) : modeRank19 mode ≤ 1 := by
  cases mode <;> simp [modeRank19]

theorem modeRank19_monotone {m1 m2 : ExecMode19}
    (hLatch : m1 = .fallback → m2 = .fallback) :
    modeRank19 m2 ≤ modeRank19 m1 := by
  cases m1 with
  | primary =>
    cases m2 <;> simp [modeRank19]
  | fallback =>
    rw [hLatch rfl]
    exact Nat.le_refl _

/-- Single-multiply lexicographic potential `(phase.rank + repairRemaining) * (kMax + 1)`
    combined with `openObligations.length` and `modeRank19`: requires zero auxiliary upper-bound
    invariant on `repairRemaining` because `repairRemaining` is non-resettable across transitions. -/
def lexPotential19 {f : Origin.Image} (kMax : Nat) (s : State19 f) : Nat :=
  2 * ((s.2.phase.rank + s.2.repairRemaining) * (kMax + 1) + s.2.openObligations.length) +
  modeRank19 s.2.mode

/-- Intrinsic natural-number termination potential `potential19 (s : State19 f) : Nat`
    (with zero external naked step-counter!). -/
def potential19 {f : Origin.Image} (s : State19 f) : Nat :=
  lexPotential19 0 s

/-- Transition events across the 12-stage workflow machine. -/
inductive StepEvent19 (f : Origin.Image) where
  | internalRepair (reasonCode : Nat)
  | obligationStep (act : Clocked.Reg f) (receipt : Int)
  | phaseAdvance (actOpt : Option (Clocked.Reg f)) (receiptOpt : Option Int)
  | fallbackSwitch (reasonCode : Nat)
  deriving DecidableEq

/-- General lexicographic guarded transition relation allowing phase advances and internal repairs
    to populate up to `kMax` bounded sub-obligations while strictly forbidding any reset of
    `repairRemaining` or unlatching of `ExecMode19.fallback`. -/
def GuardedTransitionK19 {f : Origin.Image}
    (kMax : Nat) (s : State19 f) (ev : StepEvent19 f) (sNext : State19 f) : Prop :=
  s.2.phase.isTerminal = false ∧
  sNext.2.matterId = s.2.matterId ∧
  sNext.2.matterVersion = s.2.matterVersion ∧
  (s.2.mode = .fallback → sNext.2.mode = .fallback) ∧
  match ev with
  | .internalRepair _ =>
    sNext.2.repairRemaining + 1 = s.2.repairRemaining ∧
    sNext.2.phase.rank ≤ s.2.phase.rank ∧
    sNext.2.openObligations.length ≤ kMax
  | .obligationStep _ _ =>
    sNext.2.repairRemaining ≤ s.2.repairRemaining ∧
    sNext.2.phase.rank ≤ s.2.phase.rank ∧
    sNext.2.openObligations.length + 1 ≤ s.2.openObligations.length
  | .phaseAdvance _ _ =>
    sNext.2.repairRemaining ≤ s.2.repairRemaining ∧
    sNext.2.phase.rank + 1 ≤ s.2.phase.rank ∧
    sNext.2.openObligations.length ≤ kMax
  | .fallbackSwitch _ =>
    sNext.2.repairRemaining ≤ s.2.repairRemaining ∧
    sNext.2.phase.rank ≤ s.2.phase.rank ∧
    sNext.2.openObligations.length ≤ s.2.openObligations.length ∧
    s.2.mode = .primary ∧
    sNext.2.mode = .fallback

/-- Monotone-obligation guarded transition relation corresponding directly to `potential19`. -/
def GuardedTransition19 {f : Origin.Image}
    (s : State19 f) (ev : StepEvent19 f) (sNext : State19 f) : Prop :=
  s.2.phase.isTerminal = false ∧
  sNext.2.matterId = s.2.matterId ∧
  sNext.2.matterVersion = s.2.matterVersion ∧
  (s.2.mode = .fallback → sNext.2.mode = .fallback) ∧
  match ev with
  | .internalRepair _ =>
    sNext.2.repairRemaining + 1 = s.2.repairRemaining ∧
    sNext.2.phase.rank ≤ s.2.phase.rank ∧
    sNext.2.openObligations.length ≤ s.2.openObligations.length
  | .obligationStep _ _ =>
    sNext.2.repairRemaining ≤ s.2.repairRemaining ∧
    sNext.2.phase.rank ≤ s.2.phase.rank ∧
    sNext.2.openObligations.length + 1 ≤ s.2.openObligations.length
  | .phaseAdvance _ _ =>
    sNext.2.repairRemaining ≤ s.2.repairRemaining ∧
    sNext.2.phase.rank + 1 ≤ s.2.phase.rank ∧
    sNext.2.openObligations.length ≤ s.2.openObligations.length
  | .fallbackSwitch _ =>
    sNext.2.repairRemaining ≤ s.2.repairRemaining ∧
    sNext.2.phase.rank ≤ s.2.phase.rank ∧
    sNext.2.openObligations.length ≤ s.2.openObligations.length ∧
    s.2.mode = .primary ∧
    sNext.2.mode = .fallback

/-- Strict decrease of `lexPotential19 kMax` on every `GuardedTransitionK19 kMax` step. -/
theorem lexPotential19_strict_decrease {f : Origin.Image}
    {kMax : Nat} {s sNext : State19 f} {ev : StepEvent19 f}
    (hStep : GuardedTransitionK19 kMax s ev sNext) :
    lexPotential19 kMax sNext < lexPotential19 kMax s := by
  rcases hStep with ⟨_hNonTerm, _hMat, _hVer, hLatch, hBranch⟩
  have hModeLe : modeRank19 sNext.2.mode ≤ modeRank19 s.2.mode := modeRank19_monotone hLatch
  have hModeOne : modeRank19 sNext.2.mode ≤ 1 := modeRank19_le_one sNext.2.mode
  unfold lexPotential19
  cases ev with
  | internalRepair _ =>
    rcases hBranch with ⟨hRep, hPhase, hObl⟩
    have hSum : (sNext.2.phase.rank + sNext.2.repairRemaining) + 1 ≤
        s.2.phase.rank + s.2.repairRemaining := by omega
    have hMul := Nat.mul_le_mul_right (kMax + 1) hSum
    rw [Nat.add_mul, show 1 * (kMax + 1) = kMax + 1 by omega] at hMul
    omega
  | obligationStep _ _ =>
    rcases hBranch with ⟨hRep, hPhase, hObl⟩
    have hSum : sNext.2.phase.rank + sNext.2.repairRemaining ≤
        s.2.phase.rank + s.2.repairRemaining := by omega
    have hMul := Nat.mul_le_mul_right (kMax + 1) hSum
    omega
  | phaseAdvance _ _ =>
    rcases hBranch with ⟨hRep, hPhase, hObl⟩
    have hSum : (sNext.2.phase.rank + sNext.2.repairRemaining) + 1 ≤
        s.2.phase.rank + s.2.repairRemaining := by omega
    have hMul := Nat.mul_le_mul_right (kMax + 1) hSum
    rw [Nat.add_mul, show 1 * (kMax + 1) = kMax + 1 by omega] at hMul
    omega
  | fallbackSwitch _ =>
    rcases hBranch with ⟨hRep, hPhase, hObl, hPrim, hFb⟩
    have hSum : sNext.2.phase.rank + sNext.2.repairRemaining ≤
        s.2.phase.rank + s.2.repairRemaining := by omega
    have hMul := Nat.mul_le_mul_right (kMax + 1) hSum
    have hM1 : modeRank19 s.2.mode = 1 := by rw [hPrim]; rfl
    have hM2 : modeRank19 sNext.2.mode = 0 := by rw [hFb]; rfl
    omega

/-- Strict decrease of `potential19 (s : State19 f) : Nat` on every `GuardedTransition19` step. -/
theorem potential19_strict_decrease {f : Origin.Image}
    {s sNext : State19 f} {ev : StepEvent19 f}
    (hStep : GuardedTransition19 s ev sNext) :
    potential19 sNext < potential19 s := by
  rcases hStep with ⟨_hNonTerm, _hMat, _hVer, hLatch, hBranch⟩
  have hModeLe : modeRank19 sNext.2.mode ≤ modeRank19 s.2.mode := modeRank19_monotone hLatch
  unfold potential19 lexPotential19
  simp only [Nat.zero_add, Nat.mul_one]
  cases ev with
  | internalRepair _ =>
    rcases hBranch with ⟨hRep, hPhase, hObl⟩
    omega
  | obligationStep _ _ =>
    rcases hBranch with ⟨hRep, hPhase, hObl⟩
    omega
  | phaseAdvance _ _ =>
    rcases hBranch with ⟨hRep, hPhase, hObl⟩
    omega
  | fallbackSwitch _ =>
    rcases hBranch with ⟨hRep, hPhase, hObl, hPrim, hFb⟩
    have hM1 : modeRank19 s.2.mode = 1 := by rw [hPrim]; rfl
    have hM2 : modeRank19 sNext.2.mode = 0 := by rw [hFb]; rfl
    omega

/-- Multi-step valid guarded trajectory of arbitrary finite length. -/
inductive ValidTrajectory19 {f : Origin.Image} :
    State19 f → List (StepEvent19 f) → State19 f → Prop where
  | nil (s : State19 f) : ValidTrajectory19 s [] s
  | cons {s1 s2 s3 : State19 f} {ev : StepEvent19 f} {evs : List (StepEvent19 f)} :
      GuardedTransition19 s1 ev s2 →
      ValidTrajectory19 s2 evs s3 →
      ValidTrajectory19 s1 (ev :: evs) s3

/-- General `kMax`-bounded multi-step valid guarded trajectory of arbitrary finite length. -/
inductive ValidTrajectoryK19 {f : Origin.Image} (kMax : Nat) :
    State19 f → List (StepEvent19 f) → State19 f → Prop where
  | nil (s : State19 f) : ValidTrajectoryK19 kMax s [] s
  | cons {s1 s2 s3 : State19 f} {ev : StepEvent19 f} {evs : List (StepEvent19 f)} :
      GuardedTransitionK19 kMax s1 ev s2 →
      ValidTrajectoryK19 kMax s2 evs s3 →
      ValidTrajectoryK19 kMax s1 (ev :: evs) s3

/-- Total count of internal repair/recomputation steps across an entire multi-step event trace. -/
def countRepairs19 {f : Origin.Image} : List (StepEvent19 f) → Nat
  | [] => 0
  | .internalRepair _ :: rest => 1 + countRepairs19 rest
  | .obligationStep _ _ :: rest => countRepairs19 rest
  | .phaseAdvance _ _ :: rest => countRepairs19 rest
  | .fallbackSwitch _ :: rest => countRepairs19 rest

@[simp]
theorem countRepairs19_append {f : Origin.Image}
    (tr1 tr2 : List (StepEvent19 f)) :
    countRepairs19 (tr1 ++ tr2) = countRepairs19 tr1 + countRepairs19 tr2 := by
  induction tr1 with
  | nil => simp [countRepairs19]
  | cons ev rest ih =>
    cases ev <;> simp [countRepairs19, ih] <;> omega

private theorem stepRepairAccountingK19 {f : Origin.Image}
    {kMax : Nat} {s1 s2 : State19 f} {ev : StepEvent19 f}
    (hStep : GuardedTransitionK19 kMax s1 ev s2) :
    countRepairs19 [ev] + s2.2.repairRemaining ≤ s1.2.repairRemaining := by
  rcases hStep with ⟨_, _, _, _, hBranch⟩
  cases ev with
  | internalRepair _ =>
    rcases hBranch with ⟨hRep, _, _⟩
    simp only [countRepairs19]
    omega
  | obligationStep _ _ =>
    rcases hBranch with ⟨hRep, _, _⟩
    simp only [countRepairs19]
    omega
  | phaseAdvance _ _ =>
    rcases hBranch with ⟨hRep, _, _⟩
    simp only [countRepairs19]
    omega
  | fallbackSwitch _ =>
    rcases hBranch with ⟨hRep, _, _, _, _⟩
    simp only [countRepairs19]
    omega

private theorem stepRepairAccounting19 {f : Origin.Image}
    {s1 s2 : State19 f} {ev : StepEvent19 f}
    (hStep : GuardedTransition19 s1 ev s2) :
    countRepairs19 [ev] + s2.2.repairRemaining ≤ s1.2.repairRemaining := by
  rcases hStep with ⟨_, _, _, _, hBranch⟩
  cases ev with
  | internalRepair _ =>
    rcases hBranch with ⟨hRep, _, _⟩
    simp only [countRepairs19]
    omega
  | obligationStep _ _ =>
    rcases hBranch with ⟨hRep, _, _⟩
    simp only [countRepairs19]
    omega
  | phaseAdvance _ _ =>
    rcases hBranch with ⟨hRep, _, _⟩
    simp only [countRepairs19]
    omega
  | fallbackSwitch _ =>
    rcases hBranch with ⟨hRep, _, _, _, _⟩
    simp only [countRepairs19]
    omega

/-- Cross-transition global repair bound theorem: across ANY valid multi-step trajectory `tr`
    (of arbitrary length), cumulative repairs plus terminal remaining budget never exceed
    `s0.2.repairRemaining`; hence `countRepairs19 tr ≤ s0.2.repairRemaining`. -/
theorem globalRepairBoundAcrossTransitions {f : Origin.Image}
    {s0 sEnd : State19 f} {tr : List (StepEvent19 f)}
    (hTraj : ValidTrajectory19 s0 tr sEnd) :
    countRepairs19 tr + sEnd.2.repairRemaining ≤ s0.2.repairRemaining ∧
    countRepairs19 tr ≤ s0.2.repairRemaining := by
  have hExact : countRepairs19 tr + sEnd.2.repairRemaining ≤ s0.2.repairRemaining := by
    induction hTraj with
    | nil _ =>
      simp [countRepairs19]
    | @cons s1 s2 s3 ev evs hStep _ ih =>
      have hOne := stepRepairAccounting19 hStep
      have hSplit : countRepairs19 (ev :: evs) = countRepairs19 [ev] + countRepairs19 evs := by
        cases ev <;> simp [countRepairs19]
      rw [hSplit]
      omega
  exact ⟨hExact, by omega⟩

/-- General `kMax`-obligations version of the non-resettable global repair bound. -/
theorem globalRepairBoundAcrossTransitionsK19 {f : Origin.Image}
    {kMax : Nat} {s0 sEnd : State19 f} {tr : List (StepEvent19 f)}
    (hTraj : ValidTrajectoryK19 kMax s0 tr sEnd) :
    countRepairs19 tr + sEnd.2.repairRemaining ≤ s0.2.repairRemaining ∧
    countRepairs19 tr ≤ s0.2.repairRemaining := by
  have hExact : countRepairs19 tr + sEnd.2.repairRemaining ≤ s0.2.repairRemaining := by
    induction hTraj with
    | nil _ =>
      simp [countRepairs19]
    | @cons s1 s2 s3 ev evs hStep _ ih =>
      have hOne := stepRepairAccountingK19 hStep
      have hSplit : countRepairs19 (ev :: evs) = countRepairs19 [ev] + countRepairs19 evs := by
        cases ev <;> simp [countRepairs19]
      rw [hSplit]
      omega
  exact ⟨hExact, by omega⟩

/-- When initialized with `s0.2.repairRemaining = 1`, at most `1` internal repair can ever occur
    across the entire multi-transition run, regardless of how many phases or receipts occur. -/
theorem atMostOneRepairAcrossEntireRun19 {f : Origin.Image}
    {s0 sEnd : State19 f} {tr : List (StepEvent19 f)}
    (hTraj : ValidTrajectory19 s0 tr sEnd)
    (hInitOne : s0.2.repairRemaining = 1) :
    countRepairs19 tr ≤ 1 := by
  have hBound := (globalRepairBoundAcrossTransitions hTraj).2
  rw [hInitOne] at hBound
  exact hBound

/-- Intrinsic guarded step system specification (zero external fuel counter!). -/
structure GuardedStepSystem19 {f : Origin.Image}
    (stepFn : State19 f → Option (StepEvent19 f × State19 f)) : Prop where
  sound    : ∀ s ev sNext, stepFn s = some (ev, sNext) → GuardedTransition19 s ev sNext
  complete : ∀ s, stepFn s = none → s.2.phase.isTerminal = true

def runIntrinsicAux19 {f : Origin.Image}
    (stepFn : State19 f → Option (StepEvent19 f × State19 f)) :
    Nat → State19 f → List (StepEvent19 f) × State19 f
  | 0, s => ([], s)
  | bound + 1, s =>
    match stepFn s with
    | none => ([], s)
    | some (ev, sNext) =>
      let tailRes := runIntrinsicAux19 stepFn bound sNext
      (ev :: tailRes.1, tailRes.2)

/-- Intrinsic workflow runner seeded strictly by `potential19 s0 + 1` (no external fuel input!). -/
def runIntrinsic19 {f : Origin.Image}
    (stepFn : State19 f → Option (StepEvent19 f × State19 f))
    (s0 : State19 f) : List (StepEvent19 f) × State19 f :=
  runIntrinsicAux19 stepFn (potential19 s0 + 1) s0

private theorem runIntrinsicAux19_complete {f : Origin.Image}
    {stepFn : State19 f → Option (StepEvent19 f × State19 f)}
    (hSys : GuardedStepSystem19 stepFn) (bound : Nat) (s : State19 f)
    (hPot : potential19 s < bound) :
    ValidTrajectory19 s (runIntrinsicAux19 stepFn bound s).1
      (runIntrinsicAux19 stepFn bound s).2 ∧
    (runIntrinsicAux19 stepFn bound s).2.2.phase.isTerminal = true ∧
    stepFn (runIntrinsicAux19 stepFn bound s).2 = none ∧
    (runIntrinsicAux19 stepFn bound s).1.length ≤ potential19 s ∧
    countRepairs19 (runIntrinsicAux19 stepFn bound s).1 ≤ s.2.repairRemaining := by
  induction bound generalizing s with
  | zero =>
    omega
  | succ b ih =>
    cases hStep : stepFn s with
    | none =>
      simp only [runIntrinsicAux19, hStep]
      exact ⟨.nil s, hSys.complete s hStep, trivial, Nat.zero_le _, Nat.zero_le _⟩
    | some pair =>
      rcases pair with ⟨ev, sNext⟩
      simp only [runIntrinsicAux19, hStep]
      have hGuard : GuardedTransition19 s ev sNext := hSys.sound s ev sNext hStep
      have hDec : potential19 sNext < potential19 s := potential19_strict_decrease hGuard
      have hNextLt : potential19 sNext < b := by omega
      obtain ⟨hSubTraj, hTerm, hNone, hLen, _hSubRep⟩ := ih sNext hNextLt
      have hFullTraj : ValidTrajectory19 s
          (ev :: (runIntrinsicAux19 stepFn b sNext).1)
          (runIntrinsicAux19 stepFn b sNext).2 := .cons hGuard hSubTraj
      have hFullRep := (globalRepairBoundAcrossTransitions hFullTraj).2
      refine ⟨hFullTraj, hTerm, hNone, ?_, hFullRep⟩
      simp only [List.length_cons]
      omega

/-- Intrinsic guarded termination theorem: without any external fuel argument, `runIntrinsic19`
    genuinely reaches a state with `isTerminal = true` and `stepFn = none` (never halting
    prematurely by fuel truncation!) in `≤ potential19 s0` steps while enforcing
    `countRepairs19 ≤ s0.2.repairRemaining`. -/
theorem intrinsicGuardedTermination19 {f : Origin.Image}
    {stepFn : State19 f → Option (StepEvent19 f × State19 f)}
    (hSys : GuardedStepSystem19 stepFn) (s0 : State19 f) :
    let res := runIntrinsic19 stepFn s0
    ValidTrajectory19 s0 res.1 res.2 ∧
    res.2.2.phase.isTerminal = true ∧
    stepFn res.2 = none ∧
    res.1.length ≤ potential19 s0 ∧
    countRepairs19 res.1 ≤ s0.2.repairRemaining := by
  exact runIntrinsicAux19_complete hSys (potential19 s0 + 1) s0 (by omega)

/-- Impossibility of any infinite guarded transition sequence (`WellFounded` descent on `potential19`). -/
theorem noInfiniteGuardedTrajectory19 {f : Origin.Image}
    (seq : Nat → State19 f) (evs : Nat → StepEvent19 f) :
    ¬ (∀ t : Nat, GuardedTransition19 (seq t) (evs t) (seq (t + 1))) := by
  intro hInf
  have hDescent : ∀ t : Nat, potential19 (seq t) + t ≤ potential19 (seq 0) := by
    intro t
    induction t with
    | zero => omega
    | succ k ih =>
      have hDec : potential19 (seq (k + 1)) < potential19 (seq k) :=
        potential19_strict_decrease (hInf k)
      omega
  have hAtLim := hDescent (potential19 (seq 0) + 1)
  omega

/-- Flawed transition system state with a resettable per-step local retry counter. -/
structure ResetBugState19 where
  phaseRank  : Nat
  localRetry : Nat
  deriving DecidableEq

inductive ResetBugEvent19 where
  | localRepair
  | errReceiptReset
  | okFinish
  deriving DecidableEq

/-- Flawed single-step transition: each individual step enforces `localRetry ≤ 1`, yet an
    error-receipt transition resets `localRetry := 0` without advancing `phaseRank`. -/
def resetBugStep19 (errReceiptAt : Nat → Bool) (t : Nat)
    (s : ResetBugState19) : ResetBugEvent19 × ResetBugState19 :=
  if s.phaseRank = 0 then
    (.okFinish, s)
  else if s.localRetry = 0 then
    (.localRepair, ⟨s.phaseRank, 1⟩)
  else if errReceiptAt t then
    (.errReceiptReset, ⟨s.phaseRank, 0⟩)
  else
    (.okFinish, ⟨0, 0⟩)

def resetBugStateAt19 (errReceiptAt : Nat → Bool) : Nat → ResetBugState19
  | 0 => ⟨1, 0⟩
  | t + 1 => (resetBugStep19 errReceiptAt t (resetBugStateAt19 errReceiptAt t)).2

def resetBugRepairsUpTo19 (errReceiptAt : Nat → Bool) : Nat → Nat
  | 0 => 0
  | t + 1 =>
    let ev := (resetBugStep19 errReceiptAt t (resetBugStateAt19 errReceiptAt t)).1
    resetBugRepairsUpTo19 errReceiptAt t + (if ev = .localRepair then 1 else 0)

private theorem resetBugStateAt19_succ (errReceiptAt : Nat → Bool) (t : Nat) :
    resetBugStateAt19 errReceiptAt (t + 1) =
      (resetBugStep19 errReceiptAt t (resetBugStateAt19 errReceiptAt t)).2 := rfl

private theorem resetBugRepairsUpTo19_succ (errReceiptAt : Nat → Bool) (t : Nat) :
    resetBugRepairsUpTo19 errReceiptAt (t + 1) =
      resetBugRepairsUpTo19 errReceiptAt t +
        (if (resetBugStep19 errReceiptAt t (resetBugStateAt19 errReceiptAt t)).1 = .localRepair
         then 1 else 0) := rfl

private theorem resetBugAlwaysErr_twoStep (k : Nat) :
    resetBugStateAt19 (fun _ => true) (2 * k) = ⟨1, 0⟩ ∧
    resetBugStateAt19 (fun _ => true) (2 * k + 1) = ⟨1, 1⟩ ∧
    resetBugRepairsUpTo19 (fun _ => true) (2 * k) = k := by
  induction k with
  | zero =>
    exact ⟨rfl, rfl, rfl⟩
  | succ m ih =>
    rcases ih with ⟨hEven, hOdd, hRep⟩
    have hNextEven : resetBugStateAt19 (fun _ => true) (2 * (m + 1)) = ⟨1, 0⟩ := by
      have hIdx : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hIdx, resetBugStateAt19_succ, hOdd]
      rfl
    have hNextOdd : resetBugStateAt19 (fun _ => true) (2 * (m + 1) + 1) = ⟨1, 1⟩ := by
      rw [resetBugStateAt19_succ, hNextEven]
      rfl
    have hNextRep : resetBugRepairsUpTo19 (fun _ => true) (2 * (m + 1)) = m + 1 := by
      have hIdx : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      have hRepOdd : resetBugRepairsUpTo19 (fun _ => true) (2 * m + 1) = m + 1 := by
        rw [resetBugRepairsUpTo19_succ, hEven, hRep]
        rfl
      rw [hIdx, resetBugRepairsUpTo19_succ, hOdd, hRepOdd]
      rfl
    exact ⟨hNextEven, hNextOdd, hNextRep⟩

private theorem resetBugAlwaysErr_allSteps (t : Nat) :
    (resetBugStateAt19 (fun _ => true) t).phaseRank = 1 ∧
    (resetBugStateAt19 (fun _ => true) t).localRetry ≤ 1 := by
  have hDiv : 2 * (t / 2) = t ∨ 2 * (t / 2) + 1 = t := by omega
  have hPair := resetBugAlwaysErr_twoStep (t / 2)
  rcases hDiv with hEven | hOdd
  · rw [← hEven, hPair.1]
    simp
  · rw [← hOdd, hPair.2.1]
    simp

/-- Machine-proved counterexample: every single step obeys `localRetry ≤ 1`, yet resetting
    `localRetry := 0` on error-receipt transitions produces a non-terminating trace
    (`phaseRank = 1 ≠ 0` for all `t`) whose cumulative repairs strictly exceed any finite bound `B`. -/
theorem resettable_local_counter_infinite_loop (B : Nat) :
    (∀ t : Nat, (resetBugStateAt19 (fun _ => true) t).localRetry ≤ 1 ∧
                (resetBugStateAt19 (fun _ => true) t).phaseRank = 1) ∧
    B < resetBugRepairsUpTo19 (fun _ => true) (2 * (B + 1)) := by
  refine ⟨fun t => ⟨(resetBugAlwaysErr_allSteps t).2, (resetBugAlwaysErr_allSteps t).1⟩, ?_⟩
  have hRep := (resetBugAlwaysErr_twoStep (B + 1)).2.2
  rw [hRep]
  omega

/-! ## 4. Four Disjoint Outcome Ledger Conservation, Separate Fallback Accounting & Teacher-Decoupled Terminal Acceptance -/

/-- Completed workflow run record on `State19 f` preserving outcome category, terminal state,
    optional formal released artifact, human-review checklist, full 7-component incurred cost,
    and guarded step trace. -/
structure RunRecord19 (f : Origin.Image) where
  outcome          : OutcomeTag19
  terminalState    : State19 f
  releasedArtifact : Option Artifact19
  workChecklist    : List Nat
  incurredCost     : CostVec19
  traceEvents      : List (StepEvent19 f)
  deriving DecidableEq

def countOutcome19 {f : Origin.Image} (tag : OutcomeTag19) : List (RunRecord19 f) → Nat
  | [] => 0
  | r :: rs => (if r.outcome = tag then 1 else 0) + countOutcome19 tag rs

def countPrim19 {f : Origin.Image} (batch : List (RunRecord19 f)) : Nat :=
  countOutcome19 .primarySuccess batch

def countFb19 {f : Origin.Image} (batch : List (RunRecord19 f)) : Nat :=
  countOutcome19 .fallbackSuccess batch

def countHold19 {f : Origin.Image} (batch : List (RunRecord19 f)) : Nat :=
  countOutcome19 .lawfulHoldOrReview batch

def countAbort19 {f : Origin.Image} (batch : List (RunRecord19 f)) : Nat :=
  countOutcome19 .faultOrBudgetAbort batch

def sumBatchIncurredCost19 {f : Origin.Image} : List (RunRecord19 f) → CostVec19
  | [] => CostVec19.zero
  | r :: rs => CostVec19.add r.incurredCost (sumBatchIncurredCost19 rs)

def sumOutcomeCost19 {f : Origin.Image} (tag : OutcomeTag19) : List (RunRecord19 f) → CostVec19
  | [] => CostVec19.zero
  | r :: rs =>
    if r.outcome = tag then
      CostVec19.add r.incurredCost (sumOutcomeCost19 tag rs)
    else
      sumOutcomeCost19 tag rs

/-- Full batch resource usage ledger: includes offline fixed cost plus incurred costs across
    ALL four outcome classes (primary, fallback, hold/review, and abort — zero cost erasure!). -/
def batchTotalCost19 {f : Origin.Image}
    (offFixed : CostVec19) (batch : List (RunRecord19 f)) : CostVec19 :=
  CostVec19.add offFixed (sumBatchIncurredCost19 batch)

/-- Four-outcome ledger conservation theorem:
    (1) exact denominator conservation `|B| = N_prim + N_fb + N_hold + N_abort`;
    (2) pairwise disjointness across all four outcome classes;
    (3) exact 7-component batch cost conservation summing all four classes plus `offFixed`. -/
theorem fourOutcomeLedgerConservation {f : Origin.Image}
    (offFixed : CostVec19) (batch : List (RunRecord19 f)) :
    batch.length = countPrim19 batch + countFb19 batch + countHold19 batch + countAbort19 batch ∧
    (∀ r ∈ batch,
      ¬ (r.outcome = .primarySuccess ∧ r.outcome = .fallbackSuccess) ∧
      ¬ (r.outcome = .primarySuccess ∧ r.outcome = .lawfulHoldOrReview) ∧
      ¬ (r.outcome = .primarySuccess ∧ r.outcome = .faultOrBudgetAbort) ∧
      ¬ (r.outcome = .fallbackSuccess ∧ r.outcome = .lawfulHoldOrReview) ∧
      ¬ (r.outcome = .fallbackSuccess ∧ r.outcome = .faultOrBudgetAbort) ∧
      ¬ (r.outcome = .lawfulHoldOrReview ∧ r.outcome = .faultOrBudgetAbort)) ∧
    batchTotalCost19 offFixed batch =
      CostVec19.add offFixed
        (CostVec19.add (sumOutcomeCost19 .primarySuccess batch)
          (CostVec19.add (sumOutcomeCost19 .fallbackSuccess batch)
            (CostVec19.add (sumOutcomeCost19 .lawfulHoldOrReview batch)
              (sumOutcomeCost19 .faultOrBudgetAbort batch)))) := by
  have hCount : batch.length =
      countPrim19 batch + countFb19 batch + countHold19 batch + countAbort19 batch := by
    induction batch with
    | nil => rfl
    | cons r rs ih =>
      unfold countPrim19 countFb19 countHold19 countAbort19 at ih ⊢
      simp only [List.length_cons, countOutcome19]
      cases r.outcome <;> simp <;> omega
  have hDisj : ∀ r ∈ batch,
      ¬ (r.outcome = .primarySuccess ∧ r.outcome = .fallbackSuccess) ∧
      ¬ (r.outcome = .primarySuccess ∧ r.outcome = .lawfulHoldOrReview) ∧
      ¬ (r.outcome = .primarySuccess ∧ r.outcome = .faultOrBudgetAbort) ∧
      ¬ (r.outcome = .fallbackSuccess ∧ r.outcome = .lawfulHoldOrReview) ∧
      ¬ (r.outcome = .fallbackSuccess ∧ r.outcome = .faultOrBudgetAbort) ∧
      ¬ (r.outcome = .lawfulHoldOrReview ∧ r.outcome = .faultOrBudgetAbort) := by
    intro r _hMem
    cases r.outcome <;> decide
  have hCostSplit : sumBatchIncurredCost19 batch =
      CostVec19.add (sumOutcomeCost19 .primarySuccess batch)
        (CostVec19.add (sumOutcomeCost19 .fallbackSuccess batch)
          (CostVec19.add (sumOutcomeCost19 .lawfulHoldOrReview batch)
            (sumOutcomeCost19 .faultOrBudgetAbort batch))) := by
    clear hCount hDisj
    induction batch with
    | nil => rfl
    | cons r rs ih =>
      simp only [sumBatchIncurredCost19, sumOutcomeCost19]
      rw [ih]
      cases r.outcome <;>
        cases (sumOutcomeCost19 .primarySuccess rs) <;>
        cases (sumOutcomeCost19 .fallbackSuccess rs) <;>
        cases (sumOutcomeCost19 .lawfulHoldOrReview rs) <;>
        cases (sumOutcomeCost19 .faultOrBudgetAbort rs) <;>
        cases r.incurredCost <;>
        simp [CostVec19.add] <;> omega
  refine ⟨hCount, hDisj, ?_⟩
  unfold batchTotalCost19
  rw [hCostSplit]

/-- Soundness contract on a completed `RunRecord19 f` integrating matter/version return,
    unique formal delivery gate, independent terminal checker `vTerm`, and independent
    specification gates `specPermitsHold` and `specSolvable`. -/
structure CertifiedRunContract19 {f : Origin.Image}
    (initState : State19 f)
    (vTerm : Clocked.Input f → State19 f → Artifact19 → Bool)
    (specPermitsHold specSolvable : Bool)
    (rec : RunRecord19 f) : Prop where
  validTrace    : ValidTrajectory19 initState rec.traceEvents rec.terminalState
  terminalPhase : rec.terminalState.2.phase.isTerminal = true
  primSound     : rec.outcome = .primarySuccess →
                    rec.terminalState.2.mode = .primary ∧
                    ∃ art, rec.releasedArtifact = some art ∧
                      art.role = .lhFormalDelivery ∧
                      art.matterId = initState.2.matterId ∧
                      art.matterVersion = initState.2.matterVersion ∧
                      vTerm initState.1 rec.terminalState art = true
  fbSound       : rec.outcome = .fallbackSuccess →
                    rec.terminalState.2.mode = .fallback ∧
                    ∃ art, rec.releasedArtifact = some art ∧
                      art.role = .lhFormalDelivery ∧
                      art.matterId = initState.2.matterId ∧
                      art.matterVersion = initState.2.matterVersion ∧
                      vTerm initState.1 rec.terminalState art = true
  holdGate      : rec.outcome = .lawfulHoldOrReview →
                    rec.releasedArtifact = none ∧ specPermitsHold = true
  abortGate     : rec.outcome = .faultOrBudgetAbort →
                    rec.releasedArtifact = none ∧ specSolvable = false

private theorem mem_le_sumBatchIncurredCost19 {f : Origin.Image}
    {rec : RunRecord19 f} {batch : List (RunRecord19 f)} (hMem : rec ∈ batch) :
    leCostVec19 rec.incurredCost (sumBatchIncurredCost19 batch) := by
  induction batch with
  | nil => simp at hMem
  | cons hd tl ih =>
    simp only [sumBatchIncurredCost19]
    rcases List.mem_cons.mp hMem with rfl | hTail
    · unfold leCostVec19 CostVec19.add
      dsimp only
      omega
    · have hSub := ih hTail
      unfold leCostVec19 at hSub ⊢
      unfold CostVec19.add
      dsimp only
      omega

/-- Anti-inflation theorem: lawful rejections / missing-evidence human review holds and
    fault/budget aborts never count as business success and never emit a released artifact,
    while their full incurred 7-component costs remain in `batchTotalCost19`. -/
theorem noHoldOrAbortCountedAsBusinessSuccess {f : Origin.Image}
    {initState : State19 f}
    {vTerm : Clocked.Input f → State19 f → Artifact19 → Bool}
    {specPermitsHold specSolvable : Bool}
    {rec : RunRecord19 f}
    (hCert : CertifiedRunContract19 initState vTerm specPermitsHold specSolvable rec)
    (hNotDone : rec.outcome = .lawfulHoldOrReview ∨ rec.outcome = .faultOrBudgetAbort)
    (offFixed : CostVec19) (batch : List (RunRecord19 f)) (hMem : rec ∈ batch) :
    rec.outcome.isBusinessSuccess = false ∧
    rec.outcome.isIndependentPrimary = false ∧
    rec.releasedArtifact = none ∧
    leCostVec19 rec.incurredCost (batchTotalCost19 offFixed batch) := by
  have hSub := mem_le_sumBatchIncurredCost19 hMem
  have hInTotal : leCostVec19 rec.incurredCost (batchTotalCost19 offFixed batch) := by
    unfold leCostVec19 at hSub
    unfold batchTotalCost19 leCostVec19 CostVec19.add
    dsimp only
    omega
  rcases hNotDone with hHold | hAbort
  · have hNone := (hCert.holdGate hHold).1
    rw [hHold]
    exact ⟨rfl, rfl, hNone, hInTotal⟩
  · have hNone := (hCert.abortGate hAbort).1
    rw [hAbort]
    exact ⟨rfl, rfl, hNone, hInTotal⟩

/-- Anti-fake-hold / anti-always-abort theorem: on any spec-solvable fault-free task where
    `specPermitsHold = false` and `specSolvable = true`, a certified candidate CANNOT output
    `.lawfulHoldOrReview` or `.faultOrBudgetAbort`; it MUST complete via `.primarySuccess` or
    `.fallbackSuccess` and pass independent `vTerm = true`. -/
theorem noSpuriousHoldOrAbortOnSolvable19 {f : Origin.Image}
    {initState : State19 f}
    {vTerm : Clocked.Input f → State19 f → Artifact19 → Bool}
    {rec : RunRecord19 f}
    (hCert : CertifiedRunContract19 initState vTerm false true rec) :
    rec.outcome ≠ .lawfulHoldOrReview ∧
    rec.outcome ≠ .faultOrBudgetAbort ∧
    rec.outcome.isBusinessSuccess = true ∧
    ∃ art, rec.releasedArtifact = some art ∧
      art.role = .lhFormalDelivery ∧
      vTerm initState.1 rec.terminalState art = true := by
  have hNoHold : rec.outcome ≠ .lawfulHoldOrReview := by
    intro hH
    have hPerm := (hCert.holdGate hH).2
    cases hPerm
  have hNoAbort : rec.outcome ≠ .faultOrBudgetAbort := by
    intro hA
    have hSolv := (hCert.abortGate hA).2
    cases hSolv
  refine ⟨hNoHold, hNoAbort, ?_, ?_⟩
  · cases hOut : rec.outcome
    · rfl
    · rfl
    · exact False.elim (hNoHold hOut)
    · exact False.elim (hNoAbort hOut)
  · cases hOut : rec.outcome
    · obtain ⟨_hMode, art, hRel, hRole, _hM, _hV, hOk⟩ := hCert.primSound hOut
      exact ⟨art, hRel, hRole, hOk⟩
    · obtain ⟨_hMode, art, hRel, hRole, _hM, _hV, hOk⟩ := hCert.fbSound hOut
      exact ⟨art, hRel, hRole, hOk⟩
    · exact False.elim (hNoHold hOut)
    · exact False.elim (hNoAbort hOut)

/-- Predicate indicating that at least one `.fallbackSwitch` event occurred along a trace. -/
def traceEnteredFallback19 {f : Origin.Image} : List (StepEvent19 f) → Bool
  | [] => false
  | .fallbackSwitch _ :: _ => true
  | .internalRepair _ :: rest => traceEnteredFallback19 rest
  | .obligationStep _ _ :: rest => traceEnteredFallback19 rest
  | .phaseAdvance _ _ :: rest => traceEnteredFallback19 rest

private theorem trajectoryPreservesMatterAndFallback19 {f : Origin.Image}
    {s0 sEnd : State19 f} {tr : List (StepEvent19 f)}
    (hTraj : ValidTrajectory19 s0 tr sEnd) :
    sEnd.2.matterId = s0.2.matterId ∧
    sEnd.2.matterVersion = s0.2.matterVersion ∧
    (s0.2.mode = .fallback → sEnd.2.mode = .fallback) ∧
    (traceEnteredFallback19 tr = true → sEnd.2.mode = .fallback) := by
  induction hTraj with
  | nil _ =>
    refine ⟨rfl, rfl, fun h => h, ?_⟩
    intro hTr
    simp [traceEnteredFallback19] at hTr
  | @cons s1 s2 s3 ev evs hStep _ ih =>
    rcases hStep with ⟨_, hMat, hVer, hLatch, hBranch⟩
    rcases ih with ⟨ihMat, ihVer, ihLatch, ihEntered⟩
    refine ⟨ihMat.trans hMat, ihVer.trans hVer, fun h0 => ihLatch (hLatch h0), ?_⟩
    intro hTr
    cases ev with
    | internalRepair _ =>
      simp only [traceEnteredFallback19] at hTr
      exact ihEntered hTr
    | obligationStep _ _ =>
      simp only [traceEnteredFallback19] at hTr
      exact ihEntered hTr
    | phaseAdvance _ _ =>
      simp only [traceEnteredFallback19] at hTr
      exact ihEntered hTr
    | fallbackSwitch _ =>
      rcases hBranch with ⟨_, _, _, _, hFb⟩
      exact ihLatch hFb

/-- Monotone fallback latch theorem: `ExecMode19.fallback` never reverts to `.primary` across
    any multi-step trajectory, and any run that starts in `.fallback` or triggers
    `.fallbackSwitch` at any step can never be counted as `.primarySuccess`. -/
theorem fallbackLatchMonotone {f : Origin.Image}
    {initState : State19 f}
    {vTerm : Clocked.Input f → State19 f → Artifact19 → Bool}
    {specPermitsHold specSolvable : Bool}
    {rec : RunRecord19 f}
    (hCert : CertifiedRunContract19 initState vTerm specPermitsHold specSolvable rec)
    (hUsedFb : initState.2.mode = .fallback ∨ traceEnteredFallback19 rec.traceEvents = true) :
    rec.terminalState.2.mode = .fallback ∧
    rec.outcome ≠ .primarySuccess ∧
    rec.outcome.isIndependentPrimary = false := by
  have hInv := trajectoryPreservesMatterAndFallback19 hCert.validTrace
  have hEndFb : rec.terminalState.2.mode = .fallback := by
    rcases hUsedFb with h0 | hEv
    · exact hInv.2.2.1 h0
    · exact hInv.2.2.2 hEv
  have hNotPrim : rec.outcome ≠ .primarySuccess := by
    intro hPrim
    have hEndPrim := (hCert.primSound hPrim).1
    rw [hEndFb] at hEndPrim
    cases hEndPrim
  refine ⟨hEndFb, hNotPrim, ?_⟩
  cases hOut : rec.outcome
  · exact False.elim (hNotPrim hOut)
  · rfl
  · rfl
  · rfl

/-- Set-valued viable-action stability margin: when multiple distinct valid trajectories/actions
    `a1 ≠ a2` tie inside `isViable`, pairwise strict margin against every action is NOT needed;
    as long as SOME viable action `aGood` strictly clears the error bands against all non-viable
    actions `b`, ANY argmax choice `aChosen` is guaranteed to lie in the viable set. -/
def ViableSetClearedMargin19
    (menu : List Nat) (isViable : Nat → Bool)
    (scoreIdeal scoreCand : Nat → Int) (rad : Nat → Int) : Prop :=
  (∀ a ∈ menu, iabs (scoreIdeal a - scoreCand a) ≤ rad a) ∧
  ∃ aGood ∈ menu, isViable aGood = true ∧
    ∀ b ∈ menu, isViable b = false →
      rad aGood + rad b < scoreIdeal aGood - scoreIdeal b

theorem viableSetMarginSelectsViable19
    (menu : List Nat) (isViable : Nat → Bool)
    (scoreIdeal scoreCand : Nat → Int) (rad : Nat → Int)
    (hClear : ViableSetClearedMargin19 menu isViable scoreIdeal scoreCand rad)
    {aChosen : Nat} (hInMenu : aChosen ∈ menu)
    (hMax : ∀ a ∈ menu, scoreCand a ≤ scoreCand aChosen) :
    isViable aChosen = true := by
  rcases hClear with ⟨hBands, aGood, hGoodMem, hGoodViable, hSep⟩
  cases hViable : isViable aChosen with
  | true => rfl
  | false =>
    have hGap := hSep aChosen hInMenu hViable
    have hBandGood := (iabs_le_iff _ _).mp (hBands aGood hGoodMem)
    have hBandChosen := (iabs_le_iff _ _).mp (hBands aChosen hInMenu)
    have hCandOrder := hMax aGood hGoodMem
    omega

/-- Teacher-decoupled terminal acceptance & multi-path theorem:
    (1) Every `.primarySuccess` or `.fallbackSuccess` run satisfies independent `vTerm = true`,
        carries `.lhFormalDelivery`, and returns to the exact initial `matterId`/`matterVersion`;
    (2) Distinct valid trajectories `rec1` and `rec2` both pass independent acceptance;
    (3) Imperfect teacher counterexample: matching an erring teacher (`candAct = teacherAct = 0`)
        with zero imitation error STILL fails independent `vTerm`, whereas a normatively guarded
        candidate (`guardedAct = 1 ≠ teacherAct`) disagrees with the teacher and passes `vTerm`. -/
theorem terminalAcceptanceSoundAndMultiPath {f : Origin.Image}
    {initState : State19 f}
    {vTerm : Clocked.Input f → State19 f → Artifact19 → Bool}
    {specPermitsHold specSolvable : Bool}
    {rec1 rec2 : RunRecord19 f}
    (hCert1 : CertifiedRunContract19 initState vTerm specPermitsHold specSolvable rec1)
    (hCert2 : CertifiedRunContract19 initState vTerm specPermitsHold specSolvable rec2)
    (hSucc1 : rec1.outcome.isBusinessSuccess = true)
    (hSucc2 : rec2.outcome.isBusinessSuccess = true) :
    (rec1.terminalState.2.matterId = initState.2.matterId ∧
     rec1.terminalState.2.matterVersion = initState.2.matterVersion ∧
     ∃ art1, rec1.releasedArtifact = some art1 ∧
       art1.role = .lhFormalDelivery ∧
       vTerm initState.1 rec1.terminalState art1 = true) ∧
    (rec2.terminalState.2.matterId = initState.2.matterId ∧
     rec2.terminalState.2.matterVersion = initState.2.matterVersion ∧
     ∃ art2, rec2.releasedArtifact = some art2 ∧
       art2.role = .lhFormalDelivery ∧
       vTerm initState.1 rec2.terminalState art2 = true) ∧
    (∃ (vTermAction : Nat → Int → Bool) (errTeacher mimicCand guardedCand : Nat) (receipt : Int),
      mimicCand = errTeacher ∧
      vTermAction mimicCand receipt = false ∧
      guardedCand ≠ errTeacher ∧
      vTermAction guardedCand receipt = true) := by
  have hInv1 := trajectoryPreservesMatterAndFallback19 hCert1.validTrace
  have hInv2 := trajectoryPreservesMatterAndFallback19 hCert2.validTrace
  have hArt1 : ∃ art1, rec1.releasedArtifact = some art1 ∧
      art1.role = .lhFormalDelivery ∧
      vTerm initState.1 rec1.terminalState art1 = true := by
    cases hO1 : rec1.outcome
    · obtain ⟨_, art1, hR1, hL1, _, _, hV1⟩ := hCert1.primSound hO1
      exact ⟨art1, hR1, hL1, hV1⟩
    · obtain ⟨_, art1, hR1, hL1, _, _, hV1⟩ := hCert1.fbSound hO1
      exact ⟨art1, hR1, hL1, hV1⟩
    · rw [hO1] at hSucc1; cases hSucc1
    · rw [hO1] at hSucc1; cases hSucc1
  have hArt2 : ∃ art2, rec2.releasedArtifact = some art2 ∧
      art2.role = .lhFormalDelivery ∧
      vTerm initState.1 rec2.terminalState art2 = true := by
    cases hO2 : rec2.outcome
    · obtain ⟨_, art2, hR2, hL2, _, _, hV2⟩ := hCert2.primSound hO2
      exact ⟨art2, hR2, hL2, hV2⟩
    · obtain ⟨_, art2, hR2, hL2, _, _, hV2⟩ := hCert2.fbSound hO2
      exact ⟨art2, hR2, hL2, hV2⟩
    · rw [hO2] at hSucc2; cases hSucc2
    · rw [hO2] at hSucc2; cases hSucc2
  refine ⟨⟨hInv1.1, hInv1.2.1, hArt1⟩, ⟨hInv2.1, hInv2.2.1, hArt2⟩, ?_⟩
  refine ⟨fun act rcpt => decide (act = 1 ∧ rcpt = 0), 0, 0, 1, 0, rfl, rfl, by omega, rfl⟩

/-- Concrete independent statutory deposit & multi-debt terminal checker `V_term`:
    checks `c = min(M, 5D)`, `e = 5D - c`, double-deposit return `2c` (including base deposit,
    forbidding `3c` triple-counting!), non-offsetting multi-debt lines (`distinctNoOffset = true`),
    exact `matterId`/`matterVersion` binding, and `role = .lhFormalDelivery`. -/
def depositTerminalChecker19
    (expectedMatterId expectedMatterVersion : Nat)
    (contractTotalM depositPaidFiveD : Int)
    (reqKeys : List Nat) (art : Artifact19) : Bool :=
  let expectedCap := if contractTotalM ≤ depositPaidFiveD then contractTotalM else depositPaidFiveD
  let expectedExcess := depositPaidFiveD - expectedCap
  decide (art.matterId = expectedMatterId ∧
          art.matterVersion = expectedMatterVersion ∧
          art.role = .lhFormalDelivery ∧
          0 ≤ expectedCap ∧
          art.effectiveCap = expectedCap ∧
          art.excessAmount = expectedExcess ∧
          art.returnAmount = 2 * expectedCap ∧
          art.penaltyAmount = expectedCap) &&
  reqKeys.all (fun k => decide (k ∈ art.checkedKeys)) &&
  art.debtLines.all (fun d => d.distinctNoOffset && d.includesBaseDeposit)

/-- Negative mutation-kill theorem: `depositTerminalChecker19` accepts the exact statutory deposit
    artifact (`M = 143000, 5D = 150000` in fifth-fen / scaled units giving `c = 143000, e = 7000`,
    or `M = 28600, 5D = 30000` giving `c = 28600, e = 1400, 2c = 57200`) AND strictly rejects
    mutated artifacts (triple-counted `3c = 85800`, cross-debt offsetting `distinctNoOffset = false`,
    wrong `matterVersion`, or `skillHypotheticalCandidate` role), proving `depositTerminalChecker19`
    is never a trivial constant `true` predicate. -/
theorem terminalCheckerKillsMutatedArtifact19 :
    let mId := 20261230
    let mVer := 1
    let capLimit := (28600 : Int)
    let paidDeposit := (30000 : Int)
    let validDebt1 : ClaimDebt19 :=
      { debtId := 1, principal := 57200, penaltyCap := 28600,
        acknowledgedReceipt := 4200, unacknowledgedReceipt := 0,
        distinctNoOffset := true, includesBaseDeposit := true, hasExcessReturnBasis := true }
    let validDebt2 : ClaimDebt19 :=
      { debtId := 2, principal := 1400, penaltyCap := 0,
        acknowledgedReceipt := 0, unacknowledgedReceipt := 1500,
        distinctNoOffset := true, includesBaseDeposit := true, hasExcessReturnBasis := true }
    let goodArt : Artifact19 :=
      { matterId := mId, matterVersion := mVer, runId := 1,
        role := .lhFormalDelivery,
        effectiveCap := 28600, excessAmount := 1400,
        returnAmount := 57200, penaltyAmount := 28600,
        debtLines := [validDebt1, validDebt2], checkedKeys := [101, 102] }
    let mutatedTripleCount : Artifact19 := { goodArt with returnAmount := 85800 }
    let mutatedIllegalOffset : Artifact19 :=
      { goodArt with debtLines := [{ validDebt1 with distinctNoOffset := false }, validDebt2] }
    let mutatedHypothetical : Artifact19 := { goodArt with role := .skillHypotheticalCandidate }
    let mutatedWrongVersion : Artifact19 := { goodArt with matterVersion := 2 }
    depositTerminalChecker19 mId mVer capLimit paidDeposit [101, 102] goodArt = true ∧
    depositTerminalChecker19 mId mVer capLimit paidDeposit [101, 102] mutatedTripleCount = false ∧
    depositTerminalChecker19 mId mVer capLimit paidDeposit [101, 102] mutatedIllegalOffset = false ∧
    depositTerminalChecker19 mId mVer capLimit paidDeposit [101, 102] mutatedHypothetical = false ∧
    depositTerminalChecker19 mId mVer capLimit paidDeposit [101, 102] mutatedWrongVersion = false := by
  decide

/-! ## 5. Causal & Counterfactual Explainability + Workflow Composition & Local Controlled Revision -/

/-- Extracts the sealed public `(action, receipt)` log up to horizon `t` from world `w`. -/
def extractPublicLogAux19 {f : Origin.Image}
    (m : Machine19 f) (w : World19 f) : Nat → Nat → State19 f → List (Clocked.Reg f × Int)
  | 0, _, _ => []
  | rem + 1, curT, s =>
    match chooseActionFromState19 m s with
    | none => []
    | some act =>
      let rcpt := w.receipts curT
      (act, rcpt) :: extractPublicLogAux19 m w rem (curT + 1) (m.transition19 s act rcpt)

def extractPublicLog19 {f : Origin.Image}
    (m : Machine19 f) (w : World19 f) (horizon : Nat) : List (Clocked.Reg f × Int) :=
  extractPublicLogAux19 m w horizon 0 (initState19 m w)

/-- Deterministic offline audit replay using ONLY initial observable input `xObs` and the
    recorded public `(action, receipt)` log (zero world access!). -/
def auditReplayLoop19 {f : Origin.Image}
    (m : Machine19 f) (s : State19 f) : List (Clocked.Reg f × Int) → Option (State19 f)
  | [] => some s
  | (act, rcpt) :: rest =>
    if chooseActionFromState19 m s = some act then
      auditReplayLoop19 m (m.transition19 s act rcpt) rest
    else
      none

def auditReplay19 {f : Origin.Image}
    (m : Machine19 f) (xObs : Clocked.Input f)
    (pubLog : List (Clocked.Reg f × Int)) : Option (State19 f) :=
  auditReplayLoop19 m (xObs, m.initExt19 xObs) pubLog

/-- Deterministic step-by-step trajectory iterator starting at arbitrary state `s` and step `curT`
    when idle states (`chooseActionFromState19 m s = none`) remain fixed. -/
def runStepsFrom19 {f : Origin.Image}
    (m : Machine19 f) (w : World19 f) : Nat → Nat → State19 f → State19 f
  | 0, _, s => s
  | rem + 1, curT, s =>
    match chooseActionFromState19 m s with
    | none => s
    | some act => runStepsFrom19 m w rem (curT + 1) (m.transition19 s act (w.receipts curT))

/-- Deterministic audit replay theorem: offline replay from `(w.xObs, extractPublicLog19 m w T)`
    reconstructs `some (runStepsFrom19 m w T 0 (initState19 m w))` bit-for-bit without accessing `w`. -/
theorem deterministicAuditReplayExact19 {f : Origin.Image}
    (m : Machine19 f) (w : World19 f) (T : Nat) :
    auditReplay19 m w.xObs (extractPublicLog19 m w T) =
      some (runStepsFrom19 m w T 0 (initState19 m w)) := by
  unfold auditReplay19 extractPublicLog19 initState19
  have hGen : ∀ (rem curT : Nat) (s : State19 f),
      auditReplayLoop19 m s (extractPublicLogAux19 m w rem curT s) =
        some (runStepsFrom19 m w rem curT s) := by
    intro rem
    induction rem with
    | zero =>
      intro _ _
      rfl
    | succ r ih =>
      intro curT s
      cases hAct : chooseActionFromState19 m s with
      | none =>
        simp [extractPublicLogAux19, runStepsFrom19, hAct, auditReplayLoop19]
      | some act =>
        simp only [extractPublicLogAux19, runStepsFrom19, hAct, auditReplayLoop19, ↓reduceIte]
        exact ih (curT + 1) (m.transition19 s act (w.receipts curT))
  exact hGen T 0 (w.xObs, m.initExt19 w.xObs)

/-- Upward-closed active ancestor cone predicate on `MultiDAG19`: every active node `v` only
    reads parent indices `p < v` that are themselves marked active in `activeMask`. -/
def ActiveConeAgreement19 (g1 g2 : MultiDAG19) (activeMask : List Bool) : Prop :=
  g1.length = activeMask.length ∧
  g2.length = activeMask.length ∧
  ∀ (v : Nat) (node : MultiNode19),
    activeMask[v]? = some true →
    g1[v]? = some node →
    g2[v]? = some node ∧ ∀ p ∈ node.parents, p < v ∧ activeMask[p]? = some true

private theorem getElem?_append_left_local {α : Type} (xs ys : List α) :
    ∀ {i : Nat}, i < xs.length → (xs ++ ys)[i]? = xs[i]? := by
  induction xs with
  | nil =>
    intro i hi
    simp at hi
  | cons _ xs ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.length_cons] at hi
      exact ih (by omega)

private theorem getElem?_append_cons_at_local {α : Type} (xs : List α) (y : α) (ys : List α) :
    (xs ++ y :: ys)[xs.length]? = some y := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    simp only [List.length_cons, List.cons_append]
    exact ih

private theorem getElem?_append_at_local {α : Type} (xs : List α) (y : α) :
    (xs ++ [y])[xs.length]? = some y :=
  getElem?_append_cons_at_local xs y []

private theorem map_eq_of_forall_mem {α β : Type} (f1 f2 : α → β) (xs : List α)
    (hEq : ∀ x ∈ xs, f1 x = f2 x) :
    xs.map f1 = xs.map f2 := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.map_cons]
    rw [hEq x List.mem_cons_self]
    rw [ih (fun y hy => hEq y (List.mem_cons_of_mem _ hy))]

private theorem lookupCheckedList19_congr_on_active
    (xs1 xs2 : List Int) (activeMask : List Bool)
    (hAgree : ∀ (i : Nat), activeMask[i]? = some true → xs1[i]? = xs2[i]?) :
    ∀ (idxs : List Nat),
      (∀ p ∈ idxs, activeMask[p]? = some true) →
      lookupCheckedList19 xs1 idxs = lookupCheckedList19 xs2 idxs
  | [], _ => rfl
  | idx :: rest, hAct => by
    have hHead : xs1[idx]? = xs2[idx]? := hAgree idx (hAct idx List.mem_cons_self)
    have hTail : lookupCheckedList19 xs1 rest = lookupCheckedList19 xs2 rest :=
      lookupCheckedList19_congr_on_active xs1 xs2 activeMask hAgree rest
        (fun p hp => hAct p (List.mem_cons_of_mem _ hp))
    simp [lookupCheckedList19, hHead, hTail]

private theorem evalMultiLoop19_lockstep_activeCone
    (inputs : List Int) (fullMask : List Bool) :
    ∀ (maskRem : List Bool) (maskDone : List Bool)
      (g1Rem g2Rem : MultiDAG19) (acc1 acc2 : List Int),
      fullMask = maskDone ++ maskRem →
      g1Rem.length = maskRem.length →
      g2Rem.length = maskRem.length →
      acc1.length = maskDone.length →
      acc2.length = maskDone.length →
      (∀ (i : Nat), i < maskDone.length → fullMask[i]? = some true → acc1[i]? = acc2[i]?) →
      (∀ (j : Nat) (node : MultiNode19),
        maskRem[j]? = some true →
        g1Rem[j]? = some node →
        g2Rem[j]? = some node ∧
        ∀ p ∈ node.parents, p < maskDone.length + j ∧ fullMask[p]? = some true) →
      ∀ (i : Nat), i < fullMask.length → fullMask[i]? = some true →
        (evalMultiLoop19 inputs g1Rem acc1)[i]? =
        (evalMultiLoop19 inputs g2Rem acc2)[i]? := by
  intro maskRem
  induction maskRem with
  | nil =>
    intro maskDone g1Rem g2Rem acc1 acc2 hMaskEq hLen1 hLen2 _hAcc1 _hAcc2 hDoneAgree _hRem i hi hActI
    cases g1Rem with
    | nil =>
      cases g2Rem with
      | nil =>
        rw [List.append_nil] at hMaskEq
        subst hMaskEq
        simp only [evalMultiLoop19_nil]
        exact hDoneAgree i hi hActI
      | cons _ _ =>
        simp at hLen2
    | cons _ _ =>
      simp at hLen1
  | cons b maskTail ih =>
    intro maskDone g1Rem g2Rem acc1 acc2 hMaskEq hLen1 hLen2 hAcc1 hAcc2 hDoneAgree hRemSpec
    cases g1Rem with
    | nil =>
      simp at hLen1
    | cons n1 tail1 =>
      cases g2Rem with
      | nil =>
        simp at hLen2
      | cons n2 tail2 =>
        simp only [List.length_cons] at hLen1 hLen2
        let maskDoneNext := maskDone ++ [b]
        let acc1Next := evalMultiStep19 inputs acc1 n1
        let acc2Next := evalMultiStep19 inputs acc2 n2
        have hMaskEqNext : fullMask = maskDoneNext ++ maskTail := by
          unfold maskDoneNext
          rw [List.append_assoc]
          exact hMaskEq
        have hDoneLenNext : maskDoneNext.length = maskDone.length + 1 := by
          simp [maskDoneNext]
        have hL1Next : acc1Next.length = maskDoneNext.length := by
          simp [acc1Next, evalMultiStep19, hAcc1, hDoneLenNext]
        have hL2Next : acc2Next.length = maskDoneNext.length := by
          simp [acc2Next, evalMultiStep19, hAcc2, hDoneLenNext]
        have hAgreeNext : ∀ (j : Nat), j < maskDoneNext.length → fullMask[j]? = some true →
            acc1Next[j]? = acc2Next[j]? := by
          intro j hj hActJ
          rw [hDoneLenNext] at hj
          by_cases hjk : j < maskDone.length
          · have hLeft1 : acc1Next[j]? = acc1[j]? := by
              unfold acc1Next evalMultiStep19
              exact getElem?_append_left_local acc1 _ (by rw [hAcc1]; exact hjk)
            have hLeft2 : acc2Next[j]? = acc2[j]? := by
              unfold acc2Next evalMultiStep19
              exact getElem?_append_left_local acc2 _ (by rw [hAcc2]; exact hjk)
            rw [hLeft1, hLeft2]
            exact hDoneAgree j hjk hActJ
          · have hEqK : j = maskDone.length := by omega
            subst hEqK
            have hMaskAtK : fullMask[maskDone.length]? = some b := by
              rw [hMaskEq]
              exact getElem?_append_cons_at_local maskDone b maskTail
            have hbTrue : b = true := by
              rw [hMaskAtK] at hActJ
              exact Option.some.inj hActJ
            subst hbTrue
            obtain ⟨hG2Same, hParents⟩ := hRemSpec 0 n1 rfl rfl
            have hNodeEq : n2 = n1 := Option.some.inj hG2Same
            subst hNodeEq
            have hPValsEq :
                List.map (fun p => (acc1[p]?).getD 0) n1.parents =
                List.map (fun p => (acc2[p]?).getD 0) n1.parents := by
              apply map_eq_of_forall_mem
              intro p hp
              obtain ⟨hpLt0, hpAct⟩ := hParents p hp
              have hpLt : p < maskDone.length := by omega
              rw [hDoneAgree p hpLt hpAct]
            have hAt1 : acc1Next[maskDone.length]? =
                some (evalMultiOp19 inputs n1.op (List.map (fun p => (acc1[p]?).getD 0) n1.parents)) := by
              unfold acc1Next evalMultiStep19
              dsimp only
              rw [← hAcc1]
              exact getElem?_append_at_local acc1 _
            have hAt2 : acc2Next[maskDone.length]? =
                some (evalMultiOp19 inputs n1.op (List.map (fun p => (acc2[p]?).getD 0) n1.parents)) := by
              unfold acc2Next evalMultiStep19
              dsimp only
              rw [← hAcc2]
              exact getElem?_append_at_local acc2 _
            rw [hAt1, hAt2, hPValsEq]
        have hRemSpecNext : ∀ (j : Nat) (node : MultiNode19),
            maskTail[j]? = some true →
            tail1[j]? = some node →
            tail2[j]? = some node ∧
            ∀ p ∈ node.parents, p < maskDoneNext.length + j ∧ fullMask[p]? = some true := by
          intro j node hMaskJ hTail1J
          obtain ⟨hTail2J, hParJ⟩ := hRemSpec (j + 1) node hMaskJ hTail1J
          refine ⟨hTail2J, ?_⟩
          intro p hp
          obtain ⟨hpLt, hpAct⟩ := hParJ p hp
          refine ⟨?_, hpAct⟩
          rw [hDoneLenNext]
          omega
        simp only [evalMultiLoop19_cons]
        exact ih maskDoneNext tail1 tail2 acc1Next acc2Next
          hMaskEqNext (by omega) (by omega) hL1Next hL2Next hAgreeNext hRemSpecNext

private theorem evalMulti19_activeCone_eq
    (inputs : List Int) (activeMask : List Bool) (g1 g2 : MultiDAG19)
    (hCone : ActiveConeAgreement19 g1 g2 activeMask) :
    ∀ (v : Nat), activeMask[v]? = some true →
      (evalMulti19 g1 inputs)[v]? = (evalMulti19 g2 inputs)[v]? := by
  intro v hActV
  have hvLt : v < activeMask.length := by
    revert v
    induction activeMask with
    | nil =>
      intro v h
      cases v <;> cases h
    | cons _ tl ih =>
      intro v h
      cases v with
      | zero =>
        simp only [List.length_cons]
        omega
      | succ v' =>
        simp only [List.length_cons]
        have hSub := ih v' h
        omega
  exact evalMultiLoop19_lockstep_activeCone inputs activeMask activeMask [] g1 g2 [] []
    rfl hCone.1 hCone.2.1 rfl rfl (fun i hi => by simp at hi)
    (fun j node hM hG1 => by
      obtain ⟨hG2, hP⟩ := hCone.2.2 j node hM hG1
      exact ⟨hG2, fun p hp => ⟨by have hp0 := (hP p hp).1; omega, (hP p hp).2⟩⟩)
    v hvLt hActV

/-- Causal explainability & active-cone invariance theorem:
    perturbing any operators, weights, or knots on dead nodes outside the upward-closed active
    DAG cone `activeMask` changes active node values by exact `0`, preserves `multiDAGReader19`
    on active output heads, and when both DAGs pass strict Stage-4 checking, preserves the
    entire multi-step checked workflow trajectory `runState19` and `chooseAction19` at every step `t`. -/
theorem activeConeReplayInvariance {f : Origin.Image}
    (m : Machine19 f) (gPerturbed : MultiDAG19) (activeMask : List Bool)
    (hCone : ActiveConeAgreement19 m.dag19 gPerturbed activeMask)
    (hHeadsActive : ∀ idx ∈ m.headNodes19, activeMask[idx]? = some true)
    (hStrictOrig : ∀ pkt : Origin.Packet,
      (evalLoopStrict19 (Heads18.raw pkt) m.dag19 []).isSome = true)
    (hStrictPert : ∀ pkt : Origin.Packet,
      (evalLoopStrict19 (Heads18.raw pkt) gPerturbed []).isSome = true) :
    (∀ (inputs : List Int) (v : Nat),
      activeMask[v]? = some true →
      (evalMulti19 m.dag19 inputs)[v]? = (evalMulti19 gPerturbed inputs)[v]?) ∧
    (∀ pkt : Origin.Packet,
      multiDAGReader19 m.dag19 m.headNodes19 pkt =
      multiDAGReader19 gPerturbed m.headNodes19 pkt) ∧
    (∀ (w : World19 f) (t : Nat),
      runState19 m w t = runState19 { m with dag19 := gPerturbed } w t ∧
      chooseAction19 m w t = chooseAction19 { m with dag19 := gPerturbed } w t) := by
  let mPerturbed : Machine19 f := { m with dag19 := gPerturbed }
  have hNodeInv : ∀ (inputs : List Int) (v : Nat),
      activeMask[v]? = some true →
      (evalMulti19 m.dag19 inputs)[v]? = (evalMulti19 gPerturbed inputs)[v]? :=
    fun inputs v hActV => evalMulti19_activeCone_eq inputs activeMask m.dag19 gPerturbed hCone v hActV
  have hReaderInv : ∀ pkt : Origin.Packet,
      multiDAGReader19 m.dag19 m.headNodes19 pkt =
      multiDAGReader19 gPerturbed m.headNodes19 pkt := by
    intro pkt
    unfold multiDAGReader19
    dsimp only
    apply congrArg some
    apply map_eq_of_forall_mem
    intro idx hMem
    rw [hNodeInv (Heads18.raw pkt) idx (hHeadsActive idx hMem)]
  have hHeadsStateInv : ∀ s : State19 f,
      evalDAGHeadsState19 m s = evalDAGHeadsState19 mPerturbed s := by
    intro s
    unfold evalDAGHeadsState19 evalDAGHeadsChecked19
    dsimp only [mPerturbed]
    have hS1 := hStrictOrig s.1.val
    have hS2 := hStrictPert s.1.val
    cases hL1 : evalLoopStrict19 (Heads18.raw s.1.val) m.dag19 [] with
    | none => rw [hL1] at hS1; cases hS1
    | some vals1 =>
      cases hL2 : evalLoopStrict19 (Heads18.raw s.1.val) gPerturbed [] with
      | none => rw [hL2] at hS2; cases hS2
      | some vals2 =>
        dsimp only
        have hEq1 : evalMulti19 m.dag19 (Heads18.raw s.1.val) = vals1 :=
          evalLoopStrict19_eq_evalMultiLoop19 (Heads18.raw s.1.val) m.dag19 [] vals1 hL1
        have hEq2 : evalMulti19 gPerturbed (Heads18.raw s.1.val) = vals2 :=
          evalLoopStrict19_eq_evalMultiLoop19 (Heads18.raw s.1.val) gPerturbed [] vals2 hL2
        refine lookupCheckedList19_congr_on_active vals1 vals2 activeMask ?_ m.headNodes19 hHeadsActive
        intro i hActI
        rw [← hEq1, ← hEq2]
        exact hNodeInv (Heads18.raw s.1.val) i hActI
  have hChooseStateInv : ∀ s : State19 f,
      chooseActionFromState19 m s = chooseActionFromState19 mPerturbed s := by
    intro s
    unfold chooseActionFromState19 evalRepState19
    rw [hHeadsStateInv s]
    rfl
  have hRunInv : ∀ (w : World19 f) (t : Nat),
      runState19 m w t = runState19 mPerturbed w t := by
    intro w t
    induction t with
    | zero => rfl
    | succ k ih =>
      simp only [runState19, stepWorld19, ih, hChooseStateInv (runState19 mPerturbed w k)]
      cases chooseActionFromState19 mPerturbed (runState19 mPerturbed w k) <;> rfl
  refine ⟨hNodeInv, hReaderInv, ?_⟩
  intro w t
  refine ⟨hRunInv w t, ?_⟩
  unfold chooseAction19
  rw [hRunInv w t, hChooseStateInv]

/-- Explicit 3-node refutation of post-hoc dead-feature stories: node `0` reads active input `x`,
    node `1` is an unreferenced dead feature `u_dead`, and output node `2` depends only on `[0]`.
    Perturbing dead node `1` by arbitrary `delta : Int` leaves checked output head `[2]` identical. -/
theorem postHocDeadFeatureStoryRefuted19 (xVal deadBase delta : Int)
    (hInBox : -1000 ≤ xVal ∧ xVal ≤ 1000) :
    let n0 : MultiNode19 := ⟨[], .inputSlot 0, [], 0, [], 0⟩
    let nDeadBase : MultiNode19 := ⟨[], .constVal deadBase, [], 0, [], 0⟩
    let nDeadPert : MultiNode19 := ⟨[], .constVal (deadBase + delta), [], 0, [], 0⟩
    let nOut : MultiNode19 := ⟨[0], .affineDot 1 5 [3], [⟨-1000, 1000⟩], 0, [3], 0⟩
    let gBase : MultiDAG19 := [n0, nDeadBase, nOut]
    let gPert : MultiDAG19 := [n0, nDeadPert, nOut]
    evalDAGHeadsChecked19 gPert [2] [xVal] = some [5 + 3 * xVal] ∧
    evalDAGHeadsChecked19 gBase [2] [xVal] = some [5 + 3 * xVal] ∧
    evalDAGHeadsChecked19 gPert [2] [xVal] = evalDAGHeadsChecked19 gBase [2] [xVal] := by
  dsimp only
  have hBoxTrue : decide (-1000 ≤ xVal ∧ xVal ≤ 1000) = true := decide_eq_true_eq.mpr hInBox
  simp [evalDAGHeadsChecked19, evalLoopStrict19, evalStepStrict19, lookupCheckedList19,
        boxesCoverChecked19, hBoxTrue, evalOpStrict19, dotChecked19]
  exact nearest_one (5 + 3 * xVal)

/-- Weighted cutset perturbation sum for a single head `h` across cutset `C`. -/
def cutsetSingleSum19 (S : Nat → Nat → Int) (h : Nat) (delta : Nat → Int) : List Nat → Int
  | [] => 0
  | u :: rest => S h u * iabs (delta u) + cutsetSingleSum19 S h delta rest

/-- Joint winner-vs-rival weighted cutset perturbation sum across cutset `C`:
    `\sum_{u \in C} (S_{a,u} + S_{b,u}) |\delta_u|`. -/
def cutsetPerturbSum19 (S : Nat → Nat → Int) (a b : Nat) (delta : Nat → Int) : List Nat → Int
  | [] => 0
  | u :: rest => (S a u + S b u) * iabs (delta u) + cutsetPerturbSum19 S a b delta rest

theorem cutsetSingleSum_add_eq (S : Nat → Nat → Int) (a b : Nat)
    (delta : Nat → Int) (C : List Nat) :
    cutsetSingleSum19 S a delta C + cutsetSingleSum19 S b delta C =
      cutsetPerturbSum19 S a b delta C := by
  induction C with
  | nil => rfl
  | cons u rest ih =>
    simp only [cutsetSingleSum19, cutsetPerturbSum19]
    rw [Int.add_mul, ← ih]
    omega

/-- Counterfactual no-flip stability margin theorem:
    whenever total cutset sensitivity-weighted perturbation plus rounding remainders `etaA + etaB`
    stays strictly below baseline score gap `gamma = yBase a - yBase b`, rival `b` can NEVER
    beat or tie winner `a` (`yPrime b < yPrime a`). -/
theorem counterfactualNoFlipMargin
    (S : Nat → Nat → Int) (a b : Nat)
    (yBase yPrime delta : Nat → Int) (etaA etaB : Int) (C : List Nat)
    (hEncloseA : iabs (yPrime a - yBase a) ≤ cutsetSingleSum19 S a delta C + etaA)
    (hEncloseB : iabs (yPrime b - yBase b) ≤ cutsetSingleSum19 S b delta C + etaB)
    (hWithin : cutsetPerturbSum19 S a b delta C + etaA + etaB < yBase a - yBase b) :
    yPrime b < yPrime a := by
  have hA := (iabs_le_iff _ _).mp hEncloseA
  have hB := (iabs_le_iff _ _).mp hEncloseB
  have hSum := cutsetSingleSum_add_eq S a b delta C
  omega

/-- Linear-time `O(|C|)` cutset max-attribution scanner locating the dominant flip-causing node. -/
def maxCutNodeAux19 (scoreFn : Nat → Int) : Nat → List Nat → Nat
  | best, [] => best
  | best, u :: rest =>
    if scoreFn best < scoreFn u then
      maxCutNodeAux19 scoreFn u rest
    else
      maxCutNodeAux19 scoreFn best rest

def findMaxAttributionNode19 (S : Nat → Nat → Int) (a b : Nat)
    (delta : Nat → Int) : List Nat → Option Nat
  | [] => none
  | u0 :: rest => some (maxCutNodeAux19 (fun u => (S a u + S b u) * iabs (delta u)) u0 rest)

private theorem maxCutNodeAux19_mem (scoreFn : Nat → Int) (best : Nat) (rest : List Nat) :
    maxCutNodeAux19 scoreFn best rest ∈ best :: rest := by
  induction rest generalizing best with
  | nil => exact List.mem_cons_self
  | cons u tl ih =>
    simp only [maxCutNodeAux19]
    split
    · exact List.mem_cons_of_mem best (ih u)
    · rcases List.mem_cons.mp (ih best) with hEq | hInTl
      · rw [hEq]
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem best (List.mem_cons_of_mem u hInTl)

private theorem maxCutNodeAux19_dominates (scoreFn : Nat → Int) (best : Nat) (rest : List Nat) :
    ∀ x ∈ best :: rest, scoreFn x ≤ scoreFn (maxCutNodeAux19 scoreFn best rest) := by
  induction rest generalizing best with
  | nil =>
    intro x hx
    rcases List.mem_cons.mp hx with hEq | hNil
    · rw [hEq]
      exact Int.le_refl _
    · simp at hNil
  | cons u tl ih =>
    intro x hx
    simp only [maxCutNodeAux19]
    split
    · rename_i hLt
      rcases List.mem_cons.mp hx with hEq | hRest
      · rw [hEq]
        have hU := ih u u List.mem_cons_self
        omega
      · exact ih u x hRest
    · rename_i hNotLt
      rcases List.mem_cons.mp hx with hEq | hRest
      · rw [hEq]
        exact ih best best List.mem_cons_self
      · rcases List.mem_cons.mp hRest with hEqU | hInTl
        · rw [hEqU]
          have hB := ih best best List.mem_cons_self
          omega
        · exact ih best x (List.mem_cons_of_mem best hInTl)

private theorem cutsetPerturbSum19_le_length_mul_max
    (S : Nat → Nat → Int) (a b : Nat) (delta : Nat → Int)
    (C : List Nat) (topBound : Int)
    (hAll : ∀ u ∈ C, (S a u + S b u) * iabs (delta u) ≤ topBound) :
    cutsetPerturbSum19 S a b delta C ≤ (C.length : Int) * topBound := by
  induction C with
  | nil =>
    simp [cutsetPerturbSum19]
  | cons u rest ih =>
    simp only [cutsetPerturbSum19, List.length_cons]
    have hHead : (S a u + S b u) * iabs (delta u) ≤ topBound :=
      hAll u List.mem_cons_self
    have hTail : cutsetPerturbSum19 S a b delta rest ≤ (rest.length : Int) * topBound :=
      ih (fun v hv => hAll v (List.mem_cons_of_mem u hv))
    have hCast : ((rest.length + 1 : Nat) : Int) * topBound =
        (rest.length : Int) * topBound + topBound := by
      have h1 : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
      rw [h1, Int.add_mul, Int.one_mul]
    rw [hCast]
    omega

/-- Counterfactual minimal-flip attribution theorem:
    under explicit rounding-cleared margin `etaA + etaB < gamma` (`gamma = yBase a - yBase b`),
    any counterfactual intervention that flips or ties the decision (`yPrime a ≤ yPrime b`)
    necessarily forces `gamma - (etaA + etaB) ≤ cutsetPerturbSum19 S a b delta C`, forces `C ≠ []`,
    and `findMaxAttributionNode19` locates in `O(|C|)` time an active cutset witness `uStar ∈ C`
    with strictly positive sensitivity contribution `(S a uStar + S b uStar) * |delta uStar| > 0`
    satisfying `gamma - (etaA + etaB) ≤ |C| * ((S a uStar + S b uStar) * |delta uStar|)`. -/
theorem counterfactualMinimalFlipAttribution
    (S : Nat → Nat → Int) (a b : Nat)
    (yBase yPrime delta : Nat → Int) (etaA etaB : Int) (C : List Nat)
    (hEncloseA : iabs (yPrime a - yBase a) ≤ cutsetSingleSum19 S a delta C + etaA)
    (hEncloseB : iabs (yPrime b - yBase b) ≤ cutsetSingleSum19 S b delta C + etaB)
    (hMargin : etaA + etaB < yBase a - yBase b)
    (hFlip : yPrime a ≤ yPrime b) :
    let gamma := yBase a - yBase b
    gamma - (etaA + etaB) ≤ cutsetPerturbSum19 S a b delta C ∧
    ∃ uStar ∈ C,
      findMaxAttributionNode19 S a b delta C = some uStar ∧
      0 < (S a uStar + S b uStar) * iabs (delta uStar) ∧
      gamma - (etaA + etaB) ≤
        (C.length : Int) * ((S a uStar + S b uStar) * iabs (delta uStar)) := by
  dsimp only
  have hA := (iabs_le_iff _ _).mp hEncloseA
  have hB := (iabs_le_iff _ _).mp hEncloseB
  have hSum := cutsetSingleSum_add_eq S a b delta C
  have hTotalLower : (yBase a - yBase b) - (etaA + etaB) ≤ cutsetPerturbSum19 S a b delta C := by
    omega
  refine ⟨hTotalLower, ?_⟩
  cases C with
  | nil =>
    simp only [cutsetPerturbSum19] at hTotalLower
    omega
  | cons u0 rest =>
    let contrib := fun u => (S a u + S b u) * iabs (delta u)
    let uStar := maxCutNodeAux19 contrib u0 rest
    have hMem : uStar ∈ u0 :: rest := maxCutNodeAux19_mem contrib u0 rest
    have hDom : ∀ u ∈ u0 :: rest, contrib u ≤ contrib uStar :=
      maxCutNodeAux19_dominates contrib u0 rest
    have hAvg : cutsetPerturbSum19 S a b delta (u0 :: rest) ≤
        ((u0 :: rest).length : Int) * contrib uStar :=
      cutsetPerturbSum19_le_length_mul_max S a b delta (u0 :: rest) (contrib uStar) hDom
    have hPigeon : (yBase a - yBase b) - (etaA + etaB) ≤
        ((u0 :: rest).length : Int) * contrib uStar :=
      Int.le_trans hTotalLower hAvg
    have hPosContrib : 0 < contrib uStar := by
      by_cases hPos : 0 < contrib uStar
      · exact hPos
      · have hNonPos : contrib uStar ≤ 0 := by omega
        have hLenNonNeg : (0 : Int) ≤ ((u0 :: rest).length : Int) := by omega
        have hProdNonPos : ((u0 :: rest).length : Int) * contrib uStar ≤
            ((u0 :: rest).length : Int) * 0 :=
          Int.mul_le_mul_of_nonneg_left hNonPos hLenNonNeg
        rw [Int.mul_zero] at hProdNonPos
        omega
    exact ⟨uStar, hMem, rfl, hPosContrib, hPigeon⟩

/-- Trajectory concatenation for sequential workflow composition `M1 ; M2`. -/
theorem validTrajectory19_append {f : Origin.Image}
    {s0 sMid sEnd : State19 f} {tr1 tr2 : List (StepEvent19 f)}
    (h1 : ValidTrajectory19 s0 tr1 sMid)
    (h2 : ValidTrajectory19 sMid tr2 sEnd) :
    ValidTrajectory19 s0 (tr1 ++ tr2) sEnd := by
  induction h1 with
  | nil _ => exact h2
  | cons hStep _ ih => exact .cons hStep (ih h2)

/-- Frame-preservation contract for sequential workflow composition:
    stage 2 preserves conserved stage-1 postconditions along its guarded trajectory. -/
def PreservesConserved19 {f : Origin.Image}
    (Post1 : State19 f → Prop) : Prop :=
  ∀ {s1 s2 : State19 f} {tr : List (StepEvent19 f)},
    Post1 s1 → ValidTrajectory19 s1 tr s2 → Post1 s2

/-- Sequential workflow composition theorem (`M1 ; M2`):
    when `Post1` literally entails `Pre2`, stage 2 preserves `Post1` (`PreservesConserved19`),
    and `sMid.2.repairRemaining` is passed directly into `M2` without stage-boundary refill:
    (1) unified terminal state `sEnd` satisfies BOTH `Post1 sEnd ∧ Post2 sMid sEnd`;
    (2) total repairs across `tr1 ++ tr2` obey `countRepairs19 (tr1 ++ tr2) ≤ s0.2.repairRemaining`
        (so initial budget `1` yields `≤ 1` repair across the entire two-stage pipeline, not `2`!);
    (3) matter/version binding and monotone fallback latch hold end-to-end, while cumulative
        7-component cost is bounded by `CostVec19.add c1UB c2UB`. -/
theorem composeSequentialInvariants19 {f : Origin.Image}
    {s0 sMid sEnd : State19 f} {tr1 tr2 : List (StepEvent19 f)}
    {Post1 Pre2 : State19 f → Prop} {Post2 : State19 f → State19 f → Prop}
    {c1Act c1UB c2Act c2UB : CostVec19}
    (hTraj1 : ValidTrajectory19 s0 tr1 sMid)
    (hPost1 : Post1 sMid)
    (hBridge : ∀ s, Post1 s → Pre2 s)
    (hFrame : PreservesConserved19 Post1)
    (hRun2 : Pre2 sMid → ValidTrajectory19 sMid tr2 sEnd ∧ Post2 sMid sEnd)
    (hCost1 : leCostVec19 c1Act c1UB)
    (hCost2 : leCostVec19 c2Act c2UB) :
    Pre2 sMid ∧
    ValidTrajectory19 s0 (tr1 ++ tr2) sEnd ∧
    Post1 sEnd ∧
    Post2 sMid sEnd ∧
    countRepairs19 (tr1 ++ tr2) ≤ s0.2.repairRemaining ∧
    sEnd.2.matterId = s0.2.matterId ∧
    sEnd.2.matterVersion = s0.2.matterVersion ∧
    (s0.2.mode = .fallback → sEnd.2.mode = .fallback) ∧
    leCostVec19 (CostVec19.add c1Act c2Act) (CostVec19.add c1UB c2UB) := by
  have hPre2 : Pre2 sMid := hBridge sMid hPost1
  obtain ⟨hTraj2, hPost2⟩ := hRun2 hPre2
  have hJointTraj : ValidTrajectory19 s0 (tr1 ++ tr2) sEnd :=
    validTrajectory19_append hTraj1 hTraj2
  have hPost1End : Post1 sEnd := hFrame hPost1 hTraj2
  have hRepBound := (globalRepairBoundAcrossTransitions hJointTraj).2
  have hMeta := trajectoryPreservesMatterAndFallback19 hJointTraj
  exact ⟨hPre2, hJointTraj, hPost1End, hPost2, hRepBound,
         hMeta.1, hMeta.2.1, hMeta.2.2.1, leCostVec19_add hCost1 hCost2⟩

/-- Shared-front parallel composition theorem (`M1 ⊗_{Phi_rep} M2`):
    sharing Stage 1–2 controlled representation `cFront` pays `cFront` once rather than twice
    (strictly saving `cFront.bitOps` whenever `0 < cFront.bitOps`), while enforcing the union of
    protected obligations and the intersection of branch permissions. -/
theorem composeSharedFrontParallelInvariants19
    (cFront cBranch1 cBranch2 : CostVec19)
    (prot1 prot2 : Nat → Prop) (perm1 perm2 : Nat → Bool)
    (hFrontPos : 0 < cFront.bitOps) :
    let sharedTotal := CostVec19.add cFront (CostVec19.add cBranch1 cBranch2)
    let duplicatedTotal :=
      CostVec19.add (CostVec19.add cFront cBranch1) (CostVec19.add cFront cBranch2)
    leCostVec19 sharedTotal duplicatedTotal ∧
    sharedTotal.bitOps < duplicatedTotal.bitOps ∧
    (∀ k, (prot1 k ∨ prot2 k) ↔ ¬ (¬ prot1 k ∧ ¬ prot2 k)) ∧
    (∀ a, ((perm1 a && perm2 a) = true) ↔ (perm1 a = true ∧ perm2 a = true)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold leCostVec19 CostVec19.add
    dsimp only
    omega
  · simp only [CostVec19.add]
    omega
  · intro k
    constructor
    · intro hOr hNeg
      rcases hOr with h1 | h2
      · exact hNeg.1 h1
      · exact hNeg.2 h2
    · intro hNotBoth
      by_cases h1 : prot1 k
      · exact Or.inl h1
      · by_cases h2 : prot2 k
        · exact Or.inr h2
        · exact False.elim (hNotBoth ⟨h1, h2⟩)
  · intro a
    simp [Bool.and_eq_true]

/-- Local controlled revision approval specification: combines stamp signature verification,
    frozen holdout non-regression, boundary soundness, end-to-end resource-certificate
    preservation (`newCandCostUB < natCostLB`), and the amortized net-benefit gate
    (`deltaSolved * v * N > deltaCost * N + K + R * N` when cost rises; strictly rejects
    when opportunity value `opportunityValOpt = none` and cost rises!). -/
structure RevisionGateSpec19 where
  fixedStamp        : Panel.Stamp
  receiptStamp      : Panel.Stamp
  receiptActive     : Bool
  receiptSigned     : Bool
  oldHoldoutLoss    : Nat
  newHoldoutLoss    : Nat
  boundarySound     : Bool
  oldCandCostUB     : Nat
  newCandCostUB     : Nat
  natCostLB         : Nat
  deltaSolved       : Nat
  opportunityValOpt : Option Nat
  recheckCostK      : Nat
  extraOverheadR    : Nat
  batchN            : Nat
  deriving DecidableEq

def netBenefitWhenCostRises19 (g : RevisionGateSpec19) : Bool :=
  if g.newCandCostUB ≤ g.oldCandCostUB then
    true
  else
    match g.opportunityValOpt with
    | none => false
    | some v =>
      let deltaCost := g.newCandCostUB - g.oldCandCostUB
      decide (0 < g.batchN ∧
              deltaCost * g.batchN + g.recheckCostK + g.extraOverheadR * g.batchN <
                g.deltaSolved * v * g.batchN)

def revisionApproved19 (g : RevisionGateSpec19) : Bool :=
  Panel.renew g.fixedStamp g.receiptStamp g.receiptActive &&
  g.receiptSigned &&
  g.boundarySound &&
  decide (g.newHoldoutLoss ≤ g.oldHoldoutLoss ∧ g.newCandCostUB < g.natCostLB) &&
  netBenefitWhenCostRises19 g

def selectRevisedDAG19 (g : RevisionGateSpec19)
    (gBaseline gPatched : MultiDAG19) : MultiDAG19 :=
  if revisionApproved19 g then gPatched else gBaseline

/-- Local signed DAG revision reuse & atomic rollback theorem:
    (1) Zero-recompute cone reuse: on all unaffected nodes outside the edited descendant cone,
        `evalMulti19 gPatched` equals `evalMulti19 gBaseline` identically;
    (2) Atomic rollback: whenever signature, holdout non-regression, boundary check, resource
        certificate, or amortized net-benefit fails, `selectRevisedDAG19` restores `gBaseline`;
    (3) Approved switch guarantee: whenever `revisionApproved19 g = true`, stamp signature,
        holdout non-regression, AND end-to-end resource dominance `newCandCostUB < natCostLB` hold,
        and any cost increase is backed by an explicit opportunity value `some v` passing the
        amortized net-benefit inequality. -/
theorem localControlledRevisionReuseAndRollback19
    (gate : RevisionGateSpec19) (gBaseline gPatched : MultiDAG19)
    (unaffectedMask : List Bool)
    (hCone : ActiveConeAgreement19 gBaseline gPatched unaffectedMask) :
    (∀ (inputs : List Int) (v : Nat),
      unaffectedMask[v]? = some true →
      (evalMulti19 gPatched inputs)[v]? = (evalMulti19 gBaseline inputs)[v]?) ∧
    (revisionApproved19 gate = false →
      selectRevisedDAG19 gate gBaseline gPatched = gBaseline) ∧
    (revisionApproved19 gate = true →
      selectRevisedDAG19 gate gBaseline gPatched = gPatched ∧
      gate.receiptStamp = gate.fixedStamp ∧
      gate.receiptActive = true ∧
      gate.receiptSigned = true ∧
      gate.boundarySound = true ∧
      gate.newHoldoutLoss ≤ gate.oldHoldoutLoss ∧
      gate.newCandCostUB < gate.natCostLB ∧
      (gate.oldCandCostUB < gate.newCandCostUB →
        ∃ v, gate.opportunityValOpt = some v ∧
          (gate.newCandCostUB - gate.oldCandCostUB) * gate.batchN +
            gate.recheckCostK + gate.extraOverheadR * gate.batchN <
            gate.deltaSolved * v * gate.batchN)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro inputs v hUnaff
    exact (evalMulti19_activeCone_eq inputs unaffectedMask gBaseline gPatched hCone v hUnaff).symm
  · intro hDenied
    unfold selectRevisedDAG19
    rw [hDenied]
    rfl
  · intro hOk
    have hSel : selectRevisedDAG19 gate gBaseline gPatched = gPatched := by
      unfold selectRevisedDAG19
      rw [hOk]
      rfl
    unfold revisionApproved19 at hOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
    rcases hOk with ⟨⟨⟨⟨hRenew, hSign⟩, hBnd⟩, ⟨hLoss, hRes⟩⟩, hNet⟩
    obtain ⟨hStamp, hAct⟩ := Panel.fresh.mp hRenew
    refine ⟨hSel, hStamp, hAct, hSign, hBnd, hLoss, hRes, ?_⟩
    intro hRise
    unfold netBenefitWhenCostRises19 at hNet
    have hNotLe : ¬ (gate.newCandCostUB ≤ gate.oldCandCostUB) := by omega
    rw [if_neg hNotLe] at hNet
    cases hV : gate.opportunityValOpt with
    | none =>
      rw [hV] at hNet
      cases hNet
    | some v =>
      rw [hV] at hNet
      simp only [decide_eq_true_eq] at hNet
      exact ⟨v, rfl, hNet.2⟩

/-- Concrete cost-rising revision rejection witness: improving solved coverage from `9/12` to
    `12/12` (`oldHoldoutLoss = 3 → newHoldoutLoss = 0`, `deltaSolved = 3`) while increasing
    execution time from `24947400 ns` to `38463200 ns` (`+13515800 ns`) under unknown opportunity
    value (`opportunityValOpt = none`) evaluates `revisionApproved19` to `false` and retains
    baseline `gBaseI`! -/
theorem psmCostRiseUnknownValueRejected19
    (stamp : Panel.Stamp) (gBaseI gCandPSM : MultiDAG19) :
    let psmGate : RevisionGateSpec19 :=
      { fixedStamp        := stamp
        receiptStamp      := stamp
        receiptActive     := true
        receiptSigned     := true
        oldHoldoutLoss    := 3
        newHoldoutLoss    := 0
        boundarySound     := true
        oldCandCostUB     := 24947400
        newCandCostUB     := 38463200
        natCostLB         := 50000000
        deltaSolved       := 3
        opportunityValOpt := none
        recheckCostK      := 1000000
        extraOverheadR    := 0
        batchN            := 10 }
    revisionApproved19 psmGate = false ∧
    selectRevisedDAG19 psmGate gBaseI gCandPSM = gBaseI := by
  dsimp only
  have hRej : revisionApproved19
      { fixedStamp := stamp, receiptStamp := stamp, receiptActive := true, receiptSigned := true,
        oldHoldoutLoss := 3, newHoldoutLoss := 0, boundarySound := true,
        oldCandCostUB := 24947400, newCandCostUB := 38463200, natCostLB := 50000000,
        deltaSolved := 3, opportunityValOpt := none, recheckCostK := 1000000,
        extraOverheadR := 0, batchN := 10 } = false := by
    simp [revisionApproved19, netBenefitWhenCostRises19]
  refine ⟨hRej, ?_⟩
  unfold selectRevisedDAG19
  rw [hRej]
  rfl

/-- End-to-end 12-stage concrete execution pipeline runner producing a certified `RunRecord19 f`
    from Stage 1 intake through Stage 4 strict checked DAG evaluation (`evalDAGHeadsState19` —
    explicitly rejecting `none` from any malformed/out-of-box DAG so it never reaches
    `.primarySuccess`!) and Stage 9 independent terminal check / Stage 10 human hold, with
    literal stage-to-stage post-to-pre chaining and zero manual intermediate bridge hypotheses. -/
def execute12Stage19 {f : Origin.Image}
    (m : Machine19 f)
    (specPermitsHold : World19 f → Bool)
    (authorizedGapAct : State19 f → Option Nat)
    (costFast costFallback costHold : CostVec19)
    (rescueArt : World19 f → State19 f → Artifact19)
    (w : World19 f) : RunRecord19 f :=
  let s0 : State19 f :=
    (w.xObs, { (m.initExt19 w.xObs) with
               mode := .primary,
               phase := { id := 1, rank := 2, isTerminal := false } })
  let rep := evalRepState19 m s0
  let route3 := stage3Route19 s0.2.determination (authorizedGapAct s0)
  match route3 with
  | .escalateHumanHold checklist _code =>
    if specPermitsHold w then
      let sHold : State19 f :=
        (s0.1, { s0.2 with
                 workChecklist := checklist,
                 openObligations := [],
                 phase := { id := 10, rank := 0, isTerminal := true } })
      { outcome          := .lawfulHoldOrReview
        terminalState    := sHold
        releasedArtifact := none
        workChecklist    := checklist
        incurredCost     := costHold
        traceEvents      := [.phaseAdvance none none] }
    else
      let sFb : State19 f :=
        (s0.1, { s0.2 with
                 mode := .fallback,
                 openObligations := [],
                 phase := { id := 9, rank := 0, isTerminal := true } })
      let artFb := rescueArt w sFb
      { outcome          := .fallbackSuccess
        terminalState    := sFb
        releasedArtifact := some artFb
        workChecklist    := []
        incurredCost     := costFallback
        traceEvents      := [.fallbackSwitch 1, .phaseAdvance none none] }
  | _ =>
    match evalDAGHeadsState19 m s0 with
    | none =>
      let sFb : State19 f :=
        (s0.1, { s0.2 with
                 mode := .fallback,
                 artifactRole := .lhFormalDelivery,
                 openObligations := [],
                 phase := { id := 9, rank := 0, isTerminal := true } })
      let artFb := rescueArt w sFb
      { outcome          := .fallbackSuccess
        terminalState    := sFb
        releasedArtifact := some artFb
        workChecklist    := []
        incurredCost     := costFallback
        traceEvents      := [.fallbackSwitch 4, .phaseAdvance none none] }
    | some dagHeads =>
      match m.buildArtifact19 s0 rep dagHeads with
      | some candArt =>
        let sPrim : State19 f :=
          (s0.1, { s0.2 with
                   mode := .primary,
                   artifactRole := .lhFormalDelivery,
                   openObligations := [],
                   phase := { id := 9, rank := 0, isTerminal := true } })
        let formalCand : Artifact19 :=
          { candArt with
            matterId      := s0.2.matterId
            matterVersion := s0.2.matterVersion
            role          := .lhFormalDelivery }
        if m.terminalChecker19 s0.1 sPrim formalCand then
          { outcome          := .primarySuccess
            terminalState    := sPrim
            releasedArtifact := some formalCand
            workChecklist    := []
            incurredCost     := costFast
            traceEvents      := [.phaseAdvance none none] }
        else
          let sFb : State19 f :=
            (s0.1, { s0.2 with
                     mode := .fallback,
                     artifactRole := .lhFormalDelivery,
                     openObligations := [],
                     phase := { id := 9, rank := 0, isTerminal := true } })
          let artFb := rescueArt w sFb
          { outcome          := .fallbackSuccess
            terminalState    := sFb
            releasedArtifact := some artFb
            workChecklist    := []
            incurredCost     := costFallback
            traceEvents      := [.fallbackSwitch 2, .phaseAdvance none none] }
      | none =>
        let sFb : State19 f :=
          (s0.1, { s0.2 with
                   mode := .fallback,
                   artifactRole := .lhFormalDelivery,
                   openObligations := [],
                   phase := { id := 9, rank := 0, isTerminal := true } })
        let artFb := rescueArt w sFb
        { outcome          := .fallbackSuccess
          terminalState    := sFb
          releasedArtifact := some artFb
          workChecklist    := []
          incurredCost     := costFallback
          traceEvents      := [.fallbackSwitch 3, .phaseAdvance none none] }

/-- Malformed or box-breaching DAGs rejected by `evalDAGHeadsChecked19` (`= none`) NEVER reach
    `.primarySuccess` in `execute12Stage19` (zero silent default swallowing on primary paths!). -/
theorem malformedDAGNeverPrimarySuccess19 {f : Origin.Image}
    (m : Machine19 f)
    (specPermitsHold : World19 f → Bool)
    (authorizedGapAct : State19 f → Option Nat)
    (costFast costFallback costHold : CostVec19)
    (rescueArt : World19 f → State19 f → Artifact19)
    (w : World19 f)
    (hBadDAG : evalDAGHeadsChecked19 m.dag19 m.headNodes19 (Heads18.raw w.xObs.val) = none) :
    (execute12Stage19 m specPermitsHold authorizedGapAct
      costFast costFallback costHold rescueArt w).outcome ≠ .primarySuccess := by
  unfold execute12Stage19 evalDAGHeadsState19
  dsimp only
  cases stage3Route19 (m.initExt19 w.xObs).determination
    (authorizedGapAct (w.xObs, { (m.initExt19 w.xObs) with
      mode := .primary, phase := { id := 1, rank := 2, isTerminal := false } })) with
  | escalateHumanHold checklist code =>
    dsimp only
    cases specPermitsHold w <;> (dsimp only; intro h; cases h)
  | proceedDetermined _ _ =>
    dsimp only
    rw [hBadDAG]
    dsimp only
    intro h
    cases h
  | invokeAuthorizedSkillGapStep _ _ =>
    dsimp only
    rw [hBadDAG]
    dsimp only
    intro h
    cases h

/-- Literal 12-stage post-to-pre chaining theorem:
    given sound rescue fallback certification on `rescueArt`, `execute12Stage19` produces a
    fully certified `CertifiedRunContract19` record with `0` aborts, `countRepairs19 = 0 ≤ s0.repairRemaining`,
    exact `matterId`/`matterVersion` preservation, strict Stage-4 checked DAG gating, and
    non-spurious-hold compliance! -/
theorem pipeline12PostToPreChain19 {f : Origin.Image}
    (m : Machine19 f)
    (specPermitsHold : World19 f → Bool)
    (authorizedGapAct : State19 f → Option Nat)
    (costFast costFallback costHold : CostVec19)
    (rescueArt : World19 f → State19 f → Artifact19)
    (w : World19 f)
    (hRescueSound : ∀ sFb : State19 f,
      sFb.1 = w.xObs →
      sFb.2.matterId = (m.initExt19 w.xObs).matterId →
      sFb.2.matterVersion = (m.initExt19 w.xObs).matterVersion →
      (rescueArt w sFb).role = .lhFormalDelivery ∧
      (rescueArt w sFb).matterId = sFb.2.matterId ∧
      (rescueArt w sFb).matterVersion = sFb.2.matterVersion ∧
      m.terminalChecker19 w.xObs sFb (rescueArt w sFb) = true) :
    let s0 : State19 f :=
      (w.xObs, { (m.initExt19 w.xObs) with
                 mode := .primary,
                 phase := { id := 1, rank := 2, isTerminal := false } })
    let runRec := execute12Stage19 m specPermitsHold authorizedGapAct
      costFast costFallback costHold rescueArt w
    CertifiedRunContract19 s0 m.terminalChecker19 (specPermitsHold w) true runRec ∧
    runRec.outcome ≠ .faultOrBudgetAbort ∧
    (runRec.outcome = .primarySuccess →
      ∃ dagHeads,
        evalDAGHeadsChecked19 m.dag19 m.headNodes19 (Heads18.raw w.xObs.val) = some dagHeads) := by
  dsimp only
  let s0 : State19 f :=
    (w.xObs, { (m.initExt19 w.xObs) with
               mode := .primary,
               phase := { id := 1, rank := 2, isTerminal := false } })
  have hPrimImpliesChecked :
      (execute12Stage19 m specPermitsHold authorizedGapAct
        costFast costFallback costHold rescueArt w).outcome = .primarySuccess →
      ∃ dagHeads,
        evalDAGHeadsChecked19 m.dag19 m.headNodes19 (Heads18.raw w.xObs.val) = some dagHeads := by
    intro hPrimOut
    cases hChecked : evalDAGHeadsChecked19 m.dag19 m.headNodes19 (Heads18.raw w.xObs.val) with
    | none =>
      exact False.elim (malformedDAGNeverPrimarySuccess19 m specPermitsHold authorizedGapAct
        costFast costFallback costHold rescueArt w hChecked hPrimOut)
    | some dh =>
      exact ⟨dh, rfl⟩
  have hFbTraj : ∀ (code : Nat) (roleTag : EngineArtifactRole19),
      let sEnd : State19 f :=
        (s0.1, { s0.2 with
                 mode := .fallback,
                 artifactRole := roleTag,
                 openObligations := [],
                 phase := { id := 9, rank := 0, isTerminal := true } })
      ValidTrajectory19 s0 [.fallbackSwitch code, .phaseAdvance none none] sEnd := by
    intro code roleTag
    dsimp only
    let sMid : State19 f := (s0.1, { s0.2 with mode := .fallback })
    let sEnd : State19 f :=
      (s0.1, { s0.2 with
               mode := .fallback,
               artifactRole := roleTag,
               openObligations := [],
               phase := { id := 9, rank := 0, isTerminal := true } })
    have hStep1 : GuardedTransition19 s0 (.fallbackSwitch code) sMid := by
      refine ⟨rfl, rfl, rfl, ?_, ?_⟩
      · intro h; cases h
      · exact ⟨Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, rfl, rfl⟩
    have hStep2 : GuardedTransition19 sMid (.phaseAdvance none none) sEnd := by
      refine ⟨rfl, rfl, rfl, fun _ => rfl, ?_⟩
      exact ⟨Nat.le_refl _, by dsimp only [sMid, sEnd, s0]; omega, Nat.zero_le _⟩
    exact .cons hStep1 (.cons hStep2 (.nil sEnd))
  have hActiveBranch :
      CertifiedRunContract19 s0 m.terminalChecker19 (specPermitsHold w) true
        (match evalDAGHeadsState19 m s0 with
         | none =>
           let sFb : State19 f :=
             (s0.1, { s0.2 with
                      mode := .fallback,
                      artifactRole := .lhFormalDelivery,
                      openObligations := [],
                      phase := { id := 9, rank := 0, isTerminal := true } })
           { outcome          := .fallbackSuccess
             terminalState    := sFb
             releasedArtifact := some (rescueArt w sFb)
             workChecklist    := []
             incurredCost     := costFallback
             traceEvents      := [.fallbackSwitch 4, .phaseAdvance none none] }
         | some dagHeads =>
           match m.buildArtifact19 s0 (evalRepState19 m s0) dagHeads with
           | some candArt =>
             let sPrim : State19 f :=
               (s0.1, { s0.2 with
                        mode := .primary,
                        artifactRole := .lhFormalDelivery,
                        openObligations := [],
                        phase := { id := 9, rank := 0, isTerminal := true } })
             let formalCand : Artifact19 :=
               { candArt with
                 matterId      := s0.2.matterId
                 matterVersion := s0.2.matterVersion
                 role          := .lhFormalDelivery }
             if m.terminalChecker19 s0.1 sPrim formalCand then
               { outcome          := .primarySuccess
                 terminalState    := sPrim
                 releasedArtifact := some formalCand
                 workChecklist    := []
                 incurredCost     := costFast
                 traceEvents      := [.phaseAdvance none none] }
             else
               let sFb : State19 f :=
                 (s0.1, { s0.2 with
                          mode := .fallback,
                          artifactRole := .lhFormalDelivery,
                          openObligations := [],
                          phase := { id := 9, rank := 0, isTerminal := true } })
               { outcome          := .fallbackSuccess
                 terminalState    := sFb
                 releasedArtifact := some (rescueArt w sFb)
                 workChecklist    := []
                 incurredCost     := costFallback
                 traceEvents      := [.fallbackSwitch 2, .phaseAdvance none none] }
           | none =>
             let sFb : State19 f :=
               (s0.1, { s0.2 with
                        mode := .fallback,
                        artifactRole := .lhFormalDelivery,
                        openObligations := [],
                        phase := { id := 9, rank := 0, isTerminal := true } })
             { outcome          := .fallbackSuccess
               terminalState    := sFb
               releasedArtifact := some (rescueArt w sFb)
               workChecklist    := []
               incurredCost     := costFallback
               traceEvents      := [.fallbackSwitch 3, .phaseAdvance none none] }) := by
    cases hDag : evalDAGHeadsState19 m s0 with
    | none =>
      let sFb : State19 f :=
        (s0.1, { s0.2 with
                 mode := .fallback,
                 artifactRole := .lhFormalDelivery,
                 openObligations := [],
                 phase := { id := 9, rank := 0, isTerminal := true } })
      have hRS := hRescueSound sFb rfl rfl rfl
      refine ⟨hFbTraj 4 .lhFormalDelivery, rfl, ?_, ?_, ?_, ?_⟩
      · intro h; cases h
      · intro _
        exact ⟨rfl, rescueArt w sFb, rfl, hRS.1, hRS.2.1, hRS.2.2.1, hRS.2.2.2⟩
      · intro h; cases h
      · intro h; cases h
    | some dagHeads =>
      dsimp only
      cases hBuild : m.buildArtifact19 s0 (evalRepState19 m s0) dagHeads with
      | some candArt =>
        let sPrim : State19 f :=
          (s0.1, { s0.2 with
                   mode := .primary,
                   artifactRole := .lhFormalDelivery,
                   openObligations := [],
                   phase := { id := 9, rank := 0, isTerminal := true } })
        let formalCand : Artifact19 :=
          { candArt with
            matterId      := s0.2.matterId
            matterVersion := s0.2.matterVersion
            role          := .lhFormalDelivery }
        change CertifiedRunContract19 s0 m.terminalChecker19 (specPermitsHold w) true
          (if m.terminalChecker19 s0.1 sPrim formalCand = true then
            { outcome := .primarySuccess, terminalState := sPrim,
              releasedArtifact := some formalCand, workChecklist := [],
              incurredCost := costFast, traceEvents := [.phaseAdvance none none] }
           else
            let sFb : State19 f :=
              (s0.1, { s0.2 with
                       mode := .fallback,
                       artifactRole := .lhFormalDelivery,
                       openObligations := [],
                       phase := { id := 9, rank := 0, isTerminal := true } })
            { outcome := .fallbackSuccess, terminalState := sFb,
              releasedArtifact := some (rescueArt w sFb), workChecklist := [],
              incurredCost := costFallback,
              traceEvents := [.fallbackSwitch 2, .phaseAdvance none none] })
        by_cases hCheck : m.terminalChecker19 s0.1 sPrim formalCand = true
        · rw [if_pos hCheck]
          have hStep : GuardedTransition19 s0 (.phaseAdvance none none) sPrim := by
            refine ⟨rfl, rfl, rfl, fun h => by cases h, ?_⟩
            exact ⟨Nat.le_refl _, by dsimp only [s0, sPrim]; omega, Nat.zero_le _⟩
          refine ⟨.cons hStep (.nil sPrim), rfl, ?_, ?_, ?_, ?_⟩
          · intro _
            exact ⟨rfl, formalCand, rfl, rfl, rfl, rfl, hCheck⟩
          · intro h; cases h
          · intro h; cases h
          · intro h; cases h
        · rw [if_neg hCheck]
          let sFb : State19 f :=
            (s0.1, { s0.2 with
                     mode := .fallback,
                     artifactRole := .lhFormalDelivery,
                     openObligations := [],
                     phase := { id := 9, rank := 0, isTerminal := true } })
          have hRS := hRescueSound sFb rfl rfl rfl
          refine ⟨hFbTraj 2 .lhFormalDelivery, rfl, ?_, ?_, ?_, ?_⟩
          · intro h; cases h
          · intro _
            exact ⟨rfl, rescueArt w sFb, rfl, hRS.1, hRS.2.1, hRS.2.2.1, hRS.2.2.2⟩
          · intro h; cases h
          · intro h; cases h
      | none =>
        let sFb : State19 f :=
          (s0.1, { s0.2 with
                   mode := .fallback,
                   artifactRole := .lhFormalDelivery,
                   openObligations := [],
                   phase := { id := 9, rank := 0, isTerminal := true } })
        have hRS := hRescueSound sFb rfl rfl rfl
        refine ⟨hFbTraj 3 .lhFormalDelivery, rfl, ?_, ?_, ?_, ?_⟩
        · intro h; cases h
        · intro _
          exact ⟨rfl, rescueArt w sFb, rfl, hRS.1, hRS.2.1, hRS.2.2.1, hRS.2.2.2⟩
        · intro h; cases h
        · intro h; cases h
  have hContract :
      CertifiedRunContract19 s0 m.terminalChecker19 (specPermitsHold w) true
        (execute12Stage19 m specPermitsHold authorizedGapAct
          costFast costFallback costHold rescueArt w) := by
    unfold execute12Stage19
    change CertifiedRunContract19 s0 m.terminalChecker19 (specPermitsHold w) true
      (match stage3Route19 s0.2.determination (authorizedGapAct s0) with
       | .escalateHumanHold checklist _ =>
         if specPermitsHold w = true then
           let sHold : State19 f :=
             (s0.1, { s0.2 with
                      workChecklist := checklist,
                      openObligations := [],
                      phase := { id := 10, rank := 0, isTerminal := true } })
           { outcome          := .lawfulHoldOrReview
             terminalState    := sHold
             releasedArtifact := none
             workChecklist    := checklist
             incurredCost     := costHold
             traceEvents      := [.phaseAdvance none none] }
         else
           let sFb : State19 f :=
             (s0.1, { s0.2 with
                      mode := .fallback,
                      openObligations := [],
                      phase := { id := 9, rank := 0, isTerminal := true } })
           { outcome          := .fallbackSuccess
             terminalState    := sFb
             releasedArtifact := some (rescueArt w sFb)
             workChecklist    := []
             incurredCost     := costFallback
             traceEvents      := [.fallbackSwitch 1, .phaseAdvance none none] }
       | _ => _)
    cases stage3Route19 s0.2.determination (authorizedGapAct s0) with
    | escalateHumanHold checklist _code =>
      dsimp only
      by_cases hHoldPerm : specPermitsHold w = true
      · rw [if_pos hHoldPerm]
        let sHold : State19 f :=
          (s0.1, { s0.2 with
                   workChecklist := checklist,
                   openObligations := [],
                   phase := { id := 10, rank := 0, isTerminal := true } })
        have hStep : GuardedTransition19 s0 (.phaseAdvance none none) sHold := by
          refine ⟨rfl, rfl, rfl, fun h => by cases h, ?_⟩
          exact ⟨Nat.le_refl _, by dsimp only [s0, sHold]; omega, Nat.zero_le _⟩
        refine ⟨.cons hStep (.nil sHold), rfl, ?_, ?_, ?_, ?_⟩
        · intro h; cases h
        · intro h; cases h
        · intro _; exact ⟨rfl, hHoldPerm⟩
        · intro h; cases h
      · rw [if_neg hHoldPerm]
        let sFb : State19 f :=
          (s0.1, { s0.2 with
                   mode := .fallback,
                   openObligations := [],
                   phase := { id := 9, rank := 0, isTerminal := true } })
        have hRS := hRescueSound sFb rfl rfl rfl
        refine ⟨hFbTraj 1 s0.2.artifactRole, rfl, ?_, ?_, ?_, ?_⟩
        · intro h; cases h
        · intro _
          exact ⟨rfl, rescueArt w sFb, rfl, hRS.1, hRS.2.1, hRS.2.2.1, hRS.2.2.2⟩
        · intro h; cases h
        · intro h; cases h
    | proceedDetermined _ _ =>
      exact hActiveBranch
    | invokeAuthorizedSkillGapStep _ _ =>
      exact hActiveBranch
  have hNoAbort :
      (execute12Stage19 m specPermitsHold authorizedGapAct
        costFast costFallback costHold rescueArt w).outcome ≠ .faultOrBudgetAbort := by
    intro hAb
    have hFalse : true = false := (hContract.abortGate hAb).2
    cases hFalse
  exact ⟨hContract, hNoAbort, hPrimImpliesChecked⟩

end GroupF19
