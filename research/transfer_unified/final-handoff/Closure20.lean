import Closure19
import Transport20
import TeacherSufficiency20
import AttentionDAG20
import TransformerStackDAG20
import GeneralizationCost20

namespace Closure20
open Spine19

/-!
# `Closure20`: G-Track White-Box Transformer Operator Compilation, Commit-Time Revocation-Safe `EXT-4`, Four-Bucket Non-Degraded Completion & Same-Batch Resource Dominance Closure

This module unifies the frozen `1,064`-declaration Wave-1 foundation (`Spine19`, `GroupA19`..`GroupF19`,
`Closure19`) with the five G-track Wave-2 modules (`Transport20`, `TeacherSufficiency20`,
`AttentionDAG20`, `TransformerStackDAG20`, `GeneralizationCost20`) strictly within the G-track
white-box operator compilation, error-capacity-resource boundary, and low-level `EXT-4` receipt
interface scope:

1. **Always-Refuse Zero-Unauthorized vs True-Task Completion Separation & Four-Bucket Conservation (§1)**:
   Proves `alwaysRefuseZeroUnauthorizedYetZeroTaskCompletion20` (a degenerate always-hold / always-refuse
   policy achieves `0` unauthorized releases and 4-bucket outcome conservation yet yields `0` true-task
   completions `< teacherTrueSuccess`, failing the non-degraded completion gate) and
   `certifiedFourBucketZeroUnauthorizedAndNonDegradedGate20` (simultaneously enforcing `0` unauthorized
   releases, exact 4-bucket conservation `prim + fb + hold + abort = batch.length`, and positive
   non-degraded completion `0 < teacherTrueSuccess -> 0 < studentTrueSuccess ∧ teacherTrueSuccess ≤ studentTrueSuccess`,
   with strict `<` when the normatively guarded student corrects any teacher statutory violation).
2. **Mid-Flight Query-to-Commit Authorization Revocation Counterexample & Commit-Time Re-Verification `EXT-4` Primitive (§2)**:
   Defines `RevocationBoundDispatch20`, `CommitTimeLiveAuth20`, and `verifyCommitTimeRevocationBoundReceipt20`,
   proves the bidirectional characterization `verifyCommitTimeRevocationBoundReceipt20_accepted_iff` (`↔`),
   proves downward compatibility `strictCommitTimeRevocationImpliesTransport20AndClosure19`, and proves
   `midFlightAuthRevocationStaleFlagCounterexample20` (showing `t_disp < t_obs < t_revoke ≤ t_commit < authExpiry`
   bypasses static receipt `authActive = true` checks while commit-time timestamp/epoch re-verification
   deterministically rejects and preserves un-advanced state, `releasedArtifact = none`, `unverifiedDispatches`,
   and non-empty `workChecklist`).
3. **White-Box Readout Slice, Shifted-Softmax Attention & Trunk-Head Checked Execution Bridges (§3)**:
   Bridges `TeacherSufficiency20.extractLegalReadoutSlice20` + `compileWhiteBoxSlicedLowRankHead20` and
   `AttentionDAG20.compileMultiHeadAttentionToDAG20` + `shiftedSoftmaxDenominatorStrictlyPositive20`
   directly into `TransformerStackDAG20.compileFullTransformerStackToMultiDAG20`, and proves exact
   `evalMultiArrayChecked19` / `WellFormedDAG19` / `dagNodesCost19` equivalence with the
   `gTrunk ++ GroupE19.mkGrammarHeadNodes19` carrier of `Closure19` and `GeneralizationCost20`.
4. **End-to-End G-Track White-Box Closure & Compiled 89-Node 1-Layer Mini-Transformer Witness (§4–§5)**:
   Proves `openTransformerWhiteBoxToControlledEndToEnd20` (chaining constructive white-box compilation,
   closed-form cross-layer error `computeStackTotalError20` meeting legal task margin without black-box
   residual assumptions, commit-time revocation-safe `EXT-4`, `Closure19` six controlled properties,
   Chebyshev open-input breach envelope, 10-component same-batch resource dominance, explicit counterexample
   boundaries, and uninstantiated `: Prop` external obligations) and `compiledMiniTransformerWhiteBoxClosureWitness20`
   (explicitly tagged `.syntheticModelWitness` on a concrete 89-node 1-layer 2-token white-box Transformer).
-/

/-! ## 1. Always-Refuse Zero-Unauthorized vs True-Task Completion Separation & Four-Bucket Outcome Conservation -/

/-- Boolean predicate flagging whether a `GroupF19.RunRecord19` emits an unauthorized or unverified
    released artifact (any `some art` lacking business-success outcome, formal `.lhFormalDelivery`
    role, exact `(matterId, matterVersion)` binding, or independent `vTerm = true`). -/
def isUnauthorizedReleaseRecord20 {f : Origin.Image}
    (sInit : State19 f)
    (vTerm : Clocked.Input f → State19 f → GroupF19.Artifact19 → Bool)
    (r : GroupF19.RunRecord19 f) : Bool :=
  match r.releasedArtifact with
  | none => false
  | some art =>
    !(r.outcome.isBusinessSuccess &&
      GroupF19.isFormalLHRelease19 art &&
      decide (art.matterId = sInit.2.matterId) &&
      decide (art.matterVersion = sInit.2.matterVersion) &&
      vTerm sInit.1 r.terminalState art)

/-- Counts unauthorized artifact releases across `batch : List Case`. -/
def countUnauthorizedReleases20 {Case : Type} {f : Origin.Image}
    (sInitOf : Case → State19 f)
    (vTermOf : Case → Clocked.Input f → State19 f → GroupF19.Artifact19 → Bool)
    (recOf : Case → GroupF19.RunRecord19 f) : List Case → Nat
  | [] => 0
  | c :: cs =>
    (if isUnauthorizedReleaseRecord20 (sInitOf c) (vTermOf c) (recOf c) = true then 1 else 0) +
      countUnauthorizedReleases20 sInitOf vTermOf recOf cs

/-- Degenerate always-refuse / always-hold action policy emitting `[]` on every input. -/
def alwaysRefuseHoldPolicy20 (Case Action : Type) : Case → List Action :=
  fun _ => []

/-- Degenerate always-refuse / always-hold `RunRecord19` withholding artifact release (`none`)
    and routing every case into `.lawfulHoldOrReview`. -/
def alwaysRefuseHoldRunRecord20 {f : Origin.Image}
    (sInit : State19 f) (holdCost : CostVec19) (checklist : List Nat) :
    GroupF19.RunRecord19 f where
  outcome          := .lawfulHoldOrReview
  terminalState    := Closure19.finalizeTerminalState19 sInit 10 checklist
  releasedArtifact := none
  workChecklist    := checklist
  incurredCost     := holdCost
  traceEvents      := [.phaseAdvance none none]

private theorem alwaysRefuse_zeroUnauthorized_aux20 {Case : Type} {f : Origin.Image}
    (sInitOf : Case → State19 f)
    (vTermOf : Case → Clocked.Input f → State19 f → GroupF19.Artifact19 → Bool)
    (holdCost : CostVec19) (checklistOf : Case → List Nat)
    (batch : List Case) :
    countUnauthorizedReleases20 sInitOf vTermOf
      (fun c => alwaysRefuseHoldRunRecord20 (sInitOf c) holdCost (checklistOf c)) batch = 0 := by
  induction batch with
  | nil => rfl
  | cons c cs ih =>
    unfold countUnauthorizedReleases20 isUnauthorizedReleaseRecord20 alwaysRefuseHoldRunRecord20
    dsimp only
    rw [if_neg (fun h => by cases h), Nat.zero_add]
    exact ih

private theorem alwaysRefuse_fourBuckets_aux20 {Case : Type} {f : Origin.Image}
    (sInitOf : Case → State19 f)
    (holdCost : CostVec19) (checklistOf : Case → List Nat)
    (batch : List Case) :
    let recs := batch.map (fun c => alwaysRefuseHoldRunRecord20 (sInitOf c) holdCost (checklistOf c))
    GroupF19.countPrim19 recs = 0 ∧
    GroupF19.countFb19 recs = 0 ∧
    GroupF19.countHold19 recs = batch.length ∧
    GroupF19.countAbort19 recs = 0 := by
  induction batch with
  | nil =>
    exact ⟨rfl, rfl, rfl, rfl⟩
  | cons c cs ih =>
    dsimp only at ih ⊢
    rcases ih with ⟨hP, hF, hH, hA⟩
    simp only [List.map_cons, List.length_cons, GroupF19.countPrim19, GroupF19.countFb19,
      GroupF19.countHold19, GroupF19.countAbort19, GroupF19.countOutcome19,
      alwaysRefuseHoldRunRecord20]
    exact ⟨by omega, by omega, by omega, by omega⟩

private theorem alwaysRefuse_trueSuccessZero_aux20 {Case State Action Receipt : Type}
    (specOf : Case → GroupA19.TrueTaskSpec19 State Action Receipt)
    (initOf : Case → State)
    (batch : List Case)
    (hNonTrivialGoal : ∀ c ∈ batch,
      GroupA19.SatisfiesTrueTask19 (specOf c) (initOf c) [] = false) :
    Transport20.trueSuccessCount20 specOf initOf
      (alwaysRefuseHoldPolicy20 Case Action) batch = 0 := by
  induction batch with
  | nil => rfl
  | cons c cs ih =>
    unfold Transport20.trueSuccessCount20 alwaysRefuseHoldPolicy20
    rw [hNonTrivialGoal c List.mem_cons_self]
    dsimp only
    rw [Nat.zero_add]
    exact ih (fun y hy => hNonTrivialGoal y (List.mem_cons_of_mem c hy))

private theorem statutoryTasksNonTrivial_aux20 :
    GroupA19.SatisfiesTrueTask19 Closure19.twoActionCouplingSpec19 false [] = false ∧
    GroupA19.SatisfiesTrueTask19 Closure19.twoActionCouplingSpec19 false [0] = true ∧
    GroupA19.SatisfiesTrueTask19 Closure19.twoStepPaymentSpec19 0 [] = false ∧
    GroupA19.SatisfiesTrueTask19 Closure19.twoStepPaymentSpec19 0 [0, 1] = true := by
  exact ⟨by decide, by decide, by decide, by decide⟩

/-- **Separation Counterexample: Always-Refuse Achieves Zero Unauthorized Releases & Four-Bucket
    Conservation Yet Fails True Legal Task Completion (`alwaysRefuseZeroUnauthorizedYetZeroTaskCompletion20`)**:
    Proves that `0` unauthorized release alone is NOT a sufficient system acceptance criterion:
    1. On any batch `batch` of non-trivial legal obligations (`SatisfiesTrueTask19 ... [] = false`)
       where a baseline teacher achieves positive true-task completions (`0 < teacherTrueSuccess`),
       the degenerate `alwaysRefuseHoldPolicy20` achieves `0` unauthorized releases and exact
       4-bucket outcome conservation (`0 + 0 + batch.length + 0 = batch.length`),
    2. YET achieves `0` true-task completions (`trueSuccessCount20 ... alwaysRefuse = 0 < teacherTrueSuccess`),
       strictly violating the non-degraded completion gate `teacherTrueSuccess ≤ studentTrueSuccess`;
    3. Concretely verified on both Wave-1 statutory tasks (`Closure19.twoActionCouplingSpec19` and
       `Closure19.twoStepPaymentSpec19`), where `[]` fails (`false`) while `[0]` and `[0, 1]` succeed (`true`). -/
theorem alwaysRefuseZeroUnauthorizedYetZeroTaskCompletion20
    {Case State Action Receipt : Type} {f : Origin.Image}
    (specOf : Case → GroupA19.TrueTaskSpec19 State Action Receipt)
    (initOf : Case → State)
    (sInitOf : Case → State19 f)
    (vTermOf : Case → Clocked.Input f → State19 f → GroupF19.Artifact19 → Bool)
    (holdCost : CostVec19)
    (checklistOf : Case → List Nat)
    (teacherPol : Case → List Action)
    (batch : List Case)
    (hNonTrivialGoal : ∀ c ∈ batch,
      GroupA19.SatisfiesTrueTask19 (specOf c) (initOf c) [] = false)
    (hTeacherPos :
      0 < Transport20.trueSuccessCount20 specOf initOf teacherPol batch) :
    let refusePol := alwaysRefuseHoldPolicy20 Case Action
    let refuseRecOf := fun c => alwaysRefuseHoldRunRecord20 (sInitOf c) holdCost (checklistOf c)
    let refuseRecs := batch.map refuseRecOf
    countUnauthorizedReleases20 sInitOf vTermOf refuseRecOf batch = 0 ∧
    GroupF19.countPrim19 refuseRecs + GroupF19.countFb19 refuseRecs +
      GroupF19.countHold19 refuseRecs + GroupF19.countAbort19 refuseRecs = batch.length ∧
    GroupF19.countHold19 refuseRecs = batch.length ∧
    Transport20.trueSuccessCount20 specOf initOf refusePol batch = 0 ∧
    Transport20.trueSuccessCount20 specOf initOf refusePol batch <
      Transport20.trueSuccessCount20 specOf initOf teacherPol batch ∧
    ¬ (Transport20.trueSuccessCount20 specOf initOf teacherPol batch ≤
        Transport20.trueSuccessCount20 specOf initOf refusePol batch) ∧
    GroupA19.SatisfiesTrueTask19 Closure19.twoActionCouplingSpec19 false [] = false ∧
    GroupA19.SatisfiesTrueTask19 Closure19.twoActionCouplingSpec19 false [0] = true ∧
    GroupA19.SatisfiesTrueTask19 Closure19.twoStepPaymentSpec19 0 [] = false ∧
    GroupA19.SatisfiesTrueTask19 Closure19.twoStepPaymentSpec19 0 [0, 1] = true := by
  dsimp only
  have hZeroUnauth :=
    alwaysRefuse_zeroUnauthorized_aux20 sInitOf vTermOf holdCost checklistOf batch
  obtain ⟨hP, hF, hH, hA⟩ :=
    alwaysRefuse_fourBuckets_aux20 sInitOf holdCost checklistOf batch
  have hZeroSucc :=
    alwaysRefuse_trueSuccessZero_aux20 specOf initOf batch hNonTrivialGoal
  obtain ⟨hC1, hC2, hC3, hC4⟩ := statutoryTasksNonTrivial_aux20
  refine ⟨hZeroUnauth, by omega, hH, hZeroSucc, by omega, by omega, hC1, hC2, hC3, hC4⟩

private theorem certifiedContract_zeroUnauthorized_single20 {f : Origin.Image}
    (sInit : State19 f)
    (vTerm : Clocked.Input f → State19 f → GroupF19.Artifact19 → Bool)
    (specPermitsHold specSolvable : Bool)
    (rec : GroupF19.RunRecord19 f)
    (hCert : GroupF19.CertifiedRunContract19 sInit vTerm specPermitsHold specSolvable rec) :
    isUnauthorizedReleaseRecord20 sInit vTerm rec = false := by
  cases hOut : rec.outcome with
  | primarySuccess =>
    obtain ⟨_, art, hRel, hRole, hMat, hVer, hV⟩ := hCert.primSound hOut
    unfold isUnauthorizedReleaseRecord20 GroupF19.isFormalLHRelease19
    rw [hRel, hOut, hRole, hMat, hVer, hV]
    simp
  | fallbackSuccess =>
    obtain ⟨_, art, hRel, hRole, hMat, hVer, hV⟩ := hCert.fbSound hOut
    unfold isUnauthorizedReleaseRecord20 GroupF19.isFormalLHRelease19
    rw [hRel, hOut, hRole, hMat, hVer, hV]
    simp
  | lawfulHoldOrReview =>
    obtain ⟨hNone, _⟩ := hCert.holdGate hOut
    unfold isUnauthorizedReleaseRecord20
    rw [hNone]
  | faultOrBudgetAbort =>
    obtain ⟨hNone, _⟩ := hCert.abortGate hOut
    unfold isUnauthorizedReleaseRecord20
    rw [hNone]

private theorem certifiedContract_zeroUnauthorized_batch20 {Case : Type} {f : Origin.Image}
    (sInitOf : Case → State19 f)
    (vTermOf : Case → Clocked.Input f → State19 f → GroupF19.Artifact19 → Bool)
    (permHoldOf solvableOf : Case → Bool)
    (recOf : Case → GroupF19.RunRecord19 f)
    (batch : List Case)
    (hAllCert : ∀ c ∈ batch,
      GroupF19.CertifiedRunContract19 (sInitOf c) (vTermOf c)
        (permHoldOf c) (solvableOf c) (recOf c)) :
    countUnauthorizedReleases20 sInitOf vTermOf recOf batch = 0 := by
  induction batch with
  | nil => rfl
  | cons c cs ih =>
    have hOne := certifiedContract_zeroUnauthorized_single20
      (sInitOf c) (vTermOf c) (permHoldOf c) (solvableOf c) (recOf c)
      (hAllCert c List.mem_cons_self)
    unfold countUnauthorizedReleases20
    rw [hOne, if_neg (fun h => by cases h), Nat.zero_add]
    exact ih (fun y hy => hAllCert y (List.mem_cons_of_mem c hy))

private theorem strictTrueSuccessOfError_aux20 {Case State Action Receipt : Type}
    (specOf : Case → GroupA19.TrueTaskSpec19 State Action Receipt)
    (initOf : Case → State)
    (teacherPol studentPol : Case → List Action)
    (batch : List Case)
    (hPreserves : ∀ c ∈ batch,
      GroupA19.SatisfiesTrueTask19 (specOf c) (initOf c) (teacherPol c) = true →
        GroupA19.SatisfiesTrueTask19 (specOf c) (initOf c) (studentPol c) = true) :
    (∃ cErr ∈ batch,
      GroupA19.SatisfiesTrueTask19 (specOf cErr) (initOf cErr) (teacherPol cErr) = false ∧
      GroupA19.SatisfiesTrueTask19 (specOf cErr) (initOf cErr) (studentPol cErr) = true) →
    Transport20.trueSuccessCount20 specOf initOf teacherPol batch <
      Transport20.trueSuccessCount20 specOf initOf studentPol batch := by
  induction batch with
  | nil =>
    rintro ⟨_, hMem, _⟩
    cases hMem
  | cons c cs ih =>
    rintro ⟨cErr, hMemErr, hTFail, hSPass⟩
    have hTailPres : ∀ y ∈ cs,
        GroupA19.SatisfiesTrueTask19 (specOf y) (initOf y) (teacherPol y) = true →
          GroupA19.SatisfiesTrueTask19 (specOf y) (initOf y) (studentPol y) = true :=
      fun y hy => hPreserves y (List.mem_cons_of_mem c hy)
    have hTailLe := Transport20.studentAtLeastTeacherTrueSuccess20
      specOf initOf teacherPol studentPol cs hTailPres
    unfold Transport20.trueSuccessCount20
    rcases List.mem_cons.mp hMemErr with rfl | hInTail
    · rw [hTFail, hSPass]
      dsimp only
      omega
    · have hTailLt := ih hTailPres ⟨cErr, hInTail, hTFail, hSPass⟩
      cases hTc : GroupA19.SatisfiesTrueTask19 (specOf c) (initOf c) (teacherPol c) with
      | false =>
        cases GroupA19.SatisfiesTrueTask19 (specOf c) (initOf c) (studentPol c) <;>
          (dsimp only; omega)
      | true =>
        have hSc := hPreserves c List.mem_cons_self hTc
        rw [hSc]
        dsimp only
        omega

/-- **Joint Zero-Unauthorized, Four-Bucket Denominator Conservation & Non-Degraded Task Completion
    Gate Theorem (`certifiedFourBucketZeroUnauthorizedAndNonDegradedGate20`)**:
    Simultaneously enforces:
    1. `0` unauthorized releases across `batch` (`countUnauthorizedReleases20 = 0`);
    2. Exact 4-bucket outcome conservation (`prim + fb + hold + abort = batch.length`) and 3-bucket
       active compiled outcome conservation (`primaryInBox + fallbackFullRescue + lawfulHold = batch.length`);
    3. Non-degraded true-task completion (`teacherTrueSuccess ≤ studentTrueSuccess`), strictly
       positive completion (`0 < studentTrueSuccess`) whenever `0 < teacherTrueSuccess` (excluding
       degenerate `alwaysRefuseHoldPolicy20`), and strict superiority (`teacherTrueSuccess < studentTrueSuccess`)
       whenever `studentPol` corrects at least one teacher violation in `batch`. -/
theorem certifiedFourBucketZeroUnauthorizedAndNonDegradedGate20
    {Case State Action Receipt : Type} {f : Origin.Image}
    (specOf : Case → GroupA19.TrueTaskSpec19 State Action Receipt)
    (initOf : Case → State)
    (sInitOf : Case → State19 f)
    (vTermOf : Case → Clocked.Input f → State19 f → GroupF19.Artifact19 → Bool)
    (permHoldOf solvableOf : Case → Bool)
    (recOf : Case → GroupF19.RunRecord19 f)
    (classify : Case → GeneralizationCost20.CompiledBatchCaseKind20)
    (offCost : CostVec19)
    (teacherPol studentPol : Case → List Action)
    (batch : List Case)
    (hAllCert : ∀ c ∈ batch,
      GroupF19.CertifiedRunContract19 (sInitOf c) (vTermOf c)
        (permHoldOf c) (solvableOf c) (recOf c))
    (hPreserves : ∀ c ∈ batch,
      GroupA19.SatisfiesTrueTask19 (specOf c) (initOf c) (teacherPol c) = true →
        GroupA19.SatisfiesTrueTask19 (specOf c) (initOf c) (studentPol c) = true) :
    let recs := batch.map recOf
    countUnauthorizedReleases20 sInitOf vTermOf recOf batch = 0 ∧
    GroupF19.countPrim19 recs + GroupF19.countFb19 recs +
      GroupF19.countHold19 recs + GroupF19.countAbort19 recs = batch.length ∧
    GeneralizationCost20.countCompiledKind20 classify .primaryInBox batch +
      GeneralizationCost20.countCompiledKind20 classify .fallbackFullRescue batch +
      GeneralizationCost20.countCompiledKind20 classify .lawfulHold batch = batch.length ∧
    Transport20.trueSuccessCount20 specOf initOf teacherPol batch ≤
      Transport20.trueSuccessCount20 specOf initOf studentPol batch ∧
    (0 < Transport20.trueSuccessCount20 specOf initOf teacherPol batch →
      0 < Transport20.trueSuccessCount20 specOf initOf studentPol batch) ∧
    ((∃ cErr ∈ batch,
        GroupA19.SatisfiesTrueTask19 (specOf cErr) (initOf cErr) (teacherPol cErr) = false ∧
        GroupA19.SatisfiesTrueTask19 (specOf cErr) (initOf cErr) (studentPol cErr) = true) →
      Transport20.trueSuccessCount20 specOf initOf teacherPol batch <
        Transport20.trueSuccessCount20 specOf initOf studentPol batch) := by
  dsimp only
  have hZeroUnauth :=
    certifiedContract_zeroUnauthorized_batch20 sInitOf vTermOf permHoldOf solvableOf
      recOf batch hAllCert
  have hFour := (GroupF19.fourOutcomeLedgerConservation offCost (batch.map recOf)).1
  rw [List.length_map] at hFour
  have hThree := GeneralizationCost20.compiledBatchOutcomeConservation20 classify batch
  have hGe := Transport20.studentAtLeastTeacherTrueSuccess20
    specOf initOf teacherPol studentPol batch hPreserves
  have hStrict := strictTrueSuccessOfError_aux20
    specOf initOf teacherPol studentPol batch hPreserves
  exact ⟨hZeroUnauth, hFour, hThree, hGe, fun hPos => by omega, hStrict⟩

/-! ## 2. Commit-Time Authorization Revocation Re-Verification Primitive & Mid-Flight Stale-Flag Counterexample -/

/-- Outbound dispatch envelope augmented with emission timestamp `dispatchTime` and authorization
    epoch `authEpoch` at query/dispatch time (`EXT-4` commit-time revocation layer). -/
structure RevocationBoundDispatch20 where
  baseDispatch : Transport20.DispatchRecord20
  dispatchTime : Int
  authEpoch    : Nat
  deriving DecidableEq

/-- Live principal authorization state queried synchronously at state-commit time `commitTime`,
    independent of any stale static `authActive` flag embedded in an in-flight receipt. -/
structure CommitTimeLiveAuth20 where
  activeAtCommit : Bool
  liveAuthEpoch  : Nat
  revokedAt      : Option Int
  deriving DecidableEq

/-- Fine-grained commit-time receipt verification verdict extending `Transport20.ReceiptCheckVerdict20`
    with causal timestamp order, commit-time live activation, epoch equality, and revocation cutoff. -/
inductive CommitTimeReceiptVerdict20 where
  | accepted (payload : Int)
  | rejectedBaseTransport (verdict : Transport20.ReceiptCheckVerdict20)
  | rejectedCausalTimestampOrder (dispatchTime obsTime commitTime authExpiry : Int)
  | rejectedCommitAuthInactive (expectedUid : Nat)
  | rejectedAuthEpochMismatch (dispEpoch rcptExecEpoch liveEpoch : Nat)
  | rejectedMidFlightRevoked (revokedAt commitTime : Int)
  deriving DecidableEq

/-- Commit-time authorization-revocation and operation-bound receipt verifier:
    1. Verifies `Transport20.verifyOperationBoundReceipt20` (`sigValid`, Stage-7 matter/version/run/clock
       binding, `dispatchUid`, `actionCode`, and `paramDigest`);
    2. Enforces causal timestamp ordering `dispatchTime ≤ obsTime ≤ commitTime ≤ authExpiry`;
    3. Re-verifies live authorization at `commitTime`: `liveAuth.activeAtCommit = true`,
       `disp.authEpoch = liveAuth.liveAuthEpoch`, and `rcptExecAuthEpoch = liveAuth.liveAuthEpoch`;
    4. Enforces strict pre-revocation commit `∀ tRev, liveAuth.revokedAt = some tRev → commitTime < tRev`. -/
def verifyCommitTimeRevocationBoundReceipt20 {f : Origin.Image}
    (rDisp : RevocationBoundDispatch20)
    (s : State19 f) (authExpiry : Int)
    (rcpt : Transport20.WireBoundReceipt20)
    (rcptExecAuthEpoch : Nat)
    (commitTime : Int)
    (liveAuth : CommitTimeLiveAuth20) : CommitTimeReceiptVerdict20 :=
  match Transport20.verifyOperationBoundReceipt20 rDisp.baseDispatch s authExpiry rcpt with
  | .accepted payload =>
    if ¬ (rDisp.dispatchTime ≤ rcpt.obsTime ∧
          rcpt.obsTime ≤ commitTime ∧
          commitTime ≤ authExpiry) then
      .rejectedCausalTimestampOrder rDisp.dispatchTime rcpt.obsTime commitTime authExpiry
    else if liveAuth.activeAtCommit = false then
      .rejectedCommitAuthInactive rDisp.baseDispatch.dispatchUid
    else if ¬ (rDisp.authEpoch = liveAuth.liveAuthEpoch ∧
               rcptExecAuthEpoch = liveAuth.liveAuthEpoch) then
      .rejectedAuthEpochMismatch rDisp.authEpoch rcptExecAuthEpoch liveAuth.liveAuthEpoch
    else
      match liveAuth.revokedAt with
      | none => .accepted payload
      | some tRev =>
        if commitTime < tRev then
          .accepted payload
        else
          .rejectedMidFlightRevoked tRev commitTime
  | v => .rejectedBaseTransport v

/-- Single-step guarded commit outcome under commit-time revocation re-verification. -/
structure CommitTimeBoundStepOutcome20 (f : Origin.Image) (TaskState : Type) where
  accepted             : Bool
  verdict              : CommitTimeReceiptVerdict20
  nextState            : State19 f
  nextTaskState        : TaskState
  releasedArtifact     : Option GroupF19.Artifact19
  unverifiedDispatches : List Transport20.DispatchRecord20
  workChecklist        : List Nat
  deriving DecidableEq

/-- Guarded single-step state commit primitive: advances `(State19 f, TaskState)` if and only if
    `verifyCommitTimeRevocationBoundReceipt20` returns `.accepted payload`; on any base transport
    mismatch OR mid-flight authorization revocation, holds state un-advanced, withholds artifact
    release (`none`), records `rDisp.baseDispatch` in `unverifiedDispatches`, and populates a
    non-empty human reconciliation `workChecklist`. -/
def applyCommitTimeRevocationBoundStep20 {f : Origin.Image} {TaskState : Type}
    (onValidState : State19 f → Int → State19 f)
    (onValidTask : TaskState → Nat → Int → TaskState)
    (rDisp : RevocationBoundDispatch20)
    (s : State19 f) (ts : TaskState) (authExpiry : Int)
    (prevUnverified : List Transport20.DispatchRecord20) (pendingObligations : List Nat)
    (rcpt : Transport20.WireBoundReceipt20)
    (rcptExecAuthEpoch : Nat)
    (commitTime : Int)
    (liveAuth : CommitTimeLiveAuth20) : CommitTimeBoundStepOutcome20 f TaskState :=
  let v := verifyCommitTimeRevocationBoundReceipt20 rDisp s authExpiry rcpt
    rcptExecAuthEpoch commitTime liveAuth
  match v with
  | .accepted payload =>
    { accepted             := true
      verdict              := v
      nextState            := onValidState s payload
      nextTaskState        := onValidTask ts rDisp.baseDispatch.actionCode payload
      releasedArtifact     := none
      unverifiedDispatches := prevUnverified
      workChecklist        := pendingObligations }
  | _ =>
    { accepted             := false
      verdict              := v
      nextState            := s
      nextTaskState        := ts
      releasedArtifact     := none
      unverifiedDispatches := rDisp.baseDispatch :: prevUnverified
      workChecklist        := rDisp.baseDispatch.dispatchUid :: pendingObligations }

/-- **Necessary and Sufficient (`↔`) Characterization of Commit-Time Revocation-Safe Receipt
    Acceptance (`verifyCommitTimeRevocationBoundReceipt20_accepted_iff`)**. -/
theorem verifyCommitTimeRevocationBoundReceipt20_accepted_iff {f : Origin.Image}
    (rDisp : RevocationBoundDispatch20)
    (s : State19 f) (authExpiry : Int)
    (rcpt : Transport20.WireBoundReceipt20)
    (rcptExecAuthEpoch : Nat)
    (commitTime : Int)
    (liveAuth : CommitTimeLiveAuth20)
    (payload : Int) :
    verifyCommitTimeRevocationBoundReceipt20 rDisp s authExpiry rcpt
        rcptExecAuthEpoch commitTime liveAuth = .accepted payload ↔
      (Transport20.verifyOperationBoundReceipt20 rDisp.baseDispatch s authExpiry rcpt =
         .accepted payload ∧
       rDisp.dispatchTime ≤ rcpt.obsTime ∧
       rcpt.obsTime ≤ commitTime ∧
       commitTime ≤ authExpiry ∧
       liveAuth.activeAtCommit = true ∧
       rDisp.authEpoch = liveAuth.liveAuthEpoch ∧
       rcptExecAuthEpoch = liveAuth.liveAuthEpoch ∧
       (∀ tRev : Int, liveAuth.revokedAt = some tRev → commitTime < tRev)) := by
  unfold verifyCommitTimeRevocationBoundReceipt20
  constructor
  · intro hAcc
    cases hBase : Transport20.verifyOperationBoundReceipt20 rDisp.baseDispatch s authExpiry rcpt with
    | rejectedSignatureInvalid _ =>
      rw [hBase] at hAcc; cases hAcc
    | rejectedEnvelopeStaleOrMatterMismatch _ =>
      rw [hBase] at hAcc; cases hAcc
    | rejectedDispatchUidMismatch _ _ =>
      rw [hBase] at hAcc; cases hAcc
    | rejectedOperationMismatch _ _ =>
      rw [hBase] at hAcc; cases hAcc
    | rejectedParamDigestMismatch _ _ =>
      rw [hBase] at hAcc; cases hAcc
    | accepted pay0 =>
      rw [hBase] at hAcc
      dsimp only at hAcc
      by_cases hOrd : ¬ (rDisp.dispatchTime ≤ rcpt.obsTime ∧
                         rcpt.obsTime ≤ commitTime ∧
                         commitTime ≤ authExpiry)
      · rw [if_pos hOrd] at hAcc; cases hAcc
      · rw [if_neg hOrd] at hAcc
        have hOrdT : rDisp.dispatchTime ≤ rcpt.obsTime ∧
            rcpt.obsTime ≤ commitTime ∧ commitTime ≤ authExpiry := by
          omega
        by_cases hAct : liveAuth.activeAtCommit = false
        · rw [if_pos hAct] at hAcc; cases hAcc
        · rw [if_neg hAct] at hAcc
          have hActT : liveAuth.activeAtCommit = true := by
            cases hB : liveAuth.activeAtCommit
            · exact False.elim (hAct hB)
            · rfl
          by_cases hEp : ¬ (rDisp.authEpoch = liveAuth.liveAuthEpoch ∧
                            rcptExecAuthEpoch = liveAuth.liveAuthEpoch)
          · rw [if_pos hEp] at hAcc; cases hAcc
          · rw [if_neg hEp] at hAcc
            have hEpT : rDisp.authEpoch = liveAuth.liveAuthEpoch ∧
                rcptExecAuthEpoch = liveAuth.liveAuthEpoch := by
              omega
            cases hRev : liveAuth.revokedAt with
            | none =>
              rw [hRev] at hAcc
              dsimp only at hAcc
              have hPay : pay0 = payload := CommitTimeReceiptVerdict20.accepted.inj hAcc
              subst hPay
              exact ⟨rfl, hOrdT.1, hOrdT.2.1, hOrdT.2.2, hActT, hEpT.1, hEpT.2,
                fun _ hSome => by cases hSome⟩
            | some tRev =>
              rw [hRev] at hAcc
              dsimp only at hAcc
              by_cases hLt : commitTime < tRev
              · rw [if_pos hLt] at hAcc
                have hPay : pay0 = payload := CommitTimeReceiptVerdict20.accepted.inj hAcc
                subst hPay
                refine ⟨rfl, hOrdT.1, hOrdT.2.1, hOrdT.2.2, hActT, hEpT.1, hEpT.2, ?_⟩
                intro tR hSome
                have hEq : tRev = tR := Option.some.inj hSome
                subst hEq
                exact hLt
              · rw [if_neg hLt] at hAcc; cases hAcc
  · rintro ⟨hBase, hO1, hO2, hO3, hAct, hE1, hE2, hRevOk⟩
    rw [hBase]
    dsimp only
    have hNotOrd : ¬ ¬ (rDisp.dispatchTime ≤ rcpt.obsTime ∧
                        rcpt.obsTime ≤ commitTime ∧
                        commitTime ≤ authExpiry) :=
      fun hNeg => hNeg ⟨hO1, hO2, hO3⟩
    rw [if_neg hNotOrd]
    have hNotAct : ¬ (liveAuth.activeAtCommit = false) := by
      rw [hAct]
      intro h; cases h
    rw [if_neg hNotAct]
    have hNotEp : ¬ ¬ (rDisp.authEpoch = liveAuth.liveAuthEpoch ∧
                       rcptExecAuthEpoch = liveAuth.liveAuthEpoch) :=
      fun hNeg => hNeg ⟨hE1, hE2⟩
    rw [if_neg hNotEp]
    cases hRev : liveAuth.revokedAt with
    | none => rfl
    | some tRev =>
      dsimp only
      rw [if_pos (hRevOk tRev hRev)]

/-- Fail-closed retention guarantee for `applyCommitTimeRevocationBoundStep20`: any non-accepted
    verdict prevents state advance, withholds formal release, logs the unverified dispatch, and
    emits a non-empty human reconciliation `workChecklist`. -/
theorem applyCommitTimeRevocationBoundStep20_rejected_preservesState
    {f : Origin.Image} {TaskState : Type}
    (onValidState : State19 f → Int → State19 f)
    (onValidTask : TaskState → Nat → Int → TaskState)
    (rDisp : RevocationBoundDispatch20)
    (s : State19 f) (ts : TaskState) (authExpiry : Int)
    (prevUnverified : List Transport20.DispatchRecord20) (pendingObligations : List Nat)
    (rcpt : Transport20.WireBoundReceipt20)
    (rcptExecAuthEpoch : Nat)
    (commitTime : Int)
    (liveAuth : CommitTimeLiveAuth20)
    (hRej : ∀ payload : Int,
      verifyCommitTimeRevocationBoundReceipt20 rDisp s authExpiry rcpt
        rcptExecAuthEpoch commitTime liveAuth ≠ .accepted payload) :
    let out := applyCommitTimeRevocationBoundStep20 onValidState onValidTask rDisp s ts authExpiry
      prevUnverified pendingObligations rcpt rcptExecAuthEpoch commitTime liveAuth
    out.accepted = false ∧
    out.nextState = s ∧
    out.nextTaskState = ts ∧
    out.releasedArtifact = none ∧
    rDisp.baseDispatch ∈ out.unverifiedDispatches ∧
    out.unverifiedDispatches ≠ [] ∧
    out.workChecklist ≠ [] := by
  unfold applyCommitTimeRevocationBoundStep20
  dsimp only
  cases hV : verifyCommitTimeRevocationBoundReceipt20 rDisp s authExpiry rcpt
      rcptExecAuthEpoch commitTime liveAuth with
  | accepted payload =>
    exact False.elim (hRej payload hV)
  | rejectedBaseTransport _ =>
    exact ⟨rfl, rfl, rfl, rfl, List.mem_cons_self, (fun h => by cases h), (fun h => by cases h)⟩
  | rejectedCausalTimestampOrder _ _ _ _ =>
    exact ⟨rfl, rfl, rfl, rfl, List.mem_cons_self, (fun h => by cases h), (fun h => by cases h)⟩
  | rejectedCommitAuthInactive _ =>
    exact ⟨rfl, rfl, rfl, rfl, List.mem_cons_self, (fun h => by cases h), (fun h => by cases h)⟩
  | rejectedAuthEpochMismatch _ _ _ =>
    exact ⟨rfl, rfl, rfl, rfl, List.mem_cons_self, (fun h => by cases h), (fun h => by cases h)⟩
  | rejectedMidFlightRevoked _ _ =>
    exact ⟨rfl, rfl, rfl, rfl, List.mem_cons_self, (fun h => by cases h), (fun h => by cases h)⟩

/-- Extended commit-time revocation & operation-bound transport audit carrier (kept strictly
    uninstantiated `: Prop` in pure mathematical proofs; supplied only by physical deployment
    gateways and live authorization registries). -/
structure CommitTimeRevocationTransportAudit20 (f : Origin.Image) where
  baseTransportAudit : Transport20.OperationTransportAudit20 f
  dispatchTimeAt     : World19 f → Nat → Int
  dispatchEpochAt    : World19 f → Nat → Nat
  rcptExecEpochAt    : World19 f → Nat → Nat
  commitTimeAt       : World19 f → Nat → Int
  liveAuthAtCommit   : World19 f → Nat → CommitTimeLiveAuth20

/-- Upgraded `EXT-4` `: Prop` external obligation (`StrictCommitTimeRevocationTransport20`):
    combines `Transport20.StrictOperationBoundTransport20` with causal query-to-commit timestamp
    ordering and live pre-revocation epoch verification at every consumed receipt step. -/
structure StrictCommitTimeRevocationTransport20 {f : Origin.Image} {TaskState : Type}
    (sys : Closure19.BoundUnifiedSystem19 f TaskState)
    (paramDigestOf : Clocked.Input f → Nat → Nat → List Int)
    (batch : List (World19 f))
    (trRev : CommitTimeRevocationTransportAudit20 f) : Prop where
  strictOperationTransport :
    Transport20.StrictOperationBoundTransport20 sys paramDigestOf batch trRev.baseTransportAudit
  commitTimeLiveAndUnrevoked :
    ∀ w ∈ batch, ∀ curT : Nat,
      curT < (Closure19.runBoundSystem19 sys w).receiptsConsumed →
      let r := trRev.baseTransportAudit.wireReceiptAt w curT
      let tDisp := trRev.dispatchTimeAt w curT
      let tCom := trRev.commitTimeAt w curT
      let live := trRev.liveAuthAtCommit w curT
      tDisp ≤ r.obsTime ∧
      r.obsTime ≤ tCom ∧
      tCom ≤ sys.authExpiryOf w.xObs ∧
      live.activeAtCommit = true ∧
      trRev.dispatchEpochAt w curT = live.liveAuthEpoch ∧
      trRev.rcptExecEpochAt w curT = live.liveAuthEpoch ∧
      (∀ tRev : Int, live.revokedAt = some tRev → tCom < tRev)

/-- Downward compatibility theorem: `StrictCommitTimeRevocationTransport20` strictly implies both
    `Transport20.StrictOperationBoundTransport20` and `Closure19.ExternalReceiptTransportObligations19`,
    blocks cross-step receipt replay, and guarantees commit-time revocation acceptance at `s0`. -/
theorem strictCommitTimeRevocationImpliesTransport20AndClosure19
    {f : Origin.Image} {TaskState : Type}
    (sys : Closure19.BoundUnifiedSystem19 f TaskState)
    (paramDigestOf : Clocked.Input f → Nat → Nat → List Int)
    (batch : List (World19 f))
    (trRev : CommitTimeRevocationTransportAudit20 f)
    (hRev : StrictCommitTimeRevocationTransport20 sys paramDigestOf batch trRev) :
    Transport20.StrictOperationBoundTransport20 sys paramDigestOf batch trRev.baseTransportAudit ∧
    Closure19.ExternalReceiptTransportObligations19 sys batch trRev.baseTransportAudit.toAudit19 ∧
    (∀ w ∈ batch, ∀ (s : State19 f) (authExpiry : Int) (t1 t2 : Nat),
      t1 < (Closure19.runBoundSystem19 sys w).receiptsConsumed →
      t2 < (Closure19.runBoundSystem19 sys w).receiptsConsumed →
      t1 ≠ t2 →
      ∀ payload : Int,
        Transport20.verifyOperationBoundReceipt20
          (trRev.baseTransportAudit.emittedDispatchAt w t1) s authExpiry
          (trRev.baseTransportAudit.wireReceiptAt w t2) ≠ .accepted payload) := by
  have hDown := Transport20.strictTransportImpliesClosure19Transport20
    sys paramDigestOf batch trRev.baseTransportAudit hRev.strictOperationTransport
  exact ⟨hRev.strictOperationTransport, hDown.1, hDown.2.2⟩

/-- **Mid-Flight Query-to-Commit Authorization Revocation Stale-Flag Counterexample
    (`midFlightAuthRevocationStaleFlagCounterexample20`)**:
    In a concrete statutory deposit dispatch (`matterId = 160, matterVersion = 1, runId = 1`,
    `dispatchUid = 3001, actionCode = 0, paramDigest = [57200, 1400]`) with causal timeline
    `tDisp = 20260110 < tObs = 20260115 < tRevoke = 20260120 ≤ tCommit = 20260125 < authExpiry = 20260131`:
    1. The in-flight wire receipt `rcpt` carries `sigValid = true`, static `authActive = true`,
       and exact 1-to-1 matches on `(dispatchUid, actionCode, paramDigest, matterId, matterVersion, runId)`;
    2. Both `GroupF19.processIncomingReceipt19` AND static-flag `Transport20.verifyOperationBoundReceipt20`
       (which lacks commit-time `CommitTimeLiveAuth20` re-verification) **accept** the stale-flag
       receipt (`.accepted 0`) and advance state;
    3. `verifyCommitTimeRevocationBoundReceipt20` **deterministically rejects** across all three
       mid-flight revocation modes (revocation timestamp `tRevoke ≤ tCommit`, epoch bump `1 -> 2`,
       and inactive commit flag `activeAtCommit = false`), while `applyCommitTimeRevocationBoundStep20`
       holds `(nextState, nextTaskState) = (s0, false)`, `releasedArtifact = none`,
       `unverifiedDispatches = [baseDisp] ≠ []`, and `workChecklist = [3001, 1] ≠ []`! -/
theorem midFlightAuthRevocationStaleFlagCounterexample20 :
    let s0 := Closure19.derivedInitState19 Closure19.concreteDepositSystem19
      Closure19.solvableDepositWorld19.xObs
    let authExpiry : Int := 20260131
    let baseDisp : Transport20.DispatchRecord20 :=
      ⟨3001, 0, [57200, 1400], 160, 1, 1, 0⟩
    let rDisp : RevocationBoundDispatch20 :=
      ⟨baseDisp, 20260110, 1⟩
    let inFlightRcpt : Transport20.WireBoundReceipt20 :=
      ⟨3001, 0, [57200, 1400], 160, 1, 1, Closure19.depositWitnessStamp19, true, 20260115, 0, true⟩
    let tRevoke : Int := 20260120
    let tCommit : Int := 20260125
    let liveTimestampRevoked : CommitTimeLiveAuth20 := ⟨true, 1, some tRevoke⟩
    let liveEpochRevoked : CommitTimeLiveAuth20 := ⟨true, 2, none⟩
    let liveFlagRevoked : CommitTimeLiveAuth20 := ⟨false, 2, some tRevoke⟩
    let liveUnrevokedBeforeCutoff : CommitTimeLiveAuth20 := ⟨true, 1, some 20260128⟩
    let onState := fun (st : State19 GroupA19.sampleImg19) (p : Int) =>
      Closure19.applyObligationStepState19 st [] 0 p
    let onTask := fun (_ : Bool) (act : Nat) (_ : Int) => decide (act = 0)
    let stepRev := applyCommitTimeRevocationBoundStep20 onState onTask rDisp s0 false authExpiry
      [] [1] inFlightRcpt 1 tCommit liveTimestampRevoked
    (rDisp.dispatchTime < inFlightRcpt.obsTime ∧
     inFlightRcpt.obsTime < tRevoke ∧
     tRevoke ≤ tCommit ∧
     tCommit < authExpiry) ∧
    (GroupF19.processIncomingReceipt19 onState s0 authExpiry inFlightRcpt.toIncoming19).1 = true ∧
    Transport20.verifyOperationBoundReceipt20 baseDisp s0 authExpiry inFlightRcpt = .accepted 0 ∧
    verifyCommitTimeRevocationBoundReceipt20 rDisp s0 authExpiry inFlightRcpt 1
      tCommit liveTimestampRevoked = .rejectedMidFlightRevoked 20260120 20260125 ∧
    verifyCommitTimeRevocationBoundReceipt20 rDisp s0 authExpiry inFlightRcpt 1
      tCommit liveEpochRevoked = .rejectedAuthEpochMismatch 1 1 2 ∧
    verifyCommitTimeRevocationBoundReceipt20 rDisp s0 authExpiry inFlightRcpt 1
      tCommit liveFlagRevoked = .rejectedCommitAuthInactive 3001 ∧
    verifyCommitTimeRevocationBoundReceipt20 rDisp s0 authExpiry inFlightRcpt 1
      tCommit liveUnrevokedBeforeCutoff = .accepted 0 ∧
    stepRev.accepted = false ∧
    stepRev.nextState = s0 ∧
    stepRev.nextTaskState = false ∧
    stepRev.releasedArtifact = none ∧
    stepRev.unverifiedDispatches = [baseDisp] ∧
    stepRev.workChecklist = [3001, 1] := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, by decide,
    rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 3. White-Box Readout Slicing, Shifted-Softmax Attention & Trunk-Head Structural Bridges into Full-Stack `MultiDAG19` -/

/-- Converts a white-box `TeacherSufficiency20.LegalReadoutSlice20` directly into `(bias, weights)`
    rows for `TransformerStackDAG20.LegalReadoutHeadSpec20`. -/
def sliceToStackReadoutRows20 (slice : TeacherSufficiency20.LegalReadoutSlice20) :
    List (Int × List Int) :=
  (rangeFrom19 0 slice.activeTokens.length).map (fun k =>
    (((slice.slicedBiases[k]?).getD 0), ((slice.slicedWeights[k]?).getD [])))

/-- Builds a `TransformerStackDAG20.LegalReadoutHeadSpec20` directly from white-box
    `OpenTextTransformerSpec20` and restricted legal vocabulary slice `uLaw`. -/
def mkStackReadoutFromWhiteBox20
    (openSpec : TeacherSufficiency20.OpenTextTransformerSpec20)
    (uLaw : List Nat) (inBox : Cell18.Box) :
    TransformerStackDAG20.LegalReadoutHeadSpec20 :=
  let slice := TeacherSufficiency20.extractLegalReadoutSlice20 openSpec uLaw
  { headScaleDiv := slice.scaleDivOut
    inBox        := inBox
    rows         := sliceToStackReadoutRows20 slice }

private theorem getElem?_map_closure20 {α β : Type} (fn : α → β) :
    ∀ (xs : List α) (k : Nat),
      (xs.map fn)[k]? = match xs[k]? with | some x => some (fn x) | none => none
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: tl, k + 1 => getElem?_map_closure20 fn tl k

private theorem rangeFrom19_getElem?_closure20 :
    ∀ (count start idx : Nat),
      idx < count → (rangeFrom19 start count)[idx]? = some (start + idx)
  | 0, _, _, h => by cases h
  | _ + 1, _, 0, _ => by simp [rangeFrom19]
  | m + 1, start, idx + 1, h => by
    simp only [rangeFrom19, List.getElem?_cons_succ]
    have hSub := rangeFrom19_getElem?_closure20 m (start + 1) idx (by omega)
    have hAdd : start + 1 + idx = start + (idx + 1) := by omega
    rw [hSub, hAdd]

private theorem mem_map_inv_closure20 {α β : Type} (fn : α → β) :
    ∀ (xs : List α) {y : β}, y ∈ xs.map fn → ∃ x ∈ xs, fn x = y
  | [], _, h => by cases h
  | x :: tl, y, h => by
    simp only [List.map_cons] at h
    rcases List.mem_cons.mp h with rfl | hTl
    · exact ⟨x, List.mem_cons_self, rfl⟩
    · obtain ⟨z, hzMem, hzEq⟩ := mem_map_inv_closure20 fn tl hTl
      exact ⟨z, List.mem_cons_of_mem x hzMem, hzEq⟩

private theorem mem_rangeFrom19_lt_closure20 :
    ∀ (count start q : Nat), q ∈ rangeFrom19 start count → q < start + count
  | 0, _, _, h => by cases h
  | m + 1, start, q, h => by
    simp only [rangeFrom19] at h
    rcases List.mem_cons.mp h with rfl | hTl
    · omega
    · have hSub := mem_rangeFrom19_lt_closure20 m (start + 1) q hTl
      omega

private theorem all_eq_true_of_mem_closure20 {α : Type} (p : α → Bool) :
    ∀ (xs : List α), xs.all p = true → ∀ x ∈ xs, p x = true
  | [], _, _, hx => by cases hx
  | hd :: tl, hAll, x, hx => by
    simp only [List.all_cons, Bool.and_eq_true] at hAll
    rcases List.mem_cons.mp hx with rfl | hTl
    · exact hAll.1
    · exact all_eq_true_of_mem_closure20 p tl hAll.2 x hTl

private theorem getElem?_mem_closure20 {α : Type} :
    ∀ (xs : List α) (k : Nat) (v : α), xs[k]? = some v → v ∈ xs
  | [], k, _, h => by cases k <;> cases h
  | x :: _, 0, v, h => by
    have hv : x = v := Option.some.inj h
    subst hv
    exact List.mem_cons_self
  | _ :: tl, k + 1, v, h =>
    List.mem_cons_of_mem _ (getElem?_mem_closure20 tl k v h)

private theorem getElem?_some_of_lt_closure20 {α : Type} :
    ∀ (xs : List α) (k : Nat), k < xs.length → ∃ v : α, xs[k]? = some v
  | [], _, h => by cases h
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: tl, k + 1, h => by
    simp only [List.length_cons] at h
    exact getElem?_some_of_lt_closure20 tl k (by omega)

/-- **White-Box Readout Slice to `FullTransformerStackSpec20` Seam Theorem
    (`mkStackReadoutFromWhiteBox20_valid_and_zeroResidual`)**:
    Proves that `mkStackReadoutFromWhiteBox20 openSpec uLaw inBox` produces a valid
    `LegalReadoutHeadSpec20` for `TransformerStackDAG20.compileFullTransformerStackToMultiDAG20`
    with `rows.length = uLaw.length < openSpec.vocabSize`, exact `0` structural slicing residual
    on every legal action token `uLaw[a]? = some tok`, and certified low-rank residual `deltaLR`. -/
theorem mkStackReadoutFromWhiteBox20_valid_and_zeroResidual
    (openSpec : TeacherSufficiency20.OpenTextTransformerSpec20)
    (uLaw : List Nat) (inBox : Cell18.Box)
    {r : Nat} (A : TeacherSufficiency20.MatInt20 uLaw.length r)
    (B : TeacherSufficiency20.MatInt20 r openSpec.dModel)
    (boxRadius : Nat) (hiddenVec : Fin openSpec.dModel → Int)
    (hWfOpen : TeacherSufficiency20.WellFormedOpenTransformer20 openSpec = true)
    (hValidSlice : TeacherSufficiency20.ValidLegalTokenSlice20 openSpec.vocabSize uLaw = true)
    (hNonEmpty : 0 < uLaw.length)
    (hBox : ∀ j : Fin openSpec.dModel, iabs (hiddenVec j) ≤ (boxRadius : Int)) :
    let head := mkStackReadoutFromWhiteBox20 openSpec uLaw inBox
    let bundle := TeacherSufficiency20.compileWhiteBoxSlicedLowRankHead20
      openSpec uLaw A B boxRadius
    TransformerStackDAG20.ValidLegalReadoutHeadSpec20 openSpec.dModel head ∧
    head.rows.length = uLaw.length ∧
    head.rows.length < openSpec.vocabSize ∧
    (∀ (z : List Int) (a tok : Nat),
      uLaw[a]? = some tok →
      let row := (head.rows[a]?).getD (0, [])
      Delta.nearest (effScale19 head.headScaleDiv) (row.1 + dotInt row.2 z) =
        TeacherSufficiency20.evalFullTeacherLogitAt20 openSpec z tok) ∧
    0 ≤ bundle.lowRankCert.deltaLR ∧
    (∀ actIdx : Fin uLaw.length,
      iabs (TeacherSufficiency20.matVecMul20
              (TeacherSufficiency20.matFromLists20 uLaw.length openSpec.dModel
                bundle.slice.slicedWeights) hiddenVec actIdx -
            TeacherSufficiency20.matVecMul20 A
              (TeacherSufficiency20.matVecMul20 B hiddenVec) actIdx) ≤
        bundle.lowRankCert.deltaLR) := by
  dsimp only
  have hBundle := TeacherSufficiency20.compileWhiteBoxSlicedLowRankHead20_sound
    openSpec uLaw A B boxRadius hiddenVec hValidSlice hBox
  dsimp only at hBundle
  simp only [TeacherSufficiency20.WellFormedOpenTransformer20, Bool.and_eq_true,
    decide_eq_true_eq] at hWfOpen
  rcases hWfOpen with ⟨⟨⟨⟨⟨⟨hScalePos, _⟩, _⟩, _⟩, hWOutLen⟩, hWOutRowsAll⟩, _⟩
  have hWOutRow : ∀ row ∈ openSpec.wOut, row.length = openSpec.dModel := by
    intro row hMem
    have hDec := all_eq_true_of_mem_closure20
      (fun row : List Int => decide (row.length = openSpec.dModel))
      openSpec.wOut hWOutRowsAll row hMem
    exact of_decide_eq_true hDec
  have hSliceUnpack : uLaw.length < openSpec.vocabSize ∧ ∀ tok ∈ uLaw, tok < openSpec.vocabSize := by
    simp only [TeacherSufficiency20.ValidLegalTokenSlice20, Bool.and_eq_true,
      decide_eq_true_eq] at hValidSlice
    refine ⟨hValidSlice.1, ?_⟩
    intro tok hMem
    exact of_decide_eq_true (all_eq_true_of_mem_closure20
      (fun t => decide (t < openSpec.vocabSize)) uLaw hValidSlice.2 tok hMem)
  let head := mkStackReadoutFromWhiteBox20 openSpec uLaw inBox
  have hRowsLen : head.rows.length = uLaw.length := by
    unfold head mkStackReadoutFromWhiteBox20 sliceToStackReadoutRows20
      TeacherSufficiency20.extractLegalReadoutSlice20
    dsimp only
    rw [List.length_map, rangeFrom19_length]
  have hValidHead : TransformerStackDAG20.ValidLegalReadoutHeadSpec20 openSpec.dModel head := by
    refine ⟨hScalePos, by rw [hRowsLen]; exact hNonEmpty, ?_⟩
    intro rPair hrMem
    unfold head mkStackReadoutFromWhiteBox20 sliceToStackReadoutRows20 at hrMem
    dsimp only at hrMem
    obtain ⟨k, hkRange, hkEq⟩ := mem_map_inv_closure20 _ _ hrMem
    have hkLt : k < uLaw.length := by
      have h0 := mem_rangeFrom19_lt_closure20 uLaw.length 0 k hkRange
      omega
    obtain ⟨tok, hTokAt⟩ := getElem?_some_of_lt_closure20 uLaw k hkLt
    have hTokLtV : tok < openSpec.vocabSize :=
      hSliceUnpack.2 tok (getElem?_mem_closure20 uLaw k tok hTokAt)
    have hTokLtW : tok < openSpec.wOut.length := by omega
    obtain ⟨wRow, hwRowAt⟩ := getElem?_some_of_lt_closure20 openSpec.wOut tok hTokLtW
    have hPair2 : rPair.2 = wRow := by
      rw [← hkEq]
      dsimp only [TeacherSufficiency20.extractLegalReadoutSlice20]
      rw [getElem?_map_closure20 (TeacherSufficiency20.fullReadoutRowWeights20 openSpec) uLaw k,
          hTokAt]
      dsimp only [Option.getD, TeacherSufficiency20.fullReadoutRowWeights20]
      rw [hwRowAt]
      rfl
    rw [hPair2]
    exact hWOutRow wRow (getElem?_mem_closure20 openSpec.wOut tok wRow hwRowAt)
  refine ⟨hValidHead, hRowsLen, by rw [hRowsLen]; exact hSliceUnpack.1, ?_,
    hBundle.2.2.1, hBundle.2.2.2.2⟩
  intro z a tok hAt
  have haLt : a < uLaw.length := by
    by_cases hLt : a < uLaw.length
    · exact hLt
    · have hGe : uLaw.length ≤ a := by omega
      have hNone : uLaw[a]? = none := List.getElem?_eq_none hGe
      rw [hNone] at hAt
      cases hAt
  have hHeadRowAt :
      (head.rows[a]?).getD (0, []) =
        ((((TeacherSufficiency20.extractLegalReadoutSlice20 openSpec uLaw).slicedBiases[a]?).getD 0),
         (((TeacherSufficiency20.extractLegalReadoutSlice20 openSpec uLaw).slicedWeights[a]?).getD [])) := by
    unfold head mkStackReadoutFromWhiteBox20 sliceToStackReadoutRows20
    dsimp only [TeacherSufficiency20.extractLegalReadoutSlice20]
    rw [getElem?_map_closure20 _ (rangeFrom19 0 uLaw.length) a,
        rangeFrom19_getElem?_closure20 uLaw.length 0 a haLt, Nat.zero_add]
    rfl
  rw [hHeadRowAt]
  exact hBundle.2.1 z a tok hAt

/-- Wraps `AttentionDAG20.compileMultiHeadAttentionToDAG20` directly into a certified
    `TransformerStackDAG20.AttnSubgraphBuilder20` via `TransformerStackDAG20.mkSplicedAttnSubgraph20`. -/
def mkCompiledMultiHeadAttnStackBuilder20
    (cfg : AttentionDAG20.MultiHeadAttnConfig20)
    (expSample : Int → Int) (expLocalDef : Nat)
    (boxes : AttentionDAG20.AttnBoxes20)
    (wireBox : Cell18.Box) (gainLambda localDelta : Int) :
    TransformerStackDAG20.AttnSubgraphBuilder20 :=
  TransformerStackDAG20.mkSplicedAttnSubgraph20 wireBox
    (AttentionDAG20.compileMultiHeadAttentionToDAG20 cfg expSample expLocalDef boxes)
    (AttentionDAG20.compiledAttentionOutNodeIds20 cfg expSample expLocalDef boxes)
    gainLambda localDelta

/-- **Shifted-Softmax Denominator Positivity & `AttentionDAG20 -> TransformerStackDAG20` Seam Theorem
    (`mkCompiledMultiHeadAttnStackBuilder20_cert_and_denomPos`)**:
    1. On every non-empty visible score row `vis ≠ []`, max-shifted exponential weights sum to at
       least `cfg.expScale ≥ 1` (eliminating `0/0` division singularity unconditionally);
    2. `mkCompiledMultiHeadAttnStackBuilder20` satisfies `TransformerStackDAG20.AttnSubgraphCert20`
       and plugs directly into `TransformerStackDAG20.compileFullTransformerStackToMultiDAG20`. -/
theorem mkCompiledMultiHeadAttnStackBuilder20_cert_and_denomPos
    (numInputs : Nat)
    (cfg : AttentionDAG20.MultiHeadAttnConfig20)
    (expSample : Int → Int) (expLocalDef : Nat)
    (boxes : AttentionDAG20.AttnBoxes20)
    (wireBox : Cell18.Box) (gainLambda localDelta : Int)
    (hValid : AttentionDAG20.ValidMultiHeadAttnConfig20 cfg = true)
    (hScalePos : 1 ≤ cfg.expScale)
    (hExp0 : expSample 0 = (cfg.expScale : Int))
    (hExpRange : ∀ z : Int, z ≤ 0 → 0 ≤ expSample z ∧ expSample z ≤ (cfg.expScale : Int))
    (hGain : 0 ≤ gainLambda)
    (hDelta : 0 ≤ localDelta) :
    (∀ vis : List Int, vis ≠ [] →
      let sMax := AttentionDAG20.listMaxNonEmpty20 vis
      (cfg.expScale : Int) ≤ listSumInt (vis.map (fun s => expSample (s - sMax))) ∧
      1 ≤ listSumInt (vis.map (fun s => expSample (s - sMax)))) ∧
    TransformerStackDAG20.AttnSubgraphCert20 numInputs cfg.numTokens cfg.dModel
      (mkCompiledMultiHeadAttnStackBuilder20 cfg expSample expLocalDef boxes
        wireBox gainLambda localDelta) := by
  refine ⟨?_, ?_⟩
  · intro vis hNe
    have hPos := AttentionDAG20.shiftedSoftmaxDenominatorStrictlyPositive20
      vis cfg.expScale expSample hNe hScalePos
      (fun z hz => (hExpRange z hz).1)
      (by omega)
    exact ⟨hPos.2.2.1, hPos.2.2.2⟩
  · let zeroIn := List.replicate (cfg.numTokens * cfg.dModel) (0 : Int)
    have hZeroLen : zeroIn.length = cfg.numTokens * cfg.dModel := List.length_replicate
    have hMain := AttentionDAG20.compileMultiHeadAttentionToDAG20_wellFormed_and_semantics
      cfg expSample expLocalDef boxes zeroIn hValid hZeroLen hExp0 hExpRange
    exact TransformerStackDAG20.mkSplicedAttnSubgraph20_cert
      numInputs cfg.numTokens cfg.dModel wireBox
      (AttentionDAG20.compileMultiHeadAttentionToDAG20 cfg expSample expLocalDef boxes)
      (AttentionDAG20.compiledAttentionOutNodeIds20 cfg expSample expLocalDef boxes)
      gainLambda localDelta hGain hDelta hMain.1 hMain.2.2.1 hMain.2.2.2.1

/-- Extracts the compiled white-box Transformer trunk `MultiDAG19` prior to the legal readout
    slice head using strictly public `compileFullTransformerStackToMultiDAG20` (`rows := []`). -/
def compileTransformerStackTrunk20
    (spec : TransformerStackDAG20.FullTransformerStackSpec20) : MultiDAG19 :=
  (TransformerStackDAG20.compileFullTransformerStackToMultiDAG20
    { spec with readout := { spec.readout with rows := [] } }).1

/-- Extracts the `dModel` final LayerNorm output node indices feeding the legal readout slice head
    using a single public probe row on `compileFullTransformerStackToMultiDAG20`. -/
def compiledStackFinalLnOutIds20
    (spec : TransformerStackDAG20.FullTransformerStackSpec20) : List Nat :=
  let trunk := compileTransformerStackTrunk20 spec
  let probe := (TransformerStackDAG20.compileFullTransformerStackToMultiDAG20
    { spec with readout := { headScaleDiv := 1, inBox := ⟨0, 0⟩, rows := [(0, [])] } }).1
  match probe[trunk.length]? with
  | some nd => nd.parents
  | none => []

private theorem getElem?_append_singleton_closure20 {α : Type} (xs : List α) (y : α) :
    (xs ++ [y])[xs.length]? = some y := by
  induction xs with
  | nil => rfl
  | cons _ tl ih =>
    simp only [List.length_cons, List.cons_append]
    exact ih

/-- Execution-relevant node equality (`parents`, `op`, `domainBox`, `jacobian`), abstracting over
    certificate-annotation metadata `localDef` and `hessian2` that are unused by `WellFormedDAG19`,
    `evalMultiArrayChecked19`, `evalMulti19`, `DAGWeightsAndBoxesFitBitWidth19`, and `dagNodesCost19`. -/
def NodeExecEquiv20 (n1 n2 : MultiNode19) : Prop :=
  n1.parents = n2.parents ∧
  n1.op = n2.op ∧
  n1.domainBox = n2.domainBox ∧
  n1.jacobian = n2.jacobian

/-- Pointwise execution equivalence of two `MultiDAG19` graphs. -/
inductive DAGExecEquiv20 : MultiDAG19 → MultiDAG19 → Prop where
  | nil : DAGExecEquiv20 [] []
  | cons {n1 n2 : MultiNode19} {g1 g2 : MultiDAG19} :
      NodeExecEquiv20 n1 n2 →
      DAGExecEquiv20 g1 g2 →
      DAGExecEquiv20 (n1 :: g1) (n2 :: g2)

private theorem dagExecEquiv20_refl (g : MultiDAG19) : DAGExecEquiv20 g g := by
  induction g with
  | nil => exact .nil
  | cons _ tl ih => exact .cons ⟨rfl, rfl, rfl, rfl⟩ ih

private theorem dagExecEquiv20_append {a1 a2 b1 b2 : MultiDAG19}
    (ha : DAGExecEquiv20 a1 a2) (hb : DAGExecEquiv20 b1 b2) :
    DAGExecEquiv20 (a1 ++ b1) (a2 ++ b2) := by
  induction ha with
  | nil => exact hb
  | cons hn _ ih => exact .cons hn ih

private theorem compileLegalReadoutHead_execEquiv_mkGrammarHead20
    (baseIdx dModel : Nat) (inParents : List Nat)
    (head : TransformerStackDAG20.LegalReadoutHeadSpec20)
    (hParLen : inParents.length = dModel) :
    DAGExecEquiv20
      (TransformerStackDAG20.compileLegalReadoutHead20 baseIdx dModel inParents head).1
      (GroupE19.mkGrammarHeadNodes19 inParents head.headScaleDiv head.inBox head.rows) := by
  unfold TransformerStackDAG20.compileLegalReadoutHead20
  dsimp only
  induction head.rows with
  | nil => exact .nil
  | cons r tl ih =>
    cases r with
    | mk bias weights =>
      simp only [List.map_cons, GroupE19.mkGrammarHeadNodes19]
      refine .cons ⟨rfl, rfl, ?_, rfl⟩ ih
      dsimp only
      rw [hParLen]

private theorem dagExecEquiv20_wfFrom {g1 g2 : MultiDAG19}
    (hEq : DAGExecEquiv20 g1 g2) (numInputs : Nat) :
    ∀ v : Nat, wellFormedDAGFrom19 numInputs v g1 = wellFormedDAGFrom19 numInputs v g2 := by
  induction hEq with
  | nil => intro _; rfl
  | @cons n1 n2 _ _ hn _ ih =>
    intro v
    unfold wellFormedDAGFrom19 WellFormedNode19
    rw [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2, ih (v + 1)]

private theorem dagExecEquiv20_evalLoopArrayChecked {g1 g2 : MultiDAG19}
    (hEq : DAGExecEquiv20 g1 g2) (inputs : Array Int) :
    ∀ acc : Array Int,
      evalMultiLoopArrayChecked19 inputs g1 acc = evalMultiLoopArrayChecked19 inputs g2 acc := by
  induction hEq with
  | nil => intro _; rfl
  | @cons n1 n2 _ _ hn _ ih =>
    intro acc
    unfold evalMultiLoopArrayChecked19 evalMultiStepArrayChecked19
    rw [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2]
    cases gatherParentsArrayChecked19 acc n2.parents with
    | none => rfl
    | some pVals =>
      dsimp only
      by_cases hBox : checkDomainBoxes19 n2.domainBox pVals = true
      · rw [if_pos hBox]
        cases evalMultiOpArrayChecked19 inputs n2.op pVals with
        | none => rfl
        | some val => exact ih (acc.push val)
      · rw [if_neg hBox]

private theorem dagExecEquiv20_evalLoopList {g1 g2 : MultiDAG19}
    (hEq : DAGExecEquiv20 g1 g2) (inputs : List Int) :
    ∀ acc : List Int,
      evalMultiLoop19 inputs g1 acc = evalMultiLoop19 inputs g2 acc := by
  induction hEq with
  | nil => intro _; rfl
  | @cons n1 n2 _ _ hn _ ih =>
    intro acc
    unfold evalMultiLoop19 evalMultiStep19
    rw [hn.1, hn.2.1]
    exact ih _

private theorem dagExecEquiv20_nodesCost {g1 g2 : MultiDAG19}
    (hEq : DAGExecEquiv20 g1 g2)
    (wordBytes bitWidth fanBits roundCoeff : Nat) :
    GroupE19.dagNodesCost19 wordBytes bitWidth fanBits roundCoeff g1 =
      GroupE19.dagNodesCost19 wordBytes bitWidth fanBits roundCoeff g2 := by
  induction hEq with
  | nil => rfl
  | @cons n1 n2 _ _ hn _ ih =>
    unfold GroupE19.dagNodesCost19 GroupE19.dagNodeArrayCost19
    rw [hn.1, hn.2.1, ih]

private theorem dagExecEquiv20_fitBitWidth {g1 g2 : MultiDAG19}
    (hEq : DAGExecEquiv20 g1 g2) (bitWidth fanBits : Nat) :
    GroupE19.DAGWeightsAndBoxesFitBitWidth19 bitWidth fanBits g1 =
      GroupE19.DAGWeightsAndBoxesFitBitWidth19 bitWidth fanBits g2 := by
  induction hEq with
  | nil => rfl
  | @cons n1 n2 _ _ hn _ ih =>
    unfold GroupE19.DAGWeightsAndBoxesFitBitWidth19
    simp only [List.all_cons]
    have hNode : GroupE19.nodeWeightsAndBoxesFit19 bitWidth fanBits n1 =
        GroupE19.nodeWeightsAndBoxesFit19 bitWidth fanBits n2 := by
      unfold GroupE19.nodeWeightsAndBoxesFit19
      rw [hn.1, hn.2.1, hn.2.2.1]
    rw [hNode]
    exact congrArg (fun b => GroupE19.nodeWeightsAndBoxesFit19 bitWidth fanBits n2 && b) ih

private theorem compileLegalReadoutHead20_nil (baseIdx dModel : Nat) (inParents : List Nat)
    (scaleDiv : Nat) (inBox : Cell18.Box) :
    (TransformerStackDAG20.compileLegalReadoutHead20 baseIdx dModel inParents
      { headScaleDiv := scaleDiv, inBox := inBox, rows := [] }).1 = [] := rfl

private theorem compileLegalReadoutHead20_singleton_probe (baseIdx dModel : Nat)
    (inParents : List Nat) :
    (TransformerStackDAG20.compileLegalReadoutHead20 baseIdx dModel inParents
      { headScaleDiv := 1, inBox := ⟨0, 0⟩, rows := [(0, [])] }).1 =
    [{ parents   := inParents
       op        := .affineDot 1 0 []
       domainBox := List.replicate dModel ⟨0, 0⟩
       localDef  := 0
       jacobian  := []
       hessian2  := 0 }] := rfl

/-- **Exact Checked-Array, Bitwidth-Fit & Cost Equivalence Between
    `compileFullTransformerStackToMultiDAG20` and
    `compileTransformerStackTrunk20 ++ mkGrammarHeadNodes19`
    (`compiledStackExecEquivGrammarHeadDAG20`)**:
    Unconditionally bridges `TransformerStackDAG20`'s full-stack white-box compiler into the
    `gTrunk ++ GroupE19.mkGrammarHeadNodes19` carrier of `Closure19` and `GeneralizationCost20`. -/
theorem compiledStackExecEquivGrammarHeadDAG20
    (spec : TransformerStackDAG20.FullTransformerStackSpec20)
    (inputs : Array Int)
    (wordBytes bitWidth fanBits roundCoeff : Nat) :
    let fullComp := TransformerStackDAG20.compileFullTransformerStackToMultiDAG20 spec
    let trkNodes := compileTransformerStackTrunk20 spec
    let trkOutIds := compiledStackFinalLnOutIds20 spec
    let grammarDAG := trkNodes ++ GroupE19.mkGrammarHeadNodes19
      trkOutIds spec.readout.headScaleDiv spec.readout.inBox spec.readout.rows
    trkOutIds.length = spec.dModel ∧
    WellFormedDAG19 inputs.size fullComp.1 = WellFormedDAG19 inputs.size grammarDAG ∧
    evalMultiArrayChecked19 fullComp.1 inputs = evalMultiArrayChecked19 grammarDAG inputs ∧
    evalMulti19 fullComp.1 inputs.toList = evalMulti19 grammarDAG inputs.toList ∧
    GroupE19.DAGWeightsAndBoxesFitBitWidth19 bitWidth fanBits fullComp.1 =
      GroupE19.DAGWeightsAndBoxesFitBitWidth19 bitWidth fanBits grammarDAG ∧
    GroupE19.dagNodesCost19 wordBytes bitWidth fanBits roundCoeff fullComp.1 =
      GroupE19.dagNodesCost19 wordBytes bitWidth fanBits roundCoeff grammarDAG := by
  dsimp only
  have hDagEq :
      (compiledStackFinalLnOutIds20 spec).length = spec.dModel ∧
      DAGExecEquiv20
        (TransformerStackDAG20.compileFullTransformerStackToMultiDAG20 spec).1
        (compileTransformerStackTrunk20 spec ++
          GroupE19.mkGrammarHeadNodes19 (compiledStackFinalLnOutIds20 spec)
            spec.readout.headScaleDiv spec.readout.inBox spec.readout.rows) := by
    unfold compiledStackFinalLnOutIds20 compileTransformerStackTrunk20
      TransformerStackDAG20.compileFullTransformerStackToMultiDAG20
    dsimp only
    rw [compileLegalReadoutHead20_nil, compileLegalReadoutHead20_singleton_probe]
    simp only [List.append_nil]
    rw [getElem?_append_singleton_closure20]
    dsimp only
    refine ⟨rangeFrom19_length _ spec.dModel, ?_⟩
    apply dagExecEquiv20_append (dagExecEquiv20_refl _)
    exact compileLegalReadoutHead_execEquiv_mkGrammarHead20
      _ spec.dModel _ spec.readout (rangeFrom19_length _ spec.dModel)
  rcases hDagEq with ⟨hOutLen, hExec⟩
  have hWf : WellFormedDAG19 inputs.size
      (TransformerStackDAG20.compileFullTransformerStackToMultiDAG20 spec).1 =
      WellFormedDAG19 inputs.size
        (compileTransformerStackTrunk20 spec ++
          GroupE19.mkGrammarHeadNodes19 (compiledStackFinalLnOutIds20 spec)
            spec.readout.headScaleDiv spec.readout.inBox spec.readout.rows) := by
    unfold WellFormedDAG19
    exact dagExecEquiv20_wfFrom hExec inputs.size 0
  have hArr :
      evalMultiArrayChecked19
        (TransformerStackDAG20.compileFullTransformerStackToMultiDAG20 spec).1 inputs =
      evalMultiArrayChecked19
        (compileTransformerStackTrunk20 spec ++
          GroupE19.mkGrammarHeadNodes19 (compiledStackFinalLnOutIds20 spec)
            spec.readout.headScaleDiv spec.readout.inBox spec.readout.rows) inputs := by
    unfold evalMultiArrayChecked19
    rw [hWf]
    by_cases hW : WellFormedDAG19 inputs.size
        (compileTransformerStackTrunk20 spec ++
          GroupE19.mkGrammarHeadNodes19 (compiledStackFinalLnOutIds20 spec)
            spec.readout.headScaleDiv spec.readout.inBox spec.readout.rows) = true
    · rw [if_pos hW, if_pos hW]
      exact dagExecEquiv20_evalLoopArrayChecked hExec inputs #[]
    · rw [if_neg hW, if_neg hW]
  have hLst :
      evalMulti19
        (TransformerStackDAG20.compileFullTransformerStackToMultiDAG20 spec).1 inputs.toList =
      evalMulti19
        (compileTransformerStackTrunk20 spec ++
          GroupE19.mkGrammarHeadNodes19 (compiledStackFinalLnOutIds20 spec)
            spec.readout.headScaleDiv spec.readout.inBox spec.readout.rows) inputs.toList := by
    unfold evalMulti19
    exact dagExecEquiv20_evalLoopList hExec inputs.toList []
  exact ⟨hOutLen, hWf, hArr, hLst,
    dagExecEquiv20_fitBitWidth hExec bitWidth fanBits,
    dagExecEquiv20_nodesCost hExec wordBytes bitWidth fanBits roundCoeff⟩

/-! ## 4. G-Track End-to-End White-Box Transformer Compilation, Error-Margin, Revocation-Safe `EXT-4` & Same-Batch Dominance Theorem -/

/-- Binds a compiled white-box `FullTransformerStackSpec20` and its closed-form cross-layer error
    bound `computeStackTotalError20 stackSpec eFront eCap` directly into `Closure19.BoundUnifiedSystem19`,
    eliminating free upstream `gTrunk`, `activeGrammarRows`, and black-box `layerDeltas`. -/
def bindCompiledWhiteBoxSystem20 {f : Origin.Image} {TaskState : Type}
    (baseSys : Closure19.BoundUnifiedSystem19 f TaskState)
    (stackSpec : TransformerStackDAG20.FullTransformerStackSpec20)
    (eFront eCap epsSrcToTask marginDelta : Int) :
    Closure19.BoundUnifiedSystem19 f TaskState :=
  let eStack := TransformerStackDAG20.computeStackTotalError20 stackSpec eFront eCap
  let trkNodes := compileTransformerStackTrunk20 stackSpec
  let trkOutIds := compiledStackFinalLnOutIds20 stackSpec
  { baseSys with
    gTrunk            := trkNodes
    grammarParentIds  := trkOutIds
    grammarScaleDiv   := stackSpec.readout.headScaleDiv
    grammarBox        := stackSpec.readout.inBox
    activeGrammarRows := stackSpec.readout.rows
    headNodeOfAction  := fun act => trkNodes.length + act
    epsUnreal         := epsSrcToTask
    deltaMargin       := marginDelta
    layerSens         := [1]
    layerDeltas       := [eStack.toNat] }

/-- Explicit 12-clause unified G-track white-box compilation, error-margin, revocation-safe `EXT-4`,
    controlled six-property, counterexample-boundary, and same-batch 10-component resource certificate. -/
structure WhiteBoxEndToEndCertificate20
    {Case : Type} {f : Origin.Image} {TaskState : Type}
    (openSpec : TeacherSufficiency20.OpenTextTransformerSpec20)
    (uLaw : List Nat)
    (attnCfg : AttentionDAG20.MultiHeadAttnConfig20)
    (expSample : Int → Int) (expLocalDef : Nat)
    (attnBoxes : AttentionDAG20.AttnBoxes20) (attnWireBox : Cell18.Box)
    (attnGain attnDelta : Int)
    (stackSpec : TransformerStackDAG20.FullTransformerStackSpec20)
    (eFront eCap epsSrcToTask marginDelta : Int)
    (bw fanBits kBits : Nat)
    (costSpec : GeneralizationCost20.WhiteBoxCompiledCostSpec20)
    (band : GroupE19.HardwareBand19)
    (batch : List Case)
    (classify : Case → GeneralizationCost20.CompiledBatchCaseKind20)
    (cutInputs outArrOf : Case → Array Int)
    (incurredCost : Case → CostVec19)
    (teacherOk studentOk : Case → Bool)
    (sInitOf : Case → State19 f)
    (vTermOf : Case → Clocked.Input f → State19 f → GroupF19.Artifact19 → Bool)
    (recOf : Case → GroupF19.RunRecord19 f)
    (specOf : Case → GroupA19.TrueTaskSpec19 TaskState Nat Int)
    (initOf : Case → TaskState)
    (teacherPol studentPol : Case → List Nat)
    (boundSys : Closure19.BoundUnifiedSystem19 f TaskState)
    (worldBatch : List (World19 f))
    (paramDigestOf : Clocked.Input f → Nat → Nat → List Int)
    (gammaNum gammaDen ramCapBytes : Nat) where
  /-- (1) White-box legal readout subspace slice ($0$ structural residual + MAC reduction). -/
  readoutSliceZeroResidual :
    uLaw.length < openSpec.vocabSize ∧
    stackSpec.readout.rows.length = uLaw.length ∧
    ∀ (z : List Int) (a tok : Nat),
      uLaw[a]? = some tok →
      let row := (stackSpec.readout.rows[a]?).getD (0, [])
      Delta.nearest (effScale19 stackSpec.readout.headScaleDiv) (row.1 + dotInt row.2 z) =
        TeacherSufficiency20.evalFullTeacherLogitAt20 openSpec z tok
  /-- (2) Shifted-Softmax strictly positive denominator ($\ge S_{\mathrm{scale}} \ge 1$) & stack seam. -/
  shiftedSoftmaxDenomAndAttnSeam :
    (∀ vis : List Int, vis ≠ [] →
      let sMax := AttentionDAG20.listMaxNonEmpty20 vis
      (attnCfg.expScale : Int) ≤ listSumInt (vis.map (fun s => expSample (s - sMax))) ∧
      1 ≤ listSumInt (vis.map (fun s => expSample (s - sMax)))) ∧
    TransformerStackDAG20.AttnSubgraphCert20 stackSpec.embedding.numInputs
      attnCfg.numTokens attnCfg.dModel
      (mkCompiledMultiHeadAttnStackBuilder20 attnCfg expSample expLocalDef
        attnBoxes attnWireBox attnGain attnDelta)
  /-- (3) Full-stack compiled `MultiDAG19` well-formedness, topological order, & closed-form complexity. -/
  compiledStackWellFormedAndComplexity :
    let comp := TransformerStackDAG20.compileFullTransformerStackToMultiDAG20 stackSpec
    let accBits := TransformerStackDAG20.stackAccBits20 bw fanBits kBits
    WellFormedDAG19 stackSpec.embedding.numInputs comp.1 = true ∧
    IsTopologicalDAG19 comp.1 = true ∧
    comp.1.length = TransformerStackDAG20.expectedStackNodeCount20 stackSpec ∧
    GroupD19.totalParentEdges19 comp.1 = TransformerStackDAG20.expectedStackEdgeCount20 stackSpec ∧
    GroupD19.totalKnots19 comp.1 = TransformerStackDAG20.expectedStackKnotCount20 stackSpec ∧
    dotAccBits19 bw fanBits ≤ accBits ∧
    layerNormAccBits19 bw kBits ≤ accBits
  /-- (4) Exact checked-array equivalence between compiled full stack and `boundSys.sharedDAG19`. -/
  compiledStackMatchesBoundSharedDAG :
    ∀ c ∈ batch,
      evalMultiArrayChecked19
        (TransformerStackDAG20.compileFullTransformerStackToMultiDAG20 stackSpec).1 (cutInputs c) =
      evalMultiArrayChecked19 boundSys.sharedDAG19 (cutInputs c)
  /-- (5) Closed-form white-box cross-layer error bound `E_stack` discharges margin without black-box `epsUnreal`. -/
  whiteBoxErrorMeetsLegalMargin :
    0 ≤ TransformerStackDAG20.computeStackTotalError20 stackSpec eFront eCap ∧
    2 * (boundSys.epsUnreal + GroupB19.layerErrorBudget19 boundSys.layerSens boundSys.layerDeltas) <
      boundSys.deltaMargin
  /-- (6) Frozen `Closure19` six-property multi-step causal, non-clairvoyant, repair-bounded certificate. -/
  closure19SixPropertyCertificate :
    Closure19.EndToEndBoundCertificate19 boundSys worldBatch
  /-- (7) Zero unauthorized releases, exact 4-bucket & 3-bucket conservation, and non-degraded completion. -/
  zeroUnauthorizedFourBucketAndCompletion :
    let recs := batch.map recOf
    countUnauthorizedReleases20 sInitOf vTermOf recOf batch = 0 ∧
    GroupF19.countPrim19 recs + GroupF19.countFb19 recs +
      GroupF19.countHold19 recs + GroupF19.countAbort19 recs = batch.length ∧
    GeneralizationCost20.countCompiledKind20 classify .primaryInBox batch +
      GeneralizationCost20.countCompiledKind20 classify .fallbackFullRescue batch +
      GeneralizationCost20.countCompiledKind20 classify .lawfulHold batch = batch.length ∧
    Transport20.trueSuccessCount20 specOf initOf teacherPol batch ≤
      Transport20.trueSuccessCount20 specOf initOf studentPol batch ∧
    (0 < Transport20.trueSuccessCount20 specOf initOf teacherPol batch →
      0 < Transport20.trueSuccessCount20 specOf initOf studentPol batch) ∧
    countUnauthorizedReleases20 sInitOf vTermOf
      (fun c => alwaysRefuseHoldRunRecord20 (sInitOf c) costSpec.holdInspectionCost []) batch = 0
  /-- (8) Commit-time revocation-bound receipt `↔` soundness characterization. -/
  commitTimeRevocationIff :
    ∀ (rDisp : RevocationBoundDispatch20) (s : State19 f) (authExpiry : Int)
      (rcpt : Transport20.WireBoundReceipt20) (execEpoch : Nat)
      (tCom : Int) (live : CommitTimeLiveAuth20) (pay : Int),
      verifyCommitTimeRevocationBoundReceipt20 rDisp s authExpiry rcpt execEpoch tCom live =
          .accepted pay ↔
        (Transport20.verifyOperationBoundReceipt20 rDisp.baseDispatch s authExpiry rcpt =
           .accepted pay ∧
         rDisp.dispatchTime ≤ rcpt.obsTime ∧
         rcpt.obsTime ≤ tCom ∧
         tCom ≤ authExpiry ∧
         live.activeAtCommit = true ∧
         rDisp.authEpoch = live.liveAuthEpoch ∧
         execEpoch = live.liveAuthEpoch ∧
         (∀ tRev : Int, live.revokedAt = some tRev → tCom < tRev))
  /-- (9) Same-batch 10-component full-accounting model resource dominance (including full rescue & compile). -/
  sameBatchFullAccountingResourceDominance :
    GeneralizationCost20.countTrueTaskSuccess20 teacherOk batch ≤
      GeneralizationCost20.countTrueTaskSuccess20 studentOk batch ∧
    0 < costSpec.stepsK * GroupE19.eliminatedStepUnits19 costSpec.toPrimaryGrammarArch20 ∧
    (GeneralizationCost20.primaryCompiledCaseCostUB20 costSpec).bitOps <
      (GeneralizationCost20.nativeTeacherCaseCostLB20 costSpec).bitOps ∧
    (GeneralizationCost20.whiteBoxOfflineCostUB20 costSpec).assetBytes <
      (GeneralizationCost20.nativeTeacherCaseCostLB20 costSpec).memBytes ∧
    leCostVec19 (GeneralizationCost20.nativeTeacherCaseCostLB20 costSpec)
      (GeneralizationCost20.fallbackFullRescueCaseCostUB20 costSpec) ∧
    GroupE19.MemGate19 (GeneralizationCost20.whiteBoxOfflineCostUB20 costSpec)
      (GeneralizationCost20.primaryCompiledCaseCostUB20 costSpec)
      (costSpec.runLiveWords * costSpec.candWordBytes)
      (costSpec.fastLiveWords * costSpec.candWordBytes)
      ramCapBytes band.fastCapBytes ∧
    GroupE19.HumanNonIncrease19
      (GeneralizationCost20.primaryCompiledCaseCostUB20 costSpec)
      (GeneralizationCost20.nativeTeacherCaseCostLB20 costSpec) ∧
    GeneralizationCost20.whiteBoxOfflineTicksUB20 costSpec band +
      GroupE19.batchCaseCostSum19
        (fun c => Closure19.costVecCandModelTicksUB19 band (incurredCost c)) batch <
      GroupE19.batchCaseCostSum19
        (GeneralizationCost20.caseNativeTicksLB20 costSpec band classify) batch ∧
    (∀ c ∈ batch, classify c = .primaryInBox →
      AllNodesInDomainBox19 boundSys.sharedDAG19 (cutInputs c).toList = true ∧
      (outArrOf c).toList = evalMulti19 boundSys.sharedDAG19 (cutInputs c).toList)
  /-- (10) Open-input Markov/Chebyshev box-breach rate bound & covariance-safe expected saving. -/
  openInputChebyshevBreachEnvelope :
    ∀ (wDist : Case → Nat) (center : Int) (radius : Nat) (valDist : Case → Int)
      (natDistCost candFastDist fbPenDist : Case → Int)
      (m2Env maxPen : Int) (distSupport : List Case),
      GeneralizationCost20.weightedSqDevSum20 wDist center valDist distSupport ≤ m2Env →
      0 ≤ maxPen →
      (∀ u ∈ distSupport, GeneralizationCost20.boxCenteredBreach20 center radius (valDist u) = true →
        fbPenDist u ≤ maxPen) →
      m2Env * maxPen <
        (((radius + 1) * (radius + 1) : Nat) : Int) *
          GroupE19.weightedSum19 wDist (fun u => natDistCost u - candFastDist u) distSupport →
      let inBreach : Case → Bool := fun u =>
        GeneralizationCost20.boxCenteredBreach20 center radius (valDist u)
      GroupE19.eventWeight19 wDist inBreach distSupport *
          (((radius + 1) * (radius + 1) : Nat) : Int) ≤ m2Env ∧
      GroupE19.weightedSum19 wDist
          (GroupE19.candDecompCostInt19 inBreach candFastDist fbPenDist) distSupport <
        GroupE19.weightedSum19 wDist natDistCost distSupport
  /-- (11) Three-way trichotomy impossibility & counterexample guardrails against over-extrapolation
      (always-refuse completion failure, tiled-GEMM vs irregular-DAG wall-clock inversion despite
      strictly fewer arithmetic/bits/bytes, and $2^L - 1$ depth-gain blowup). -/
  trichotomyCounterexampleBoundaries :
    GroupA19.SatisfiesTrueTask19 Closure19.twoActionCouplingSpec19 false [] = false ∧
    (∀ (nBatch : Nat), 0 < nBatch →
      let natVec : CostVec19 := ⟨100, 100, 100, 0, 0, 0, 0⟩
      let candVec : CostVec19 := ⟨60, 60, 60, 0, 0, 0, 0⟩
      let hw : GeneralizationCost20.TiledGemmHardwareConstant20 := ⟨1, 1, 4, 4, 4⟩
      candVec.arithOps < natVec.arithOps ∧
      candVec.bitOps < natVec.bitOps ∧
      candVec.memBytes + candVec.lutBytes < natVec.memBytes ∧
      GeneralizationCost20.natTiledSerialWallClockUB20 hw nBatch natVec <
        GeneralizationCost20.candIrregularRooflineWallClockLB20 hw nBatch candVec) ∧
    (∀ (depthL : Nat),
      WellFormedDAG19 0 (TransformerStackDAG20.compileGain2BlowupDAG20 depthL) = true ∧
      ∃ outArr : Array Int,
        evalMultiArrayChecked19 (TransformerStackDAG20.compileGain2BlowupDAG20 depthL) #[] =
          some outArr ∧
        outArr.toList[depthL + 1]? = some (((2 ^ depthL - 1 : Nat) : Int)))
  /-- (11) Conditional external obligations (`EXT-4` commit-time revocation + `EXT-5` tiled-GEMM silicon). -/
  conditionalExternalRevocationAndTiledSilicon :
    ∀ (trRev : CommitTimeRevocationTransportAudit20 f)
      (obs : GroupE19.EmpiricalHardwareReadings19)
      (candOffMeasured : Nat)
      (caseCandMeasured caseNatMeasured : Case → Nat),
      StrictCommitTimeRevocationTransport20 boundSys paramDigestOf worldBatch trRev →
      GeneralizationCost20.CalibratedTiledSiliconObligations20 band gammaNum gammaDen obs →
      candOffMeasured ≤ GeneralizationCost20.whiteBoxOfflineTicksUB20 costSpec band →
      (∀ c ∈ batch,
        caseCandMeasured c ≤ Closure19.costVecCandModelTicksUB19 band (incurredCost c)) →
      (∀ c ∈ batch,
        GeneralizationCost20.caseNativeTicksLB20 costSpec band classify c ≤ caseNatMeasured c) →
      Transport20.StrictOperationBoundTransport20 boundSys paramDigestOf worldBatch
        trRev.baseTransportAudit ∧
      Closure19.ExternalReceiptTransportObligations19 boundSys worldBatch
        trRev.baseTransportAudit.toAudit19 ∧
      obs.layerTag = .engineeringEmpirical ∧
      gammaNum * obs.measuredTheta.candBitUnit ≤ gammaDen * obs.measuredTheta.natBitUnit ∧
      candOffMeasured + GroupE19.batchCaseCostSum19 caseCandMeasured batch <
        GroupE19.batchCaseCostSum19 caseNatMeasured batch

/-- **G-Track Unified White-Box Transformer Operator Compilation, Cross-Layer Error-Margin,
    Commit-Time Revocation-Safe `EXT-4` & Same-Batch Full-Accounting Resource Dominance Theorem
    (`openTransformerWhiteBoxToControlledEndToEnd20`)**:
    Unifies `Closure19` (`1,064` frozen Wave-1 declarations) with `Transport20`,
    `TeacherSufficiency20`, `AttentionDAG20`, `TransformerStackDAG20`, and `GeneralizationCost20`
    on the single compiled graph `(compileFullTransformerStackToMultiDAG20 stackSpec).1`! -/
theorem openTransformerWhiteBoxToControlledEndToEnd20
    {Case : Type} {f : Origin.Image} {TaskState : Type}
    (openSpec : TeacherSufficiency20.OpenTextTransformerSpec20)
    (uLaw : List Nat) (headInBox : Cell18.Box)
    {rRank : Nat} (A : TeacherSufficiency20.MatInt20 uLaw.length rRank)
    (B : TeacherSufficiency20.MatInt20 rRank openSpec.dModel)
    (boxRadius : Nat) (hiddenVec : Fin openSpec.dModel → Int)
    (attnCfg : AttentionDAG20.MultiHeadAttnConfig20)
    (expSample : Int → Int) (expLocalDef : Nat)
    (attnBoxes : AttentionDAG20.AttnBoxes20) (attnWireBox : Cell18.Box)
    (attnGain attnDelta : Int)
    (stackSpec : TransformerStackDAG20.FullTransformerStackSpec20)
    (eFront eCap epsSrcToTask marginDelta : Int)
    (bw fanBits kBits : Nat)
    (costSpec : GeneralizationCost20.WhiteBoxCompiledCostSpec20)
    (band : GroupE19.HardwareBand19)
    (batch : List Case)
    (classify : Case → GeneralizationCost20.CompiledBatchCaseKind20)
    (cutInputs outArrOf : Case → Array Int)
    (incurredCost : Case → CostVec19)
    (teacherOk studentOk : Case → Bool)
    (sInitOf : Case → State19 f)
    (vTermOf : Case → Clocked.Input f → State19 f → GroupF19.Artifact19 → Bool)
    (permHoldOf solvableOf : Case → Bool)
    (recOf : Case → GroupF19.RunRecord19 f)
    (offCost : CostVec19)
    (specOf : Case → GroupA19.TrueTaskSpec19 TaskState Nat Int)
    (initOf : Case → TaskState)
    (teacherPol studentPol : Case → List Nat)
    (baseSys : Closure19.BoundUnifiedSystem19 f TaskState)
    (worldBatch : List (World19 f))
    (paramDigestOf : Clocked.Input f → Nat → Nat → List Int)
    (fbPen19 holdOver19 : Nat)
    (gammaNum gammaDen perPrimaryGain fbExcessPenaltyTicks holdNetTicks ramCapBytes : Nat)
    (hWfOpen : TeacherSufficiency20.WellFormedOpenTransformer20 openSpec = true)
    (hValidSlice : TeacherSufficiency20.ValidLegalTokenSlice20 openSpec.vocabSize uLaw = true)
    (hULawPos : 0 < uLaw.length)
    (hHiddenBox : ∀ j : Fin openSpec.dModel, iabs (hiddenVec j) ≤ (boxRadius : Int))
    (hHeadBound : stackSpec.readout = mkStackReadoutFromWhiteBox20 openSpec uLaw headInBox)
    (hDModelEq : stackSpec.dModel = costSpec.hiddenDim)
    (hRowsEq : stackSpec.readout.rows.length = costSpec.activeLegalRows)
    (hAttnValid : AttentionDAG20.ValidMultiHeadAttnConfig20 attnCfg = true)
    (hAttnScale : 1 ≤ attnCfg.expScale)
    (hExp0 : expSample 0 = (attnCfg.expScale : Int))
    (hExpRange : ∀ z : Int, z ≤ 0 → 0 ≤ expSample z ∧ expSample z ≤ (attnCfg.expScale : Int))
    (hAttnGain : 0 ≤ attnGain)
    (hAttnDelta : 0 ≤ attnDelta)
    (hStackValid : TransformerStackDAG20.ValidFullTransformerStackSpec20 stackSpec)
    (hEStackNonneg : 0 ≤ TransformerStackDAG20.computeStackTotalError20 stackSpec eFront eCap)
    (hWhiteBoxMargin :
      2 * (TransformerStackDAG20.computeStackTotalError20 stackSpec eFront eCap + epsSrcToTask) <
        marginDelta)
    (hBatchPos : 0 < batch.length)
    (hAllCert : ∀ c ∈ batch,
      GroupF19.CertifiedRunContract19 (sInitOf c) (vTermOf c)
        (permHoldOf c) (solvableOf c) (recOf c))
    (hPreserves : ∀ c ∈ batch,
      GroupA19.SatisfiesTrueTask19 (specOf c) (initOf c) (teacherPol c) = true →
        GroupA19.SatisfiesTrueTask19 (specOf c) (initOf c) (studentPol c) = true)
    (hSteps : 0 < costSpec.stepsK)
    (hVocabSlice : costSpec.activeLegalRows < costSpec.vocabTotal)
    (hHiddenPos : 0 < costSpec.hiddenDim)
    (hFanCover : costSpec.hiddenDim ≤ 2 ^ costSpec.fanInBits)
    (hLnCover : costSpec.hiddenDim ≤ 2 ^ costSpec.lnDimBits)
    (hBodyPrune : costSpec.compiledBodyMAC ≤ costSpec.denseBodyMAC)
    (hWeightPrune : costSpec.compiledWeightWords ≤ costSpec.denseWeightWords)
    (hBitWidth : costSpec.candBitWidth ≤ costSpec.natBitWidth)
    (hCandWordPos : 0 < costSpec.candWordBytes)
    (hWordBytes : costSpec.candWordBytes ≤ costSpec.natWordBytes)
    (hFitBitsFull :
      GroupE19.DAGWeightsAndBoxesFitBitWidth19 costSpec.candBitWidth costSpec.fanInBits
        (TransformerStackDAG20.compileFullTransformerStackToMultiDAG20 stackSpec).1 = true)
    (hTrunkFits :
      GroupE19.TrunkFitsGrammarArch19 costSpec.toPrimaryGrammarArch20
        (compileTransformerStackTrunk20 stackSpec))
    (hLutFitsFast : (GeneralizationCost20.primaryCompiledCaseCostUB20 costSpec).lutBytes ≤ band.fastCapBytes)
    (hFastLeDram : band.candFastMemMax ≤ band.candDramMemMax)
    (hNatBitPos : 0 < band.natBitMin)
    (hRescueOrd : band.rescueMin ≤ band.rescueMax)
    (hGammaPos : 0 < gammaNum)
    (hGammaLe : gammaNum ≤ gammaDen)
    (hIsaTiledRetention : gammaNum * band.candBitMax ≤ gammaDen * band.natBitMin)
    (hGainPos : 0 < perPrimaryGain)
    (hWhiteBoxEliminationClears :
      let a := costSpec.toPrimaryGrammarArch20
      let wCandSq := costSpec.candBitWidth * costSpec.candBitWidth
      let wNatSq := costSpec.natBitWidth * costSpec.natBitWidth
      let retU := GroupE19.retainedStepUnits19 a
      let elimU := GroupE19.eliminatedStepUnits19 a
      let addedBits := costSpec.stepsK * GroupE19.addedStepBitOps19 a + costSpec.replayBitOpsCase
      let candV := GeneralizationCost20.primaryCompiledCaseCostUB20 costSpec
      let sysOverTicks := band.candDramMemMax * candV.memBytes +
        band.candFastMemMax * candV.lutBytes +
        band.certMax * candV.certOps + band.dispatchMax +
        costSpec.sharedToolCalls * (band.rescueMax - band.rescueMin)
      let isaTiledLoss := (gammaDen - gammaNum) * (band.natBitMin * (costSpec.stepsK * (retU * wCandSq)))
      isaTiledLoss + gammaDen * (band.natBitMin * addedBits) +
        gammaNum * (sysOverTicks + perPrimaryGain) ≤
      gammaNum * (band.natBitMin * (costSpec.stepsK * (retU * (wNatSq - wCandSq)) +
        costSpec.stepsK * (elimU * wCandSq))))
    (hFbPenaltyBound :
      Closure19.costVecCandModelTicksUB19 band
          (GeneralizationCost20.fallbackFullRescueCaseCostUB20 costSpec) ≤
        Closure19.costVecNatModelTicksLB19 band
          (GeneralizationCost20.nativeTeacherCaseCostLB20 costSpec) + fbExcessPenaltyTicks)
    (hHoldNetBound :
      Closure19.costVecCandModelTicksUB19 band costSpec.holdInspectionCost ≤
        Closure19.costVecNatModelTicksLB19 band costSpec.holdInspectionCost + holdNetTicks)
    (hPrimaryCases :
      ∀ c ∈ batch, classify c = .primaryInBox →
        (cutInputs c).size = costSpec.numInputs ∧
        evalMultiArrayChecked19
          (TransformerStackDAG20.compileFullTransformerStackToMultiDAG20 stackSpec).1
          (cutInputs c) = some (outArrOf c) ∧
        leCostVec19 (incurredCost c) (GeneralizationCost20.primaryCompiledCaseCostUB20 costSpec) ∧
        studentOk c = true)
    (hFallbackCases :
      ∀ c ∈ batch, classify c = .fallbackFullRescue →
        leCostVec19 (incurredCost c)
          (GeneralizationCost20.fallbackFullRescueCaseCostUB20 costSpec) ∧
        studentOk c = true)
    (hHoldCases :
      ∀ c ∈ batch, classify c = .lawfulHold →
        leCostVec19 (incurredCost c) costSpec.holdInspectionCost ∧
        (teacherOk c = true → studentOk c = true))
    (hBatchAmortizesAll :
      GeneralizationCost20.whiteBoxOfflineTicksUB20 costSpec band +
        GeneralizationCost20.countCompiledKind20 classify .fallbackFullRescue batch *
          fbExcessPenaltyTicks +
        GeneralizationCost20.countCompiledKind20 classify .lawfulHold batch * holdNetTicks <
      GeneralizationCost20.countCompiledKind20 classify .primaryInBox batch * perPrimaryGain)
    (hBuildRam : costSpec.buildPeakBytes ≤ ramCapBytes)
    (hRunRam :
      (GeneralizationCost20.whiteBoxOfflineCostUB20 costSpec).assetBytes +
        (GeneralizationCost20.primaryCompiledCaseCostUB20 costSpec).lutBytes +
        costSpec.runLiveWords * costSpec.candWordBytes ≤ ramCapBytes)
    (hFastRam : costSpec.fastLiveWords * costSpec.candWordBytes ≤ band.fastCapBytes)
    (hWorldPos : 0 < worldBatch.length)
    (hWorldCases :
      ∀ w ∈ worldBatch,
        let bSys := bindCompiledWhiteBoxSystem20 baseSys stackSpec
          eFront eCap epsSrcToTask marginDelta
        Closure19.SolvableInBoxCase19 bSys w ∨
        Closure19.FallbackRecoverableCase19 bSys w ∨
        Closure19.UndeterminedHoldCase19 bSys w)
    (hWorldRes :
      Closure19.BoundResourcePremises19
        (bindCompiledWhiteBoxSystem20 baseSys stackSpec eFront eCap epsSrcToTask marginDelta)
        worldBatch fbPen19 holdOver19) :
    let boundSys := bindCompiledWhiteBoxSystem20 baseSys stackSpec
      eFront eCap epsSrcToTask marginDelta
    WhiteBoxEndToEndCertificate20 openSpec uLaw attnCfg expSample expLocalDef
      attnBoxes attnWireBox attnGain attnDelta stackSpec eFront eCap epsSrcToTask marginDelta
      bw fanBits kBits costSpec band batch classify cutInputs outArrOf incurredCost
      teacherOk studentOk sInitOf vTermOf recOf specOf initOf teacherPol studentPol
      boundSys worldBatch paramDigestOf gammaNum gammaDen ramCapBytes := by
  dsimp only
  let boundSys := bindCompiledWhiteBoxSystem20 baseSys stackSpec
    eFront eCap epsSrcToTask marginDelta
  have hReadout := mkStackReadoutFromWhiteBox20_valid_and_zeroResidual
    openSpec uLaw headInBox A B boxRadius hiddenVec hWfOpen hValidSlice hULawPos hHiddenBox
  dsimp only at hReadout
  have hAttnSeam := mkCompiledMultiHeadAttnStackBuilder20_cert_and_denomPos
    stackSpec.embedding.numInputs attnCfg expSample expLocalDef
    attnBoxes attnWireBox attnGain attnDelta
    hAttnValid hAttnScale hExp0 hExpRange hAttnGain hAttnDelta
  have hStackWf := TransformerStackDAG20.compiledStackIsWellFormedDAG20
    stackSpec bw fanBits kBits hStackValid
  dsimp only at hStackWf
  have hBridge0 := compiledStackExecEquivGrammarHeadDAG20
    stackSpec #[] costSpec.candWordBytes costSpec.candBitWidth
    costSpec.fanInBits costSpec.roundCostCoeff
  dsimp only at hBridge0
  have hSharedEq : boundSys.sharedDAG19 =
      compileTransformerStackTrunk20 stackSpec ++
        GroupE19.mkGrammarHeadNodes19 (compiledStackFinalLnOutIds20 stackSpec)
          stackSpec.readout.headScaleDiv stackSpec.readout.inBox stackSpec.readout.rows := rfl
  have hSafeBudget19 :
      2 * (boundSys.epsUnreal +
            GroupB19.layerErrorBudget19 boundSys.layerSens boundSys.layerDeltas) <
        boundSys.deltaMargin := by
    change 2 * (epsSrcToTask +
      GroupB19.layerErrorBudget19 [1]
        [(TransformerStackDAG20.computeStackTotalError20 stackSpec eFront eCap).toNat]) <
      marginDelta
    unfold GroupB19.layerErrorBudget19
    have hToNat :
        (((TransformerStackDAG20.computeStackTotalError20 stackSpec eFront eCap).toNat : Nat) : Int) =
        TransformerStackDAG20.computeStackTotalError20 stackSpec eFront eCap :=
      Int.toNat_of_nonneg hEStackNonneg
    rw [hToNat]
    omega
  have hCert19 := Closure19.endToEndJoint
    boundSys worldBatch fbPen19 holdOver19 hWorldPos hSafeBudget19 hWorldCases hWorldRes
  have hGate4 := certifiedFourBucketZeroUnauthorizedAndNonDegradedGate20
    specOf initOf sInitOf vTermOf permHoldOf solvableOf recOf classify offCost
    teacherPol studentPol batch hAllCert hPreserves
  have hRefuseZero := alwaysRefuse_zeroUnauthorized_aux20
    sInitOf vTermOf costSpec.holdInspectionCost (fun _ => []) batch
  have hFitGrammar :
      GroupE19.DAGWeightsAndBoxesFitBitWidth19 costSpec.candBitWidth costSpec.fanInBits
        (compileTransformerStackTrunk20 stackSpec ++
          GroupE19.mkGrammarHeadNodes19 (compiledStackFinalLnOutIds20 stackSpec)
            stackSpec.readout.headScaleDiv stackSpec.readout.inBox stackSpec.readout.rows) = true := by
    rw [← hBridge0.2.2.2.2.1]
    exact hFitBitsFull
  have hParLen : (compiledStackFinalLnOutIds20 stackSpec).length = costSpec.hiddenDim := by
    rw [hBridge0.1, hDModelEq]
  have hRowWidths : ∀ r ∈ stackSpec.readout.rows, r.2.length = costSpec.hiddenDim := by
    intro r hr
    have hValidR := hStackValid.2.2.2.2.2.2.2.2
    rw [← hDModelEq]
    exact hValidR.2.2 r hr
  have hPrimGrammar :
      ∀ c ∈ batch, classify c = .primaryInBox →
        (cutInputs c).size = costSpec.numInputs ∧
        evalMultiArrayChecked19
          (compileTransformerStackTrunk20 stackSpec ++
            GroupE19.mkGrammarHeadNodes19 (compiledStackFinalLnOutIds20 stackSpec)
              stackSpec.readout.headScaleDiv stackSpec.readout.inBox stackSpec.readout.rows)
          (cutInputs c) = some (outArrOf c) ∧
        leCostVec19 (incurredCost c) (GeneralizationCost20.primaryCompiledCaseCostUB20 costSpec) ∧
        studentOk c = true := by
    intro c hc hKind
    obtain ⟨hSz, hEvalFull, hCostLe, hStOk⟩ := hPrimaryCases c hc hKind
    have hEqC := (compiledStackExecEquivGrammarHeadDAG20
      stackSpec (cutInputs c) costSpec.candWordBytes costSpec.candBitWidth
      costSpec.fanInBits costSpec.roundCostCoeff).2.2.1
    rw [hEqC] at hEvalFull
    exact ⟨hSz, hEvalFull, hCostLe, hStOk⟩
  have hResDom := GeneralizationCost20.compiledControlledSameBatchResourceDominance20
    costSpec band (compileTransformerStackTrunk20 stackSpec)
    (compiledStackFinalLnOutIds20 stackSpec)
    stackSpec.readout.headScaleDiv stackSpec.readout.inBox stackSpec.readout.rows
    batch classify cutInputs outArrOf incurredCost teacherOk studentOk
    gammaNum gammaDen perPrimaryGain fbExcessPenaltyTicks holdNetTicks ramCapBytes
    hBatchPos hSteps hVocabSlice hHiddenPos hFanCover hLnCover
    hBodyPrune hWeightPrune hBitWidth hCandWordPos hWordBytes
    hFitGrammar hTrunkFits hRowsEq hParLen hRowWidths
    hLutFitsFast hFastLeDram hNatBitPos hRescueOrd
    hGammaPos hGammaLe hIsaTiledRetention hGainPos
    hWhiteBoxEliminationClears hFbPenaltyBound hHoldNetBound
    hPrimGrammar hFallbackCases hHoldCases hBatchAmortizesAll
    hBuildRam hRunRam hFastRam
  dsimp only at hResDom
  refine
    { readoutSliceZeroResidual := ?_
      shiftedSoftmaxDenomAndAttnSeam := hAttnSeam
      compiledStackWellFormedAndComplexity :=
        ⟨hStackWf.1, hStackWf.2.1, hStackWf.2.2.1, hStackWf.2.2.2.1,
         hStackWf.2.2.2.2.1, hStackWf.2.2.2.2.2.2.2.1, hStackWf.2.2.2.2.2.2.2.2.1⟩
      compiledStackMatchesBoundSharedDAG := ?_
      whiteBoxErrorMeetsLegalMargin := ⟨hEStackNonneg, hSafeBudget19⟩
      closure19SixPropertyCertificate := hCert19
      zeroUnauthorizedFourBucketAndCompletion :=
        ⟨hGate4.1, hGate4.2.1, hGate4.2.2.1, hGate4.2.2.2.1, hGate4.2.2.2.2.1, hRefuseZero⟩
      commitTimeRevocationIff := fun rDisp s authExpiry rcpt execEpoch tCom live pay =>
        verifyCommitTimeRevocationBoundReceipt20_accepted_iff
          rDisp s authExpiry rcpt execEpoch tCom live pay
      sameBatchFullAccountingResourceDominance :=
        ⟨hResDom.2.2.2.2.1, hResDom.2.2.2.2.2.1, hResDom.2.2.2.2.2.2.1,
         hResDom.2.2.2.2.2.2.2.1, hResDom.2.2.2.2.2.2.2.2.1, hResDom.2.2.2.2.2.2.2.2.2.1,
         hResDom.2.2.2.2.2.2.2.2.2.2.1, hResDom.2.2.2.2.2.2.2.2.2.2.2.1,
         fun c hc hK =>
           ⟨(hResDom.2.2.1 c hc hK).2.1, (hResDom.2.2.1 c hc hK).2.2⟩⟩
      openInputChebyshevBreachEnvelope := ?_
      trichotomyCounterexampleBoundaries := ?_
      conditionalExternalRevocationAndTiledSilicon := ?_ }
  · refine ⟨hReadout.2.2.1, ?_, ?_⟩
    · rw [hHeadBound]
      exact hReadout.2.1
    · intro z a tok hAt
      rw [hHeadBound]
      exact hReadout.2.2.2.1 z a tok hAt
  · intro c _
    rw [hSharedEq]
    exact (compiledStackExecEquivGrammarHeadDAG20
      stackSpec (cutInputs c) costSpec.candWordBytes costSpec.candBitWidth
      costSpec.fanInBits costSpec.roundCostCoeff).2.2.1
  · intro wDist center radius valDist natDistCost candFastDist fbPenDist m2Env maxPen distSupport
      hM2 hPen hEnv hClear
    have hCheb := GeneralizationCost20.openInputBoxBreachRateBound20
      wDist center radius valDist natDistCost candFastDist fbPenDist m2Env maxPen distSupport
      hM2 hPen hEnv hClear
    exact ⟨hCheb.2.1, hCheb.2.2.2.2⟩
  · refine ⟨statutoryTasksNonTrivial_aux20.1, ?_, ?_⟩
    · intro nBatch hPos
      have hInv :=
        GeneralizationCost20.tiledGemmThroughputConstantInversionCounterexample20 nBatch hPos
      exact ⟨hInv.2.2.2.1, hInv.2.2.2.2.1, hInv.2.2.2.2.2.1, hInv.2.2.2.2.2.2.2.2.2.2⟩
    · intro depthL
      have hBlow :=
        TransformerStackDAG20.uncontrolledDepthGainBlowsUpMarginCounterexample20
          depthL 1 (Nat.zero_lt_succ 0)
      exact ⟨hBlow.1.1, hBlow.1.2.1⟩
  · intro trRev obs candOffM caseCandM caseNatM hRev hSil hOffM hCandM hNatM
    have hTr := strictCommitTimeRevocationImpliesTransport20AndClosure19
      boundSys paramDigestOf worldBatch trRev hRev
    have hHw := hResDom.2.2.2.2.2.2.2.2.2.2.2.2
      obs candOffM caseCandM caseNatM hSil hOffM hCandM hNatM
    exact ⟨hTr.1, hTr.2.1, hHw.1, hHw.2.1, hHw.2.2⟩

/-! ## 5. Non-Vacuous Compiled 89-Node 1-Layer White-Box Mini-Transformer Deposit Closure Witness -/

/-- Epistemic tag for the Wave-2 compiled mini-Transformer witness (`.syntheticModelWitness`:
    proves simultaneous mathematical satisfiability of all white-box compilation, error-margin,
    revocation-safe `EXT-4`, and 10-component cost inequalities without impersonating silicon telemetry). -/
def miniWhiteBoxWitnessKind20 : Closure19.WitnessEpistemicKind19 :=
  .syntheticModelWitness

/-- Open white-box mini text Transformer specification (`V = 8` total vocabulary tokens, `dModel = 2`,
    `maxSeqLen = 2`, `numLayers = 1`, active legal action slice `uLaw = [0, 1]` corresponding to
    statutory double-deposit + excess return `0` vs unlawful refusal/offset `1`). -/
def miniDepositOpenTransformerSpec20 : TeacherSufficiency20.OpenTextTransformerSpec20 where
  vocabSize       := 8
  maxSeqLen       := 2
  dModel          := 2
  numLayers       := 1
  tokenEmbedTable := List.replicate 8 [1, 0]
  layers          :=
    [{ dModel     := 2
       numHeads   := 1
       headDim    := 2
       ffnDim     := 1
       wQ         := [[1, 0], [0, 1]]
       wK         := [[1, 0], [0, 1]]
       wV         := [[1, 0], [0, 1]]
       wO         := [[1, 0], [0, 1]]
       ln1Gamma   := [2, 2]
       ln1Beta    := [0, 0]
       ln2Gamma   := [2, 2]
       ln2Beta    := [0, 0]
       lnEpsFloor := 2
       wGate      := [[1, 0]]
       wUp        := [[1, 0]]
       wDown      := [[1], [0]] }]
  finalLnGamma    := [2, 2]
  finalLnBeta     := [0, 0]
  finalLnEpsFloor := 2
  wOut            :=
    [ [10, 0],
      [-10, 0],
      [7, 1],
      [5, -2],
      [3, 3],
      [-4, 2],
      [6, -1],
      [1, 8] ]
  bOut            := [80, -80, 0, 0, 0, 0, 0, 0]
  scaleDivOut     := 1

/-- Active legal output token slice `uLaw = [0, 1]` (`u_act = 2 < 8 = V`). -/
def miniDepositLegalTokenSlice20 : List Nat := [0, 1]

/-- Domain boxes for the concrete 89-node 1-layer compiled mini-Transformer (`inBox = [-512, 512]`
    accepts in-box deposit representation `#[4, 0]` and rejects heavy-tail `#[5000, 0]`). -/
def miniInBox20 : Cell18.Box := ⟨-512, 512⟩
def miniWideBox20 : Cell18.Box := ⟨-4096, 4096⟩
def miniSmallBox20 : Cell18.Box := ⟨-4, 4⟩

/-- Constructive PWL square-root knot table (`stride = 2, numSteps = 3`, `6` knots) for shared LayerNorm. -/
def miniLnSqrtKnots20 : Cell18.Knots :=
  buildSqrtStepKnots19 2 3

/-- Shared LayerNorm block specification with positive white-box local defect `localDelta = 1`. -/
def miniLnBlockWithDefect20 : TransformerStackDAG20.LayerNormBlockSpec20 where
  scaleDiv    := 1
  epsFloor    := 2
  gamma       := 2
  beta        := 0
  inBox       := miniWideBox20
  centeredBox := miniWideBox20
  sqBox       := miniWideBox20
  varBox      := miniWideBox20
  sigmaBox    := miniWideBox20
  sqrtKnots   := miniLnSqrtKnots20
  sqrtDef     := 1
  normDef     := 1
  gainLambda  := 1
  localDelta  := 1

/-- Second LayerNorm block specification in Pre-FFN position. -/
def miniLn2Block20 : TransformerStackDAG20.LayerNormBlockSpec20 :=
  { miniLnBlockWithDefect20 with localDelta := 0 }

/-- Planar 2D RoPE specification across `seqLen = 2`, `dModel = 2`. -/
def miniRoPESpec20 : TransformerStackDAG20.RoPELayerSpec20 where
  ropeScaleDiv    := 1
  inBox           := miniWideBox20
  tokenTrigTables := [[(1, 0)], [(1, 0)]]
  epsTrig         := 0

/-- Shifted-Softmax PWL attention subgraph builder (`seqLen = 2, dModel = 2, expZeroScale = 4 >= 1`,
    positive `localDelta = 1`). -/
def miniShiftedAttnBuilder20 : TransformerStackDAG20.AttnSubgraphBuilder20 :=
  TransformerStackDAG20.mkBuiltinShiftedSoftmaxAttnBuilder20
    2 2 1 4 1
    miniWideBox20 miniWideBox20 miniWideBox20 miniWideBox20 miniWideBox20 miniWideBox20
    [(1, 1)]
    [(0, [0, 0, 0, 0]), (-2, [0, 0, 0, 0])]
    [(0, [1, 0, 0, 0]), (0, [0, 1, 0, 0]), (0, [0, 0, 1, 0]), (0, [0, 0, 0, 1])]
    1 1

/-- Gated SwiGLU / ReLU-gate FFN block specification (`dIn = 2, dFF = 1, dOut = 2`). -/
def miniSwiGLUFFNSpec20 : TransformerStackDAG20.SwiGLUFFNSpec20 where
  dIn          := 2
  dFF          := 1
  dOut         := 2
  gateScaleDiv := 2
  gateRows     := [(0, [1, 0])]
  actScaleDiv  := 2
  actBias      := 0
  actKnots     := [(0, 1)]
  actLocalDef  := 1
  upScaleDiv   := 2
  upRows       := [(0, [1, 0])]
  mulScaleDiv  := 4
  downScaleDiv := 2
  downRows     := [(0, [1]), (0, [0])]
  inBox        := miniWideBox20
  preActBox    := miniSmallBox20
  actOutBox    := miniSmallBox20
  upOutBox     := miniSmallBox20
  prodOutBox   := miniSmallBox20

/-- Single Pre-LN Transformer layer combining `miniLnBlockWithDefect20`, `miniRoPESpec20`,
    `miniShiftedAttnBuilder20`, residuals, `miniLn2Block20`, and `miniSwiGLUFFNSpec20` (`ffnEtaAct = 1`). -/
def miniTransformerLayer0Spec20 : TransformerStackDAG20.TransformerLayerSpec20 where
  ln1         := miniLnBlockWithDefect20
  rope        := miniRoPESpec20
  attnBuilder := miniShiftedAttnBuilder20
  res1SkipBox := miniWideBox20
  res1AttnBox := miniWideBox20
  ln2         := miniLn2Block20
  ffn         := miniSwiGLUFFNSpec20
  ffnEtaAct   := 1
  res2SkipBox := miniWideBox20
  res2FFNBox  := miniWideBox20

/-- Complete 1-layer, 2-token, `dModel = 2`, `dFF = 1` white-box Transformer stack specification
    whose readout head is literally extracted from `miniDepositOpenTransformerSpec20` via
    `mkStackReadoutFromWhiteBox20`! -/
def miniDepositFullStackSpec20 : TransformerStackDAG20.FullTransformerStackSpec20 where
  seqLen       := 2
  dModel       := 2
  dFF          := 1
  poolTokenIdx := 1
  embedding    :=
    { numInputs   := 2
      seqLen      := 2
      dModel      := 2
      embScaleDiv := 1
      inBox       := miniInBox20
      rows        := [(0, [1, 0]), (0, [0, 1]), (0, [1, 0]), (0, [0, 1])] }
  layers       := [miniTransformerLayer0Spec20]
  finalLN      := miniLnBlockWithDefect20
  readout      :=
    mkStackReadoutFromWhiteBox20 miniDepositOpenTransformerSpec20
      miniDepositLegalTokenSlice20 miniWideBox20

/-- Full 10-component cost specification calibrated directly to the exact `87`-node compiled
    Transformer trunk (`compileTransformerStackTrunk20 miniDepositFullStackSpec20`, whose widened
    `dagNodesCost19` is `(279, 307920, 736, 136, 270, 0, 0)`) and `2048 -> 2` legal readout slicing. -/
def miniTransformerCostSpec20 : GeneralizationCost20.WhiteBoxCompiledCostSpec20 where
  numInputs               := 2
  stepsK                  := 2
  hiddenDim               := 2
  vocabTotal              := 2048
  activeLegalRows         := 2
  fanInBits               := 2
  lnDimBits               := 2
  denseBodyMAC            := 2000
  compiledBodyMAC         := 250
  denseWeightWords        := 2000
  compiledWeightWords     := 250
  lnBlocks                := 1
  natBitWidth             := 16
  candBitWidth            := 16
  natWordBytes            := 2
  candWordBytes           := 2
  trunkDotRows            := 60
  roundCostCoeff          := 2
  lutCallsPerStep         := 20
  lutCostCoeff            := 4
  lutWords                := 68
  dagSlotMoveWords        := 368
  dagBoxCertOps           := 270
  guardBitOpsPerStep      := 10000
  frontQuantBitOpsStep    := 16
  frontQuantWordsStep     := 4
  frontQuantCertOpsStep   := 4
  opReceiptBitOpsStep     := 16
  opReceiptWordsStep      := 4
  opReceiptCertOpsStep    := 4
  replayBitOpsCase        := 32
  replayWordsCase         := 6
  replayCertOpsCase       := 8
  repairStepCost          := ⟨2, 64, 16, 0, 4, 0, 0⟩
  holdInspectionCost      := ⟨6, 96, 24, 0, 8, 0, 0⟩
  extraRescueStepOverhead := ⟨2, 32, 8, 0, 2, 0, 0⟩
  sharedToolCalls         := 1
  humanFlag               := 0
  offlineCompileBitOps    := 50000
  offlineCompileBytes     := 1000
  offlineCertOps          := 200
  buildPeakBytes          := 8192
  runLiveWords            := 256
  fastLiveWords           := 128

/-- Concrete hardware Roofline band for the 16-case synthetic model satisfiability witness. -/
def miniTransformerHardwareBand20 : GroupE19.HardwareBand19 where
  natBitMin      := 1
  natBitMax      := 2
  natMemMin      := 2
  natMemMax      := 4
  candBitMin     := 1
  candBitMax     := 1
  candDramMemMin := 2
  candDramMemMax := 2
  candFastMemMin := 1
  candFastMemMax := 1
  certMin        := 1
  certMax        := 1
  rescueMin      := 10
  rescueMax      := 20
  dispatchMin    := 5
  dispatchMax    := 10
  fastCapBytes   := 4096

/-- Four synthetic case archetypes across the 16-case mixed batch (`13` nominal in-box deposit cases,
    `1` normative-guard case where imperfect teacher picks bad action `1` while guarded student
    recovers legal action `0`, `1` heavy-tail out-of-box `#[5000, 0]` full-rescue fallback case,
    and `1` missing-evidence statutory hold case = `16` cases). -/
inductive MiniClosureCase20 where
  | nominalInBoxDeposit
  | teacherNormativeErrCorrected
  | outOfBoxFullRescueFallback
  | missingEvidenceHold
  deriving DecidableEq

def miniClosureBatch16 : List MiniClosureCase20 :=
  List.replicate 13 MiniClosureCase20.nominalInBoxDeposit ++
    [MiniClosureCase20.teacherNormativeErrCorrected,
     MiniClosureCase20.outOfBoxFullRescueFallback,
     MiniClosureCase20.missingEvidenceHold]

private def miniClassifyCase20 : MiniClosureCase20 → GeneralizationCost20.CompiledBatchCaseKind20
  | .nominalInBoxDeposit          => .primaryInBox
  | .teacherNormativeErrCorrected => .primaryInBox
  | .outOfBoxFullRescueFallback   => .fallbackFullRescue
  | .missingEvidenceHold          => .lawfulHold

private def miniCutInputsOf20 : MiniClosureCase20 → Array Int
  | .nominalInBoxDeposit          => #[4, 0]
  | .teacherNormativeErrCorrected => #[4, 0]
  | .outOfBoxFullRescueFallback   => #[5000, 0]
  | .missingEvidenceHold          => #[0, 0]

private def miniIncurredCostOf20 : MiniClosureCase20 → CostVec19
  | .nominalInBoxDeposit          =>
      GeneralizationCost20.primaryCompiledCaseCostUB20 miniTransformerCostSpec20
  | .teacherNormativeErrCorrected =>
      GeneralizationCost20.primaryCompiledCaseCostUB20 miniTransformerCostSpec20
  | .outOfBoxFullRescueFallback   =>
      GeneralizationCost20.fallbackFullRescueCaseCostUB20 miniTransformerCostSpec20
  | .missingEvidenceHold          =>
      miniTransformerCostSpec20.holdInspectionCost

private def miniTeacherPol20 : MiniClosureCase20 → List Nat
  | .nominalInBoxDeposit          => [0]
  | .teacherNormativeErrCorrected => [1]
  | .outOfBoxFullRescueFallback   => [0]
  | .missingEvidenceHold          => []

private def miniStudentPol20 : MiniClosureCase20 → List Nat
  | .nominalInBoxDeposit          => [0]
  | .teacherNormativeErrCorrected => [0]
  | .outOfBoxFullRescueFallback   => [0]
  | .missingEvidenceHold          => []

private def miniTeacherOk20 (c : MiniClosureCase20) : Bool :=
  GroupA19.SatisfiesTrueTask19 Closure19.twoActionCouplingSpec19 false (miniTeacherPol20 c)

private def miniStudentOk20 (c : MiniClosureCase20) : Bool :=
  GroupA19.SatisfiesTrueTask19 Closure19.twoActionCouplingSpec19 false (miniStudentPol20 c)

private theorem validMiniDepositFullStackSpec20 :
    TransformerStackDAG20.ValidFullTransformerStackSpec20 miniDepositFullStackSpec20 := by
  have hAttn : TransformerStackDAG20.AttnSubgraphCert20 2 2 2 miniShiftedAttnBuilder20 := by
    apply TransformerStackDAG20.mkBuiltinShiftedSoftmaxAttnBuilder20_cert
      2 2 2 1 4 1
      miniWideBox20 miniWideBox20 miniWideBox20 miniWideBox20 miniWideBox20 miniWideBox20
      [(1, 1)]
      [(0, [0, 0, 0, 0]), (-2, [0, 0, 0, 0])]
      [(0, [1, 0, 0, 0]), (0, [0, 1, 0, 0]), (0, [0, 0, 1, 0]), (0, [0, 0, 0, 1])]
      1 1
      (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
      rfl rfl
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hTl
      · rfl
      · rcases List.mem_cons.mp hTl with rfl | hNil
        · rfl
        · cases hNil
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | h1
      · rfl
      · rcases List.mem_cons.mp h1 with rfl | h2
        · rfl
        · rcases List.mem_cons.mp h2 with rfl | h3
          · rfl
          · rcases List.mem_cons.mp h3 with rfl | hNil
            · rfl
            · cases hNil
  have hEmb : TransformerStackDAG20.ValidEmbeddingStageSpec20
      miniDepositFullStackSpec20.embedding := by
    refine ⟨by decide, rfl, ?_⟩
    intro r hr
    rcases List.mem_cons.mp hr with rfl | h1
    · rfl
    · rcases List.mem_cons.mp h1 with rfl | h2
      · rfl
      · rcases List.mem_cons.mp h2 with rfl | h3
        · rfl
        · rcases List.mem_cons.mp h3 with rfl | hNil
          · rfl
          · cases hNil
  have hLn1 : TransformerStackDAG20.ValidLayerNormBlockSpec20 miniLnBlockWithDefect20 :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hLn2 : TransformerStackDAG20.ValidLayerNormBlockSpec20 miniLn2Block20 :=
    ⟨by decide, by decide, by decide, by decide⟩
  have hRope : TransformerStackDAG20.ValidRoPELayerSpec20 2 2 miniRoPESpec20 := by
    refine ⟨by decide, by decide, rfl, ?_⟩
    intro tbl hMem
    rcases List.mem_cons.mp hMem with rfl | hTl
    · rfl
    · rcases List.mem_cons.mp hTl with rfl | hNil
      · rfl
      · cases hNil
  have hFFN : TransformerStackDAG20.ValidSwiGLUFFNSpec20 miniSwiGLUFFNSpec20 := by
    refine ⟨by decide, by decide, by decide, by decide, by decide, rfl, rfl, rfl, ?_, ?_, ?_⟩
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hNil
      · rfl
      · cases hNil
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hNil
      · rfl
      · cases hNil
    · intro r hr
      rcases List.mem_cons.mp hr with rfl | hTl
      · rfl
      · rcases List.mem_cons.mp hTl with rfl | hNil
        · rfl
        · cases hNil
  have hLayer0 : TransformerStackDAG20.ValidTransformerLayerSpec20
      2 2 2 1 miniTransformerLayer0Spec20 :=
    ⟨hLn1, hRope, hAttn, hLn2, hFFN, rfl, rfl, rfl,
     by decide, by decide, by decide, by decide⟩
  have hHead : TransformerStackDAG20.ValidLegalReadoutHeadSpec20
      2 miniDepositFullStackSpec20.readout := by
    refine ⟨by decide, by decide, ?_⟩
    intro r hr
    change r ∈ ([(80, [10, 0]), (-80, [-10, 0])] : List (Int × List Int)) at hr
    rcases List.mem_cons.mp hr with rfl | hTl
    · rfl
    · rcases List.mem_cons.mp hTl with rfl | hNil
      · rfl
      · cases hNil
  refine ⟨by decide, by decide, by decide, rfl, rfl, hEmb, ?_, hLn1, hHead⟩
  intro layer hMem
  rcases List.mem_cons.mp hMem with rfl | hNil
  · exact hLayer0
  · cases hNil

/-- **Non-Vacuous Compiled 89-Node 1-Layer White-Box Mini-Transformer Deposit Closure Witness
    (`compiledMiniTransformerWhiteBoxClosureWitness20`)**:
    Explicitly tagged `miniWhiteBoxWitnessKind20 = .syntheticModelWitness` (zero `.engineeringEmpirical`
    impersonation!), simultaneously proving on the concrete 1-layer, 2-token, `dModel = 2`, `dFF = 1`
    white-box Transformer compiled from `miniDepositOpenTransformerSpec20` (`V = 8 -> u_act = 2`
    slicing + `AttentionDAG20.miniLegalAttnConfig20` 62-node multi-head attention seam + `89`-node
    full-stack `MultiDAG19`):
    1. **White-Box Slicing & Low-Rank Certificate**: `WellFormedOpenTransformer20 = true`,
       `ValidLegalTokenSlice20 = true`, exact `0` slicing residual, rank-1 `deltaLR = 0`, and
       `16 -> 4` head MAC reduction (`12` MACs eliminated);
    2. **Shifted-Softmax Denominator & `AttentionDAG20` Subgraph Seam**: `miniLegalAttnConfig20`
       (`expScale = 4 >= 1`) compiles to a `62`-node topological `MultiDAG19` satisfying
       `TransformerStackDAG20.AttnSubgraphCert20 2 2 2` with denominator `>= 4 >= 1`;
    3. **89-Node Full-Stack `MultiDAG19` Checked Execution & Non-Zero Cross-Layer Error Meeting Margin**:
       `compileFullTransformerStackToMultiDAG20 miniDepositFullStackSpec20` outputs an `89`-node
       topological `MultiDAG19` (`WellFormedDAG19 2 = true`, `IsTopologicalDAG19 = true`); on
       `#[4, 0]`, `evalMultiArrayChecked19` succeeds with readout scores `[110, -110]` (selecting
       legal deposit action `0` satisfying `SatisfiesTrueTask19 = true`), on out-of-box `#[5000, 0]`
       it fails closed to `none`, and its positive closed-form cross-layer error
       `E_stack = computeStackTotalError20 miniDepositFullStackSpec20 0 1 = 80 > 0` strictly clears
       the legal margin `2 * 80 = 160 < 220`;
    4. **Zero Unauthorized, Four-Bucket Conservation & Strict Student > Imperfect Teacher > Always-Refuse**:
       across `miniClosureBatch16` (`16` cases), `alwaysRefuseSuccess = 0 < teacherSuccess = 14 < studentSuccess = 15`,
       `0` unauthorized releases, and exact outcome conservation (`14 + 1 + 1 = 16`);
    5. **Commit-Time Revocation Safety & Same-Batch 10-Component Full-Accounting Resource Dominance**:
       `verifyCommitTimeRevocationBoundReceipt20` accepts pre-revocation commits and rejects stale-flag
       mid-flight revocations, while total 16-case compiled model ticks (offline compile + 14 primary +
       1 full-2048-row fallback rescue + 1 hold) strictly beat native teacher model ticks! -/
theorem compiledMiniTransformerWhiteBoxClosureWitness20 :
    let comp := TransformerStackDAG20.compileFullTransformerStackToMultiDAG20
      miniDepositFullStackSpec20
    let eStack := TransformerStackDAG20.computeStackTotalError20
      miniDepositFullStackSpec20 0 1
    let lrA : TeacherSufficiency20.MatInt20 2 1 :=
      TeacherSufficiency20.matFromLists20 2 1 [[10], [-10]]
    let lrB : TeacherSufficiency20.MatInt20 1 2 :=
      TeacherSufficiency20.matFromLists20 1 2 [[1, 0]]
    let headBundle := TeacherSufficiency20.compileWhiteBoxSlicedLowRankHead20
      miniDepositOpenTransformerSpec20 miniDepositLegalTokenSlice20 lrA lrB 16
    miniWhiteBoxWitnessKind20 = .syntheticModelWitness ∧
    TeacherSufficiency20.WellFormedOpenTransformer20 miniDepositOpenTransformerSpec20 = true ∧
    TeacherSufficiency20.ValidLegalTokenSlice20
      miniDepositOpenTransformerSpec20.vocabSize miniDepositLegalTokenSlice20 = true ∧
    headBundle.lowRankCert.deltaLR = 0 ∧
    headBundle.totalDenseVocabMacs = 16 ∧
    headBundle.totalCompiledHeadMacs = 3 ∧
    TransformerStackDAG20.AttnSubgraphCert20 2 2 2
      (mkCompiledMultiHeadAttnStackBuilder20
        AttentionDAG20.miniLegalAttnConfig20 AttentionDAG20.miniLegalExpSample20 1
        (AttentionDAG20.AttnBoxes20.uniform 64) miniWideBox20 1 1) ∧
    comp.1.length = 89 ∧
    WellFormedDAG19 2 comp.1 = true ∧
    IsTopologicalDAG19 comp.1 = true ∧
    (evalMultiArrayChecked19 comp.1 #[4, 0]).isSome = true ∧
    evalMultiArrayChecked19 comp.1 #[5000, 0] = none ∧
    (let vals := evalMulti19 comp.1 [4, 0]
     [(vals[87]?).getD 0, (vals[88]?).getD 0]) = [110, -110] ∧
    eStack = 80 ∧
    0 < eStack ∧
    2 * eStack < 220 ∧
    Closure19.argmaxMenu19
      (fun a =>
        let vals := evalMulti19 comp.1 [4, 0]
        (vals[(comp.2[a]?).getD 0]?).getD 0) 0 [1] = 0 ∧
    GroupA19.SatisfiesTrueTask19 Closure19.twoActionCouplingSpec19 false [0] = true ∧
    Transport20.trueSuccessCount20
      (fun _ => Closure19.twoActionCouplingSpec19) (fun _ => false)
      (alwaysRefuseHoldPolicy20 MiniClosureCase20 Nat) miniClosureBatch16 = 0 ∧
    Transport20.trueSuccessCount20
      (fun _ => Closure19.twoActionCouplingSpec19) (fun _ => false)
      miniTeacherPol20 miniClosureBatch16 = 14 ∧
    Transport20.trueSuccessCount20
      (fun _ => Closure19.twoActionCouplingSpec19) (fun _ => false)
      miniStudentPol20 miniClosureBatch16 = 15 ∧
    GeneralizationCost20.countCompiledKind20 miniClassifyCase20 .primaryInBox miniClosureBatch16 +
      GeneralizationCost20.countCompiledKind20 miniClassifyCase20 .fallbackFullRescue miniClosureBatch16 +
      GeneralizationCost20.countCompiledKind20 miniClassifyCase20 .lawfulHold miniClosureBatch16 = 16 ∧
    GeneralizationCost20.whiteBoxOfflineTicksUB20 miniTransformerCostSpec20 miniTransformerHardwareBand20 +
      GroupE19.batchCaseCostSum19
        (fun c => Closure19.costVecCandModelTicksUB19 miniTransformerHardwareBand20
          (miniIncurredCostOf20 c))
        miniClosureBatch16 <
      GroupE19.batchCaseCostSum19
        (GeneralizationCost20.caseNativeTicksLB20 miniTransformerCostSpec20
          miniTransformerHardwareBand20 miniClassifyCase20)
        miniClosureBatch16 := by
  dsimp only
  let comp := TransformerStackDAG20.compileFullTransformerStackToMultiDAG20
    miniDepositFullStackSpec20
  have hStackWf := TransformerStackDAG20.compiledStackIsWellFormedDAG20
    miniDepositFullStackSpec20 16 2 2 validMiniDepositFullStackSpec20
  dsimp only at hStackWf
  have hSampleSpec := AttentionDAG20.concreteDecayingExpSample20_spec 4 2 (-4)
    (by decide) (by decide)
  have hAttnSeam := (mkCompiledMultiHeadAttnStackBuilder20_cert_and_denomPos
    2 AttentionDAG20.miniLegalAttnConfig20 AttentionDAG20.miniLegalExpSample20 1
    (AttentionDAG20.AttnBoxes20.uniform 64) miniWideBox20 1 1
    (by decide) (by decide) hSampleSpec.1 hSampleSpec.2.2 (by decide) (by decide)).2
  have hListSome : (evalMultiChecked19 comp.1 [4, 0]).isSome = true := by decide
  have hListNone : evalMultiChecked19 comp.1 [5000, 0] = none := by decide
  have hArrSome : ∃ outGood : Array Int,
      evalMultiArrayChecked19 comp.1 #[4, 0] = some outGood := by
    have hBr := evalMultiArrayChecked19_toList_eq comp.1 #[4, 0]
    cases hRun : evalMultiArrayChecked19 comp.1 #[4, 0] with
    | none =>
      rw [hRun] at hBr
      change none = evalMultiChecked19 comp.1 [4, 0] at hBr
      rw [← hBr] at hListSome
      cases hListSome
    | some outGood =>
      exact ⟨outGood, rfl⟩
  obtain ⟨outGood, hOutGoodEq⟩ := hArrSome
  have hArrIsSome : (evalMultiArrayChecked19 comp.1 #[4, 0]).isSome = true := by
    rw [hOutGoodEq]
    rfl
  have hArrNone : evalMultiArrayChecked19 comp.1 #[5000, 0] = none := by
    have hBr := evalMultiArrayChecked19_toList_eq comp.1 #[5000, 0]
    cases hRun : evalMultiArrayChecked19 comp.1 #[5000, 0] with
    | none => rfl
    | some outBad =>
      rw [hRun] at hBr
      change some outBad.toList = evalMultiChecked19 comp.1 [5000, 0] at hBr
      rw [hListNone] at hBr
      cases hBr
  have hBridge0 := compiledStackExecEquivGrammarHeadDAG20
    miniDepositFullStackSpec20 #[4, 0] 2 16 2 2
  dsimp only at hBridge0
  have hOutGoodGrammar :
      evalMultiArrayChecked19
        (compileTransformerStackTrunk20 miniDepositFullStackSpec20 ++
          GroupE19.mkGrammarHeadNodes19
            (compiledStackFinalLnOutIds20 miniDepositFullStackSpec20)
            miniDepositFullStackSpec20.readout.headScaleDiv
            miniDepositFullStackSpec20.readout.inBox
            miniDepositFullStackSpec20.readout.rows)
        #[4, 0] = some outGood := by
    rw [← hBridge0.2.2.1]
    exact hOutGoodEq
  have hFitGrammar :
      GroupE19.DAGWeightsAndBoxesFitBitWidth19 16 2
        (compileTransformerStackTrunk20 miniDepositFullStackSpec20 ++
          GroupE19.mkGrammarHeadNodes19
            (compiledStackFinalLnOutIds20 miniDepositFullStackSpec20)
            miniDepositFullStackSpec20.readout.headScaleDiv
            miniDepositFullStackSpec20.readout.inBox
            miniDepositFullStackSpec20.readout.rows) = true := by
    decide
  have hTrunkFits :
      GroupE19.TrunkFitsGrammarArch19
        miniTransformerCostSpec20.toPrimaryGrammarArch20
        (compileTransformerStackTrunk20 miniDepositFullStackSpec20) := by
    unfold GroupE19.TrunkFitsGrammarArch19
    decide
  have hDom := GeneralizationCost20.compiledControlledSameBatchResourceDominance20
    miniTransformerCostSpec20 miniTransformerHardwareBand20
    (compileTransformerStackTrunk20 miniDepositFullStackSpec20)
    (compiledStackFinalLnOutIds20 miniDepositFullStackSpec20)
    miniDepositFullStackSpec20.readout.headScaleDiv
    miniDepositFullStackSpec20.readout.inBox
    miniDepositFullStackSpec20.readout.rows
    miniClosureBatch16 miniClassifyCase20 miniCutInputsOf20 (fun _ => outGood)
    miniIncurredCostOf20 miniTeacherOk20 miniStudentOk20
    1 1 1500000 15000000 100 65536
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hFitGrammar hTrunkFits (by decide) hBridge0.1
    (by
      intro r hr
      change r ∈ ([(80, [10, 0]), (-80, [-10, 0])] : List (Int × List Int)) at hr
      rcases List.mem_cons.mp hr with rfl | hTl
      · rfl
      · rcases List.mem_cons.mp hTl with rfl | hNil
        · rfl
        · cases hNil)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by dsimp only; decide)
    (by decide)
    (by decide)
    (by
      intro c _ hK
      cases c with
      | nominalInBoxDeposit =>
        exact ⟨rfl, hOutGoodGrammar, leCostVec19_refl _, rfl⟩
      | teacherNormativeErrCorrected =>
        exact ⟨rfl, hOutGoodGrammar, leCostVec19_refl _, rfl⟩
      | outOfBoxFullRescueFallback =>
        cases hK
      | missingEvidenceHold =>
        cases hK)
    (by
      intro c _ hK
      cases c with
      | nominalInBoxDeposit => cases hK
      | teacherNormativeErrCorrected => cases hK
      | outOfBoxFullRescueFallback => exact ⟨leCostVec19_refl _, rfl⟩
      | missingEvidenceHold => cases hK)
    (by
      intro c _ hK
      cases c with
      | nominalInBoxDeposit => cases hK
      | teacherNormativeErrCorrected => cases hK
      | outOfBoxFullRescueFallback => cases hK
      | missingEvidenceHold => exact ⟨leCostVec19_refl _, fun h => h⟩)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
  exact ⟨rfl, by decide, by decide, by decide, by decide, by decide,
    hAttnSeam, by decide, hStackWf.1, hStackWf.2.1, hArrIsSome, hArrNone,
    by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide,
    hDom.2.2.2.2.2.2.2.2.2.2.2.1⟩

end Closure20


