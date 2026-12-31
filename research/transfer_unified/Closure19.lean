import Closure18
import Spine19
import GroupA19
import GroupB19
import GroupC19
import GroupD19
import GroupE19
import GroupF19

namespace Closure19

open Spine19

/-! ## 1. Binary-Subgraph Compatibility Bridge Connecting `Closure18` to `Spine19` & Groups A–F -/

/-- Direct carrier identity showing `Closure18` states instantiated at `Y := Spine19.LegalStateExt19`
    coincide definitionally with `Spine19.State19 f`. -/
def closure18StateCarrierEq19 (f : Origin.Image) :
    Clocked.State f LegalStateExt19 = State19 f :=
  rfl

/-- Direct specialization of `Closure18.joint` onto unified legal state `Y := Spine19.LegalStateExt19`
    (`Clocked.State f LegalStateExt19 = State19 f`). -/
def closure18JointInstantiatedOnState19 (f : Origin.Image) :=
  @Closure18.joint f LegalStateExt19

/-- Compatibility theorem connecting `Closure18`'s pruned compiled binary graph
    `g18 := Prune18.prune cut (Extract18.compile sem lift scale spec)` and packet framing
    (`Closure18.framed`, `Closure18.whole`, `Closure18.feed`) directly to `Spine19`'s topological
    multi-parent `MultiDAG19`, `O(|V| + |E|)` `Array`-backed evaluator `evalMultiArray19`, and
    world-level causal non-clairvoyance on `State19 f` / `World19 f`. -/
theorem closure18BinarySubgraphCompatibility19
    {f : Origin.Image} {V : Type}
    (sem : Cell18.Sem V) (lift : Int → V)
    (hGrid : ∀ i : Int, sem.project (lift i) = i)
    (scale cut windowK : Nat) (spec : Extract18.Net) (extra : List Nat)
    (t : Nat) (w1 w2 : World19 f) (s : State19 f) (outStack : List Int)
    (hStateObs : s.1 = w1.xObs)
    (hWindow : s.1.val.seen.length ≤ windowK)
    (hSamePrefix : GroupA19.SameObservablePrefix19 t w1 w2)
    (hPlay :
      Graph18.play
        (Graph18.lower (Prune18.prune cut (Extract18.compile sem lift scale spec)))
        (Heads18.raw s.1.val) = some outStack) :
    Choice18.Inputs sem (Closure18.feed lift) 0 s.1.val ∧
    Window.trim windowK s.1.val = s.1.val ∧
    Graph18.source (Prune18.prune cut (Extract18.compile sem lift scale spec)) =
      Extract18.original spec ∧
    ((Graph18.lower (Prune18.prune cut (Extract18.compile sem lift scale spec))).map
      (fun node => Extract18.count node.op)).sum ≤
      (spec.map (fun node => Extract18.calls node.op)).sum ∧
    (Pack18.pack f extra
        (Prune18.prune cut (Extract18.compile sem lift scale spec))).program.length +
      Slice18.freed (fun _ => 1)
        (Slice18.mark (Pack18.roots f extra)
          (Zero18.shrink
            (Graph18.lower (Prune18.prune cut (Extract18.compile sem lift scale spec))))).2 =
      (Prune18.prune cut (Extract18.compile sem lift scale spec)).length ∧
    IsTopologicalDAG19
      (embedGraph18WithInputs (Heads18.raw s.1.val).length
        (Prune18.prune cut (Extract18.compile sem lift scale spec))) = true ∧
    (∀ node ∈ embedGraph18WithInputs (Heads18.raw s.1.val).length
        (Prune18.prune cut (Extract18.compile sem lift scale spec)),
      node.parents.length ≤ 2) ∧
    StackAligned19 (Heads18.raw s.1.val).length
      (Prune18.prune cut (Extract18.compile sem lift scale spec)).length
      outStack
      (evalMulti19
        (embedGraph18WithInputs (Heads18.raw s.1.val).length
          (Prune18.prune cut (Extract18.compile sem lift scale spec)))
        (Heads18.raw s.1.val)) ∧
    (evalMultiArray19
        (embedGraph18WithInputs (Heads18.raw s.1.val).length
          (Prune18.prune cut (Extract18.compile sem lift scale spec)))
        (Heads18.raw s.1.val).toArray).toList =
      evalMulti19
        (embedGraph18WithInputs (Heads18.raw s.1.val).length
          (Prune18.prune cut (Extract18.compile sem lift scale spec)))
        (Heads18.raw s.1.val) ∧
    Choice18.teacher sem (Closure18.feed lift)
        (Prune18.prune cut (Extract18.compile sem lift scale spec))
        (GroupA19.prefixPacketAt19 w1 t) =
      Choice18.teacher sem (Closure18.feed lift)
        (Prune18.prune cut (Extract18.compile sem lift scale spec))
        (GroupA19.prefixPacketAt19 w2 t) ∧
    Pack18.exec
        (Pack18.pack f extra (Prune18.prune cut (Extract18.compile sem lift scale spec)))
        (GroupA19.prefixPacketAt19 w1 t) =
      Pack18.exec
        (Pack18.pack f extra (Prune18.prune cut (Extract18.compile sem lift scale spec)))
        (GroupA19.prefixPacketAt19 w2 t) ∧
    evalMultiChecked19
        (embedGraph18WithInputs (Heads18.raw w1.xObs.val).length
          (Prune18.prune cut (Extract18.compile sem lift scale spec)))
        (Heads18.raw (GroupA19.prefixPacketAt19 w1 t)) =
      evalMultiChecked19
        (embedGraph18WithInputs (Heads18.raw w1.xObs.val).length
          (Prune18.prune cut (Extract18.compile sem lift scale spec)))
        (Heads18.raw (GroupA19.prefixPacketAt19 w2 t)) := by
  let g18 := Prune18.prune cut (Extract18.compile sem lift scale spec)
  let dag19 := embedGraph18WithInputs (Heads18.raw s.1.val).length g18
  have hPruned := Prune18.same cut (Extract18.compile sem lift scale spec)
  have hFramed := Closure18.framed sem lift hGrid s.1.val
  have hWhole := Closure18.whole windowK s.1.val hWindow
  have hSrc : Graph18.source g18 = Extract18.original spec :=
    hPruned.1.trans (Extract18.projection sem lift scale spec)
  have hCap :
      ((Graph18.lower g18).map (fun node => Extract18.count node.op)).sum ≤
        (spec.map (fun node => Extract18.calls node.op)).sum :=
    Nat.le_trans (Nat.le_of_eq hPruned.2.1) (Extract18.capacity sem lift scale spec)
  have hPackLen := Pack18.lengthBound extra g18 f
  have hTopo := embedGraph18WithInputs_isTopological (Heads18.raw s.1.val).length g18
  have hArity := embedGraph18WithInputs_arity_le_two (Heads18.raw s.1.val).length g18
  have hAlign := evalMulti19_embedGraph18WithInputs g18 (Heads18.raw s.1.val) outStack hPlay
  have hArrEq :
      (evalMultiArray19 dag19 (Heads18.raw s.1.val).toArray).toList =
        evalMulti19 dag19 (Heads18.raw s.1.val) := by
    have h1 := evalMultiArray19_toList_eq dag19 (Heads18.raw s.1.val).toArray
    have h2 : (Heads18.raw s.1.val).toArray.toList = Heads18.raw s.1.val := by simp
    rw [h2] at h1
    exact h1
  have hDagObsEq :
      embedGraph18WithInputs (Heads18.raw w1.xObs.val).length g18 = dag19 := by
    dsimp only [dag19]
    rw [hStateObs]
  have hCausal := GroupA19.causal_multiDAG_and_closure18_invariance19
    sem lift g18 extra dag19 t w1 w2 hSamePrefix
  rw [hDagObsEq]
  exact ⟨hFramed, hWhole, hSrc, hCap, hPackLen, hTopo, hArity, hAlign, hArrEq,
    hCausal.2.2.2.1, hCausal.2.2.2.2, hCausal.2.2.1⟩

/-! ## 2. Guarded Menu Argmax & Refutation of Decoupled Free-Interface Bundles -/

/-- Greedy maximizer over a non-empty legal action list `best :: rest`. -/
def argmaxMenu19 (score : Nat → Int) : Nat → List Nat → Nat
  | best, [] => best
  | best, a :: rest =>
    if score best < score a then
      argmaxMenu19 score a rest
    else
      argmaxMenu19 score best rest

private theorem argmaxMenu19_mem_and_max (score : Nat → Int) (best : Nat) (rest : List Nat) :
    argmaxMenu19 score best rest ∈ best :: rest ∧
    ∀ v ∈ best :: rest, score v ≤ score (argmaxMenu19 score best rest) := by
  induction rest generalizing best with
  | nil =>
    refine ⟨List.mem_cons_self, ?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hNil
    · exact Int.le_refl _
    · cases hNil
  | cons a tl ih =>
    unfold argmaxMenu19
    by_cases hLt : score best < score a
    · rw [if_pos hLt]
      obtain ⟨hMemA, hMaxA⟩ := ih a
      refine ⟨List.mem_cons_of_mem best hMemA, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hTail
      · have hAA := hMaxA a List.mem_cons_self
        omega
      · exact hMaxA v hTail
    · rw [if_neg hLt]
      obtain ⟨hMemB, hMaxB⟩ := ih best
      have hMemFull : argmaxMenu19 score best tl ∈ best :: a :: tl := by
        rcases List.mem_cons.mp hMemB with hEq | hInTl
        · rw [hEq]
          exact List.mem_cons_self
        · exact List.mem_cons_of_mem best (List.mem_cons_of_mem a hInTl)
      refine ⟨hMemFull, ?_⟩
      intro v hv
      rcases List.mem_cons.mp hv with rfl | hTail
      · exact hMaxB v List.mem_cons_self
      · rcases List.mem_cons.mp hTail with rfl | hInTl
        · have hBB := hMaxB best List.mem_cons_self
          omega
        · exact hMaxB v (List.mem_cons_of_mem best hInTl)

/-- Independent binary legal task specification for the two-action (`good = 0`, `bad = 1`)
    interface-coupling diagnostic: only `good = 0` establishes `terminalGoal = true` across
    all admissible external receipts `[0, 1]`. -/
def twoActionCouplingSpec19 : GroupA19.TrueTaskSpec19 Bool Nat Int where
  admissibleReceipts := [0, 1]
  stepLegal          := fun _ act => decide (act = 0 ∨ act = 1)
  transition         := fun _ act _ => decide (act = 0)
  terminalGoal       := fun ok => ok

/-- **Refutation of Decoupled Score / Policy / Terminal-Checker Interfaces
    (`freeInterfaceDecouplingCounterexample19`)**:
    On two legal actions `{good = 0, bad = 1}` where `muStar`, `muArch`, and `muHat` all strictly
    prefer `good = 0` (`100 > 0`, margin `100`, zero score perturbation `0`):
    1. Every score-stability hypothesis holds (`argmaxMenu19 muHat 0 [1] = 0`);
    2. Yet an uncoupled free policy `freePolicy := fun _ => 1` (`bad`) paired with an uncoupled
       constant-true checker `trivialChecker := fun _ => true` executes `bad = 1`, passes
       `trivialChecker = true`, and **violates `GroupA19.SatisfiesTrueTask19`** (`= false`);
    3. Rigidly binding online selection to `argmaxMenu19 muHat` and terminal acceptance to
       `GroupA19.SatisfiesTrueTask19` forces execution of `good = 0` (`SatisfiesTrueTask19 = true`)
       and strictly rejects `bad = 1`. -/
theorem freeInterfaceDecouplingCounterexample19 :
    let menu : List Nat := [0, 1]
    let viable : List Nat := [0]
    let muStar : Nat → Int := fun a => if a = 0 then 100 else 0
    let muArch : Nat → Int := muStar
    let muHat : Nat → Int := muArch
    let freePolicy : Unit → Nat := fun _ => 1
    let trivialChecker : Nat → Bool := fun _ => true
    let boundSelected := argmaxMenu19 muHat 0 [1]
    (∀ uHat ∈ menu, (∀ v ∈ menu, muHat v ≤ muHat uHat) → uHat ∈ viable) ∧
    freePolicy () = 1 ∧
    trivialChecker (freePolicy ()) = true ∧
    GroupA19.SatisfiesTrueTask19 twoActionCouplingSpec19 false [freePolicy ()] = false ∧
    boundSelected = 0 ∧
    GroupA19.SatisfiesTrueTask19 twoActionCouplingSpec19 false [boundSelected] = true := by
  refine ⟨?_, rfl, rfl, by decide, by decide, by decide⟩
  intro uHat huMenu hMax
  rcases List.mem_cons.mp huMenu with rfl | hTail
  · exact List.mem_cons.mpr (Or.inl rfl)
  · rcases List.mem_cons.mp hTail with rfl | hNil
    · have h0 := hMax 0 (List.mem_cons.mpr (Or.inl rfl))
      dsimp only at h0
      omega
    · cases hNil

/-! ## 3. Multi-Step Rigidly Bound Six-Group System (`BoundUnifiedSystem19`) -/

/-- Epistemic classification explicitly separating synthetic mathematical model-satisfiability
    witnesses (`.syntheticModelWitness`, which never claim physical silicon measurements) from
    externally collected empirical deployment telemetry (`.externalEmpiricalDeployment`). -/
inductive WitnessEpistemicKind19 where
  | syntheticModelWitness
  | externalEmpiricalDeployment
  deriving DecidableEq

/-- Fixed-scale integer quantizer mapping a controlled front vector directly into a typed
    `CutRepresentation19` (`dim`, `bitWidth`, rounded integer coordinates). -/
def quantizeVecToCutRep19 (dim b scaleDiv : Nat) (xs : List Int) : CutRepresentation19 where
  dim      := dim
  bitWidth := b
  coords   := xs.map (fun v => Delta.nearest (effScale19 scaleDiv) v)

/-- Observable per-step receipt envelope metadata decoded at cursor `curT` from `(inp, curT, rawPayload)`
    (depends strictly on `inp : Clocked.Input f`, `curT : Nat`, and incoming receipt word `rawPayload`,
    never on hidden targets or future receipts `u > curT`; physical channel origin authenticity is
    governed by the explicit external premise `ExternalReceiptTransportObligations19`). -/
structure StepReceiptMeta19 where
  matterId      : Nat
  matterVersion : Nat
  runId         : Nat
  stamp         : Panel.Stamp
  authActive    : Bool
  obsTime       : Int
  deriving DecidableEq

/-- Unified multi-step six-group system with **zero** free `repMap`, **zero** free `muHat`,
    **zero** free `stepPolicy`, **zero** free `terminalChecker`, **zero** hardcoded subjects/relations,
    **zero** lower-bound-for-upper-bound fallback billing, and **zero** self-assumed `hRescueSound`:
    1. Initial `State19 f` (`derivedInitState19`) extracts `subjectsOf`, `relationsOf`, and
       non-empty procedural `initObligationsOf` causally from `w.xObs` via `identify19` -> `determine19`;
    2. At each step `curT` along causal `(action, receipt)` prefix `pubLog`, raw input `w.xObs`
       and `encodeStepHist pubLog` flow through the single composite chain
       `front.phi0 w.xObs (encodeStepHist pubLog)` -> `quantizeVecToCutRep19` (`derivedCutRepAt19`) ->
       `Spine19.evalMultiArrayChecked19 sharedDAG19 cutRep.coords.toArray` (`derivedCheckedArrayOutAt19`);
    3. Candidate action scores `derivedHeadScore19` literally read `outArr[headNodeOfAction act]`,
       and online selection `argmaxMenu19` maximizes `derivedHeadScore19` over state-dependent
       `derivedLegalMenuAt19` (filtered by human principal `authorityMaskOf` and `stepLegal ts`),
       consuming fresh receipt `w.receipts curT` through `GroupF19.processIncomingReceipt19`,
       accumulating step-granular operational costs (`intakeAndDetStepCost19`, `frontQuantMenuStepCost19`,
       `primaryStepCost19`, `receiptGateStepCost19`, `repairEventCost19`, `fallbackRescueStepCostUB19`,
       `terminalReplayCertCost19`), and advancing cursor `curT -> curT + 1`;
    4. Pre-dispatch rejections and post-action failed receipts (`rcpt ∉ admissibleReceipts`)
       monotonically latch `.fallback` at the **current** `(State19 f, TaskState, curT)` without
       ever resetting to `s0` or reusing `w.receipts 0`, continuing via stateful `nativeSolver19`
       and fresh receipts `w.receipts curT, w.receipts (curT + 1), ...`; post-dispatch receipt-binding
       faults (`checked.1 = false`) retain the dispatched unknown-side-effect record in `executedLog`,
       `identifiedView`, and `unverifiedDispatches` with non-empty pending `workChecklist` and halt
       fail-closed (`releasedArtifact = none`). -/
structure BoundUnifiedSystem19 (f : Origin.Image) (TaskState : Type) where
  rawObsOf                     : Clocked.Input f → GroupA19.RawObservation19 f
  statuteRule                  : StatuteRule19
  revokedIds                   : List Nat
  transferOnlyIds              : List Nat
  matterIdOf                   : Clocked.Input f → Nat
  matterVersionOf              : Clocked.Input f → Nat
  subjectsOf                   : Clocked.Input f → List Nat
  relationsOf                  : Clocked.Input f → List (Nat × Nat × Nat)
  initObligationsOf            : Clocked.Input f → List Nat
  authorityMaskOf              : Clocked.Input f → List Nat
  stampOf                      : Clocked.Input f → Panel.Stamp
  authExpiryOf                 : Clocked.Input f → Int
  receiptMetaOf                : Clocked.Input f → Nat → Int → StepReceiptMeta19
  actionRegOf                  : Nat → Clocked.Reg f
  encodeStepHist               : List (Nat × Int) → List Int
  front                        : GroupC19.ControlledFront19 (Clocked.Input f) Int
  cutDim                       : Nat
  cutBitWidth                  : Nat
  quantScaleDiv                : Nat
  gTrunk                       : MultiDAG19
  grammarParentIds             : List Nat
  grammarScaleDiv              : Nat
  grammarBox                   : Cell18.Box
  activeGrammarRows            : List (Int × List Int)
  actionMenu                   : List Nat
  headNodeOfAction             : Nat → Nat
  trueTaskSpecOf               : Clocked.Input f → GroupA19.TrueTaskSpec19 TaskState Nat Int
  initTaskStateOf              : Clocked.Input f → TaskState
  muStarAtOf                   : Clocked.Input f → TaskState → List (Nat × Int) → Nat → Int
  muArchAtOf                   : Clocked.Input f → List (Nat × Int) → Nat → Int
  epsUnreal                    : Int
  deltaMargin                  : Int
  layerSens                    : List Nat
  layerDeltas                  : List Nat
  nativeSolver19               : Clocked.Input f → TaskState → List (Nat × Int) → Nat
  buildArtifactOf              : State19 f → TaskState → List (Nat × Int) → Array Int → GroupF19.Artifact19
  domainStatutoryCheck19       : Clocked.Input f → GroupF19.Artifact19 → Bool
  arch                         : GroupE19.GrammarDotArch19
  band                         : GroupE19.HardwareBand19
  holdInspectionCost19         : CostVec19
  extraFallbackStepOverheadUB19 : CostVec19
  gammaNum                     : Nat
  gammaDen                     : Nat
  perItemGain                  : Nat
  ramCapBytes                  : Nat

/-- Shared concrete multi-parent `MultiDAG19` across Groups C, D, E, and F. -/
def BoundUnifiedSystem19.sharedDAG19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : MultiDAG19 :=
  sys.gTrunk ++ GroupE19.mkGrammarHeadNodes19
    sys.grammarParentIds sys.grammarScaleDiv sys.grammarBox sys.activeGrammarRows

/-- History-conditioned Step 1 of the single composite chain at causal prefix `pubLog`. -/
def derivedFrontVecAt19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (inp : Clocked.Input f) (pubLog : List (Nat × Int)) : List Int :=
  sys.front.phi0 inp (sys.encodeStepHist pubLog)

/-- Initial (`pubLog = []`) front vector of the single composite input chain. -/
def derivedFrontVec19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (inp : Clocked.Input f) : List Int :=
  derivedFrontVecAt19 sys inp []

/-- History-conditioned Step 2 of the single composite chain: quantized `CutRepresentation19`. -/
def derivedCutRepAt19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (inp : Clocked.Input f) (pubLog : List (Nat × Int)) : CutRepresentation19 :=
  quantizeVecToCutRep19 sys.cutDim sys.cutBitWidth sys.quantScaleDiv
    (derivedFrontVecAt19 sys inp pubLog)

/-- Initial (`pubLog = []`) quantized `CutRepresentation19`. -/
def derivedCutRep19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (inp : Clocked.Input f) : CutRepresentation19 :=
  derivedCutRepAt19 sys inp []

/-- History-conditioned Step 3 of the single composite chain: `O(|V| + |E|)` `Array`-backed
    zero-default checked multi-parent DAG evaluation at causal prefix `pubLog`. -/
def derivedCheckedArrayOutAt19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (inp : Clocked.Input f) (pubLog : List (Nat × Int)) : Option (Array Int) :=
  let c := derivedCutRepAt19 sys inp pubLog
  if inBitRange19 c then
    evalMultiArrayChecked19 sys.sharedDAG19 c.coords.toArray
  else
    none

/-- Initial (`pubLog = []`) checked `Array` output of the single composite chain. -/
def derivedCheckedArrayOut19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (inp : Clocked.Input f) : Option (Array Int) :=
  derivedCheckedArrayOutAt19 sys inp []

/-- Checked-path-only `Spine19.dagCheckedExecCost19` ledger at widened `layerNormAccBits19`. -/
def derivedCheckedArrayCostOpt19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (inp : Clocked.Input f) (pubLog : List (Nat × Int)) : Option CostVec19 :=
  let c := derivedCutRepAt19 sys inp pubLog
  let lnAcc := layerNormAccBits19 sys.arch.candBitWidth sys.arch.lnDimBits
  if inBitRange19 c then
    dagCheckedExecCost19 lnAcc sys.sharedDAG19 c.coords.toArray
  else
    none

/-- Step 4 of the single composite chain: candidate score for action `act` literally extracted
    from slot `sys.headNodeOfAction act` of `outArr`. -/
def derivedHeadScore19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (outArr : Array Int) (act : Nat) : Int :=
  match outArr[sys.headNodeOfAction act]? with
  | some v => v
  | none => 0

/-- Guard checking that every candidate action's output-head slot lies strictly in bounds. -/
def allActionHeadsInBounds19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (outArr : Array Int) : Bool :=
  sys.actionMenu.all (fun act => decide (sys.headNodeOfAction act < outArr.size))

/-- State-dependent legal action menu at current task state `ts`, filtered strictly by
    human-principal `authorityMaskOf` and `(trueTaskSpecOf inp).stepLegal ts`. -/
def derivedLegalMenuAt19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (inp : Clocked.Input f) (ts : TaskState) : List Nat :=
  sys.actionMenu.filter (fun act =>
    decide (act ∈ sys.authorityMaskOf inp) &&
    (sys.trueTaskSpecOf inp).stepLegal ts act)

/-- Initial legal action menu at `sys.initTaskStateOf inp`. -/
def derivedLegalMenu19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (inp : Clocked.Input f) : List Nat :=
  derivedLegalMenuAt19 sys inp (sys.initTaskStateOf inp)

/-- Dynamic-programming multi-step task completability in `remSteps` authorized legal transitions
    under all admissible unknown receipts in `spec.admissibleReceipts`. -/
def canCompleteInSteps19 {TaskState : Type}
    (spec : GroupA19.TrueTaskSpec19 TaskState Nat Int)
    (authMask menu : List Nat) : Nat → TaskState → Bool
  | 0, ts => spec.terminalGoal ts
  | k + 1, ts =>
    menu.any (fun act =>
      decide (act ∈ authMask) &&
      !spec.admissibleReceipts.isEmpty &&
      spec.stepLegal ts act &&
      spec.admissibleReceipts.all (fun r =>
        canCompleteInSteps19 spec authMask menu k (spec.transition ts act r)))

/-- Multi-step action viability predicate at `(ts, remAfter)`: coincides with authorized
    `GroupA19.SatisfiesTrueTask19 spec ts [act]` when `remAfter = 0`, and requires an authorized
    multi-step `SatisfiesTrueTask19`-completing continuation of length `remAfter` across all
    admissible receipts when `remAfter > 0`. -/
def stepActionViable19 {TaskState : Type}
    (spec : GroupA19.TrueTaskSpec19 TaskState Nat Int)
    (authMask menu : List Nat) (remAfter : Nat) (ts : TaskState) (act : Nat) : Bool :=
  decide (act ∈ authMask) &&
  !spec.admissibleReceipts.isEmpty &&
  spec.stepLegal ts act &&
  spec.admissibleReceipts.all (fun r =>
    canCompleteInSteps19 spec authMask menu remAfter (spec.transition ts act r))

/-- Multi-step viable action subset of `derivedLegalMenuAt19` at `(ts, remAfter)`. -/
def derivedViableMenuAt19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (inp : Clocked.Input f) (ts : TaskState) (remAfter : Nat) : List Nat :=
  (derivedLegalMenuAt19 sys inp ts).filter (fun act =>
    stepActionViable19 (sys.trueTaskSpecOf inp)
      (sys.authorityMaskOf inp) sys.actionMenu remAfter ts act)

/-- Single-step (`remAfter = 0`) viable action subset at `sys.initTaskStateOf inp`. -/
def derivedViableMenu19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (inp : Clocked.Input f) : List Nat :=
  derivedViableMenuAt19 sys inp (sys.initTaskStateOf inp) 0

/-- Group A Breakpoint-2 (`identify19`) output on `sys.rawObsOf inp`. -/
def derivedIdView19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (inp : Clocked.Input f) : GroupA19.IdentifiedView19 :=
  GroupA19.identify19 (sys.rawObsOf inp)

/-- Group A Breakpoint-3 (`determine19`) normative status on `sys.rawObsOf inp`. -/
def derivedDetStatus19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (inp : Clocked.Input f) : DetStatus19 :=
  let obs := sys.rawObsOf inp
  GroupA19.determine19 (derivedIdView19 sys inp) sys.statuteRule obs.caseTime obs.knowledgeCutoff
    obs.expectedStamp sys.revokedIds sys.transferOnlyIds obs.rawClaims

/-- Independent normative hold-permission predicate: human-review hold is permitted if and only if
    normative determination `determine19` did NOT reach `.determined` (i.e., missing required
    evidence, unresolved equal-rank conflict, open-enum unknown extension, or temporal exclusion). -/
def derivedSpecPermitsHold19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (inp : Clocked.Input f) : Bool :=
  match derivedDetStatus19 sys inp with
  | .determined _ _ => false
  | _ => true

/-- Initial `State19 f` constructed causally from `inp` by chaining `identify19` and `determine19`
    with input-derived `subjectsOf`, `relationsOf`, and `initObligationsOf` (zero hardcoding). -/
def derivedInitState19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (inp : Clocked.Input f) : State19 f :=
  let obs := sys.rawObsOf inp
  let idV := derivedIdView19 sys inp
  let det := derivedDetStatus19 sys inp
  (inp,
   { matterId        := sys.matterIdOf inp
     matterVersion   := sys.matterVersionOf inp
     runId           := 1
     caseTime        := obs.caseTime
     subjects        := sys.subjectsOf inp
     relations       := sys.relationsOf inp
     evidenceLedger  := obs.rawEvidence
     identifiedView  := idV.record
     determination   := det
     phase           := { id := 5, rank := 2, isTerminal := false }
     authorityMask   := sys.authorityMaskOf inp
     repairRemaining := 1
     openObligations := sys.initObligationsOf inp
     workChecklist   := []
     artifactRole    := .lhFormalDelivery
     mode            := .primary
     stamp           := sys.stampOf inp })

/-- Stamps candidate artifact with formal delivery role and exact initial `matterId`/`matterVersion`. -/
def stampFormalArtifact19 {f : Origin.Image}
    (sInit : State19 f) (rawArt : GroupF19.Artifact19) : GroupF19.Artifact19 :=
  { rawArt with
    matterId      := sInit.2.matterId
    matterVersion := sInit.2.matterVersion
    role          := .lhFormalDelivery }

/-- Constructs the Stage-7 `GroupF19.IncomingReceipt19` envelope at receipt cursor `curT`
    from observable envelope decoder `sys.receiptMetaOf s.1 curT rawPayload` and external receipt
    payload `rawPayload`. Note: `GroupF19.processIncomingReceipt19` verifies state-machine
    envelope binding rules (`matterId`, `matterVersion`, `runId`, `obsTime <= authExpiry`,
    `Panel.renew`), while physical wire source authentication of the envelope carrier is an
    explicit external obligation (`ExternalReceiptTransportObligations19`). -/
def mkStepIncomingReceipt19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (s : State19 f)
    (curT : Nat) (rawPayload : Int) : GroupF19.IncomingReceipt19 :=
  let rcptMeta := sys.receiptMetaOf s.1 curT rawPayload
  { matterId      := rcptMeta.matterId
    matterVersion := rcptMeta.matterVersion
    runId         := rcptMeta.runId
    stamp         := rcptMeta.stamp
    authActive    := rcptMeta.authActive
    obsTime       := rcptMeta.obsTime
    payload       := rawPayload }

/-- Single-step `State19 f` transition on accepted receipt `(act, rcpt)` discharging the head
    open obligation (`ob :: obRest -> obRest`) and recording `(act, rcpt)` in `identifiedView`. -/
def applyObligationStepState19 {f : Origin.Image}
    (s : State19 f) (obRest : List Nat) (act : Nat) (rcpt : Int) : State19 f :=
  (s.1,
   { s.2 with
     openObligations := obRest
     identifiedView  := s.2.identifiedView ++
       Meaning.project 2 [(.evidence, .raw 0), (.evidence, .raw 1)] ⟨[(act : Int), rcpt], []⟩ })

/-- Non-resettable repair-budget decrement transition (`repairRemaining -> repairRemaining - 1`). -/
def consumeRepairBudgetState19 {f : Origin.Image} (s : State19 f) : State19 f :=
  (s.1, { s.2 with repairRemaining := s.2.repairRemaining - 1 })

/-- One-way fallback mode latch transition (`mode -> .fallback`). -/
def latchFallbackState19 {f : Origin.Image} (s : State19 f) : State19 f :=
  (s.1, { s.2 with mode := .fallback })

/-- Terminal phase transition preserving `openObligations`, `mode`, `repairRemaining`, and
    `identifiedView` as derived by actual executed steps (never artificially clearing obligations). -/
def finalizeTerminalState19 {f : Origin.Image}
    (s : State19 f) (phaseId : Nat) (checklist : List Nat) : State19 f :=
  (s.1,
   { s.2 with
     workChecklist := checklist
     phase         := { id := phaseId, rank := 0, isTerminal := true } })

/-- Deterministic offline domain `TaskState` replay over a causal `(action, receipt)` log:
    verifies human-principal `authorityMask` membership and state-dependent `stepLegal ts act`
    at EVERY intermediate task state before applying `spec.transition ts act rcpt` (zero world access). -/
def replayTaskLog19 {TaskState : Type}
    (spec : GroupA19.TrueTaskSpec19 TaskState Nat Int)
    (authMask : List Nat) : TaskState → List (Nat × Int) → Option TaskState
  | ts, [] => some ts
  | ts, (act, rcpt) :: rest =>
    if decide (act ∈ authMask) && spec.stepLegal ts act then
      replayTaskLog19 spec authMask (spec.transition ts act rcpt) rest
    else
      none

/-- Deterministic offline `State19 f` obligation and receipt-ledger replay over `pubLog`
    without accessing `World19 f`. -/
def replayStateLog19 {f : Origin.Image} :
    State19 f → List (Nat × Int) → Option (State19 f)
  | s, [] => some s
  | s, (act, rcpt) :: rest =>
    match s.2.openObligations with
    | [] => none
    | _ :: obRest =>
      replayStateLog19 (applyObligationStepState19 s obRest act rcpt) rest

/-- Multi-step rigidly bound terminal acceptance verifier (`derivedTerminalAccept19`):
    operates purely on `(sInit, sEnd, pubLog, art)` with zero omniscient world access, verifying:
    1. `.lhFormalDelivery` role and exact `matterId`/`matterVersion` preservation;
    2. All procedural obligations genuinely discharged (`sEnd.2.openObligations = []`) across a
       non-empty executed causal trajectory (`pubLog ≠ []`);
    3. Offline multi-step replay `replayTaskLog19` succeeds (every step authorized & `stepLegal`
       in its derived intermediate state) and reaches `spec.terminalGoal tsFinal = true`;
    4. Domain statutory invariants `sys.domainStatutoryCheck19 sInit.1 art = true`. -/
def derivedTerminalAccept19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (sInit sEnd : State19 f)
    (pubLog : List (Nat × Int)) (art : GroupF19.Artifact19) : Bool :=
  let spec := sys.trueTaskSpecOf sInit.1
  let ts0 := sys.initTaskStateOf sInit.1
  decide (art.role = .lhFormalDelivery ∧
          art.matterId = sInit.2.matterId ∧
          art.matterVersion = sInit.2.matterVersion ∧
          sEnd.2.matterId = sInit.2.matterId ∧
          sEnd.2.matterVersion = sInit.2.matterVersion ∧
          sEnd.2.openObligations = [] ∧
          pubLog ≠ []) &&
  (match replayTaskLog19 spec sInit.2.authorityMask ts0 pubLog with
   | some tsFinal => spec.terminalGoal tsFinal
   | none => false) &&
  sys.domainStatutoryCheck19 sInit.1 art

/-- Baseline shared tool-dispatch and human-boundary cost vector of a determined case execution. -/
def BoundUnifiedSystem19.baseSharedCaseCost19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : CostVec19 :=
  ⟨0, 0, 0, 0, 0, sys.arch.sharedToolCalls, sys.arch.humanFlag⟩

/-- Concrete Stage 1–3 intake (`identify19`) and statutory determination (`determine19`) cost meter. -/
def BoundUnifiedSystem19.intakeAndDetStepCost19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : CostVec19 :=
  let kReq := sys.statuteRule.reqKeys.length
  let bw := sys.arch.candBitWidth
  let wb := sys.arch.candWordBytes
  { arithOps  := kReq + 4
    bitOps    := (2 * kReq + 8) * bw
    memBytes  := (2 * kReq + 6) * wb
    lutBytes  := 0
    certOps   := 2 * kReq + 6
    rescueOps := 0
    humanOps  := 0 }

/-- Concrete per-step controlled front (`dagArrayExecCost19` on `sys.front.dag`), cutset
    quantization/range guard (`quantizeVecToCutRep19`, `inBitRange19`), and legal-menu `argmaxMenu19`
    selection cost meter. -/
def BoundUnifiedSystem19.frontQuantMenuStepCost19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : CostVec19 :=
  let frontDagCost := dagArrayExecCost19 sys.cutBitWidth sys.front.dag
  let bw := sys.arch.candBitWidth
  let wb := sys.arch.candWordBytes
  let d := sys.cutDim
  let m := sys.actionMenu.length
  CostVec19.add frontDagCost
    { arithOps  := d + m + 1
      bitOps    := (2 * d + m + 2) * bw
      memBytes  := (2 * d + m + 1) * wb
      lutBytes  := 0
      certOps   := 2 * d + 2 * m + 1
      rescueOps := 0
      humanOps  := 0 }

/-- Single-step concrete bounded-array DAG execution cost upper bound with widened `dotAccBits`
    and shared binary-search `LayerNorm` `lnAccBits`. -/
def BoundUnifiedSystem19.primaryStepCost19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : CostVec19 :=
  GroupE19.dagExecutionCostUB19 sys.arch.numInputs sys.arch.candWordBytes sys.arch.candBitWidth
    sys.arch.fanInBits sys.arch.roundCostCoeff sys.arch.lnBlocks sys.arch.outDim
    sys.arch.lnDimBits sys.sharedDAG19

/-- Concrete per-step incoming receipt envelope validation (`processIncomingReceipt19`,
    `Panel.renew`, and `admissibleReceipts` check) cost meter. -/
def BoundUnifiedSystem19.receiptGateStepCost19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : CostVec19 :=
  let bw := sys.arch.candBitWidth
  let wb := sys.arch.candWordBytes
  { arithOps  := 4
    bitOps    := 11 * bw
    memBytes  := 9 * wb
    lutBytes  := 0
    certOps   := 11
    rescueOps := 0
    humanOps  := 0 }

/-- Concrete internal repair budget decrement and fault-routing step cost meter. -/
def BoundUnifiedSystem19.repairEventCost19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : CostVec19 :=
  let bw := sys.arch.candBitWidth
  let wb := sys.arch.candWordBytes
  { arithOps  := 2
    bitOps    := 4 * bw
    memBytes  := 4 * wb
    lutBytes  := 0
    certOps   := 4
    rescueOps := 0
    humanOps  := 0 }

/-- Concrete `steps`-scaled offline causal log replay (`replayTaskLog19`) and terminal statutory
    acceptance check (`derivedTerminalAccept19`) cost meter. -/
def BoundUnifiedSystem19.terminalReplayCertCost19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (steps : Nat) : CostVec19 :=
  let bw := sys.arch.candBitWidth
  let wb := sys.arch.candWordBytes
  { arithOps  := steps + 4
    bitOps    := (3 * steps + 8) * bw
    memBytes  := (2 * steps + 6) * wb
    lutBytes  := 0
    certOps   := 3 * steps + 10
    rescueOps := 0
    humanOps  := 0 }

/-- Per-step primary pre-dispatch attempt cost (`frontQuantMenuStepCost19 + primaryStepCost19`),
    billed on every primary step evaluation including pre-dispatch fallback switches. -/
def BoundUnifiedSystem19.primaryAttemptStepCost19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : CostVec19 :=
  CostVec19.add sys.frontQuantMenuStepCost19 sys.primaryStepCost19

/-- Complete single primary step upper-bound cost (`primaryAttemptStepCost19 + receiptGateStepCost19`). -/
def BoundUnifiedSystem19.primarySingleStepFullUB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : CostVec19 :=
  CostVec19.add sys.primaryAttemptStepCost19 sys.receiptGateStepCost19

/-- Native irreducible single-case **lower-bound** `CostVec19` from `sys.arch`
    (used strictly on the native lower-bound side `caseNatModelTicksLB19`, never as a rescue upper bound). -/
def BoundUnifiedSystem19.nativeCaseCostLB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : CostVec19 :=
  GroupE19.natLBFromGrammarArch19 sys.arch

/-- Diagnostic predicate demonstrating why substituting a native lower bound `natLB` for an actual
    rescue upper bound `actualRescue` strictly under-bills fallback (`10 + 100 < 10 + 500`). -/
def lowerBoundFallbackUnderbillGap19 (sunkPrim natLB actualRescue : Nat) : Bool :=
  decide (natLB < actualRescue ∧ sunkPrim + natLB < sunkPrim + actualRescue)

/-- Per-step full unpruned, unsliced (`vocabTotal` rows) native rescue execution **upper-bound**
    `CostVec19` at native precision (`natBitWidth`, `natWordBytes`), charging widened native
    accumulators/rounding, full weight + activation memory transfers, full online certificate checks,
    and `1` fallback rescue invocation (`rescueOps := 1`). -/
def BoundUnifiedSystem19.structuralNativeRescueStepUB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : CostVec19 :=
  let a := sys.arch
  let wNatSq := a.natBitWidth * a.natBitWidth
  let natDotAcc := GroupE19.dotWidenedAccBits19 a.natBitWidth a.fanInBits
  let natDotAccSq := natDotAcc * natDotAcc
  let natLnAcc := GroupE19.layerNormWidenedAccBits19 a.natBitWidth a.lnDimBits
  let natLnAccSq := natLnAcc * natLnAcc
  let natU := GroupE19.natStepUnits19 a
  let natWeightWords := a.bodyWeightWords + a.lnBlocks * (2 * a.outDim) +
    a.outDim * a.vocabTotal
  let natActWords := a.numInputs + a.trunkSlotMoveWords +
    a.lnBlocks * (4 * a.outDim + 4) + a.vocabTotal * (a.outDim + 1)
  let m := sys.actionMenu.length
  { arithOps  := natU + a.trunkDotRows + a.lutCallsPerStep +
                 a.lnBlocks * (2 * a.outDim + 3 * natLnAcc) + a.vocabTotal + m + 2
    bitOps    := natU * wNatSq +
                 (a.bodyMAC + a.vocabTotal * a.outDim) * natDotAcc +
                 (a.trunkDotRows + a.vocabTotal) * (a.roundCostCoeff * natDotAccSq) +
                 a.lnBlocks * ((6 * a.outDim + 3 * natLnAcc) * natLnAccSq) +
                 (a.lutCallsPerStep * a.lutCostCoeff) * natDotAccSq +
                 a.guardBitOpsPerStep
    memBytes  := (natWeightWords + natActWords) * a.natWordBytes
    lutBytes  := a.lutWords * a.natWordBytes
    certOps   := a.numInputs + a.trunkCertOps +
                 a.lnBlocks * (2 * a.outDim + 2 * natLnAcc + 1) +
                 a.vocabTotal * (1 + a.outDim) + 2 * m + 2
    rescueOps := 1
    humanOps  := 0 }

/-- Complete per-step native fallback solver upper-bound cost (`structuralNativeRescueStepUB19` plus
    explicit domain reconciliation/audit overhead `extraFallbackStepOverheadUB19`). -/
def BoundUnifiedSystem19.fallbackRescueStepCostUB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : CostVec19 :=
  CostVec19.add sys.structuralNativeRescueStepUB19 sys.extraFallbackStepOverheadUB19

/-- Complete single fallback step upper-bound cost (`fallbackRescueStepCostUB19 + receiptGateStepCost19`). -/
def BoundUnifiedSystem19.fallbackSingleStepFullUB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : CostVec19 :=
  CostVec19.add sys.fallbackRescueStepCostUB19 sys.receiptGateStepCost19

/-- Case-level primary execution upper-bound `CostVec19` across up to `stepsK` obligations:
    `baseSharedCaseCost19 + intakeAndDetStepCost19 + stepsK * primarySingleStepFullUB19 + terminalReplayCertCost19 stepsK`. -/
def BoundUnifiedSystem19.primaryCaseCostUB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : CostVec19 :=
  CostVec19.add
    (CostVec19.add sys.baseSharedCaseCost19 sys.intakeAndDetStepCost19)
    (CostVec19.add
      (CostVec19.scale sys.arch.stepsK sys.primarySingleStepFullUB19)
      (sys.terminalReplayCertCost19 sys.arch.stepsK))

/-- Case-level full fallback rescue upper-bound `CostVec19` across up to `stepsK` obligations:
    upper-bounds sunk primary execution (`primaryCaseCostUB19`), internal repair (`repairEventCost19`),
    up to `stepsK` full native rescue steps (`stepsK * fallbackSingleStepFullUB19`), and fallback
    terminal replay verification (`terminalReplayCertCost19 stepsK`), strictly dominating
    `nativeCaseCostLB19` whenever `0 < sys.arch.stepsK`. -/
def BoundUnifiedSystem19.fallbackFullCaseCostUB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : CostVec19 :=
  CostVec19.add
    sys.primaryCaseCostUB19
    (CostVec19.add
      sys.repairEventCost19
      (CostVec19.add
        (CostVec19.scale sys.arch.stepsK sys.fallbackSingleStepFullUB19)
        (sys.terminalReplayCertCost19 sys.arch.stepsK)))

/-- Packaged multi-step case execution result carrying the Group F `RunRecord19`, the full causal
    `(action, receipt)` execution log `executedLog`, any post-dispatch receipt-binding fault
    records `unverifiedDispatches` (`(curT, act, rawPayload)` with unknown external side-effect
    awaiting human reconciliation), and the advanced receipt cursor `receiptsConsumed`. -/
structure BoundCaseRun19 (f : Origin.Image) where
  record               : GroupF19.RunRecord19 f
  executedLog          : List (Nat × Int)
  unverifiedDispatches : List (Nat × Nat × Int)
  receiptsConsumed     : Nat
  deriving DecidableEq

/-- Full sequence of external actions executed across the multi-step run. -/
def BoundCaseRun19.executedActions {f : Origin.Image} (r : BoundCaseRun19 f) : List Nat :=
  r.executedLog.map Prod.fst

/-- Initial executed action (`some a0` when at least one step ran; `none` on hold or 0-step abort). -/
def BoundCaseRun19.executedAction {f : Origin.Image} (r : BoundCaseRun19 f) : Option Nat :=
  match r.executedLog with
  | [] => none
  | (act, _) :: _ => some act

/-- Prepends a single `GroupF19.StepEvent19` to a suffix `BoundCaseRun19` trace while preserving
    terminal state, outcome, cost, `executedLog`, `unverifiedDispatches`, and `receiptsConsumed`. -/
def prependTraceEvent19 {f : Origin.Image}
    (ev : GroupF19.StepEvent19 f) (r : BoundCaseRun19 f) : BoundCaseRun19 f :=
  { r with
    record := { r.record with traceEvents := ev :: r.record.traceEvents } }

/-- Accumulates an operational step `CostVec19` into `r.record.incurredCost` while preserving
    trace events, terminal state, outcome, `executedLog`, `unverifiedDispatches`, and cursor. -/
def addStepCost19 {f : Origin.Image}
    (stepCost : CostVec19) (r : BoundCaseRun19 f) : BoundCaseRun19 f :=
  { r with
    record := { r.record with incurredCost := CostVec19.add stepCost r.record.incurredCost } }

/-- Fail-closed terminal abort constructor in `.fallback` mode when no unverified external action
    was dispatched in the failing step, preserving remaining obligations in `workChecklist` and
    charging the actual step cost `stepCost`. -/
def mkFallbackAbortRun19 {f : Origin.Image}
    (s : State19 f) (stepCost : CostVec19)
    (curT : Nat) (pubLog : List (Nat × Int)) : BoundCaseRun19 f :=
  let sAb := finalizeTerminalState19 s 11 s.2.openObligations
  { record :=
      { outcome          := .faultOrBudgetAbort
        terminalState    := sAb
        releasedArtifact := none
        workChecklist    := s.2.openObligations
        incurredCost     := stepCost
        traceEvents      := [.phaseAdvance none none] }
    executedLog          := pubLog
    unverifiedDispatches := []
    receiptsConsumed     := curT }

/-- Terminal state transition when an action `act` has ALREADY been externally dispatched at step
    `curT` and its incoming receipt fails envelope binding (`checked.1 = false`):
    1. Preserves `openObligations` undischarged (never pretending the unverified step completed);
    2. Records `(act, rawPayload)` in `identifiedView` (`unackReceipts` audit ledger);
    3. Populates non-empty `workChecklist := pendingChecklist` for mandatory human verification. -/
def finalizePostDispatchBindingHaltState19 {f : Origin.Image}
    (s : State19 f) (act : Nat) (rawPayload : Int)
    (pendingChecklist : List Nat) : State19 f :=
  (s.1,
   { s.2 with
     identifiedView := s.2.identifiedView ++
       Meaning.project 2 [(.evidence, .raw 0), (.evidence, .raw 1)] ⟨[(act : Int), rawPayload], []⟩
     workChecklist  := pendingChecklist
     phase          := { id := 11, rank := 0, isTerminal := true } })

/-- Fail-closed halt constructor for post-dispatch receipt-binding errors (`checked.1 = false`
    after `act` was emitted to the external channel): retains `(act, rawPayload)` in `executedLog`,
    `identifiedView`, `traceEvents`, and `unverifiedDispatches := [(curT, act, rawPayload)]`,
    populates non-empty `workChecklist := pendingObls`, charges `stepCost`, advances
    `receiptsConsumed := curT + 1`, and halts with `releasedArtifact = none`. -/
def mkPostDispatchBindingHalt19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (s : State19 f) (pendingObls : List Nat) (stepCost : CostVec19)
    (curT : Nat) (act : Nat) (rawPayload : Int)
    (pubLog : List (Nat × Int)) : BoundCaseRun19 f :=
  let sHalt := finalizePostDispatchBindingHaltState19 s act rawPayload pendingObls
  { record :=
      { outcome          := .faultOrBudgetAbort
        terminalState    := sHalt
        releasedArtifact := none
        workChecklist    := pendingObls
        incurredCost     := stepCost
        traceEvents      := [.phaseAdvance (some (sys.actionRegOf act)) (some rawPayload)] }
    executedLog          := pubLog ++ [(act, rawPayload)]
    unverifiedDispatches := [(curT, act, rawPayload)]
    receiptsConsumed     := curT + 1 }

/-- Stateful multi-step fallback continuation loop driven strictly by remaining `openObligations`
    (zero external fuel, zero reset to `sInit`, zero reuse of past receipts):
    continues from current `(s, ts, curT, pubLog)`, bills each executed native rescue step,
    receipt gate, and terminal replay check dynamically via `addStepCost19`, and routes any
    post-dispatch receipt-binding error through `mkPostDispatchBindingHalt19`. -/
def runFallbackSteps19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) :
    List Nat → State19 f → TaskState → Nat → List (Nat × Int) → BoundCaseRun19 f
  | [], s, ts, curT, pubLog =>
    let sFbTerm := finalizeTerminalState19 s 9 []
    let artFb := stampFormalArtifact19 sInit (sys.buildArtifactOf sFbTerm ts pubLog #[])
    let termCost := sys.terminalReplayCertCost19 pubLog.length
    if derivedTerminalAccept19 sys sInit sFbTerm pubLog artFb then
      { record :=
          { outcome          := .fallbackSuccess
            terminalState    := sFbTerm
            releasedArtifact := some artFb
            workChecklist    := []
            incurredCost     := termCost
            traceEvents      := [.phaseAdvance none none] }
        executedLog          := pubLog
        unverifiedDispatches := []
        receiptsConsumed     := curT }
    else
      mkFallbackAbortRun19 s termCost curT pubLog
  | ob :: obRest, s, ts, curT, pubLog =>
    let spec := sys.trueTaskSpecOf sInit.1
    let aFb := sys.nativeSolver19 sInit.1 ts pubLog
    if decide (aFb ∈ sInit.2.authorityMask) && spec.stepLegal ts aFb then
      let env := mkStepIncomingReceipt19 sys s curT (w.receipts curT)
      let checked := GroupF19.processIncomingReceipt19
        (fun st payload => applyObligationStepState19 st obRest aFb payload)
        s (sys.authExpiryOf sInit.1) env
      if checked.1 then
        let rcpt := env.payload
        let sNext := checked.2
        let tsNext := spec.transition ts aFb rcpt
        let pubLogNext := pubLog ++ [(aFb, rcpt)]
        let stepEv := GroupF19.StepEvent19.obligationStep (sys.actionRegOf aFb) rcpt
        addStepCost19 sys.fallbackSingleStepFullUB19
          (prependTraceEvent19 stepEv
            (runFallbackSteps19 sys w sInit obRest sNext tsNext (curT + 1) pubLogNext))
      else
        mkPostDispatchBindingHalt19 sys s (ob :: obRest) sys.fallbackSingleStepFullUB19
          curT aFb env.payload pubLog
    else
      mkFallbackAbortRun19 s sys.fallbackRescueStepCostUB19 curT pubLog

/-- Pre-dispatch one-way fallback latch at current `(remObls, s, ts, curT, pubLog)` when primary
    checked DAG evaluation or menu check declines before emitting an external action. -/
def latchPreDispatchFallback19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) (reasonCode : Nat)
    (remObls : List Nat) (s : State19 f) (ts : TaskState)
    (curT : Nat) (pubLog : List (Nat × Int)) : BoundCaseRun19 f :=
  let sFb := latchFallbackState19 s
  prependTraceEvent19 (.fallbackSwitch reasonCode)
    (runFallbackSteps19 sys w sInit remObls sFb ts curT pubLog)

/-- Post-dispatch receipt-fault recovery latch: after an external action has already been committed
    into `(sNext, tsNext, nextT = curT + 1, pubLogNext)` and returned an abnormal receipt
    `rcpt ∉ spec.admissibleReceipts`, consumes 1 non-resettable repair budget (charging
    `sys.repairEventCost19`), latches `.fallbackSwitch`, and continues `runFallbackSteps19` from
    `(tsNext, nextT, pubLogNext)` using fresh receipt `w.receipts nextT`. -/
def latchPostReceiptFaultFallback19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) (reasonCode : Nat)
    (obRest : List Nat) (sNext : State19 f) (tsNext : TaskState)
    (nextT : Nat) (pubLogNext : List (Nat × Int)) : BoundCaseRun19 f :=
  if 0 < sNext.2.repairRemaining then
    let sRep := consumeRepairBudgetState19 sNext
    let sFb := latchFallbackState19 sRep
    addStepCost19 sys.repairEventCost19
      (prependTraceEvent19 (.internalRepair reasonCode)
        (prependTraceEvent19 (.fallbackSwitch reasonCode)
          (runFallbackSteps19 sys w sInit obRest sFb tsNext nextT pubLogNext)))
  else
    let sFb := latchFallbackState19 sNext
    prependTraceEvent19 (.fallbackSwitch reasonCode)
      (runFallbackSteps19 sys w sInit obRest sFb tsNext nextT pubLogNext)

/-- Multi-step causal primary workflow executor driven by remaining `openObligations`:
    evaluates `front.phi0 -> derivedCutRepAt19 -> evalMultiArrayChecked19` on `pubLog`, selects
    `argmaxMenu19` over `derivedLegalMenuAt19 sys sInit.1 ts`, validates fresh receipt
    `w.receipts curT` via `GroupF19.processIncomingReceipt19`, dynamically bills each front,
    checked-DAG, receipt-gate, repair, fallback, and terminal-replay operation via `addStepCost19`,
    and routes any post-dispatch receipt-binding fault through `mkPostDispatchBindingHalt19`. -/
def runPrimarySteps19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) :
    List Nat → State19 f → TaskState → Nat → List (Nat × Int) → Array Int → BoundCaseRun19 f
  | [], s, ts, curT, pubLog, lastOutArr =>
    let sPrimTerm := finalizeTerminalState19 s 9 []
    let artCand := stampFormalArtifact19 sInit (sys.buildArtifactOf sPrimTerm ts pubLog lastOutArr)
    let termCost := sys.terminalReplayCertCost19 pubLog.length
    if derivedTerminalAccept19 sys sInit sPrimTerm pubLog artCand then
      { record :=
          { outcome          := .primarySuccess
            terminalState    := sPrimTerm
            releasedArtifact := some artCand
            workChecklist    := []
            incurredCost     := termCost
            traceEvents      := [.phaseAdvance none none] }
        executedLog          := pubLog
        unverifiedDispatches := []
        receiptsConsumed     := curT }
    else
      addStepCost19 termCost
        (latchPreDispatchFallback19 sys w sInit 2 [] s ts curT pubLog)
  | ob :: obRest, s, ts, curT, pubLog, _prevOutArr =>
    match derivedCheckedArrayOutAt19 sys sInit.1 pubLog with
    | none =>
      addStepCost19 sys.primaryAttemptStepCost19
        (latchPreDispatchFallback19 sys w sInit 4 (ob :: obRest) s ts curT pubLog)
    | some outArr =>
      if allActionHeadsInBounds19 sys outArr then
        match derivedLegalMenuAt19 sys sInit.1 ts with
        | [] =>
          addStepCost19 sys.primaryAttemptStepCost19
            (latchPreDispatchFallback19 sys w sInit 3 (ob :: obRest) s ts curT pubLog)
        | a0 :: aRest =>
          let spec := sys.trueTaskSpecOf sInit.1
          let aCand := argmaxMenu19 (derivedHeadScore19 sys outArr) a0 aRest
          let env := mkStepIncomingReceipt19 sys s curT (w.receipts curT)
          let checked := GroupF19.processIncomingReceipt19
            (fun st payload => applyObligationStepState19 st obRest aCand payload)
            s (sys.authExpiryOf sInit.1) env
          if checked.1 then
            let rcpt := env.payload
            let sNext := checked.2
            let tsNext := spec.transition ts aCand rcpt
            let pubLogNext := pubLog ++ [(aCand, rcpt)]
            let stepEv := GroupF19.StepEvent19.obligationStep (sys.actionRegOf aCand) rcpt
            if decide (rcpt ∈ spec.admissibleReceipts) then
              addStepCost19 sys.primarySingleStepFullUB19
                (prependTraceEvent19 stepEv
                  (runPrimarySteps19 sys w sInit obRest sNext tsNext (curT + 1) pubLogNext outArr))
            else
              addStepCost19 sys.primarySingleStepFullUB19
                (prependTraceEvent19 stepEv
                  (latchPostReceiptFaultFallback19 sys w sInit 7
                    obRest sNext tsNext (curT + 1) pubLogNext))
          else
            let sFb := latchFallbackState19 s
            prependTraceEvent19 (.fallbackSwitch 6)
              (mkPostDispatchBindingHalt19 sys sFb (ob :: obRest) sys.primarySingleStepFullUB19
                curT aCand env.payload pubLog)
      else
        addStepCost19 sys.primaryAttemptStepCost19
          (latchPreDispatchFallback19 sys w sInit 5 (ob :: obRest) s ts curT pubLog)

/-- End-to-end multi-step bound case runner `runBoundSystem19`:
    1. Stage 1–3 runs `identify19` -> `determine19`; any non-`.determined` status routes strictly
       to `.lawfulHoldOrReview` (`releasedArtifact = none`, non-zero `holdInspectionCost19`);
    2. Otherwise charges `baseSharedCaseCost19 + intakeAndDetStepCost19` and runs
       `runPrimarySteps19` across `s0.2.openObligations` from `(s0, initTaskStateOf)` at cursor `0`. -/
def runBoundSystem19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (w : World19 f) : BoundCaseRun19 f :=
  let s0 := derivedInitState19 sys w.xObs
  match GroupF19.stage3Route19 s0.2.determination none with
  | .escalateHumanHold checklist _ =>
    let sHold := finalizeTerminalState19 s0 10 checklist
    { record :=
        { outcome          := .lawfulHoldOrReview
          terminalState    := sHold
          releasedArtifact := none
          workChecklist    := checklist
          incurredCost     := sys.holdInspectionCost19
          traceEvents      := [.phaseAdvance none none] }
      executedLog          := []
      unverifiedDispatches := []
      receiptsConsumed     := 0 }
  | _ =>
    addStepCost19 (CostVec19.add sys.baseSharedCaseCost19 sys.intakeAndDetStepCost19)
      (runPrimarySteps19 sys w s0 s0.2.openObligations s0 (sys.initTaskStateOf w.xObs) 0 [] #[])

/-- Batch execution mapping `runBoundSystem19 sys` across an explicit batch `batch : List (World19 f)`. -/
def runBatch19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (batch : List (World19 f)) : List (BoundCaseRun19 f) :=
  batch.map (runBoundSystem19 sys)

/-- Extracted Group F `RunRecord19` list across `batch : List (World19 f)`. -/
def runBatchRecords19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (batch : List (World19 f)) : List (GroupF19.RunRecord19 f) :=
  batch.map (fun w => (runBoundSystem19 sys w).record)

/-- Candidate single-case model Roofline upper-bound ticks for a `CostVec19` on `HardwareBand19`. -/
def costVecCandModelTicksUB19 (b : GroupE19.HardwareBand19) (c : CostVec19) : Nat :=
  GroupE19.candNonRescueSingle19 b.candBitMax b.candDramMemMax b.candFastMemMax
    b.certMax b.dispatchMax b.fastCapBytes c +
  c.rescueOps * b.rescueMax

/-- Native single-case model Roofline lower-bound ticks for a `CostVec19` on `HardwareBand19`. -/
def costVecNatModelTicksLB19 (b : GroupE19.HardwareBand19) (c : CostVec19) : Nat :=
  GroupE19.natSingleRoofline19 b.natBitMin b.natMemMin c +
  c.rescueOps * b.rescueMin

/-- Per-run candidate model Roofline upper-bound ticks (includes full `sunk + rescue` on fallback
    and non-zero `holdInspectionCost19` on lawful hold). -/
def runCandModelTicksUB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (r : GroupF19.RunRecord19 f) : Nat :=
  costVecCandModelTicksUB19 sys.band r.incurredCost

/-- Per-case native baseline model Roofline lower-bound ticks on `w`. -/
def caseNatModelTicksLB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (w : World19 f) : Nat :=
  if derivedSpecPermitsHold19 sys w.xObs then
    costVecNatModelTicksLB19 sys.band sys.holdInspectionCost19
  else
    costVecNatModelTicksLB19 sys.band sys.nativeCaseCostLB19

/-- One-time offline build model Roofline upper-bound ticks for `sys.arch` on `sys.band`. -/
def BoundUnifiedSystem19.offlineModelTicksUB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) : Nat :=
  GroupE19.candOfflineTicks19 sys.band.candBitMax sys.band.candDramMemMax sys.band.certMax
    (GroupE19.candOffFromGrammarArch19 sys.arch)

/-- Summed batch candidate model upper-bound ticks (`offlineBuild + \sum_{w \in batch} candUB(w)`). -/
def batchCandTotalModelTicksUB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (batch : List (World19 f)) : Nat :=
  sys.offlineModelTicksUB19 +
    GroupE19.batchCaseCostSum19
      (fun w => runCandModelTicksUB19 sys (runBoundSystem19 sys w).record) batch

/-- Summed batch native baseline model lower-bound ticks (`\sum_{w \in batch} natLB(w)`). -/
def batchNatTotalModelTicksLB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (batch : List (World19 f)) : Nat :=
  GroupE19.batchCaseCostSum19 (caseNatModelTicksLB19 sys) batch

/-- Group E homogeneous `CostCertificate19` instantiated at actual batch length `batch.length`. -/
def BoundUnifiedSystem19.costCertForBatch19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (batch : List (World19 f)) :
    GroupE19.CostCertificate19 :=
  GroupE19.certFromGrammarArch19 sys.arch sys.band batch.length sys.ramCapBytes

/-- External transport and cryptographic channel provenance audit carrier for incoming inputs
    and step receipt envelopes (kept strictly uninstantiated in mathematical proofs and supplied
    only by authenticated physical deployment channels). -/
structure ReceiptTransportAudit19 (f : Origin.Image) where
  layerTag                    : ConclusionLayer19
  authenticatedInputCount     : Nat
  expectedBatchCount          : Nat
  authenticatedEnvelopeSteps  : World19 f → Nat
  trustedChannelVerifyPassed  : World19 f → Nat → Bool

/-- Explicit `: Prop` external transport obligation (`ExternalReceiptTransportObligations19`):
    `mkStepIncomingReceipt19` and `GroupF19.processIncomingReceipt19` machine-verify the internal
    state-machine envelope binding logic (`matterId`, `matterVersion`, `runId`, `obsTime <= authExpiry`,
    `Panel.renew`), whereas physical wire origin authenticity and tamper-free envelope decoding of
    `w.xObs` and of every consumed step receipt at `curT < (runBoundSystem19 sys w).receiptsConsumed`
    must be discharged externally on real transport channels. -/
structure ExternalReceiptTransportObligations19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (batch : List (World19 f))
    (trAudit : ReceiptTransportAudit19 f) : Prop where
  empiricalTransportLayerTagged :
    trAudit.layerTag = .engineeringEmpirical
  allBatchInputsOriginAuthenticated :
    batch.length ≤ trAudit.authenticatedInputCount ∧
    trAudit.expectedBatchCount = batch.length
  consumedEnvelopesOriginAuthenticated :
    ∀ w ∈ batch,
      (runBoundSystem19 sys w).receiptsConsumed ≤ trAudit.authenticatedEnvelopeSteps w ∧
      ∀ curT : Nat, curT < (runBoundSystem19 sys w).receiptsConsumed →
        trAudit.trustedChannelVerifyPassed w curT = true
  authenticatedEnvelopeBindsActiveMatter :
    ∀ w ∈ batch, ∀ curT : Nat,
      curT < (runBoundSystem19 sys w).receiptsConsumed →
      trAudit.trustedChannelVerifyPassed w curT = true →
      (sys.receiptMetaOf w.xObs curT (w.receipts curT)).matterId = sys.matterIdOf w.xObs ∧
      (sys.receiptMetaOf w.xObs curT (w.receipts curT)).matterVersion =
        sys.matterVersionOf w.xObs ∧
      (sys.receiptMetaOf w.xObs curT (w.receipts curT)).runId =
        (derivedInitState19 sys w.xObs).2.runId

/-! ## 4. Multi-Step Guarded Trajectory, Prefix Non-Clairvoyance & Case Classification Lemmas -/

private def NonTermExecState19 {f : Origin.Image}
    (sInit s : State19 f) (remObls : List Nat) (expectedMode : ExecMode19) : Prop :=
  s.1 = sInit.1 ∧
  s.2.matterId = sInit.2.matterId ∧
  s.2.matterVersion = sInit.2.matterVersion ∧
  s.2.authorityMask = sInit.2.authorityMask ∧
  s.2.phase.isTerminal = false ∧
  1 ≤ s.2.phase.rank ∧
  s.2.repairRemaining ≤ 1 ∧
  s.2.openObligations = remObls ∧
  s.2.mode = expectedMode

private theorem processIncomingReceipt19_true_eq {f : Origin.Image}
    (onValid : State19 f → Int → State19 f)
    (s : State19 f) (authExpiry : Int) (rcpt : GroupF19.IncomingReceipt19)
    (hOk : (GroupF19.processIncomingReceipt19 onValid s authExpiry rcpt).1 = true) :
    GroupF19.receiptBindingValid19 s authExpiry rcpt = true ∧
    (GroupF19.processIncomingReceipt19 onValid s authExpiry rcpt).2 = onValid s rcpt.payload := by
  unfold GroupF19.processIncomingReceipt19 at hOk ⊢
  cases hB : GroupF19.receiptBindingValid19 s authExpiry rcpt with
  | false =>
    rw [hB] at hOk
    cases hOk
  | true =>
    exact ⟨rfl, rfl⟩

private theorem processIncomingReceipt19_of_valid {f : Origin.Image}
    (onValid : State19 f → Int → State19 f)
    (s : State19 f) (authExpiry : Int) (rcpt : GroupF19.IncomingReceipt19)
    (hValid : GroupF19.receiptBindingValid19 s authExpiry rcpt = true) :
    GroupF19.processIncomingReceipt19 onValid s authExpiry rcpt =
      (true, onValid s rcpt.payload) := by
  unfold GroupF19.processIncomingReceipt19
  rw [hValid]
  rfl

private theorem guarded_obligationStep_local19 {f : Origin.Image}
    {sInit s : State19 f} {ob : Nat} {obRest : List Nat} {m : ExecMode19}
    (hSt : NonTermExecState19 sInit s (ob :: obRest) m)
    (reg : Clocked.Reg f) (act : Nat) (rcpt : Int) :
    GroupF19.GuardedTransition19 s (.obligationStep reg rcpt)
      (applyObligationStepState19 s obRest act rcpt) ∧
    NonTermExecState19 sInit (applyObligationStepState19 s obRest act rcpt) obRest m := by
  rcases hSt with ⟨h1, hMat, hVer, hAuth, hNonTerm, hRank, hRep, hObl, hMode⟩
  refine ⟨⟨hNonTerm, rfl, rfl, fun h => h, Nat.le_refl _, Nat.le_refl _, ?_⟩,
    ⟨h1, hMat, hVer, hAuth, hNonTerm, hRank, hRep, rfl, hMode⟩⟩
  unfold applyObligationStepState19
  dsimp only
  have hLenCons : (ob :: obRest).length = obRest.length + 1 := rfl
  rw [hObl, hLenCons]
  exact Nat.le_refl _

private theorem guarded_internalRepair_local19 {f : Origin.Image}
    {sInit s : State19 f} {remObls : List Nat}
    (hSt : NonTermExecState19 sInit s remObls .primary)
    (hRepPos : 0 < s.2.repairRemaining) (reasonCode : Nat) :
    GroupF19.GuardedTransition19 s (.internalRepair reasonCode)
      (consumeRepairBudgetState19 s) ∧
    NonTermExecState19 sInit (consumeRepairBudgetState19 s) remObls .primary := by
  rcases hSt with ⟨h1, hMat, hVer, hAuth, hNonTerm, hRank, hRepLe, hObl, hMode⟩
  refine ⟨⟨hNonTerm, rfl, rfl, fun h => h, ?_, Nat.le_refl _, Nat.le_refl _⟩,
    ⟨h1, hMat, hVer, hAuth, hNonTerm, hRank, ?_, hObl, hMode⟩⟩
  · unfold consumeRepairBudgetState19
    dsimp only
    omega
  · unfold consumeRepairBudgetState19
    dsimp only
    omega

private theorem guarded_fallbackSwitch_local19 {f : Origin.Image}
    {sInit s : State19 f} {remObls : List Nat}
    (hSt : NonTermExecState19 sInit s remObls .primary) (reasonCode : Nat) :
    GroupF19.GuardedTransition19 s (.fallbackSwitch reasonCode)
      (latchFallbackState19 s) ∧
    NonTermExecState19 sInit (latchFallbackState19 s) remObls .fallback := by
  rcases hSt with ⟨h1, hMat, hVer, hAuth, hNonTerm, hRank, hRep, hObl, hMode⟩
  exact ⟨⟨hNonTerm, rfl, rfl, fun _ => rfl,
    Nat.le_refl _, Nat.le_refl _, Nat.le_refl _, hMode, rfl⟩,
    ⟨h1, hMat, hVer, hAuth, hNonTerm, hRank, hRep, hObl, rfl⟩⟩

private theorem guarded_finalizeTerminal_local19 {f : Origin.Image}
    {sInit s : State19 f} {remObls : List Nat} {m : ExecMode19}
    (hSt : NonTermExecState19 sInit s remObls m)
    (phaseId : Nat) (checklist : List Nat) :
    GroupF19.ValidTrajectory19 s [.phaseAdvance none none]
      (finalizeTerminalState19 s phaseId checklist) ∧
    (finalizeTerminalState19 s phaseId checklist).2.phase.isTerminal = true := by
  rcases hSt with ⟨_, _, _, _, hNonTerm, hRank, _, _, _⟩
  have hStep : GroupF19.GuardedTransition19 s (.phaseAdvance none none)
      (finalizeTerminalState19 s phaseId checklist) := by
    refine ⟨hNonTerm, rfl, rfl, fun h => h, Nat.le_refl _, ?_, Nat.le_refl _⟩
    unfold finalizeTerminalState19
    dsimp only
    omega
  exact ⟨.cons hStep (.nil _), rfl⟩

private theorem guarded_postDispatchBindingHalt_local19 {f : Origin.Image}
    {sInit s : State19 f} {remObls : List Nat} {m : ExecMode19}
    (hSt : NonTermExecState19 sInit s remObls m)
    (reg : Clocked.Reg f) (act : Nat) (rawPayload : Int) (checklist : List Nat) :
    GroupF19.ValidTrajectory19 s [.phaseAdvance (some reg) (some rawPayload)]
      (finalizePostDispatchBindingHaltState19 s act rawPayload checklist) ∧
    (finalizePostDispatchBindingHaltState19 s act rawPayload checklist).2.phase.isTerminal = true := by
  rcases hSt with ⟨_, _, _, _, hNonTerm, hRank, _, _, _⟩
  have hStep : GroupF19.GuardedTransition19 s (.phaseAdvance (some reg) (some rawPayload))
      (finalizePostDispatchBindingHaltState19 s act rawPayload checklist) := by
    refine ⟨hNonTerm, rfl, rfl, fun h => h, Nat.le_refl _, ?_, Nat.le_refl _⟩
    unfold finalizePostDispatchBindingHaltState19
    dsimp only
    omega
  exact ⟨.cons hStep (.nil _), rfl⟩

private theorem mul_le_mul_local19 {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    a1 * b1 ≤ a2 * b2 :=
  Nat.le_trans (Nat.mul_le_mul_right b1 ha) (Nat.mul_le_mul_left a2 hb)

private theorem costVecScale_succ_eq19 (n : Nat) (v : CostVec19) :
    CostVec19.scale (n + 1) v = CostVec19.add v (CostVec19.scale n v) := by
  cases v with
  | mk c1 c2 c3 c4 c5 c6 c7 =>
    unfold CostVec19.scale CostVec19.add
    dsimp only
    have e1 : (n + 1) * c1 = c1 + n * c1 := by rw [Nat.add_mul, Nat.one_mul]; omega
    have e2 : (n + 1) * c2 = c2 + n * c2 := by rw [Nat.add_mul, Nat.one_mul]; omega
    have e3 : (n + 1) * c3 = c3 + n * c3 := by rw [Nat.add_mul, Nat.one_mul]; omega
    have e4 : (n + 1) * c4 = c4 + n * c4 := by rw [Nat.add_mul, Nat.one_mul]; omega
    have e5 : (n + 1) * c5 = c5 + n * c5 := by rw [Nat.add_mul, Nat.one_mul]; omega
    have e6 : (n + 1) * c6 = c6 + n * c6 := by rw [Nat.add_mul, Nat.one_mul]; omega
    have e7 : (n + 1) * c7 = c7 + n * c7 := by rw [Nat.add_mul, Nat.one_mul]; omega
    rw [e1, e2, e3, e4, e5, e6, e7]

private theorem costVecScale_mono_left19 {n1 n2 : Nat} (h : n1 ≤ n2) (v : CostVec19) :
    leCostVec19 (CostVec19.scale n1 v) (CostVec19.scale n2 v) := by
  unfold leCostVec19 CostVec19.scale
  exact ⟨Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h,
         Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h, Nat.mul_le_mul_right _ h,
         Nat.mul_le_mul_right _ h⟩

private theorem costVecScale_mono_right19 (n : Nat) {v1 v2 : CostVec19}
    (h : leCostVec19 v1 v2) :
    leCostVec19 (CostVec19.scale n v1) (CostVec19.scale n v2) := by
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7⟩
  unfold leCostVec19 CostVec19.scale
  exact ⟨Nat.mul_le_mul_left n h1, Nat.mul_le_mul_left n h2, Nat.mul_le_mul_left n h3,
         Nat.mul_le_mul_left n h4, Nat.mul_le_mul_left n h5, Nat.mul_le_mul_left n h6,
         Nat.mul_le_mul_left n h7⟩

private theorem terminalReplayCertCost19_mono {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) {s1 s2 : Nat} (h : s1 ≤ s2) :
    leCostVec19 (sys.terminalReplayCertCost19 s1) (sys.terminalReplayCertCost19 s2) := by
  unfold BoundUnifiedSystem19.terminalReplayCertCost19 leCostVec19
  dsimp only
  exact ⟨by omega,
         Nat.mul_le_mul_right _ (by omega),
         Nat.mul_le_mul_right _ (by omega),
         Nat.le_refl 0,
         by omega,
         Nat.le_refl 0,
         Nat.le_refl 0⟩

private theorem costVecCandModelTicksUB19_mono
    (b : GroupE19.HardwareBand19) {c1 c2 : CostVec19}
    (hFastLeDram : b.candFastMemMax ≤ b.candDramMemMax)
    (hLe : leCostVec19 c1 c2) :
    costVecCandModelTicksUB19 b c1 ≤ costVecCandModelTicksUB19 b c2 := by
  rcases hLe with ⟨_hArith, hBit, hMem, hLut, hCert, hRes, _hHum⟩
  unfold costVecCandModelTicksUB19 GroupE19.candNonRescueSingle19
  dsimp only
  have hLutUnit :
      GroupE19.effLutMemUnit19 b.fastCapBytes c1.lutBytes b.candFastMemMax b.candDramMemMax ≤
      GroupE19.effLutMemUnit19 b.fastCapBytes c2.lutBytes b.candFastMemMax b.candDramMemMax := by
    unfold GroupE19.effLutMemUnit19
    split <;> split <;> omega
  have q1 := Nat.mul_le_mul_left b.candBitMax hBit
  have q2 := Nat.mul_le_mul_left b.candDramMemMax hMem
  have q3 := mul_le_mul_local19 hLutUnit hLut
  have q4 := Nat.mul_le_mul_left b.certMax hCert
  have q5 := Nat.mul_le_mul_right b.rescueMax hRes
  omega

/-- Proves that `fallbackFullCaseCostUB19` is a genuine upper bound dominating `nativeCaseCostLB19`
    componentwise across all 7 cost dimensions whenever `0 < sys.arch.stepsK`. -/
private theorem nativeCaseCostLB19_le_fallbackFullCaseCostUB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (hStepsPos : 0 < sys.arch.stepsK) :
    leCostVec19 sys.nativeCaseCostLB19 sys.fallbackFullCaseCostUB19 := by
  have hStepSub : leCostVec19 sys.structuralNativeRescueStepUB19 sys.fallbackSingleStepFullUB19 := by
    unfold BoundUnifiedSystem19.fallbackSingleStepFullUB19
      BoundUnifiedSystem19.fallbackRescueStepCostUB19 leCostVec19 CostVec19.add
    dsimp only
    omega
  have hScaledSub :
      leCostVec19 (CostVec19.scale sys.arch.stepsK sys.structuralNativeRescueStepUB19)
        (CostVec19.scale sys.arch.stepsK sys.fallbackSingleStepFullUB19) :=
    costVecScale_mono_right19 sys.arch.stepsK hStepSub
  have hEnvSub :
      leCostVec19
        (CostVec19.add sys.baseSharedCaseCost19
          (CostVec19.scale sys.arch.stepsK sys.structuralNativeRescueStepUB19))
        sys.fallbackFullCaseCostUB19 := by
    unfold leCostVec19 at hScaledSub
    unfold BoundUnifiedSystem19.fallbackFullCaseCostUB19
      BoundUnifiedSystem19.primaryCaseCostUB19 leCostVec19 CostVec19.add
    dsimp only at hScaledSub ⊢
    omega
  have hNatLeMid :
      leCostVec19 sys.nativeCaseCostLB19
        (CostVec19.add sys.baseSharedCaseCost19
          (CostVec19.scale sys.arch.stepsK sys.structuralNativeRescueStepUB19)) := by
    unfold BoundUnifiedSystem19.nativeCaseCostLB19 GroupE19.natLBFromGrammarArch19
      BoundUnifiedSystem19.baseSharedCaseCost19
      BoundUnifiedSystem19.structuralNativeRescueStepUB19
      leCostVec19 CostVec19.add CostVec19.scale
    dsimp only
    let a := sys.arch
    let natWW := a.bodyWeightWords + a.lnBlocks * (2 * a.outDim) + a.outDim * a.vocabTotal
    let natAW := a.numInputs + a.trunkSlotMoveWords +
      a.lnBlocks * (4 * a.outDim + 4) + a.vocabTotal * (a.outDim + 1)
    have hMem1 : natWW * a.natWordBytes ≤ (natWW + natAW) * a.natWordBytes :=
      Nat.mul_le_mul_right a.natWordBytes (by omega)
    have hMem2 : 1 * ((natWW + natAW) * a.natWordBytes) ≤
        a.stepsK * ((natWW + natAW) * a.natWordBytes) :=
      Nat.mul_le_mul_right _ hStepsPos
    rw [Nat.one_mul] at hMem2
    dsimp only [a, natWW, natAW] at hMem1 hMem2
    refine ⟨?_, ?_, by omega, by omega, by omega, by omega, by omega⟩
    · have hArith := Nat.mul_le_mul_left a.stepsK
        (show GroupE19.natStepUnits19 a ≤
          GroupE19.natStepUnits19 a + a.trunkDotRows + a.lutCallsPerStep +
          a.lnBlocks * (2 * a.outDim + 3 * GroupE19.layerNormWidenedAccBits19 a.natBitWidth a.lnDimBits) +
          a.vocabTotal + sys.actionMenu.length + 2 by omega)
      dsimp only [a] at hArith
      omega
    · let wNatSq := a.natBitWidth * a.natBitWidth
      let natDotAcc := GroupE19.dotWidenedAccBits19 a.natBitWidth a.fanInBits
      let natDotAccSq := natDotAcc * natDotAcc
      let natLnAcc := GroupE19.layerNormWidenedAccBits19 a.natBitWidth a.lnDimBits
      let natLnAccSq := natLnAcc * natLnAcc
      have hBits := Nat.mul_le_mul_left a.stepsK
        (show GroupE19.natStepUnits19 a * wNatSq ≤
          GroupE19.natStepUnits19 a * wNatSq +
          (a.bodyMAC + a.vocabTotal * a.outDim) * natDotAcc +
          (a.trunkDotRows + a.vocabTotal) * (a.roundCostCoeff * natDotAccSq) +
          a.lnBlocks * ((6 * a.outDim + 3 * natLnAcc) * natLnAccSq) +
          (a.lutCallsPerStep * a.lutCostCoeff) * natDotAccSq +
          a.guardBitOpsPerStep by omega)
      dsimp only [a, wNatSq, natDotAcc, natDotAccSq, natLnAcc, natLnAccSq] at hBits
      omega
  exact leCostVec19_trans hNatLeMid hEnvSub

private theorem getElem?_append_left_local19 {α : Type} (xs ys : List α) :
    ∀ {k : Nat}, k < xs.length → (xs ++ ys)[k]? = xs[k]? := by
  induction xs with
  | nil =>
    intro k hk
    cases hk
  | cons _ tl ih =>
    intro k hk
    cases k with
    | zero => rfl
    | succ j =>
      simp only [List.length_cons] at hk
      exact ih (by omega)

private theorem getElem?_append_self_local19 {α : Type} (xs : List α) (y : α) :
    (xs ++ [y])[xs.length]? = some y := by
  induction xs with
  | nil => rfl
  | cons _ tl ih =>
    simp only [List.length_cons, List.cons_append]
    exact ih

private theorem length_append_singleton_local19 {α : Type} (xs : List α) (y : α) :
    (xs ++ [y]).length = xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons _ tl ih =>
    simp only [List.cons_append, List.length_cons, ih]

private theorem derivedTerminalAccept19_unpack {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (sInit sEnd : State19 f)
    (pubLog : List (Nat × Int)) (art : GroupF19.Artifact19)
    (hAcc : derivedTerminalAccept19 sys sInit sEnd pubLog art = true) :
    art.role = .lhFormalDelivery ∧
    art.matterId = sInit.2.matterId ∧
    art.matterVersion = sInit.2.matterVersion ∧
    sEnd.2.openObligations = [] ∧
    pubLog ≠ [] ∧
    ∃ tsFinal : TaskState,
      replayTaskLog19 (sys.trueTaskSpecOf sInit.1) sInit.2.authorityMask
        (sys.initTaskStateOf sInit.1) pubLog = some tsFinal ∧
      (sys.trueTaskSpecOf sInit.1).terminalGoal tsFinal = true := by
  unfold derivedTerminalAccept19 at hAcc
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hAcc
  rcases hAcc with ⟨⟨hMeta, hReplayOk⟩, _hDom⟩
  cases hRep : replayTaskLog19 (sys.trueTaskSpecOf sInit.1) sInit.2.authorityMask
      (sys.initTaskStateOf sInit.1) pubLog with
  | none =>
    rw [hRep] at hReplayOk
    cases hReplayOk
  | some tsFinal =>
    rw [hRep] at hReplayOk
    exact ⟨hMeta.1, hMeta.2.1, hMeta.2.2.1, hMeta.2.2.2.2.2.1, hMeta.2.2.2.2.2.2,
      tsFinal, rfl, hReplayOk⟩

/-- Inductive multi-step structural invariants of `runFallbackSteps19`:
    proves valid guarded trajectory, terminal phase, fallback mode lock, monotone receipt cursor
    `curT ≤ receiptsConsumed`, fresh step-by-step receipt indexing
    `(executedLog[k]?).map Prod.snd = some (w.receipts k)`, terminal acceptance soundness, and
    post-dispatch receipt-binding fault retention (`unverifiedDispatches ≠ []` halts fail-closed
    with retained unknown-side-effect log and non-empty pending `workChecklist`). -/
private theorem runFallbackSteps19_invariants {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) :
    ∀ (remObls : List Nat) (s : State19 f) (ts : TaskState)
      (curT : Nat) (pubLog : List (Nat × Int)),
      NonTermExecState19 sInit s remObls .fallback →
      pubLog.length = curT →
      (∀ k, k < pubLog.length → (pubLog[k]?).map Prod.snd = some (w.receipts k)) →
      let r := runFallbackSteps19 sys w sInit remObls s ts curT pubLog
      GroupF19.ValidTrajectory19 s r.record.traceEvents r.record.terminalState ∧
      r.record.terminalState.2.phase.isTerminal = true ∧
      r.record.terminalState.2.mode = .fallback ∧
      r.record.outcome ≠ .primarySuccess ∧
      r.record.outcome ≠ .lawfulHoldOrReview ∧
      curT ≤ r.receiptsConsumed ∧
      (∀ k, k < r.executedLog.length → (r.executedLog[k]?).map Prod.snd = some (w.receipts k)) ∧
      (r.unverifiedDispatches ≠ [] →
        r.record.outcome = .faultOrBudgetAbort ∧
        r.record.releasedArtifact = none ∧
        r.record.workChecklist ≠ [] ∧
        r.record.terminalState.2.openObligations ≠ [] ∧
        ∀ entry ∈ r.unverifiedDispatches, (entry.2.1, entry.2.2) ∈ r.executedLog) ∧
      (r.record.outcome = .fallbackSuccess →
        ∃ art, r.record.releasedArtifact = some art ∧
          derivedTerminalAccept19 sys sInit r.record.terminalState r.executedLog art = true) ∧
      (r.record.outcome = .faultOrBudgetAbort → r.record.releasedArtifact = none) := by
  intro remObls
  induction remObls with
  | nil =>
    intro s ts curT pubLog hSt _hLen hAt
    dsimp only
    unfold runFallbackSteps19
    have hModeFb : s.2.mode = .fallback := hSt.2.2.2.2.2.2.2.2
    let sFbTerm := finalizeTerminalState19 s 9 []
    let artFb := stampFormalArtifact19 sInit (sys.buildArtifactOf sFbTerm ts pubLog #[])
    by_cases hAcc : derivedTerminalAccept19 sys sInit sFbTerm pubLog artFb = true
    · rw [if_pos hAcc]
      obtain ⟨hTraj, hTerm⟩ := guarded_finalizeTerminal_local19 hSt 9 []
      refine ⟨hTraj, hTerm, hModeFb, (fun h => by cases h), (fun h => by cases h),
        Nat.le_refl _, hAt, fun hUnv => False.elim (hUnv rfl), ?_, ?_⟩
      · intro _; exact ⟨artFb, rfl, hAcc⟩
      · intro hAb; cases hAb
    · rw [if_neg hAcc]
      unfold mkFallbackAbortRun19
      obtain ⟨hTraj, hTerm⟩ := guarded_finalizeTerminal_local19 hSt 11 s.2.openObligations
      refine ⟨hTraj, hTerm, hModeFb, (fun h => by cases h), (fun h => by cases h),
        Nat.le_refl _, hAt, fun hUnv => False.elim (hUnv rfl), ?_, ?_⟩
      · intro hFb; cases hFb
      · intro _; rfl
  | cons ob obRest ih =>
    intro s ts curT pubLog hSt hLen hAt
    dsimp only
    unfold runFallbackSteps19
    have hOblEq : s.2.openObligations = ob :: obRest := hSt.2.2.2.2.2.2.2.1
    have hModeFb : s.2.mode = .fallback := hSt.2.2.2.2.2.2.2.2
    let spec := sys.trueTaskSpecOf sInit.1
    let aFb := sys.nativeSolver19 sInit.1 ts pubLog
    by_cases hLeg : (decide (aFb ∈ sInit.2.authorityMask) && spec.stepLegal ts aFb) = true
    · rw [if_pos hLeg]
      dsimp only
      let env := mkStepIncomingReceipt19 sys s curT (w.receipts curT)
      let checked := GroupF19.processIncomingReceipt19
        (fun st payload => applyObligationStepState19 st obRest aFb payload)
        s (sys.authExpiryOf sInit.1) env
      let pubLogNext := pubLog ++ [(aFb, w.receipts curT)]
      have hLenNext : pubLogNext.length = curT + 1 := by
        dsimp only [pubLogNext]
        rw [length_append_singleton_local19, hLen]
      have hAtNext :
          ∀ k, k < pubLogNext.length →
            (pubLogNext[k]?).map Prod.snd = some (w.receipts k) := by
        intro k hk
        rw [hLenNext] at hk
        by_cases hLt : k < curT
        · have hLtL : k < pubLog.length := by omega
          dsimp only [pubLogNext]
          rw [getElem?_append_left_local19 pubLog [(aFb, w.receipts curT)] hLtL]
          exact hAt k hLtL
        · have hEq : k = pubLog.length := by omega
          dsimp only [pubLogNext]
          rw [hEq, getElem?_append_self_local19 pubLog (aFb, w.receipts curT)]
          dsimp only [Option.map]
          rw [hLen]
      by_cases hChk : checked.1 = true
      · rw [if_pos hChk]
        obtain ⟨_hValid, hNextEq⟩ := processIncomingReceipt19_true_eq
          (fun st payload => applyObligationStepState19 st obRest aFb payload)
          s (sys.authExpiryOf sInit.1) env hChk
        have hNextEq' :
            (GroupF19.processIncomingReceipt19
              (fun st payload => applyObligationStepState19 st obRest aFb payload)
              s (sys.authExpiryOf sInit.1)
              (mkStepIncomingReceipt19 sys s curT (w.receipts curT))).2 =
            applyObligationStepState19 s obRest aFb (w.receipts curT) := hNextEq
        have hPay :
            (mkStepIncomingReceipt19 sys s curT (w.receipts curT)).payload = w.receipts curT := rfl
        rw [hNextEq', hPay]
        unfold addStepCost19 prependTraceEvent19
        dsimp only
        let sNext := applyObligationStepState19 s obRest aFb (w.receipts curT)
        obtain ⟨hGuardStep, hNextSt⟩ :=
          guarded_obligationStep_local19 hSt (sys.actionRegOf aFb) aFb (w.receipts curT)
        have hSub := ih sNext (spec.transition ts aFb (w.receipts curT))
          (curT + 1) pubLogNext hNextSt hLenNext hAtNext
        rcases hSub with ⟨hSubTraj, hTerm, hMode, hNoPrim, hNoHold,
          hCurLe, hLogAt, hUnvSnd, hFbSnd, hAbSnd⟩
        exact ⟨.cons hGuardStep hSubTraj, hTerm, hMode, hNoPrim, hNoHold,
          Nat.le_trans (Nat.le_succ curT) hCurLe, hLogAt, hUnvSnd, hFbSnd, hAbSnd⟩
      · rw [if_neg hChk]
        unfold mkPostDispatchBindingHalt19
        obtain ⟨hTraj, hTerm⟩ :=
          guarded_postDispatchBindingHalt_local19 hSt (sys.actionRegOf aFb) aFb
            (w.receipts curT) (ob :: obRest)
        refine ⟨hTraj, hTerm, hModeFb, (fun h => by cases h), (fun h => by cases h),
          Nat.le_succ curT, hAtNext, ?_, ?_, ?_⟩
        · intro _
          refine ⟨rfl, rfl, (fun h => by cases h), ?_, ?_⟩
          · unfold finalizePostDispatchBindingHaltState19
            dsimp only
            rw [hOblEq]
            intro h; cases h
          · intro entry hMem
            rcases List.mem_cons.mp hMem with rfl | hNil
            · exact List.mem_append.mpr (Or.inr List.mem_cons_self)
            · cases hNil
        · intro hFb; cases hFb
        · intro _; rfl
    · rw [if_neg hLeg]
      unfold mkFallbackAbortRun19
      obtain ⟨hTraj, hTerm⟩ := guarded_finalizeTerminal_local19 hSt 11 s.2.openObligations
      refine ⟨hTraj, hTerm, hModeFb, (fun h => by cases h), (fun h => by cases h),
        Nat.le_refl _, hAt, fun hUnv => False.elim (hUnv rfl), ?_, ?_⟩
      · intro hFb; cases hFb
      · intro _; rfl

private def PrimaryRunInvariant19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit s : State19 f) (curT : Nat)
    (r : BoundCaseRun19 f) : Prop :=
  GroupF19.ValidTrajectory19 s r.record.traceEvents r.record.terminalState ∧
  r.record.terminalState.2.phase.isTerminal = true ∧
  r.record.outcome ≠ .lawfulHoldOrReview ∧
  curT ≤ r.receiptsConsumed ∧
  (∀ k, k < r.executedLog.length → (r.executedLog[k]?).map Prod.snd = some (w.receipts k)) ∧
  (r.unverifiedDispatches ≠ [] →
    r.record.outcome = .faultOrBudgetAbort ∧
    r.record.releasedArtifact = none ∧
    r.record.workChecklist ≠ [] ∧
    r.record.terminalState.2.openObligations ≠ [] ∧
    ∀ entry ∈ r.unverifiedDispatches, (entry.2.1, entry.2.2) ∈ r.executedLog) ∧
  (r.record.outcome = .primarySuccess →
    r.record.terminalState.2.mode = .primary ∧
    ∃ art, r.record.releasedArtifact = some art ∧
      derivedTerminalAccept19 sys sInit r.record.terminalState r.executedLog art = true) ∧
  (r.record.outcome = .fallbackSuccess →
    r.record.terminalState.2.mode = .fallback ∧
    ∃ art, r.record.releasedArtifact = some art ∧
      derivedTerminalAccept19 sys sInit r.record.terminalState r.executedLog art = true) ∧
  (r.record.outcome = .faultOrBudgetAbort →
    r.record.releasedArtifact = none)

private theorem latchPreDispatchFallback19_invariants {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit s : State19 f)
    (stepCost : CostVec19) (rc : Nat) (remObls : List Nat)
    (ts : TaskState) (curT : Nat) (pubLog : List (Nat × Int))
    (hSt : NonTermExecState19 sInit s remObls .primary)
    (hLen : pubLog.length = curT)
    (hAt : ∀ k, k < pubLog.length → (pubLog[k]?).map Prod.snd = some (w.receipts k)) :
    PrimaryRunInvariant19 sys w sInit s curT
      (addStepCost19 stepCost
        (latchPreDispatchFallback19 sys w sInit rc remObls s ts curT pubLog)) := by
  unfold PrimaryRunInvariant19 addStepCost19 latchPreDispatchFallback19 prependTraceEvent19
  dsimp only
  obtain ⟨hSw, hFbSt⟩ := guarded_fallbackSwitch_local19 hSt rc
  have hSub := runFallbackSteps19_invariants sys w sInit remObls
    (latchFallbackState19 s) ts curT pubLog hFbSt hLen hAt
  rcases hSub with ⟨hSubTraj, hTerm, hMode, hNoPrim, hNoHold,
    hCurLe, hLogAt, hUnvSnd, hFbSnd, hAbSnd⟩
  refine ⟨.cons hSw hSubTraj, hTerm, hNoHold, hCurLe, hLogAt, hUnvSnd, ?_, ?_, hAbSnd⟩
  · intro hPr; exact False.elim (hNoPrim hPr)
  · intro hFb; exact ⟨hMode, hFbSnd hFb⟩

private theorem latchPostReceiptFaultFallback19_invariants {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit s : State19 f)
    {ob : Nat} (obRest : List Nat) (aCand : Nat) (rcpt : Int)
    (tsNext : TaskState) (curT : Nat) (pubLogNext : List (Nat × Int))
    (hSt : NonTermExecState19 sInit s (ob :: obRest) .primary)
    (hLenNext : pubLogNext.length = curT + 1)
    (hAtNext : ∀ k, k < pubLogNext.length → (pubLogNext[k]?).map Prod.snd = some (w.receipts k)) :
    PrimaryRunInvariant19 sys w sInit s curT
      (addStepCost19 sys.primarySingleStepFullUB19
        (prependTraceEvent19 (.obligationStep (sys.actionRegOf aCand) rcpt)
          (latchPostReceiptFaultFallback19 sys w sInit 7 obRest
            (applyObligationStepState19 s obRest aCand rcpt)
            tsNext (curT + 1) pubLogNext))) := by
  let sNext := applyObligationStepState19 s obRest aCand rcpt
  obtain ⟨hGuardStep, hNextSt⟩ :=
    guarded_obligationStep_local19 (ob := ob) hSt (sys.actionRegOf aCand) aCand rcpt
  unfold latchPostReceiptFaultFallback19
  by_cases hRepPos : 0 < sNext.2.repairRemaining
  · rw [if_pos hRepPos]
    unfold PrimaryRunInvariant19 addStepCost19 prependTraceEvent19
    dsimp only
    obtain ⟨hRepGuard, hRepSt⟩ := guarded_internalRepair_local19 hNextSt hRepPos 7
    obtain ⟨hSwGuard, hFbSt⟩ := guarded_fallbackSwitch_local19 hRepSt 7
    have hSub := runFallbackSteps19_invariants sys w sInit obRest
      (latchFallbackState19 (consumeRepairBudgetState19 sNext))
      tsNext (curT + 1) pubLogNext hFbSt hLenNext hAtNext
    rcases hSub with ⟨hSubTraj, hTerm, hMode, hNoPrim, hNoHold,
      hCurLe, hLogAt, hUnvSnd, hFbSnd, hAbSnd⟩
    refine ⟨.cons hGuardStep (.cons hRepGuard (.cons hSwGuard hSubTraj)),
      hTerm, hNoHold, Nat.le_trans (Nat.le_succ curT) hCurLe, hLogAt, hUnvSnd, ?_, ?_, hAbSnd⟩
    · intro hPr; exact False.elim (hNoPrim hPr)
    · intro hFb; exact ⟨hMode, hFbSnd hFb⟩
  · rw [if_neg hRepPos]
    unfold PrimaryRunInvariant19 addStepCost19 prependTraceEvent19
    dsimp only
    obtain ⟨hSwGuard, hFbSt⟩ := guarded_fallbackSwitch_local19 hNextSt 7
    have hSub := runFallbackSteps19_invariants sys w sInit obRest
      (latchFallbackState19 sNext)
      tsNext (curT + 1) pubLogNext hFbSt hLenNext hAtNext
    rcases hSub with ⟨hSubTraj, hTerm, hMode, hNoPrim, hNoHold,
      hCurLe, hLogAt, hUnvSnd, hFbSnd, hAbSnd⟩
    refine ⟨.cons hGuardStep (.cons hSwGuard hSubTraj),
      hTerm, hNoHold, Nat.le_trans (Nat.le_succ curT) hCurLe, hLogAt, hUnvSnd, ?_, ?_, hAbSnd⟩
    · intro hPr; exact False.elim (hNoPrim hPr)
    · intro hFb; exact ⟨hMode, hFbSnd hFb⟩

private theorem postDispatchPrimaryHalt19_invariants {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit s : State19 f)
    (ob : Nat) (obRest : List Nat) (aCand : Nat)
    (curT : Nat) (pubLog : List (Nat × Int))
    (hSt : NonTermExecState19 sInit s (ob :: obRest) .primary)
    (hAtNext : ∀ k, k < (pubLog ++ [(aCand, w.receipts curT)]).length →
      ((pubLog ++ [(aCand, w.receipts curT)])[k]?).map Prod.snd = some (w.receipts k)) :
    PrimaryRunInvariant19 sys w sInit s curT
      (prependTraceEvent19 (.fallbackSwitch 6)
        (mkPostDispatchBindingHalt19 sys (latchFallbackState19 s) (ob :: obRest)
          sys.primarySingleStepFullUB19 curT aCand (w.receipts curT) pubLog)) := by
  have hOblEq : s.2.openObligations = ob :: obRest := hSt.2.2.2.2.2.2.2.1
  obtain ⟨hSw, hFbSt⟩ := guarded_fallbackSwitch_local19 hSt 6
  obtain ⟨hAbTraj, hTerm⟩ :=
    guarded_postDispatchBindingHalt_local19 hFbSt (sys.actionRegOf aCand) aCand
      (w.receipts curT) (ob :: obRest)
  unfold PrimaryRunInvariant19 prependTraceEvent19 mkPostDispatchBindingHalt19
  dsimp only
  refine ⟨.cons hSw hAbTraj, hTerm, (fun h => by cases h), Nat.le_succ curT,
    hAtNext, ?_, (fun hPr => by cases hPr), (fun hFb => by cases hFb), (fun _ => rfl)⟩
  intro _
  refine ⟨rfl, rfl, (fun h => by cases h), ?_, ?_⟩
  · unfold finalizePostDispatchBindingHaltState19 latchFallbackState19
    dsimp only
    rw [hOblEq]
    intro h; cases h
  · intro entry hMem
    rcases List.mem_cons.mp hMem with rfl | hNil
    · exact List.mem_append.mpr (Or.inr List.mem_cons_self)
    · cases hNil

/-- Inductive multi-step structural invariants of `runPrimarySteps19`. -/
private theorem runPrimarySteps19_invariants {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) :
    ∀ (remObls : List Nat) (s : State19 f) (ts : TaskState)
      (curT : Nat) (pubLog : List (Nat × Int)) (lastOutArr : Array Int),
      NonTermExecState19 sInit s remObls .primary →
      pubLog.length = curT →
      (∀ k, k < pubLog.length → (pubLog[k]?).map Prod.snd = some (w.receipts k)) →
      let r := runPrimarySteps19 sys w sInit remObls s ts curT pubLog lastOutArr
      GroupF19.ValidTrajectory19 s r.record.traceEvents r.record.terminalState ∧
      r.record.terminalState.2.phase.isTerminal = true ∧
      r.record.outcome ≠ .lawfulHoldOrReview ∧
      curT ≤ r.receiptsConsumed ∧
      (∀ k, k < r.executedLog.length → (r.executedLog[k]?).map Prod.snd = some (w.receipts k)) ∧
      (r.unverifiedDispatches ≠ [] →
        r.record.outcome = .faultOrBudgetAbort ∧
        r.record.releasedArtifact = none ∧
        r.record.workChecklist ≠ [] ∧
        r.record.terminalState.2.openObligations ≠ [] ∧
        ∀ entry ∈ r.unverifiedDispatches, (entry.2.1, entry.2.2) ∈ r.executedLog) ∧
      (r.record.outcome = .primarySuccess →
        r.record.terminalState.2.mode = .primary ∧
        ∃ art, r.record.releasedArtifact = some art ∧
          derivedTerminalAccept19 sys sInit r.record.terminalState r.executedLog art = true) ∧
      (r.record.outcome = .fallbackSuccess →
        r.record.terminalState.2.mode = .fallback ∧
        ∃ art, r.record.releasedArtifact = some art ∧
          derivedTerminalAccept19 sys sInit r.record.terminalState r.executedLog art = true) ∧
      (r.record.outcome = .faultOrBudgetAbort →
        r.record.releasedArtifact = none) := by
  intro remObls
  induction remObls with
  | nil =>
    intro s ts curT pubLog lastOutArr hSt hLen hAt
    change PrimaryRunInvariant19 sys w sInit s curT
      (runPrimarySteps19 sys w sInit [] s ts curT pubLog lastOutArr)
    unfold runPrimarySteps19
    have hModePr : s.2.mode = .primary := hSt.2.2.2.2.2.2.2.2
    let sPrimTerm := finalizeTerminalState19 s 9 []
    let artCand := stampFormalArtifact19 sInit (sys.buildArtifactOf sPrimTerm ts pubLog lastOutArr)
    by_cases hAcc : derivedTerminalAccept19 sys sInit sPrimTerm pubLog artCand = true
    · rw [if_pos hAcc]
      unfold PrimaryRunInvariant19
      dsimp only
      obtain ⟨hTraj, hTerm⟩ := guarded_finalizeTerminal_local19 hSt 9 []
      refine ⟨hTraj, hTerm, (fun h => by cases h), Nat.le_refl _, hAt,
        fun hUnv => False.elim (hUnv rfl), ?_,
        (fun hFb => by cases hFb), (fun hAb => by cases hAb)⟩
      intro _
      exact ⟨hModePr, artCand, rfl, hAcc⟩
    · rw [if_neg hAcc]
      exact latchPreDispatchFallback19_invariants sys w sInit s
        (sys.terminalReplayCertCost19 pubLog.length) 2 [] ts curT pubLog hSt hLen hAt
  | cons ob obRest ih =>
    intro s ts curT pubLog prevOutArr hSt hLen hAt
    change PrimaryRunInvariant19 sys w sInit s curT
      (runPrimarySteps19 sys w sInit (ob :: obRest) s ts curT pubLog prevOutArr)
    unfold runPrimarySteps19
    cases hArr : derivedCheckedArrayOutAt19 sys sInit.1 pubLog with
    | none =>
      dsimp only
      exact latchPreDispatchFallback19_invariants sys w sInit s
        sys.primaryAttemptStepCost19 4 (ob :: obRest) ts curT pubLog hSt hLen hAt
    | some outArr =>
      dsimp only
      by_cases hHeads : allActionHeadsInBounds19 sys outArr = true
      · rw [if_pos hHeads]
        cases hMenu : derivedLegalMenuAt19 sys sInit.1 ts with
        | nil =>
          dsimp only
          exact latchPreDispatchFallback19_invariants sys w sInit s
            sys.primaryAttemptStepCost19 3 (ob :: obRest) ts curT pubLog hSt hLen hAt
        | cons a0 aRest =>
          dsimp only
          let spec := sys.trueTaskSpecOf sInit.1
          let aCand := argmaxMenu19 (derivedHeadScore19 sys outArr) a0 aRest
          let env := mkStepIncomingReceipt19 sys s curT (w.receipts curT)
          let checked := GroupF19.processIncomingReceipt19
            (fun st payload => applyObligationStepState19 st obRest aCand payload)
            s (sys.authExpiryOf sInit.1) env
          let pubLogNext := pubLog ++ [(aCand, w.receipts curT)]
          have hLenNext : pubLogNext.length = curT + 1 := by
            dsimp only [pubLogNext]
            rw [length_append_singleton_local19, hLen]
          have hAtNext :
              ∀ k, k < pubLogNext.length →
                (pubLogNext[k]?).map Prod.snd = some (w.receipts k) := by
            intro k hk
            rw [hLenNext] at hk
            by_cases hLt : k < curT
            · have hLtL : k < pubLog.length := by omega
              dsimp only [pubLogNext]
              rw [getElem?_append_left_local19 pubLog [(aCand, w.receipts curT)] hLtL]
              exact hAt k hLtL
            · have hEq : k = pubLog.length := by omega
              dsimp only [pubLogNext]
              rw [hEq, getElem?_append_self_local19 pubLog (aCand, w.receipts curT)]
              dsimp only [Option.map]
              rw [hLen]
          have hPay :
              (mkStepIncomingReceipt19 sys s curT (w.receipts curT)).payload = w.receipts curT := rfl
          by_cases hChk : checked.1 = true
          · rw [if_pos hChk]
            obtain ⟨_hValid, hNextEq⟩ := processIncomingReceipt19_true_eq
              (fun st payload => applyObligationStepState19 st obRest aCand payload)
              s (sys.authExpiryOf sInit.1) env hChk
            have hNextEq' :
                (GroupF19.processIncomingReceipt19
                  (fun st payload => applyObligationStepState19 st obRest aCand payload)
                  s (sys.authExpiryOf sInit.1)
                  (mkStepIncomingReceipt19 sys s curT (w.receipts curT))).2 =
                applyObligationStepState19 s obRest aCand (w.receipts curT) := hNextEq
            rw [hNextEq', hPay]
            by_cases hAdm : decide (w.receipts curT ∈ spec.admissibleReceipts) = true
            · rw [if_pos hAdm]
              unfold PrimaryRunInvariant19 addStepCost19 prependTraceEvent19
              dsimp only
              let sNext := applyObligationStepState19 s obRest aCand (w.receipts curT)
              obtain ⟨hGuardStep, hNextSt⟩ :=
                guarded_obligationStep_local19 hSt (sys.actionRegOf aCand) aCand (w.receipts curT)
              have hSub := ih sNext (spec.transition ts aCand (w.receipts curT))
                (curT + 1) pubLogNext outArr hNextSt hLenNext hAtNext
              rcases hSub with ⟨hSubTraj, hTerm, hNoHold, hCurLe, hLogAt, hUnvS, hPrS, hFbS, hAbS⟩
              exact ⟨.cons hGuardStep hSubTraj, hTerm, hNoHold,
                Nat.le_trans (Nat.le_succ curT) hCurLe, hLogAt,
                hUnvS, hPrS, hFbS, hAbS⟩
            · rw [if_neg hAdm]
              exact latchPostReceiptFaultFallback19_invariants sys w sInit s
                obRest aCand (w.receipts curT)
                (spec.transition ts aCand (w.receipts curT))
                curT pubLogNext hSt hLenNext hAtNext
          · rw [if_neg hChk, hPay]
            exact postDispatchPrimaryHalt19_invariants sys w sInit s
              ob obRest aCand curT pubLog hSt hAtNext
      · rw [if_neg hHeads]
        exact latchPreDispatchFallback19_invariants sys w sInit s
          sys.primaryAttemptStepCost19 5 (ob :: obRest) ts curT pubLog hSt hLen hAt

private def fbSuffixCostUB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (remLen : Nat) : CostVec19 :=
  CostVec19.add
    (CostVec19.scale remLen sys.fallbackSingleStepFullUB19)
    (sys.terminalReplayCertCost19 sys.arch.stepsK)

private def primOnlySuffixCostUB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (remLen : Nat) : CostVec19 :=
  CostVec19.add
    (CostVec19.scale remLen sys.primarySingleStepFullUB19)
    (sys.terminalReplayCertCost19 sys.arch.stepsK)

private def anyPrimaryRunSuffixCostUB19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (remLen : Nat) : CostVec19 :=
  CostVec19.add
    (primOnlySuffixCostUB19 sys remLen)
    (CostVec19.add sys.repairEventCost19 (fbSuffixCostUB19 sys remLen))

private theorem fbSuffixCostUB19_mono {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) {n1 n2 : Nat} (h : n1 ≤ n2) :
    leCostVec19 (fbSuffixCostUB19 sys n1) (fbSuffixCostUB19 sys n2) :=
  leCostVec19_add (costVecScale_mono_left19 h sys.fallbackSingleStepFullUB19)
    (leCostVec19_refl _)

private theorem primOnlySuffixCostUB19_mono {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) {n1 n2 : Nat} (h : n1 ≤ n2) :
    leCostVec19 (primOnlySuffixCostUB19 sys n1) (primOnlySuffixCostUB19 sys n2) :=
  leCostVec19_add (costVecScale_mono_left19 h sys.primarySingleStepFullUB19)
    (leCostVec19_refl _)

private theorem anyPrimaryRunSuffixCostUB19_mono {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) {n1 n2 : Nat} (h : n1 ≤ n2) :
    leCostVec19 (anyPrimaryRunSuffixCostUB19 sys n1) (anyPrimaryRunSuffixCostUB19 sys n2) :=
  leCostVec19_add (primOnlySuffixCostUB19_mono sys h)
    (leCostVec19_add (leCostVec19_refl _) (fbSuffixCostUB19_mono sys h))

/-- Inductive step-by-step operational cost upper-bound lemma for `runFallbackSteps19`. -/
private theorem runFallbackSteps19_costUB {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) :
    ∀ (remObls : List Nat) (s : State19 f) (ts : TaskState)
      (curT : Nat) (pubLog : List (Nat × Int)),
      pubLog.length + remObls.length ≤ sys.arch.stepsK →
      leCostVec19
        (runFallbackSteps19 sys w sInit remObls s ts curT pubLog).record.incurredCost
        (fbSuffixCostUB19 sys remObls.length) := by
  intro remObls
  induction remObls with
  | nil =>
    intro s ts curT pubLog hFit
    simp only [List.length, Nat.add_zero] at hFit
    have hTermLe := terminalReplayCertCost19_mono sys hFit
    unfold runFallbackSteps19 fbSuffixCostUB19
    dsimp only
    by_cases hAcc :
        derivedTerminalAccept19 sys sInit (finalizeTerminalState19 s 9 []) pubLog
          (stampFormalArtifact19 sInit
            (sys.buildArtifactOf (finalizeTerminalState19 s 9 []) ts pubLog #[])) = true
    · rw [if_pos hAcc]
      unfold leCostVec19 at hTermLe ⊢
      unfold CostVec19.add
      dsimp only at hTermLe ⊢
      omega
    · rw [if_neg hAcc]
      unfold mkFallbackAbortRun19
      unfold leCostVec19 at hTermLe ⊢
      unfold CostVec19.add
      dsimp only at hTermLe ⊢
      omega
  | cons ob obRest ih =>
    intro s ts curT pubLog hFit
    simp only [List.length_cons] at hFit ⊢
    have hSucc : fbSuffixCostUB19 sys (obRest.length + 1) =
        CostVec19.add
          (CostVec19.add sys.fallbackSingleStepFullUB19
            (CostVec19.scale obRest.length sys.fallbackSingleStepFullUB19))
          (sys.terminalReplayCertCost19 sys.arch.stepsK) := by
      unfold fbSuffixCostUB19
      rw [costVecScale_succ_eq19]
    rw [hSucc]
    unfold runFallbackSteps19
    dsimp only
    let spec := sys.trueTaskSpecOf sInit.1
    let aFb := sys.nativeSolver19 sInit.1 ts pubLog
    by_cases hLeg : (decide (aFb ∈ sInit.2.authorityMask) && spec.stepLegal ts aFb) = true
    · rw [if_pos hLeg]
      let env := mkStepIncomingReceipt19 sys s curT (w.receipts curT)
      let checked := GroupF19.processIncomingReceipt19
        (fun st payload => applyObligationStepState19 st obRest aFb payload)
        s (sys.authExpiryOf sInit.1) env
      by_cases hChk : checked.1 = true
      · rw [if_pos hChk]
        unfold addStepCost19 prependTraceEvent19
        dsimp only
        have hNextFit : (pubLog ++ [(aFb, env.payload)]).length + obRest.length ≤ sys.arch.stepsK := by
          rw [length_append_singleton_local19]
          omega
        have hSub := ih checked.2 (spec.transition ts aFb env.payload)
          (curT + 1) (pubLog ++ [(aFb, env.payload)]) hNextFit
        dsimp only [checked, spec, aFb, env] at hSub
        unfold fbSuffixCostUB19 at hSub
        unfold leCostVec19 CostVec19.add at hSub ⊢
        dsimp only at hSub ⊢
        omega
      · rw [if_neg hChk]
        unfold mkPostDispatchBindingHalt19 leCostVec19 CostVec19.add
        dsimp only
        omega
    · rw [if_neg hLeg]
      unfold mkFallbackAbortRun19 BoundUnifiedSystem19.fallbackSingleStepFullUB19
        leCostVec19 CostVec19.add
      dsimp only
      omega

/-- Inductive step-by-step operational cost upper-bound lemma for `runPrimarySteps19`:
    bounds dynamically billed `.primarySuccess` trajectories by `primOnlySuffixCostUB19` and all
    fallback / repair / abort trajectories by `anyPrimaryRunSuffixCostUB19`. -/
private theorem runPrimarySteps19_costUB {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) :
    ∀ (remObls : List Nat) (s : State19 f) (ts : TaskState)
      (curT : Nat) (pubLog : List (Nat × Int)) (lastOutArr : Array Int),
      NonTermExecState19 sInit s remObls .primary →
      pubLog.length = curT →
      (∀ k, k < pubLog.length → (pubLog[k]?).map Prod.snd = some (w.receipts k)) →
      pubLog.length + remObls.length ≤ sys.arch.stepsK →
      let r := runPrimarySteps19 sys w sInit remObls s ts curT pubLog lastOutArr
      (r.record.outcome = .primarySuccess →
        leCostVec19 r.record.incurredCost (primOnlySuffixCostUB19 sys remObls.length)) ∧
      leCostVec19 r.record.incurredCost (anyPrimaryRunSuffixCostUB19 sys remObls.length) := by
  intro remObls
  induction remObls with
  | nil =>
    intro s ts curT pubLog lastOutArr hSt hLen hAt hFit
    simp only [List.length, Nat.add_zero] at hFit ⊢
    have hTermLe := terminalReplayCertCost19_mono sys hFit
    unfold runPrimarySteps19
    let sPrimTerm := finalizeTerminalState19 s 9 []
    let artCand := stampFormalArtifact19 sInit (sys.buildArtifactOf sPrimTerm ts pubLog lastOutArr)
    by_cases hAcc : derivedTerminalAccept19 sys sInit sPrimTerm pubLog artCand = true
    · rw [if_pos hAcc]
      refine ⟨fun _ => ?_, ?_⟩
      · unfold leCostVec19 at hTermLe
        unfold primOnlySuffixCostUB19 leCostVec19 CostVec19.add
        dsimp only at hTermLe ⊢
        omega
      · unfold leCostVec19 at hTermLe
        unfold anyPrimaryRunSuffixCostUB19 primOnlySuffixCostUB19 fbSuffixCostUB19
          leCostVec19 CostVec19.add
        dsimp only at hTermLe ⊢
        omega
    · rw [if_neg hAcc]
      obtain ⟨_hSw, hFbSt⟩ := guarded_fallbackSwitch_local19 hSt 2
      have hNoPrim := (runFallbackSteps19_invariants sys w sInit []
        (latchFallbackState19 s) ts curT pubLog hFbSt hLen hAt).2.2.2.1
      have hFbCost := runFallbackSteps19_costUB sys w sInit []
        (latchFallbackState19 s) ts curT pubLog (by dsimp only [List.length]; omega)
      simp only [List.length] at hFbCost
      unfold addStepCost19 latchPreDispatchFallback19 prependTraceEvent19
      dsimp only
      refine ⟨fun hP => False.elim (hNoPrim hP), ?_⟩
      unfold leCostVec19 at hTermLe
      unfold fbSuffixCostUB19 leCostVec19 CostVec19.add CostVec19.scale at hFbCost
      unfold anyPrimaryRunSuffixCostUB19 primOnlySuffixCostUB19 fbSuffixCostUB19
        leCostVec19 CostVec19.add CostVec19.scale
      dsimp only at hTermLe hFbCost ⊢
      omega
  | cons ob obRest ih =>
    intro s ts curT pubLog _prevOutArr hSt hLen hAt hFit
    simp only [List.length_cons] at hFit ⊢
    unfold runPrimarySteps19
    have hPrimSucc : primOnlySuffixCostUB19 sys (obRest.length + 1) =
        CostVec19.add
          (CostVec19.add sys.primarySingleStepFullUB19
            (CostVec19.scale obRest.length sys.primarySingleStepFullUB19))
          (sys.terminalReplayCertCost19 sys.arch.stepsK) := by
      unfold primOnlySuffixCostUB19
      rw [costVecScale_succ_eq19]
    have hFbGrow :
        leCostVec19 (fbSuffixCostUB19 sys obRest.length)
          (fbSuffixCostUB19 sys (obRest.length + 1)) :=
      fbSuffixCostUB19_mono sys (by omega)
    have hPreCost : ∀ rc : Nat,
        let r := addStepCost19 sys.primaryAttemptStepCost19
          (latchPreDispatchFallback19 sys w sInit rc (ob :: obRest) s ts curT pubLog)
        (r.record.outcome = .primarySuccess →
          leCostVec19 r.record.incurredCost (primOnlySuffixCostUB19 sys (obRest.length + 1))) ∧
        leCostVec19 r.record.incurredCost (anyPrimaryRunSuffixCostUB19 sys (obRest.length + 1)) := by
      intro rc
      dsimp only
      obtain ⟨_hSw, hFbSt⟩ := guarded_fallbackSwitch_local19 hSt rc
      have hNoPrim := (runFallbackSteps19_invariants sys w sInit (ob :: obRest)
        (latchFallbackState19 s) ts curT pubLog hFbSt hLen hAt).2.2.2.1
      have hFbCost := runFallbackSteps19_costUB sys w sInit (ob :: obRest)
        (latchFallbackState19 s) ts curT pubLog (by simp only [List.length_cons]; exact hFit)
      simp only [List.length_cons] at hFbCost
      unfold addStepCost19 latchPreDispatchFallback19 prependTraceEvent19
      dsimp only
      refine ⟨fun hP => False.elim (hNoPrim hP), ?_⟩
      unfold anyPrimaryRunSuffixCostUB19
      rw [hPrimSucc]
      unfold leCostVec19 at hFbCost
      unfold BoundUnifiedSystem19.primarySingleStepFullUB19
        leCostVec19 CostVec19.add
      dsimp only at hFbCost ⊢
      omega
    cases hArr : derivedCheckedArrayOutAt19 sys sInit.1 pubLog with
    | none =>
      dsimp only
      exact hPreCost 4
    | some outArr =>
      dsimp only
      by_cases hHeads : allActionHeadsInBounds19 sys outArr = true
      · rw [if_pos hHeads]
        cases hMenu : derivedLegalMenuAt19 sys sInit.1 ts with
        | nil =>
          dsimp only
          exact hPreCost 3
        | cons a0 aRest =>
          dsimp only
          let spec := sys.trueTaskSpecOf sInit.1
          let aCand := argmaxMenu19 (derivedHeadScore19 sys outArr) a0 aRest
          let env := mkStepIncomingReceipt19 sys s curT (w.receipts curT)
          let checked := GroupF19.processIncomingReceipt19
            (fun st payload => applyObligationStepState19 st obRest aCand payload)
            s (sys.authExpiryOf sInit.1) env
          by_cases hChk : checked.1 = true
          · rw [if_pos hChk]
            obtain ⟨_hValid, hNextEq⟩ := processIncomingReceipt19_true_eq
              (fun st payload => applyObligationStepState19 st obRest aCand payload)
              s (sys.authExpiryOf sInit.1) env hChk
            change checked.2 = applyObligationStepState19 s obRest aCand (w.receipts curT) at hNextEq
            obtain ⟨_hGuardStep, hNextSt⟩ :=
              guarded_obligationStep_local19 hSt (sys.actionRegOf aCand) aCand (w.receipts curT)
            rw [← hNextEq] at hNextSt
            let pubLogNext := pubLog ++ [(aCand, w.receipts curT)]
            have hLenNext : pubLogNext.length = curT + 1 := by
              dsimp only [pubLogNext]
              rw [length_append_singleton_local19, hLen]
            have hAtNext :
                ∀ k, k < pubLogNext.length →
                  (pubLogNext[k]?).map Prod.snd = some (w.receipts k) := by
              intro k hk
              rw [hLenNext] at hk
              by_cases hLt : k < curT
              · have hLtL : k < pubLog.length := by omega
                dsimp only [pubLogNext]
                rw [getElem?_append_left_local19 pubLog [(aCand, w.receipts curT)] hLtL]
                exact hAt k hLtL
              · have hEq : k = pubLog.length := by omega
                dsimp only [pubLogNext]
                rw [hEq, getElem?_append_self_local19 pubLog (aCand, w.receipts curT)]
                dsimp only [Option.map]
                rw [hLen]
            have hNextFit : pubLogNext.length + obRest.length ≤ sys.arch.stepsK := by omega
            by_cases hAdm : decide (env.payload ∈ spec.admissibleReceipts) = true
            · rw [if_pos hAdm]
              have hSub := ih checked.2 (spec.transition ts aCand (w.receipts curT))
                (curT + 1) pubLogNext outArr hNextSt hLenNext hAtNext hNextFit
              rcases hSub with ⟨hSubPrim, hSubAny⟩
              unfold addStepCost19 prependTraceEvent19
              dsimp only
              refine ⟨?_, ?_⟩
              · intro hP
                have hSubP := hSubPrim hP
                rw [hPrimSucc]
                unfold primOnlySuffixCostUB19 at hSubP
                unfold leCostVec19 CostVec19.add at hSubP ⊢
                dsimp only [checked, spec, aCand, env, pubLogNext] at hSubP
                dsimp only [mkStepIncomingReceipt19] at hSubP ⊢
                dsimp only at hSubP ⊢
                omega
              · unfold anyPrimaryRunSuffixCostUB19 at hSubAny ⊢
                rw [hPrimSucc]
                unfold primOnlySuffixCostUB19 at hSubAny
                unfold fbSuffixCostUB19 at hSubAny hFbGrow ⊢
                unfold leCostVec19 CostVec19.add at hSubAny hFbGrow ⊢
                dsimp only [checked, spec, aCand, env, pubLogNext] at hSubAny
                dsimp only [mkStepIncomingReceipt19] at hSubAny ⊢
                dsimp only at hSubAny hFbGrow ⊢
                omega
            · rw [if_neg hAdm]
              unfold latchPostReceiptFaultFallback19
              by_cases hRepPos : 0 < checked.2.2.repairRemaining
              · rw [if_pos hRepPos]
                obtain ⟨_hRepGuard, hRepSt⟩ := guarded_internalRepair_local19 hNextSt hRepPos 7
                obtain ⟨_hSwGuard, hFbSt⟩ := guarded_fallbackSwitch_local19 hRepSt 7
                have hNoPrim := (runFallbackSteps19_invariants sys w sInit obRest
                  (latchFallbackState19 (consumeRepairBudgetState19 checked.2))
                  (spec.transition ts aCand (w.receipts curT)) (curT + 1) pubLogNext
                  hFbSt hLenNext hAtNext).2.2.2.1
                have hFbCost := runFallbackSteps19_costUB sys w sInit obRest
                  (latchFallbackState19 (consumeRepairBudgetState19 checked.2))
                  (spec.transition ts aCand (w.receipts curT)) (curT + 1) pubLogNext hNextFit
                unfold addStepCost19 prependTraceEvent19
                dsimp only
                refine ⟨fun hP => False.elim (hNoPrim hP), ?_⟩
                unfold anyPrimaryRunSuffixCostUB19
                rw [hPrimSucc]
                unfold fbSuffixCostUB19 at hFbCost hFbGrow ⊢
                unfold leCostVec19 CostVec19.add at hFbCost hFbGrow ⊢
                dsimp only [checked, spec, aCand, env, pubLogNext] at hFbCost
                dsimp only [mkStepIncomingReceipt19] at hFbCost ⊢
                dsimp only at hFbCost hFbGrow ⊢
                omega
              · rw [if_neg hRepPos]
                obtain ⟨_hSwGuard, hFbSt⟩ := guarded_fallbackSwitch_local19 hNextSt 7
                have hNoPrim := (runFallbackSteps19_invariants sys w sInit obRest
                  (latchFallbackState19 checked.2)
                  (spec.transition ts aCand (w.receipts curT)) (curT + 1) pubLogNext
                  hFbSt hLenNext hAtNext).2.2.2.1
                have hFbCost := runFallbackSteps19_costUB sys w sInit obRest
                  (latchFallbackState19 checked.2)
                  (spec.transition ts aCand (w.receipts curT)) (curT + 1) pubLogNext hNextFit
                unfold addStepCost19 prependTraceEvent19
                dsimp only
                refine ⟨fun hP => False.elim (hNoPrim hP), ?_⟩
                unfold anyPrimaryRunSuffixCostUB19
                rw [hPrimSucc]
                unfold fbSuffixCostUB19 at hFbCost hFbGrow ⊢
                unfold leCostVec19 CostVec19.add at hFbCost hFbGrow ⊢
                dsimp only [checked, spec, aCand, env, pubLogNext] at hFbCost
                dsimp only [mkStepIncomingReceipt19] at hFbCost ⊢
                dsimp only at hFbCost hFbGrow ⊢
                omega
          · rw [if_neg hChk]
            unfold prependTraceEvent19 mkPostDispatchBindingHalt19
            dsimp only
            refine ⟨(fun hP => by cases hP), ?_⟩
            unfold anyPrimaryRunSuffixCostUB19
            rw [hPrimSucc]
            unfold leCostVec19 CostVec19.add
            dsimp only
            omega
      · rw [if_neg hHeads]
        exact hPreCost 5

private theorem runFallbackSteps19_curT_le_consumed {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) :
    ∀ (remObls : List Nat) (s : State19 f) (ts : TaskState)
      (curT : Nat) (pubLog : List (Nat × Int)),
      curT ≤ (runFallbackSteps19 sys w sInit remObls s ts curT pubLog).receiptsConsumed := by
  intro remObls
  induction remObls with
  | nil =>
    intro s ts curT pubLog
    unfold runFallbackSteps19
    dsimp only
    split
    · exact Nat.le_refl _
    · exact Nat.le_refl _
  | cons _ obRest ih =>
    intro s ts curT pubLog
    unfold runFallbackSteps19
    dsimp only
    let spec := sys.trueTaskSpecOf sInit.1
    let aFb := sys.nativeSolver19 sInit.1 ts pubLog
    let env := mkStepIncomingReceipt19 sys s curT (w.receipts curT)
    let checked := GroupF19.processIncomingReceipt19
      (fun st payload => applyObligationStepState19 st obRest aFb payload)
      s (sys.authExpiryOf sInit.1) env
    split
    · split
      · have hSub := ih checked.2 (spec.transition ts aFb env.payload)
          (curT + 1) (pubLog ++ [(aFb, env.payload)])
        unfold addStepCost19 prependTraceEvent19
        dsimp only
        exact Nat.le_trans (Nat.le_succ curT) hSub
      · unfold mkPostDispatchBindingHalt19
        dsimp only
        omega
    · exact Nat.le_refl _

private theorem runPrimarySteps19_curT_le_consumed {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) :
    ∀ (remObls : List Nat) (s : State19 f) (ts : TaskState)
      (curT : Nat) (pubLog : List (Nat × Int)) (lastOutArr : Array Int),
      curT ≤ (runPrimarySteps19 sys w sInit remObls s ts curT pubLog lastOutArr).receiptsConsumed := by
  intro remObls
  induction remObls with
  | nil =>
    intro s ts curT pubLog lastOutArr
    unfold runPrimarySteps19
    dsimp only
    split
    · exact Nat.le_refl _
    · unfold addStepCost19 latchPreDispatchFallback19 prependTraceEvent19
      dsimp only
      exact runFallbackSteps19_curT_le_consumed sys w sInit [] _ _ curT pubLog
  | cons ob obRest ih =>
    intro s ts curT pubLog _prevOutArr
    unfold runPrimarySteps19
    cases derivedCheckedArrayOutAt19 sys sInit.1 pubLog with
    | none =>
      dsimp only
      unfold addStepCost19 latchPreDispatchFallback19 prependTraceEvent19
      dsimp only
      exact runFallbackSteps19_curT_le_consumed sys w sInit (ob :: obRest) _ _ curT pubLog
    | some outArr =>
      dsimp only
      split
      · cases derivedLegalMenuAt19 sys sInit.1 ts with
        | nil =>
          dsimp only
          unfold addStepCost19 latchPreDispatchFallback19 prependTraceEvent19
          dsimp only
          exact runFallbackSteps19_curT_le_consumed sys w sInit (ob :: obRest) _ _ curT pubLog
        | cons a0 aRest =>
          dsimp only
          let spec := sys.trueTaskSpecOf sInit.1
          let aCand := argmaxMenu19 (derivedHeadScore19 sys outArr) a0 aRest
          let env := mkStepIncomingReceipt19 sys s curT (w.receipts curT)
          let checked := GroupF19.processIncomingReceipt19
            (fun st payload => applyObligationStepState19 st obRest aCand payload)
            s (sys.authExpiryOf sInit.1) env
          let tsNext := spec.transition ts aCand env.payload
          let pubLogNext := pubLog ++ [(aCand, env.payload)]
          split
          · split
            · have hSub := ih checked.2 tsNext (curT + 1) pubLogNext outArr
              unfold addStepCost19 prependTraceEvent19
              dsimp only
              exact Nat.le_trans (Nat.le_succ curT) hSub
            · unfold addStepCost19 prependTraceEvent19 latchPostReceiptFaultFallback19
              dsimp only
              split
              · unfold addStepCost19 prependTraceEvent19
                dsimp only
                have hSub := runFallbackSteps19_curT_le_consumed sys w sInit obRest
                  (latchFallbackState19 (consumeRepairBudgetState19 checked.2))
                  tsNext (curT + 1) pubLogNext
                exact Nat.le_trans (Nat.le_succ curT) hSub
              · unfold prependTraceEvent19
                dsimp only
                have hSub := runFallbackSteps19_curT_le_consumed sys w sInit obRest
                  (latchFallbackState19 checked.2)
                  tsNext (curT + 1) pubLogNext
                exact Nat.le_trans (Nat.le_succ curT) hSub
          · unfold prependTraceEvent19 mkPostDispatchBindingHalt19
            dsimp only
            omega
      · unfold addStepCost19 latchPreDispatchFallback19 prependTraceEvent19
        dsimp only
        exact runFallbackSteps19_curT_le_consumed sys w sInit (ob :: obRest) _ _ curT pubLog

private theorem runFallbackSteps19_prefixNonClairvoyant {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w1 w2 : World19 f) (sInit : State19 f) :
    ∀ (remObls : List Nat) (s : State19 f) (ts : TaskState)
      (curT : Nat) (pubLog : List (Nat × Int)),
      (∀ t, t < (runFallbackSteps19 sys w1 sInit remObls s ts curT pubLog).receiptsConsumed →
        w1.receipts t = w2.receipts t) →
      runFallbackSteps19 sys w1 sInit remObls s ts curT pubLog =
        runFallbackSteps19 sys w2 sInit remObls s ts curT pubLog := by
  intro remObls
  induction remObls with
  | nil =>
    intro _ _ _ _ _
    rfl
  | cons ob obRest ih =>
    intro s ts curT pubLog hPast
    unfold runFallbackSteps19
    dsimp only
    by_cases hLeg : (decide (sys.nativeSolver19 sInit.1 ts pubLog ∈ sInit.2.authorityMask) &&
        (sys.trueTaskSpecOf sInit.1).stepLegal ts (sys.nativeSolver19 sInit.1 ts pubLog)) = true
    · rw [if_pos hLeg, if_pos hLeg]
      let aFb := sys.nativeSolver19 sInit.1 ts pubLog
      let env1 := mkStepIncomingReceipt19 sys s curT (w1.receipts curT)
      let chk1 := GroupF19.processIncomingReceipt19
        (fun st payload => applyObligationStepState19 st obRest aFb payload)
        s (sys.authExpiryOf sInit.1) env1
      have hCurLt :
          curT < (if chk1.1 = true then
            addStepCost19 sys.fallbackSingleStepFullUB19
              (prependTraceEvent19 (.obligationStep (sys.actionRegOf aFb) env1.payload)
                (runFallbackSteps19 sys w1 sInit obRest chk1.2
                  ((sys.trueTaskSpecOf sInit.1).transition ts aFb env1.payload)
                  (curT + 1) (pubLog ++ [(aFb, env1.payload)])))
          else
            mkPostDispatchBindingHalt19 sys s (ob :: obRest) sys.fallbackSingleStepFullUB19
              curT aFb env1.payload pubLog).receiptsConsumed := by
        by_cases hC : chk1.1 = true
        · rw [if_pos hC]
          unfold addStepCost19 prependTraceEvent19
          dsimp only
          have hSubLe := runFallbackSteps19_curT_le_consumed sys w1 sInit obRest chk1.2
            ((sys.trueTaskSpecOf sInit.1).transition ts aFb env1.payload)
            (curT + 1) (pubLog ++ [(aFb, env1.payload)])
          omega
        · rw [if_neg hC]
          unfold mkPostDispatchBindingHalt19
          dsimp only
          omega
      have hPastSimp :
          ∀ t, t < (if chk1.1 = true then
            addStepCost19 sys.fallbackSingleStepFullUB19
              (prependTraceEvent19 (.obligationStep (sys.actionRegOf aFb) env1.payload)
                (runFallbackSteps19 sys w1 sInit obRest chk1.2
                  ((sys.trueTaskSpecOf sInit.1).transition ts aFb env1.payload)
                  (curT + 1) (pubLog ++ [(aFb, env1.payload)])))
          else
            mkPostDispatchBindingHalt19 sys s (ob :: obRest) sys.fallbackSingleStepFullUB19
              curT aFb env1.payload pubLog).receiptsConsumed →
          w1.receipts t = w2.receipts t := by
        intro t ht
        apply hPast t
        unfold runFallbackSteps19
        dsimp only
        rw [if_pos hLeg]
        exact ht
      have hRcptEq : w1.receipts curT = w2.receipts curT := hPastSimp curT hCurLt
      rw [← hRcptEq]
      by_cases hC : chk1.1 = true
      · change (if chk1.1 = true then _ else _) = (if chk1.1 = true then _ else _)
        rw [if_pos hC, if_pos hC]
        apply congrArg (addStepCost19 _)
        apply congrArg (prependTraceEvent19 _)
        apply ih
        intro t ht
        apply hPastSimp t
        rw [if_pos hC]
        exact ht
      · change (if chk1.1 = true then _ else _) = (if chk1.1 = true then _ else _)
        rw [if_neg hC, if_neg hC]
    · rw [if_neg hLeg, if_neg hLeg]

private theorem runPrimarySteps19_prefixNonClairvoyant {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w1 w2 : World19 f) (sInit : State19 f) :
    ∀ (remObls : List Nat) (s : State19 f) (ts : TaskState)
      (curT : Nat) (pubLog : List (Nat × Int)) (lastOutArr : Array Int),
      (∀ t, t < (runPrimarySteps19 sys w1 sInit remObls s ts curT pubLog lastOutArr).receiptsConsumed →
        w1.receipts t = w2.receipts t) →
      runPrimarySteps19 sys w1 sInit remObls s ts curT pubLog lastOutArr =
        runPrimarySteps19 sys w2 sInit remObls s ts curT pubLog lastOutArr := by
  intro remObls
  induction remObls with
  | nil =>
    intro s ts curT pubLog lastOutArr hPast
    unfold runPrimarySteps19
    dsimp only
    by_cases hAcc :
        derivedTerminalAccept19 sys sInit (finalizeTerminalState19 s 9 []) pubLog
          (stampFormalArtifact19 sInit
            (sys.buildArtifactOf (finalizeTerminalState19 s 9 []) ts pubLog lastOutArr)) = true
    · rw [if_pos hAcc, if_pos hAcc]
    · rw [if_neg hAcc, if_neg hAcc]
      apply congrArg (addStepCost19 _)
      unfold latchPreDispatchFallback19
      apply congrArg (prependTraceEvent19 _)
      apply runFallbackSteps19_prefixNonClairvoyant
      intro t ht
      apply hPast t
      unfold runPrimarySteps19
      dsimp only
      rw [if_neg hAcc]
      exact ht
  | cons ob obRest ih =>
    intro s ts curT pubLog lastOutArr hPast
    unfold runPrimarySteps19
    cases hArr : derivedCheckedArrayOutAt19 sys sInit.1 pubLog with
    | none =>
      dsimp only
      apply congrArg (addStepCost19 _)
      unfold latchPreDispatchFallback19
      apply congrArg (prependTraceEvent19 _)
      apply runFallbackSteps19_prefixNonClairvoyant
      intro t ht
      apply hPast t
      unfold runPrimarySteps19
      rw [hArr]
      exact ht
    | some outArr =>
      dsimp only
      by_cases hHeads : allActionHeadsInBounds19 sys outArr = true
      · rw [if_pos hHeads, if_pos hHeads]
        cases hMenu : derivedLegalMenuAt19 sys sInit.1 ts with
        | nil =>
          dsimp only
          apply congrArg (addStepCost19 _)
          unfold latchPreDispatchFallback19
          apply congrArg (prependTraceEvent19 _)
          apply runFallbackSteps19_prefixNonClairvoyant
          intro t ht
          apply hPast t
          unfold runPrimarySteps19
          rw [hArr]
          dsimp only
          rw [if_pos hHeads, hMenu]
          exact ht
        | cons a0 aRest =>
          dsimp only
          let spec := sys.trueTaskSpecOf sInit.1
          let aCand := argmaxMenu19 (derivedHeadScore19 sys outArr) a0 aRest
          let env1 := mkStepIncomingReceipt19 sys s curT (w1.receipts curT)
          let chk1 := GroupF19.processIncomingReceipt19
            (fun st payload => applyObligationStepState19 st obRest aCand payload)
            s (sys.authExpiryOf sInit.1) env1
          have hBranchPast :
              ∀ t, t < (if chk1.1 = true then
                if decide (env1.payload ∈ spec.admissibleReceipts) = true then
                  addStepCost19 sys.primarySingleStepFullUB19
                    (prependTraceEvent19 (.obligationStep (sys.actionRegOf aCand) env1.payload)
                      (runPrimarySteps19 sys w1 sInit obRest chk1.2
                        (spec.transition ts aCand env1.payload)
                        (curT + 1) (pubLog ++ [(aCand, env1.payload)]) outArr))
                else
                  addStepCost19 sys.primarySingleStepFullUB19
                    (prependTraceEvent19 (.obligationStep (sys.actionRegOf aCand) env1.payload)
                      (latchPostReceiptFaultFallback19 sys w1 sInit 7 obRest chk1.2
                        (spec.transition ts aCand env1.payload)
                        (curT + 1) (pubLog ++ [(aCand, env1.payload)])))
              else
                prependTraceEvent19 (.fallbackSwitch 6)
                  (mkPostDispatchBindingHalt19 sys (latchFallbackState19 s) (ob :: obRest)
                    sys.primarySingleStepFullUB19 curT aCand env1.payload pubLog)).receiptsConsumed →
              w1.receipts t = w2.receipts t := by
            intro t ht
            apply hPast t
            unfold runPrimarySteps19
            rw [hArr]
            dsimp only
            rw [if_pos hHeads, hMenu]
            exact ht
          have hCurLt :
              curT < (if chk1.1 = true then
                if decide (env1.payload ∈ spec.admissibleReceipts) = true then
                  addStepCost19 sys.primarySingleStepFullUB19
                    (prependTraceEvent19 (.obligationStep (sys.actionRegOf aCand) env1.payload)
                      (runPrimarySteps19 sys w1 sInit obRest chk1.2
                        (spec.transition ts aCand env1.payload)
                        (curT + 1) (pubLog ++ [(aCand, env1.payload)]) outArr))
                else
                  addStepCost19 sys.primarySingleStepFullUB19
                    (prependTraceEvent19 (.obligationStep (sys.actionRegOf aCand) env1.payload)
                      (latchPostReceiptFaultFallback19 sys w1 sInit 7 obRest chk1.2
                        (spec.transition ts aCand env1.payload)
                        (curT + 1) (pubLog ++ [(aCand, env1.payload)])))
              else
                prependTraceEvent19 (.fallbackSwitch 6)
                  (mkPostDispatchBindingHalt19 sys (latchFallbackState19 s) (ob :: obRest)
                    sys.primarySingleStepFullUB19 curT aCand env1.payload pubLog)).receiptsConsumed := by
            by_cases hC : chk1.1 = true
            · rw [if_pos hC]
              by_cases hAdm : decide (env1.payload ∈ spec.admissibleReceipts) = true
              · rw [if_pos hAdm]
                unfold addStepCost19 prependTraceEvent19
                dsimp only
                have hSubLe := runPrimarySteps19_curT_le_consumed sys w1 sInit obRest chk1.2
                  (spec.transition ts aCand env1.payload)
                  (curT + 1) (pubLog ++ [(aCand, env1.payload)]) outArr
                omega
              · rw [if_neg hAdm]
                unfold addStepCost19 prependTraceEvent19 latchPostReceiptFaultFallback19
                dsimp only
                by_cases hRep : 0 < chk1.2.2.repairRemaining
                · rw [if_pos hRep]
                  unfold addStepCost19 prependTraceEvent19
                  dsimp only
                  have hSubLe := runFallbackSteps19_curT_le_consumed sys w1 sInit obRest
                    (latchFallbackState19 (consumeRepairBudgetState19 chk1.2))
                    (spec.transition ts aCand env1.payload)
                    (curT + 1) (pubLog ++ [(aCand, env1.payload)])
                  omega
                · rw [if_neg hRep]
                  unfold prependTraceEvent19
                  dsimp only
                  have hSubLe := runFallbackSteps19_curT_le_consumed sys w1 sInit obRest
                    (latchFallbackState19 chk1.2)
                    (spec.transition ts aCand env1.payload)
                    (curT + 1) (pubLog ++ [(aCand, env1.payload)])
                  omega
            · rw [if_neg hC]
              unfold prependTraceEvent19 mkPostDispatchBindingHalt19
              dsimp only
              omega
          have hRcptEq : w1.receipts curT = w2.receipts curT := hBranchPast curT hCurLt
          rw [← hRcptEq]
          by_cases hC : chk1.1 = true
          · change (if chk1.1 = true then _ else _) = (if chk1.1 = true then _ else _)
            rw [if_pos hC, if_pos hC]
            by_cases hAdm : decide (env1.payload ∈ spec.admissibleReceipts) = true
            · rw [if_pos hAdm, if_pos hAdm]
              apply congrArg (addStepCost19 _)
              apply congrArg (prependTraceEvent19 _)
              apply ih
              intro t ht
              apply hBranchPast t
              rw [if_pos hC, if_pos hAdm]
              exact ht
            · rw [if_neg hAdm, if_neg hAdm]
              apply congrArg (addStepCost19 _)
              apply congrArg (prependTraceEvent19 _)
              unfold latchPostReceiptFaultFallback19
              by_cases hRep : 0 < chk1.2.2.repairRemaining
              · rw [if_pos hRep, if_pos hRep]
                apply congrArg (addStepCost19 _)
                apply congrArg (prependTraceEvent19 _)
                apply congrArg (prependTraceEvent19 _)
                apply runFallbackSteps19_prefixNonClairvoyant
                intro t ht
                apply hBranchPast t
                rw [if_pos hC, if_neg hAdm]
                unfold addStepCost19 prependTraceEvent19 latchPostReceiptFaultFallback19
                rw [if_pos hRep]
                exact ht
              · rw [if_neg hRep, if_neg hRep]
                apply congrArg (prependTraceEvent19 _)
                apply runFallbackSteps19_prefixNonClairvoyant
                intro t ht
                apply hBranchPast t
                rw [if_pos hC, if_neg hAdm]
                unfold addStepCost19 prependTraceEvent19 latchPostReceiptFaultFallback19
                rw [if_neg hRep]
                exact ht
          · change (if chk1.1 = true then _ else _) = (if chk1.1 = true then _ else _)
            rw [if_neg hC, if_neg hC]
      · rw [if_neg hHeads, if_neg hHeads]
        apply congrArg (addStepCost19 _)
        unfold latchPreDispatchFallback19
        apply congrArg (prependTraceEvent19 _)
        apply runFallbackSteps19_prefixNonClairvoyant
        intro t ht
        apply hPast t
        unfold runPrimarySteps19
        rw [hArr]
        dsimp only
        rw [if_neg hHeads]
        exact ht

private theorem runBoundSystem19_of_determined {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (w : World19 f)
    (facts : List (Nat × Int)) (claims : List ClaimDebt19)
    (hDet : derivedDetStatus19 sys w.xObs = .determined facts claims) :
    runBoundSystem19 sys w =
      let s0 := derivedInitState19 sys w.xObs
      addStepCost19 (CostVec19.add sys.baseSharedCaseCost19 sys.intakeAndDetStepCost19)
        (runPrimarySteps19 sys w s0 s0.2.openObligations s0
          (sys.initTaskStateOf w.xObs) 0 [] #[]) := by
  unfold runBoundSystem19
  dsimp only
  have hs0 : (derivedInitState19 sys w.xObs).2.determination = .determined facts claims := hDet
  rw [hs0]
  rfl

private theorem runBoundSystem19_of_escalateHold {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (w : World19 f)
    (checklist : List Nat) (code : Nat)
    (hRoute : GroupF19.stage3Route19 (derivedDetStatus19 sys w.xObs) none =
      .escalateHumanHold checklist code) :
    runBoundSystem19 sys w =
      let s0 := derivedInitState19 sys w.xObs
      { record :=
          { outcome          := .lawfulHoldOrReview
            terminalState    := finalizeTerminalState19 s0 10 checklist
            releasedArtifact := none
            workChecklist    := checklist
            incurredCost     := sys.holdInspectionCost19
            traceEvents      := [.phaseAdvance none none] }
        executedLog          := []
        unverifiedDispatches := []
        receiptsConsumed     := 0 } := by
  unfold runBoundSystem19
  dsimp only
  have hs0 : (derivedInitState19 sys w.xObs).2.determination = derivedDetStatus19 sys w.xObs := rfl
  rw [hs0, hRoute]

/-- Universal `GroupF19.CertifiedRunContract19`, causal prefix non-clairvoyance, fresh receipt
    cursor alignment, offline replay soundness, and post-dispatch receipt-binding fault retention
    theorem for `runBoundSystem19 sys w`. -/
private theorem runBoundSystem19_multiStepExecutionLaw {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (w : World19 f) :
    let r := runBoundSystem19 sys w
    let s0 := derivedInitState19 sys w.xObs
    GroupF19.ValidTrajectory19 s0 r.record.traceEvents r.record.terminalState ∧
    r.record.terminalState.2.phase.isTerminal = true ∧
    GroupF19.countRepairs19 r.record.traceEvents ≤ 1 ∧
    (GroupF19.traceEnteredFallback19 r.record.traceEvents = true →
      r.record.terminalState.2.mode = .fallback ∧
      r.record.outcome ≠ .primarySuccess) ∧
    (∀ k, k < r.executedLog.length →
      (r.executedLog[k]?).map Prod.snd = some (w.receipts k)) ∧
    (∀ w2 : World19 f,
      w.xObs = w2.xObs →
      (∀ t, t < r.receiptsConsumed → w.receipts t = w2.receipts t) →
      runBoundSystem19 sys w = runBoundSystem19 sys w2) ∧
    (r.unverifiedDispatches ≠ [] →
      r.record.outcome = .faultOrBudgetAbort ∧
      r.record.releasedArtifact = none ∧
      r.record.workChecklist ≠ [] ∧
      r.record.terminalState.2.openObligations ≠ [] ∧
      ∀ entry ∈ r.unverifiedDispatches, (entry.2.1, entry.2.2) ∈ r.executedLog) ∧
    (r.record.outcome.isBusinessSuccess = true →
      r.record.terminalState.2.openObligations = [] ∧
      r.executedLog ≠ [] ∧
      ∃ tsFinal : TaskState,
        replayTaskLog19 (sys.trueTaskSpecOf w.xObs) (sys.authorityMaskOf w.xObs)
          (sys.initTaskStateOf w.xObs) r.executedLog = some tsFinal ∧
        (sys.trueTaskSpecOf w.xObs).terminalGoal tsFinal = true) := by
  dsimp only
  let s0 := derivedInitState19 sys w.xObs
  let r := runBoundSystem19 sys w
  have hs0St : NonTermExecState19 s0 s0 s0.2.openObligations .primary :=
    ⟨rfl, rfl, rfl, rfl, rfl,
      by dsimp only [s0, derivedInitState19]; omega,
      by dsimp only [s0, derivedInitState19]; omega,
      rfl, rfl⟩
  have hNonClair :
      ∀ w2 : World19 f,
        w.xObs = w2.xObs →
        (∀ t, t < r.receiptsConsumed → w.receipts t = w2.receipts t) →
        runBoundSystem19 sys w = runBoundSystem19 sys w2 := by
    intro w2 hObs hPast
    dsimp only [r] at hPast
    unfold runBoundSystem19 at hPast ⊢
    dsimp only at hPast ⊢
    rw [← hObs]
    cases hRoute : GroupF19.stage3Route19 (derivedInitState19 sys w.xObs).2.determination none with
    | escalateHumanHold checklist code =>
      rfl
    | proceedDetermined facts claims =>
      rw [hRoute] at hPast
      dsimp only [addStepCost19] at hPast
      apply congrArg (addStepCost19 _)
      exact runPrimarySteps19_prefixNonClairvoyant sys w w2 (derivedInitState19 sys w.xObs)
        (derivedInitState19 sys w.xObs).2.openObligations (derivedInitState19 sys w.xObs)
        (sys.initTaskStateOf w.xObs) 0 [] #[] hPast
    | invokeAuthorizedSkillGapStep keys actId =>
      rw [hRoute] at hPast
      dsimp only [addStepCost19] at hPast
      apply congrArg (addStepCost19 _)
      exact runPrimarySteps19_prefixNonClairvoyant sys w w2 (derivedInitState19 sys w.xObs)
        (derivedInitState19 sys w.xObs).2.openObligations (derivedInitState19 sys w.xObs)
        (sys.initTaskStateOf w.xObs) 0 [] #[] hPast
  let certProp : BoundCaseRun19 f → Prop := fun r0 =>
    GroupF19.CertifiedRunContract19 s0
      (fun _ sEnd art => derivedTerminalAccept19 sys s0 sEnd r0.executedLog art)
      (derivedSpecPermitsHold19 sys w.xObs)
      (decide (r0.record.outcome ≠ .faultOrBudgetAbort))
      r0.record ∧
    (∀ k, k < r0.executedLog.length →
      (r0.executedLog[k]?).map Prod.snd = some (w.receipts k)) ∧
    (r0.unverifiedDispatches ≠ [] →
      r0.record.outcome = .faultOrBudgetAbort ∧
      r0.record.releasedArtifact = none ∧
      r0.record.workChecklist ≠ [] ∧
      r0.record.terminalState.2.openObligations ≠ [] ∧
      ∀ entry ∈ r0.unverifiedDispatches, (entry.2.1, entry.2.2) ∈ r0.executedLog)
  have hCertAndAt : certProp r := by
    dsimp only [r]
    cases hD : derivedDetStatus19 sys w.xObs with
    | determined facts claims =>
      rw [runBoundSystem19_of_determined sys w facts claims hD]
      dsimp only [certProp, addStepCost19]
      have hInv := runPrimarySteps19_invariants sys w s0 s0.2.openObligations s0
        (sys.initTaskStateOf w.xObs) 0 [] #[] hs0St rfl (fun _ hk => by cases hk)
      rcases hInv with ⟨hTraj, hTerm, hNoHold, _hCur, hLogAt, hUnvS, hPrS, hFbS, hAbS⟩
      refine ⟨?_, hLogAt, hUnvS⟩
      refine
        { validTrace    := hTraj
          terminalPhase := hTerm
          primSound     := fun hP => by
            obtain ⟨hM, art, hRel, hAcc⟩ := hPrS hP
            obtain ⟨hRole, hMat, hVer, _, _, _⟩ :=
              derivedTerminalAccept19_unpack sys s0 _ _ art hAcc
            exact ⟨hM, art, hRel, hRole, hMat, hVer, hAcc⟩
          fbSound       := fun hF => by
            obtain ⟨hM, art, hRel, hAcc⟩ := hFbS hF
            obtain ⟨hRole, hMat, hVer, _, _, _⟩ :=
              derivedTerminalAccept19_unpack sys s0 _ _ art hAcc
            exact ⟨hM, art, hRel, hRole, hMat, hVer, hAcc⟩
          holdGate      := fun hH => False.elim (hNoHold hH)
          abortGate     := fun hA =>
            ⟨hAbS hA, Bool.eq_false_iff.mpr (fun ht => (of_decide_eq_true ht) hA)⟩ }
    | missingRequired keys =>
      have hPerm : derivedSpecPermitsHold19 sys w.xObs = true := by
        unfold derivedSpecPermitsHold19; rw [hD]
      have hRoute : GroupF19.stage3Route19 (derivedDetStatus19 sys w.xObs) none =
          .escalateHumanHold keys 1 := by
        rw [hD]; rfl
      rw [runBoundSystem19_of_escalateHold sys w keys 1 hRoute]
      dsimp only [certProp]
      obtain ⟨hTraj, hTerm⟩ := guarded_finalizeTerminal_local19 hs0St 10 keys
      refine ⟨?_, (fun _ hk => by cases hk), fun hUnv => False.elim (hUnv rfl)⟩
      exact
        { validTrace    := hTraj
          terminalPhase := hTerm
          primSound     := fun hP => by cases hP
          fbSound       := fun hF => by cases hF
          holdGate      := fun _ => ⟨rfl, hPerm⟩
          abortGate     := fun hA => by cases hA }
    | conflictUnresolved k e1 e2 =>
      have hPerm : derivedSpecPermitsHold19 sys w.xObs = true := by
        unfold derivedSpecPermitsHold19; rw [hD]
      have hRoute : GroupF19.stage3Route19 (derivedDetStatus19 sys w.xObs) none =
          .escalateHumanHold [k] 2 := by
        rw [hD]; rfl
      rw [runBoundSystem19_of_escalateHold sys w [k] 2 hRoute]
      dsimp only [certProp]
      obtain ⟨hTraj, hTerm⟩ := guarded_finalizeTerminal_local19 hs0St 10 [k]
      refine ⟨?_, (fun _ hk => by cases hk), fun hUnv => False.elim (hUnv rfl)⟩
      exact
        { validTrace    := hTraj
          terminalPhase := hTerm
          primSound     := fun hP => by cases hP
          fbSound       := fun hF => by cases hF
          holdGate      := fun _ => ⟨rfl, hPerm⟩
          abortGate     := fun hA => by cases hA }
    | openExtensionHold rawCode =>
      have hPerm : derivedSpecPermitsHold19 sys w.xObs = true := by
        unfold derivedSpecPermitsHold19; rw [hD]
      have hRoute : GroupF19.stage3Route19 (derivedDetStatus19 sys w.xObs) none =
          .escalateHumanHold [rawCode] 3 := by
        rw [hD]; rfl
      rw [runBoundSystem19_of_escalateHold sys w [rawCode] 3 hRoute]
      dsimp only [certProp]
      obtain ⟨hTraj, hTerm⟩ := guarded_finalizeTerminal_local19 hs0St 10 [rawCode]
      refine ⟨?_, (fun _ hk => by cases hk), fun hUnv => False.elim (hUnv rfl)⟩
      exact
        { validTrace    := hTraj
          terminalPhase := hTerm
          primSound     := fun hP => by cases hP
          fbSound       := fun hF => by cases hF
          holdGate      := fun _ => ⟨rfl, hPerm⟩
          abortGate     := fun hA => by cases hA }
    | temporalInapplicable ct ef =>
      have hPerm : derivedSpecPermitsHold19 sys w.xObs = true := by
        unfold derivedSpecPermitsHold19; rw [hD]
      have hRoute : GroupF19.stage3Route19 (derivedDetStatus19 sys w.xObs) none =
          .escalateHumanHold [] 4 := by
        rw [hD]; rfl
      rw [runBoundSystem19_of_escalateHold sys w [] 4 hRoute]
      dsimp only [certProp]
      obtain ⟨hTraj, hTerm⟩ := guarded_finalizeTerminal_local19 hs0St 10 []
      refine ⟨?_, (fun _ hk => by cases hk), fun hUnv => False.elim (hUnv rfl)⟩
      exact
        { validTrace    := hTraj
          terminalPhase := hTerm
          primSound     := fun hP => by cases hP
          fbSound       := fun hF => by cases hF
          holdGate      := fun _ => ⟨rfl, hPerm⟩
          abortGate     := fun hA => by cases hA }
  dsimp only [certProp] at hCertAndAt
  rcases hCertAndAt with ⟨hCert, hLogAt, hUnvS⟩
  have hRepLeOne : GroupF19.countRepairs19 r.record.traceEvents ≤ 1 :=
    GroupF19.atMostOneRepairAcrossEntireRun19 hCert.validTrace rfl
  have hLatch :
      GroupF19.traceEnteredFallback19 r.record.traceEvents = true →
      r.record.terminalState.2.mode = .fallback ∧
      r.record.outcome ≠ .primarySuccess := by
    intro hEntered
    have hFbMono := GroupF19.fallbackLatchMonotone hCert (Or.inr hEntered)
    exact ⟨hFbMono.1, hFbMono.2.1⟩
  have hBizReplay :
      r.record.outcome.isBusinessSuccess = true →
      r.record.terminalState.2.openObligations = [] ∧
      r.executedLog ≠ [] ∧
      ∃ tsFinal : TaskState,
        replayTaskLog19 (sys.trueTaskSpecOf w.xObs) (sys.authorityMaskOf w.xObs)
          (sys.initTaskStateOf w.xObs) r.executedLog = some tsFinal ∧
        (sys.trueTaskSpecOf w.xObs).terminalGoal tsFinal = true := by
    intro hBiz
    cases hOut : r.record.outcome with
    | primarySuccess =>
      obtain ⟨_, art, _, _, _, _, hAcc⟩ := hCert.primSound hOut
      obtain ⟨_, _, _, hOblEmpty, hLogNe, tsFinal, hRep, hGoal⟩ :=
        derivedTerminalAccept19_unpack sys s0 r.record.terminalState r.executedLog art hAcc
      exact ⟨hOblEmpty, hLogNe, tsFinal, hRep, hGoal⟩
    | fallbackSuccess =>
      obtain ⟨_, art, _, _, _, _, hAcc⟩ := hCert.fbSound hOut
      obtain ⟨_, _, _, hOblEmpty, hLogNe, tsFinal, hRep, hGoal⟩ :=
        derivedTerminalAccept19_unpack sys s0 r.record.terminalState r.executedLog art hAcc
      exact ⟨hOblEmpty, hLogNe, tsFinal, hRep, hGoal⟩
    | lawfulHoldOrReview =>
      rw [hOut] at hBiz; cases hBiz
    | faultOrBudgetAbort =>
      rw [hOut] at hBiz; cases hBiz
  exact ⟨hCert.validTrace, hCert.terminalPhase, hRepLeOne, hLatch,
    hLogAt, hNonClair, hUnvS, hBizReplay⟩

/-- Per-step in-box checked DAG evaluation and viable-action score-margin specification at
    current `(ts, pubLog, remAfter)`. -/
def StepInBoxMargin19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (inp : Clocked.Input f) (ts : TaskState)
    (pubLog : List (Nat × Int)) (remAfter : Nat) : Prop :=
  inBitRange19 (derivedCutRepAt19 sys inp pubLog) = true ∧
  (∃ outArr : Array Int,
    evalMultiArrayChecked19 sys.sharedDAG19 (derivedCutRepAt19 sys inp pubLog).coords.toArray =
      some outArr ∧
    (derivedCutRepAt19 sys inp pubLog).coords.toArray.size = sys.arch.numInputs ∧
    allActionHeadsInBounds19 sys outArr = true ∧
    (∀ act ∈ derivedLegalMenuAt19 sys inp ts,
      iabs (derivedHeadScore19 sys outArr act - sys.muArchAtOf inp pubLog act) ≤
        GroupB19.layerErrorBudget19 sys.layerSens sys.layerDeltas)) ∧
  derivedLegalMenuAt19 sys inp ts ≠ [] ∧
  (∀ b ∈ derivedLegalMenuAt19 sys inp ts,
    b ∉ derivedViableMenuAt19 sys inp ts remAfter →
    ∃ a ∈ derivedViableMenuAt19 sys inp ts remAfter,
      sys.deltaMargin ≤ sys.muStarAtOf inp ts pubLog a - sys.muStarAtOf inp ts pubLog b) ∧
  (∀ act ∈ derivedLegalMenuAt19 sys inp ts,
    iabs (sys.muArchAtOf inp pubLog act - sys.muStarAtOf inp ts pubLog act) ≤ sys.epsUnreal)

/-- Inductive multi-step primary solvability specification over remaining obligations `remObls`. -/
def PrimaryStepsSucceed19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) :
    List Nat → State19 f → TaskState → Nat → List (Nat × Int) → Array Int → Prop
  | [], s, ts, _curT, pubLog, lastOutArr =>
    let sPrimTerm := finalizeTerminalState19 s 9 []
    let artCand := stampFormalArtifact19 sInit (sys.buildArtifactOf sPrimTerm ts pubLog lastOutArr)
    derivedTerminalAccept19 sys sInit sPrimTerm pubLog artCand = true
  | _ :: obRest, s, ts, curT, pubLog, _prevOutArr =>
    StepInBoxMargin19 sys sInit.1 ts pubLog obRest.length ∧
    GroupF19.receiptBindingValid19 s (sys.authExpiryOf sInit.1)
      (mkStepIncomingReceipt19 sys s curT (w.receipts curT)) = true ∧
    w.receipts curT ∈ (sys.trueTaskSpecOf sInit.1).admissibleReceipts ∧
    ∀ (outArr : Array Int),
      derivedCheckedArrayOutAt19 sys sInit.1 pubLog = some outArr →
      ∀ aCand ∈ derivedViableMenuAt19 sys sInit.1 ts obRest.length,
        let rcpt := w.receipts curT
        let sNext := applyObligationStepState19 s obRest aCand rcpt
        let tsNext := (sys.trueTaskSpecOf sInit.1).transition ts aCand rcpt
        let pubLogNext := pubLog ++ [(aCand, rcpt)]
        PrimaryStepsSucceed19 sys w sInit obRest sNext tsNext (curT + 1) pubLogNext outArr

/-- Constructive multi-step fallback recovery specification over remaining obligations `remObls`. -/
def FallbackStepsSucceed19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) :
    List Nat → State19 f → TaskState → Nat → List (Nat × Int) → Prop
  | [], s, ts, _curT, pubLog =>
    let sFbTerm := finalizeTerminalState19 s 9 []
    let artFb := stampFormalArtifact19 sInit (sys.buildArtifactOf sFbTerm ts pubLog #[])
    derivedTerminalAccept19 sys sInit sFbTerm pubLog artFb = true
  | _ :: obRest, s, ts, curT, pubLog =>
    let spec := sys.trueTaskSpecOf sInit.1
    let aFb := sys.nativeSolver19 sInit.1 ts pubLog
    aFb ∈ sInit.2.authorityMask ∧
    spec.stepLegal ts aFb = true ∧
    GroupF19.receiptBindingValid19 s (sys.authExpiryOf sInit.1)
      (mkStepIncomingReceipt19 sys s curT (w.receipts curT)) = true ∧
    FallbackStepsSucceed19 sys w sInit obRest
      (applyObligationStepState19 s obRest aFb (w.receipts curT))
      (spec.transition ts aFb (w.receipts curT))
      (curT + 1)
      (pubLog ++ [(aFb, w.receipts curT)])

/-- Constructive primary-or-stateful-fallback recoverability specification over `remObls`
    covering both pre-dispatch fallback and post-action receipt-fault recovery (`rcpt ∉ admissibleReceipts`). -/
def PrimaryOrFallbackSucceeds19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) :
    List Nat → State19 f → TaskState → Nat → List (Nat × Int) → Array Int → Prop
  | [], s, ts, curT, pubLog, lastOutArr =>
    derivedTerminalAccept19 sys sInit (finalizeTerminalState19 s 9 []) pubLog
      (stampFormalArtifact19 sInit
        (sys.buildArtifactOf (finalizeTerminalState19 s 9 []) ts pubLog lastOutArr)) = true ∨
    FallbackStepsSucceed19 sys w sInit [] (latchFallbackState19 s) ts curT pubLog
  | ob :: obRest, s, ts, curT, pubLog, _prevOutArr =>
    ((derivedCheckedArrayOutAt19 sys sInit.1 pubLog = none ∨
      ∃ outArr, derivedCheckedArrayOutAt19 sys sInit.1 pubLog = some outArr ∧
        (allActionHeadsInBounds19 sys outArr = false ∨
         derivedLegalMenuAt19 sys sInit.1 ts = [])) ∧
     FallbackStepsSucceed19 sys w sInit (ob :: obRest) (latchFallbackState19 s) ts curT pubLog) ∨
    (∃ (outArr : Array Int) (a0 : Nat) (aRest : List Nat),
      derivedCheckedArrayOutAt19 sys sInit.1 pubLog = some outArr ∧
      allActionHeadsInBounds19 sys outArr = true ∧
      derivedLegalMenuAt19 sys sInit.1 ts = a0 :: aRest ∧
      GroupF19.receiptBindingValid19 s (sys.authExpiryOf sInit.1)
        (mkStepIncomingReceipt19 sys s curT (w.receipts curT)) = true ∧
      let aCand := argmaxMenu19 (derivedHeadScore19 sys outArr) a0 aRest
      let rcpt := w.receipts curT
      let sNext := applyObligationStepState19 s obRest aCand rcpt
      let tsNext := (sys.trueTaskSpecOf sInit.1).transition ts aCand rcpt
      let pubLogNext := pubLog ++ [(aCand, rcpt)]
      if decide (rcpt ∈ (sys.trueTaskSpecOf sInit.1).admissibleReceipts) then
        PrimaryOrFallbackSucceeds19 sys w sInit obRest sNext tsNext (curT + 1) pubLogNext outArr
      else
        let sAfterRep := if 0 < sNext.2.repairRemaining then
          consumeRepairBudgetState19 sNext else sNext
        FallbackStepsSucceed19 sys w sInit obRest (latchFallbackState19 sAfterRep)
          tsNext (curT + 1) pubLogNext)

/-- Multi-step solvable in-box case predicate: normative determination succeeds, non-empty
    procedural obligations fit `sys.arch.stepsK`, and `PrimaryStepsSucceed19` holds across
    all steps of `s0.2.openObligations`. -/
def SolvableInBoxCase19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (w : World19 f) : Prop :=
  let s0 := derivedInitState19 sys w.xObs
  (∃ facts claims, derivedDetStatus19 sys w.xObs = .determined facts claims) ∧
  0 < s0.2.openObligations.length ∧
  s0.2.openObligations.length ≤ sys.arch.stepsK ∧
  PrimaryStepsSucceed19 sys w s0 s0.2.openObligations s0
    (sys.initTaskStateOf w.xObs) 0 [] #[]

/-- Undetermined lawful-hold case predicate: `determine19` refuses `.determined` due to missing
    required evidence, equal-rank conflict, open-enum unknown extension, or temporal exclusion. -/
def UndeterminedHoldCase19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (w : World19 f) : Prop :=
  ∀ facts claims, derivedDetStatus19 sys w.xObs ≠ .determined facts claims

/-- Determined fallback-recoverable case predicate: normative determination succeeds, obligations
    fit `sys.arch.stepsK`, and either primary succeeds directly or stateful fallback recovery
    (pre-dispatch or post-receipt-fault) completes via `FallbackStepsSucceed19`. -/
def FallbackRecoverableCase19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (w : World19 f) : Prop :=
  let s0 := derivedInitState19 sys w.xObs
  (∃ facts claims, derivedDetStatus19 sys w.xObs = .determined facts claims) ∧
  s0.2.openObligations.length ≤ sys.arch.stepsK ∧
  PrimaryOrFallbackSucceeds19 sys w s0 s0.2.openObligations s0
    (sys.initTaskStateOf w.xObs) 0 [] #[]

private theorem primaryStepsSucceed19_executes {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f)
    (hAuthInit : sInit.2.authorityMask = sys.authorityMaskOf sInit.1)
    (hSafeBudget :
      2 * (sys.epsUnreal + GroupB19.layerErrorBudget19 sys.layerSens sys.layerDeltas) <
        sys.deltaMargin) :
    ∀ (remObls : List Nat) (s : State19 f) (ts : TaskState)
      (curT : Nat) (pubLog : List (Nat × Int)) (lastOutArr : Array Int),
      PrimaryStepsSucceed19 sys w sInit remObls s ts curT pubLog lastOutArr →
      (∀ pair ∈ pubLog, pair.1 ∈ sInit.2.authorityMask) →
      let r := runPrimarySteps19 sys w sInit remObls s ts curT pubLog lastOutArr
      r.record.outcome = .primarySuccess ∧
      r.executedLog.length = pubLog.length + remObls.length ∧
      r.record.terminalState.2.openObligations = [] ∧
      (∀ act ∈ r.executedActions, act ∈ sInit.2.authorityMask) ∧
      ∃ tsFinal : TaskState,
        replayTaskLog19 (sys.trueTaskSpecOf sInit.1) sInit.2.authorityMask
          (sys.initTaskStateOf sInit.1) r.executedLog = some tsFinal ∧
        (sys.trueTaskSpecOf sInit.1).terminalGoal tsFinal = true := by
  intro remObls
  induction remObls with
  | nil =>
    intro s ts curT pubLog lastOutArr hSpec hLogAuth
    dsimp only [PrimaryStepsSucceed19] at hSpec
    dsimp only
    unfold runPrimarySteps19
    rw [if_pos hSpec]
    obtain ⟨_, _, _, hOblEmpty, _, tsFinal, hRep, hGoal⟩ :=
      derivedTerminalAccept19_unpack sys sInit (finalizeTerminalState19 s 9 []) pubLog _ hSpec
    have hActsAuth :
        ∀ act ∈ (pubLog.map Prod.fst), act ∈ sInit.2.authorityMask := by
      intro act hMem
      obtain ⟨pair, hInLog, rfl⟩ := List.mem_map.mp hMem
      exact hLogAuth pair hInLog
    exact ⟨rfl, by simp, hOblEmpty, hActsAuth, tsFinal, hRep, hGoal⟩
  | cons ob obRest ih =>
    intro s ts curT pubLog _prevOutArr hSpec hLogAuth
    rcases hSpec with ⟨hStepBox, hBindValid, hRcptAdm, hCont⟩
    rcases hStepBox with ⟨hBit, ⟨outArr, hArr, _hSize, hHeadsIn, hDagErr⟩,
      hMenuNe, hMargin, hUnreal⟩
    have hCheckedOut : derivedCheckedArrayOutAt19 sys sInit.1 pubLog = some outArr := by
      unfold derivedCheckedArrayOutAt19
      dsimp only
      rw [if_pos hBit, hArr]
    cases hMenuEq : derivedLegalMenuAt19 sys sInit.1 ts with
    | nil =>
      exact False.elim (hMenuNe hMenuEq)
    | cons a0 aRest =>
      let aCand := argmaxMenu19 (derivedHeadScore19 sys outArr) a0 aRest
      have hArg := argmaxMenu19_mem_and_max (derivedHeadScore19 sys outArr) a0 aRest
      have hCandInLegal : aCand ∈ derivedLegalMenuAt19 sys sInit.1 ts := by
        rw [hMenuEq]
        exact hArg.1
      have hCandMax :
          ∀ v ∈ derivedLegalMenuAt19 sys sInit.1 ts,
            derivedHeadScore19 sys outArr v ≤ derivedHeadScore19 sys outArr aCand := by
        intro v hv
        rw [hMenuEq] at hv
        exact hArg.2 v hv
      have hViableSub :
          ∀ a ∈ derivedViableMenuAt19 sys sInit.1 ts obRest.length,
            a ∈ derivedLegalMenuAt19 sys sInit.1 ts :=
        fun a ha => (List.mem_filter.mp ha).1
      have hCandViable : aCand ∈ derivedViableMenuAt19 sys sInit.1 ts obRest.length :=
        (GroupB19.layerwiseErrorBudgetDecisionStability19
          (derivedLegalMenuAt19 sys sInit.1 ts)
          (derivedViableMenuAt19 sys sInit.1 ts obRest.length) hViableSub
          (sys.muStarAtOf sInit.1 ts pubLog)
          (sys.muArchAtOf sInit.1 pubLog)
          (derivedHeadScore19 sys outArr)
          sys.epsUnreal sys.deltaMargin sys.layerSens sys.layerDeltas
          hMargin hUnreal hDagErr hSafeBudget).2 aCand hCandInLegal hCandMax
      have hLegalFilt := (List.mem_filter.mp hCandInLegal).2
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hLegalFilt
      have hCandAuth : aCand ∈ sInit.2.authorityMask := by
        rw [hAuthInit]
        exact hLegalFilt.1
      have hNextSpec := hCont outArr hCheckedOut aCand hCandViable
      let pubLogNext := pubLog ++ [(aCand, w.receipts curT)]
      have hNextAuth : ∀ pair ∈ pubLogNext, pair.1 ∈ sInit.2.authorityMask := by
        intro pair hMem
        rcases List.mem_append.mp hMem with hOld | hNew
        · exact hLogAuth pair hOld
        · rcases List.mem_cons.mp hNew with rfl | hNil
          · exact hCandAuth
          · cases hNil
      have hProc := processIncomingReceipt19_of_valid
        (fun st payload => applyObligationStepState19 st obRest aCand payload)
        s (sys.authExpiryOf sInit.1) (mkStepIncomingReceipt19 sys s curT (w.receipts curT))
        hBindValid
      have hAdmDec :
          decide (w.receipts curT ∈ (sys.trueTaskSpecOf sInit.1).admissibleReceipts) = true :=
        decide_eq_true_eq.mpr hRcptAdm
      have hSub := ih
        (applyObligationStepState19 s obRest aCand (w.receipts curT))
        ((sys.trueTaskSpecOf sInit.1).transition ts aCand (w.receipts curT))
        (curT + 1) pubLogNext outArr hNextSpec hNextAuth
      have hStepEq :
          runPrimarySteps19 sys w sInit (ob :: obRest) s ts curT pubLog _prevOutArr =
            addStepCost19 sys.primarySingleStepFullUB19
              (prependTraceEvent19
                (.obligationStep (sys.actionRegOf aCand) (w.receipts curT))
                (runPrimarySteps19 sys w sInit obRest
                  (applyObligationStepState19 s obRest aCand (w.receipts curT))
                  ((sys.trueTaskSpecOf sInit.1).transition ts aCand (w.receipts curT))
                  (curT + 1) pubLogNext outArr)) := by
        conv => lhs; unfold runPrimarySteps19
        rw [hCheckedOut]
        dsimp only
        rw [if_pos hHeadsIn, hMenuEq]
        dsimp only
        have hChk1 :
            (GroupF19.processIncomingReceipt19
              (fun st payload => applyObligationStepState19 st obRest aCand payload)
              s (sys.authExpiryOf sInit.1)
              (mkStepIncomingReceipt19 sys s curT (w.receipts curT))).1 = true := by
          rw [hProc]
        have hChk2 :
            (GroupF19.processIncomingReceipt19
              (fun st payload => applyObligationStepState19 st obRest aCand payload)
              s (sys.authExpiryOf sInit.1)
              (mkStepIncomingReceipt19 sys s curT (w.receipts curT))).2 =
            applyObligationStepState19 s obRest aCand (w.receipts curT) := by
          rw [hProc]; rfl
        have hAdmEnv :
            decide ((mkStepIncomingReceipt19 sys s curT (w.receipts curT)).payload ∈
              (sys.trueTaskSpecOf sInit.1).admissibleReceipts) = true := hAdmDec
        rw [if_pos hChk1, hChk2, if_pos hAdmEnv]
        rfl
      dsimp only
      rw [hStepEq]
      unfold addStepCost19 prependTraceEvent19
      dsimp only
      rcases hSub with ⟨hOut, hLenEq, hOblEmpty, hActsAuth, tsFinal, hRep, hGoal⟩
      have hLenStep : pubLogNext.length + obRest.length =
          pubLog.length + (ob :: obRest).length := by
        dsimp only [pubLogNext]
        rw [length_append_singleton_local19, List.length_cons]
        omega
      rw [hLenStep] at hLenEq
      exact ⟨hOut, hLenEq, hOblEmpty, hActsAuth, tsFinal, hRep, hGoal⟩

/-- Core Multi-Step Breakpoint-1 & Breakpoint-2 Closure Lemma:
    On every `SolvableInBoxCase19 sys w` when `2 * (epsUnreal + layerErrorBudget19) < deltaMargin`,
    `runBoundSystem19 sys w` executes the full multi-step causal obligation queue in `.primarySuccess`,
    discharges all `openObligations`, satisfies offline multi-step `replayTaskLog19` reaching
    `terminalGoal = true`, and satisfies `leCostVec19 incurredCost sys.primaryCaseCostUB19`. -/
private theorem solvableInBoxCase_executes_viable_primary19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (w : World19 f)
    (hSolv : SolvableInBoxCase19 sys w)
    (hSafeBudget :
      2 * (sys.epsUnreal + GroupB19.layerErrorBudget19 sys.layerSens sys.layerDeltas) <
        sys.deltaMargin) :
    ∃ (outArr0 : Array Int) (tsFinal : TaskState),
      derivedCheckedArrayOut19 sys w.xObs = some outArr0 ∧
      (derivedCutRep19 sys w.xObs).coords.toArray.size = sys.arch.numInputs ∧
      WellFormedDAG19 sys.arch.numInputs sys.sharedDAG19 = true ∧
      AllNodesInDomainBox19 sys.sharedDAG19 (derivedCutRep19 sys w.xObs).coords = true ∧
      outArr0.toList = evalMulti19 sys.sharedDAG19 (derivedCutRep19 sys w.xObs).coords ∧
      (runBoundSystem19 sys w).executedLog.length =
        (sys.initObligationsOf w.xObs).length ∧
      (runBoundSystem19 sys w).executedLog.length ≤ sys.arch.stepsK ∧
      (runBoundSystem19 sys w).record.terminalState.2.openObligations = [] ∧
      (∀ act ∈ (runBoundSystem19 sys w).executedActions,
        act ∈ sys.authorityMaskOf w.xObs) ∧
      replayTaskLog19 (sys.trueTaskSpecOf w.xObs) (sys.authorityMaskOf w.xObs)
        (sys.initTaskStateOf w.xObs) (runBoundSystem19 sys w).executedLog = some tsFinal ∧
      (sys.trueTaskSpecOf w.xObs).terminalGoal tsFinal = true ∧
      (runBoundSystem19 sys w).record.outcome = .primarySuccess ∧
      leCostVec19 (runBoundSystem19 sys w).record.incurredCost sys.primaryCaseCostUB19 ∧
      derivedSpecPermitsHold19 sys w.xObs = false := by
  let s0 := derivedInitState19 sys w.xObs
  obtain ⟨⟨facts, claims, hDet⟩, hOblPos, hOblLeK, hPrimSpec⟩ := hSolv
  have hNoHold : derivedSpecPermitsHold19 sys w.xObs = false := by
    unfold derivedSpecPermitsHold19
    rw [hDet]
  have hs0St : NonTermExecState19 s0 s0 s0.2.openObligations .primary :=
    ⟨rfl, rfl, rfl, rfl, rfl,
      by dsimp only [s0, derivedInitState19]; omega,
      by dsimp only [s0, derivedInitState19]; omega,
      rfl, rfl⟩
  have hStep0Info :
      ∃ outArr0 : Array Int,
        derivedCheckedArrayOut19 sys w.xObs = some outArr0 ∧
        (derivedCutRep19 sys w.xObs).coords.toArray.size = sys.arch.numInputs ∧
        WellFormedDAG19 sys.arch.numInputs sys.sharedDAG19 = true ∧
        AllNodesInDomainBox19 sys.sharedDAG19 (derivedCutRep19 sys w.xObs).coords = true ∧
        outArr0.toList = evalMulti19 sys.sharedDAG19 (derivedCutRep19 sys w.xObs).coords := by
    cases hOblEq : s0.2.openObligations with
    | nil =>
      rw [hOblEq] at hOblPos
      simp at hOblPos
    | cons ob0 obRest0 =>
      have hSpec0 := hPrimSpec
      rw [hOblEq] at hSpec0
      rcases hSpec0 with ⟨⟨hBit0, ⟨outArr0, hArr0, hSize0, _, _⟩, _, _, _⟩, _, _, _⟩
      have hChk0 : derivedCheckedArrayOut19 sys w.xObs = some outArr0 := by
        unfold derivedCheckedArrayOut19 derivedCheckedArrayOutAt19
        dsimp only [s0, derivedInitState19] at hBit0 hArr0
        dsimp only [derivedCutRepAt19] at hBit0 hArr0 ⊢
        rw [if_pos hBit0, hArr0]
      obtain ⟨hWF0, hBox0, hEv0⟩ := evalMultiArrayChecked19_sound hArr0
      rw [evalMultiArray19_toList_eq] at hEv0
      rw [hSize0] at hWF0
      have hToL : (derivedCutRep19 sys w.xObs).coords.toArray.toList =
          (derivedCutRep19 sys w.xObs).coords := by simp
      dsimp only [s0, derivedInitState19] at hSize0 hBox0 hEv0
      change (derivedCutRep19 sys w.xObs).coords.toArray.size = sys.arch.numInputs at hSize0
      change AllNodesInDomainBox19 sys.sharedDAG19
        (derivedCutRep19 sys w.xObs).coords.toArray.toList = true at hBox0
      change outArr0.toList =
        evalMulti19 sys.sharedDAG19 (derivedCutRep19 sys w.xObs).coords.toArray.toList at hEv0
      rw [hToL] at hBox0 hEv0
      exact ⟨outArr0, hChk0, hSize0, hWF0, hBox0, hEv0⟩
  obtain ⟨outArr0, hChk0, hSize0, hWF0, hBox0, hEv0⟩ := hStep0Info
  have hExec := primaryStepsSucceed19_executes sys w s0 rfl hSafeBudget
    s0.2.openObligations s0 (sys.initTaskStateOf w.xObs) 0 [] #[]
    hPrimSpec (fun _ hMem => by cases hMem)
  have hCostPair := runPrimarySteps19_costUB sys w s0
    s0.2.openObligations s0 (sys.initTaskStateOf w.xObs) 0 [] #[]
    hs0St rfl (fun _ hk => by simp at hk) (by dsimp only [List.length, s0]; omega)
  have hRunEq :
      runBoundSystem19 sys w =
        addStepCost19 (CostVec19.add sys.baseSharedCaseCost19 sys.intakeAndDetStepCost19)
          (runPrimarySteps19 sys w s0 s0.2.openObligations s0
            (sys.initTaskStateOf w.xObs) 0 [] #[]) := by
    unfold runBoundSystem19
    change (match GroupF19.stage3Route19 s0.2.determination none with
      | .escalateHumanHold _ _ => _
      | _ => _) = _
    have hs0Det : s0.2.determination = .determined facts claims := hDet
    rw [hs0Det]
    rfl
  rcases hExec with ⟨hOut, hLen, hOblEmpty, hActsAuth, tsFinal, hRep, hGoal⟩
  have hPrimSuffixLe :
      leCostVec19
        (runPrimarySteps19 sys w s0 s0.2.openObligations s0
          (sys.initTaskStateOf w.xObs) 0 [] #[]).record.incurredCost
        (primOnlySuffixCostUB19 sys sys.arch.stepsK) :=
    leCostVec19_trans (hCostPair.1 hOut) (primOnlySuffixCostUB19_mono sys hOblLeK)
  have hCostUB :
      leCostVec19 (runBoundSystem19 sys w).record.incurredCost sys.primaryCaseCostUB19 := by
    rw [hRunEq]
    unfold addStepCost19 BoundUnifiedSystem19.primaryCaseCostUB19
    dsimp only
    exact leCostVec19_add (leCostVec19_refl _) hPrimSuffixLe
  have hOutRun : (runBoundSystem19 sys w).record.outcome = .primarySuccess := by
    rw [hRunEq]; exact hOut
  have hLenRun : (runBoundSystem19 sys w).executedLog.length =
      (sys.initObligationsOf w.xObs).length := by
    rw [hRunEq]
    unfold addStepCost19
    dsimp only
    simp only [List.length, Nat.zero_add] at hLen
    exact hLen
  have hOblRun : (runBoundSystem19 sys w).record.terminalState.2.openObligations = [] := by
    rw [hRunEq]; exact hOblEmpty
  have hActsRun : ∀ act ∈ (runBoundSystem19 sys w).executedActions,
      act ∈ sys.authorityMaskOf w.xObs := by
    rw [hRunEq]; exact hActsAuth
  have hRepRun :
      replayTaskLog19 (sys.trueTaskSpecOf w.xObs) (sys.authorityMaskOf w.xObs)
        (sys.initTaskStateOf w.xObs) (runBoundSystem19 sys w).executedLog = some tsFinal := by
    rw [hRunEq]; exact hRep
  have hOblDef : s0.2.openObligations = sys.initObligationsOf w.xObs := rfl
  rw [hOblDef] at hOblLeK
  exact ⟨outArr0, tsFinal, hChk0, hSize0, hWF0, hBox0, hEv0,
    hLenRun, by omega, hOblRun, hActsRun, hRepRun, hGoal, hOutRun, hCostUB, hNoHold⟩

private theorem undeterminedHoldCase_routes_to_hold19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (w : World19 f)
    (hUndet : UndeterminedHoldCase19 sys w) :
    derivedSpecPermitsHold19 sys w.xObs = true ∧
    (runBoundSystem19 sys w).record.outcome = .lawfulHoldOrReview ∧
    (runBoundSystem19 sys w).record.releasedArtifact = none ∧
    (runBoundSystem19 sys w).executedLog = [] ∧
    (runBoundSystem19 sys w).record.incurredCost = sys.holdInspectionCost19 := by
  have hPerm : derivedSpecPermitsHold19 sys w.xObs = true := by
    unfold derivedSpecPermitsHold19
    cases hD : derivedDetStatus19 sys w.xObs with
    | determined facts claims =>
      exact False.elim (hUndet facts claims hD)
    | missingRequired _ => rfl
    | conflictUnresolved _ _ _ => rfl
    | openExtensionHold _ => rfl
    | temporalInapplicable _ _ => rfl
  cases hD : derivedDetStatus19 sys w.xObs with
  | determined facts claims =>
    exact False.elim (hUndet facts claims hD)
  | missingRequired keys =>
    have hRoute : GroupF19.stage3Route19 (derivedDetStatus19 sys w.xObs) none =
        .escalateHumanHold keys 1 := by
      rw [hD]; rfl
    rw [runBoundSystem19_of_escalateHold sys w keys 1 hRoute]
    exact ⟨hPerm, rfl, rfl, rfl, rfl⟩
  | conflictUnresolved k e1 e2 =>
    have hRoute : GroupF19.stage3Route19 (derivedDetStatus19 sys w.xObs) none =
        .escalateHumanHold [k] 2 := by
      rw [hD]; rfl
    rw [runBoundSystem19_of_escalateHold sys w [k] 2 hRoute]
    exact ⟨hPerm, rfl, rfl, rfl, rfl⟩
  | openExtensionHold rawCode =>
    have hRoute : GroupF19.stage3Route19 (derivedDetStatus19 sys w.xObs) none =
        .escalateHumanHold [rawCode] 3 := by
      rw [hD]; rfl
    rw [runBoundSystem19_of_escalateHold sys w [rawCode] 3 hRoute]
    exact ⟨hPerm, rfl, rfl, rfl, rfl⟩
  | temporalInapplicable ct ef =>
    have hRoute : GroupF19.stage3Route19 (derivedDetStatus19 sys w.xObs) none =
        .escalateHumanHold [] 4 := by
      rw [hD]; rfl
    rw [runBoundSystem19_of_escalateHold sys w [] 4 hRoute]
    exact ⟨hPerm, rfl, rfl, rfl, rfl⟩

private theorem fallbackStepsSucceed19_executes {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) :
    ∀ (remObls : List Nat) (s : State19 f) (ts : TaskState)
      (curT : Nat) (pubLog : List (Nat × Int)),
      FallbackStepsSucceed19 sys w sInit remObls s ts curT pubLog →
      (runFallbackSteps19 sys w sInit remObls s ts curT pubLog).record.outcome =
        .fallbackSuccess := by
  intro remObls
  induction remObls with
  | nil =>
    intro s ts curT pubLog hFb
    dsimp only [FallbackStepsSucceed19] at hFb
    unfold runFallbackSteps19
    rw [if_pos hFb]
  | cons _ obRest ih =>
    intro s ts curT pubLog hFb
    rcases hFb with ⟨hAuth, hStepLeg, hBindValid, hNext⟩
    unfold runFallbackSteps19
    have hGuard :
        (decide (sys.nativeSolver19 sInit.1 ts pubLog ∈ sInit.2.authorityMask) &&
         (sys.trueTaskSpecOf sInit.1).stepLegal ts
           (sys.nativeSolver19 sInit.1 ts pubLog)) = true := by
      rw [decide_eq_true_eq.mpr hAuth, hStepLeg]
      rfl
    rw [if_pos hGuard]
    dsimp only
    have hProc := processIncomingReceipt19_of_valid
      (fun st payload =>
        applyObligationStepState19 st obRest (sys.nativeSolver19 sInit.1 ts pubLog) payload)
      s (sys.authExpiryOf sInit.1) (mkStepIncomingReceipt19 sys s curT (w.receipts curT))
      hBindValid
    have hChk1 :
        (GroupF19.processIncomingReceipt19
          (fun st payload =>
            applyObligationStepState19 st obRest (sys.nativeSolver19 sInit.1 ts pubLog) payload)
          s (sys.authExpiryOf sInit.1)
          (mkStepIncomingReceipt19 sys s curT (w.receipts curT))).1 = true := by
      rw [hProc]
    have hChk2 :
        (GroupF19.processIncomingReceipt19
          (fun st payload =>
            applyObligationStepState19 st obRest (sys.nativeSolver19 sInit.1 ts pubLog) payload)
          s (sys.authExpiryOf sInit.1)
          (mkStepIncomingReceipt19 sys s curT (w.receipts curT))).2 =
        applyObligationStepState19 s obRest
          (sys.nativeSolver19 sInit.1 ts pubLog) (w.receipts curT) := by
      rw [hProc]; rfl
    rw [if_pos hChk1, hChk2]
    unfold addStepCost19 prependTraceEvent19
    dsimp only
    exact ih _ _ (curT + 1) _ hNext

private theorem primaryOrFallbackSucceeds19_executes {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (w : World19 f) (sInit : State19 f) :
    ∀ (remObls : List Nat) (s : State19 f) (ts : TaskState)
      (curT : Nat) (pubLog : List (Nat × Int)) (lastOutArr : Array Int),
      PrimaryOrFallbackSucceeds19 sys w sInit remObls s ts curT pubLog lastOutArr →
      (runPrimarySteps19 sys w sInit remObls s ts curT pubLog lastOutArr).record.outcome =
        .primarySuccess ∨
      (runPrimarySteps19 sys w sInit remObls s ts curT pubLog lastOutArr).record.outcome =
        .fallbackSuccess := by
  intro remObls
  induction remObls with
  | nil =>
    intro s ts curT pubLog lastOutArr hPF
    unfold runPrimarySteps19
    by_cases hAcc :
        derivedTerminalAccept19 sys sInit (finalizeTerminalState19 s 9 []) pubLog
          (stampFormalArtifact19 sInit
            (sys.buildArtifactOf (finalizeTerminalState19 s 9 []) ts pubLog lastOutArr)) = true
    · rw [if_pos hAcc]
      exact Or.inl rfl
    · rw [if_neg hAcc]
      rcases hPF with hPrimAcc | hFbSpec
      · exact False.elim (hAcc hPrimAcc)
      · unfold addStepCost19 latchPreDispatchFallback19 prependTraceEvent19
        dsimp only
        exact Or.inr (fallbackStepsSucceed19_executes sys w sInit []
          (latchFallbackState19 s) ts curT pubLog hFbSpec)
  | cons ob obRest ih =>
    intro s ts curT pubLog _prevOutArr hPF
    unfold runPrimarySteps19
    rcases hPF with ⟨hPreCond, hFbSpec⟩ | hStepBranch
    · rcases hPreCond with hNone | ⟨outArr, hSome, hHeadsOrNil⟩
      · rw [hNone]
        dsimp only
        unfold addStepCost19 latchPreDispatchFallback19 prependTraceEvent19
        dsimp only
        exact Or.inr (fallbackStepsSucceed19_executes sys w sInit (ob :: obRest)
          (latchFallbackState19 s) ts curT pubLog hFbSpec)
      · rw [hSome]
        dsimp only
        rcases hHeadsOrNil with hHeadsFalse | hMenuNil
        · rw [hHeadsFalse]
          unfold addStepCost19 latchPreDispatchFallback19 prependTraceEvent19
          dsimp only
          exact Or.inr (fallbackStepsSucceed19_executes sys w sInit (ob :: obRest)
            (latchFallbackState19 s) ts curT pubLog hFbSpec)
        · by_cases hH : allActionHeadsInBounds19 sys outArr = true
          · rw [if_pos hH, hMenuNil]
            dsimp only
            unfold addStepCost19 latchPreDispatchFallback19 prependTraceEvent19
            dsimp only
            exact Or.inr (fallbackStepsSucceed19_executes sys w sInit (ob :: obRest)
              (latchFallbackState19 s) ts curT pubLog hFbSpec)
          · rw [if_neg hH]
            unfold addStepCost19 latchPreDispatchFallback19 prependTraceEvent19
            dsimp only
            exact Or.inr (fallbackStepsSucceed19_executes sys w sInit (ob :: obRest)
              (latchFallbackState19 s) ts curT pubLog hFbSpec)
    · obtain ⟨outArr, a0, aRest, hSome, hHeads, hMenu, hBindValid, hCont⟩ := hStepBranch
      rw [hSome]
      dsimp only
      rw [if_pos hHeads, hMenu]
      dsimp only
      let aCand := argmaxMenu19 (derivedHeadScore19 sys outArr) a0 aRest
      have hProc := processIncomingReceipt19_of_valid
        (fun st payload => applyObligationStepState19 st obRest aCand payload)
        s (sys.authExpiryOf sInit.1) (mkStepIncomingReceipt19 sys s curT (w.receipts curT))
        hBindValid
      have hChk1 :
          (GroupF19.processIncomingReceipt19
            (fun st payload => applyObligationStepState19 st obRest aCand payload)
            s (sys.authExpiryOf sInit.1)
            (mkStepIncomingReceipt19 sys s curT (w.receipts curT))).1 = true := by
        rw [hProc]
      have hChk2 :
          (GroupF19.processIncomingReceipt19
            (fun st payload => applyObligationStepState19 st obRest aCand payload)
            s (sys.authExpiryOf sInit.1)
            (mkStepIncomingReceipt19 sys s curT (w.receipts curT))).2 =
          applyObligationStepState19 s obRest aCand (w.receipts curT) := by
        rw [hProc]; rfl
      rw [if_pos hChk1, hChk2]
      by_cases hAdm :
          decide (w.receipts curT ∈ (sys.trueTaskSpecOf sInit.1).admissibleReceipts) = true
      · rw [if_pos hAdm] at hCont
        have hAdmEnv :
            decide ((mkStepIncomingReceipt19 sys s curT (w.receipts curT)).payload ∈
              (sys.trueTaskSpecOf sInit.1).admissibleReceipts) = true := hAdm
        rw [if_pos hAdmEnv]
        unfold addStepCost19 prependTraceEvent19
        dsimp only
        exact ih _ _ (curT + 1) _ outArr hCont
      · rw [if_neg hAdm] at hCont
        have hAdmEnv :
            ¬ (decide ((mkStepIncomingReceipt19 sys s curT (w.receipts curT)).payload ∈
              (sys.trueTaskSpecOf sInit.1).admissibleReceipts) = true) := hAdm
        rw [if_neg hAdmEnv]
        unfold addStepCost19 prependTraceEvent19 latchPostReceiptFaultFallback19
        dsimp only at hCont ⊢
        by_cases hRep :
            0 < (applyObligationStepState19 s obRest aCand (w.receipts curT)).2.repairRemaining
        · rw [if_pos hRep] at hCont ⊢
          unfold addStepCost19 prependTraceEvent19
          dsimp only
          exact Or.inr (fallbackStepsSucceed19_executes sys w sInit obRest _ _ (curT + 1) _ hCont)
        · rw [if_neg hRep] at hCont ⊢
          unfold prependTraceEvent19
          dsimp only
          exact Or.inr (fallbackStepsSucceed19_executes sys w sInit obRest _ _ (curT + 1) _ hCont)

private theorem fallbackRecoverableCase_outcome_and_cost19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (w : World19 f)
    (hFbRec : FallbackRecoverableCase19 sys w) :
    derivedSpecPermitsHold19 sys w.xObs = false ∧
    ((runBoundSystem19 sys w).record.outcome = .primarySuccess ∨
     (runBoundSystem19 sys w).record.outcome = .fallbackSuccess) ∧
    ((runBoundSystem19 sys w).record.outcome = .primarySuccess →
      leCostVec19 (runBoundSystem19 sys w).record.incurredCost sys.primaryCaseCostUB19) ∧
    ((runBoundSystem19 sys w).record.outcome = .fallbackSuccess →
      leCostVec19 (runBoundSystem19 sys w).record.incurredCost sys.fallbackFullCaseCostUB19 ∧
      (runBoundSystem19 sys w).record.terminalState.2.mode = .fallback) := by
  let s0 := derivedInitState19 sys w.xObs
  obtain ⟨⟨facts, claims, hDet⟩, hOblLeK, hPF⟩ := hFbRec
  have hNoHold : derivedSpecPermitsHold19 sys w.xObs = false := by
    unfold derivedSpecPermitsHold19
    rw [hDet]
  have hs0St : NonTermExecState19 s0 s0 s0.2.openObligations .primary :=
    ⟨rfl, rfl, rfl, rfl, rfl,
      by dsimp only [s0, derivedInitState19]; omega,
      by dsimp only [s0, derivedInitState19]; omega,
      rfl, rfl⟩
  have hRunEq :
      runBoundSystem19 sys w =
        addStepCost19 (CostVec19.add sys.baseSharedCaseCost19 sys.intakeAndDetStepCost19)
          (runPrimarySteps19 sys w s0 s0.2.openObligations s0
            (sys.initTaskStateOf w.xObs) 0 [] #[]) := by
    unfold runBoundSystem19
    change (match GroupF19.stage3Route19 s0.2.determination none with
      | .escalateHumanHold _ _ => _
      | _ => _) = _
    have hs0Det : s0.2.determination = .determined facts claims := hDet
    rw [hs0Det]
    rfl
  have hOr := primaryOrFallbackSucceeds19_executes sys w s0
    s0.2.openObligations s0 (sys.initTaskStateOf w.xObs) 0 [] #[] hPF
  have hInv := runPrimarySteps19_invariants sys w s0
    s0.2.openObligations s0 (sys.initTaskStateOf w.xObs) 0 [] #[]
    hs0St rfl (fun _ hk => by simp at hk)
  have hCostPair := runPrimarySteps19_costUB sys w s0
    s0.2.openObligations s0 (sys.initTaskStateOf w.xObs) 0 [] #[]
    hs0St rfl (fun _ hk => by simp at hk) (by dsimp only [List.length, s0]; omega)
  rcases hInv with ⟨_, _, _, _, _, _, _, hFbS, _⟩
  refine ⟨hNoHold, ?_, ?_, ?_⟩
  · rw [hRunEq]; exact hOr
  · intro hP
    rw [hRunEq] at hP ⊢
    have hPrimLe := leCostVec19_trans (hCostPair.1 hP) (primOnlySuffixCostUB19_mono sys hOblLeK)
    unfold addStepCost19 BoundUnifiedSystem19.primaryCaseCostUB19
    dsimp only
    exact leCostVec19_add (leCostVec19_refl _) hPrimLe
  · intro hF
    rw [hRunEq] at hF ⊢
    have hAnyLe := leCostVec19_trans hCostPair.2 (anyPrimaryRunSuffixCostUB19_mono sys hOblLeK)
    refine ⟨?_, (hFbS hF).1⟩
    unfold anyPrimaryRunSuffixCostUB19 primOnlySuffixCostUB19 fbSuffixCostUB19
      leCostVec19 CostVec19.add at hAnyLe
    unfold addStepCost19 BoundUnifiedSystem19.fallbackFullCaseCostUB19
      BoundUnifiedSystem19.primaryCaseCostUB19 leCostVec19 CostVec19.add
    dsimp only at hAnyLe ⊢
    omega

private theorem countAbort19_eq_zero_of_no_abort {f : Origin.Image}
    (rs : List (GroupF19.RunRecord19 f))
    (hNoAbort : ∀ r ∈ rs, r.outcome ≠ .faultOrBudgetAbort) :
    GroupF19.countAbort19 rs = 0 := by
  induction rs with
  | nil => rfl
  | cons r tl ih =>
    have hHead : r.outcome ≠ .faultOrBudgetAbort := hNoAbort r List.mem_cons_self
    have hTail : GroupF19.countAbort19 tl = 0 :=
      ih (fun x hx => hNoAbort x (List.mem_cons_of_mem r hx))
    unfold GroupF19.countAbort19 at hTail ⊢
    unfold GroupF19.countOutcome19
    rw [if_neg hHead, hTail]

/-- Inductive same-batch accounting lemma uniting `countPrim19`, `countFb19`, `countHold19`,
    per-case primary saving `perItemGain`, fallback `sunk + rescue` penalty `fbPenaltyTicks`,
    and non-zero hold inspection overhead `holdOverheadTicks` over ANY `batch : List (World19 f)`. -/
private theorem batchPerCaseTicksAccounting19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (fbPenaltyTicks holdOverheadTicks : Nat)
    (batch : List (World19 f))
    (hNoAbort : ∀ w ∈ batch, (runBoundSystem19 sys w).record.outcome ≠ .faultOrBudgetAbort)
    (hPrimGain : ∀ w ∈ batch,
      (runBoundSystem19 sys w).record.outcome = .primarySuccess →
      runCandModelTicksUB19 sys (runBoundSystem19 sys w).record + sys.perItemGain ≤
        caseNatModelTicksLB19 sys w)
    (hFbPen : ∀ w ∈ batch,
      (runBoundSystem19 sys w).record.outcome = .fallbackSuccess →
      runCandModelTicksUB19 sys (runBoundSystem19 sys w).record ≤
        caseNatModelTicksLB19 sys w + fbPenaltyTicks)
    (hHoldPen : ∀ w ∈ batch,
      (runBoundSystem19 sys w).record.outcome = .lawfulHoldOrReview →
      runCandModelTicksUB19 sys (runBoundSystem19 sys w).record ≤
        caseNatModelTicksLB19 sys w + holdOverheadTicks) :
    GroupE19.batchCaseCostSum19
        (fun w => runCandModelTicksUB19 sys (runBoundSystem19 sys w).record) batch +
      GroupF19.countPrim19 (runBatchRecords19 sys batch) * sys.perItemGain ≤
    GroupE19.batchCaseCostSum19 (caseNatModelTicksLB19 sys) batch +
      GroupF19.countFb19 (runBatchRecords19 sys batch) * fbPenaltyTicks +
      GroupF19.countHold19 (runBatchRecords19 sys batch) * holdOverheadTicks := by
  induction batch with
  | nil =>
    simp [GroupE19.batchCaseCostSum19, runBatchRecords19,
      GroupF19.countPrim19, GroupF19.countFb19, GroupF19.countHold19, GroupF19.countOutcome19]
  | cons w ws ih =>
    have ihSub := ih
      (fun v hv => hNoAbort v (List.mem_cons_of_mem w hv))
      (fun v hv => hPrimGain v (List.mem_cons_of_mem w hv))
      (fun v hv => hFbPen v (List.mem_cons_of_mem w hv))
      (fun v hv => hHoldPen v (List.mem_cons_of_mem w hv))
    unfold runBatchRecords19 at ihSub
    simp only [GroupE19.batchCaseCostSum19, runBatchRecords19, List.map_cons]
    unfold GroupF19.countPrim19 GroupF19.countFb19 GroupF19.countHold19 at ihSub ⊢
    simp only [GroupF19.countOutcome19]
    cases hOut : (runBoundSystem19 sys w).record.outcome with
    | primarySuccess =>
      have hHead := hPrimGain w List.mem_cons_self hOut
      simp only [↓reduceIte]
      rw [Nat.add_mul, show 1 * sys.perItemGain = sys.perItemGain by omega]
      have h0Fb : (if OutcomeTag19.primarySuccess = OutcomeTag19.fallbackSuccess then 1 else 0) = 0 := rfl
      have h0Hd : (if OutcomeTag19.primarySuccess = OutcomeTag19.lawfulHoldOrReview then 1 else 0) = 0 := rfl
      rw [h0Fb, h0Hd]
      simp only [Nat.zero_add]
      omega
    | fallbackSuccess =>
      have hHead := hFbPen w List.mem_cons_self hOut
      have h0Pr : (if OutcomeTag19.fallbackSuccess = OutcomeTag19.primarySuccess then 1 else 0) = 0 := rfl
      have h1Fb : (if OutcomeTag19.fallbackSuccess = OutcomeTag19.fallbackSuccess then 1 else 0) = 1 := rfl
      have h0Hd : (if OutcomeTag19.fallbackSuccess = OutcomeTag19.lawfulHoldOrReview then 1 else 0) = 0 := rfl
      rw [h0Pr, h1Fb, h0Hd]
      simp only [Nat.zero_add]
      rw [Nat.add_mul, show 1 * fbPenaltyTicks = fbPenaltyTicks by omega]
      omega
    | lawfulHoldOrReview =>
      have hHead := hHoldPen w List.mem_cons_self hOut
      have h0Pr : (if OutcomeTag19.lawfulHoldOrReview = OutcomeTag19.primarySuccess then 1 else 0) = 0 := rfl
      have h0Fb : (if OutcomeTag19.lawfulHoldOrReview = OutcomeTag19.fallbackSuccess then 1 else 0) = 0 := rfl
      have h1Hd : (if OutcomeTag19.lawfulHoldOrReview = OutcomeTag19.lawfulHoldOrReview then 1 else 0) = 1 := rfl
      rw [h0Pr, h0Fb, h1Hd]
      simp only [Nat.zero_add]
      rw [Nat.add_mul, show 1 * holdOverheadTicks = holdOverheadTicks by omega]
      omega
    | faultOrBudgetAbort =>
      exact False.elim (hNoAbort w List.mem_cons_self hOut)

/-! ## 5. Main Six-Group Unified End-to-End Batch Joint Theorem (`Closure19.endToEndJoint`) -/

/-- Structural resource and widened-bitwidth architecture premises for `BoundUnifiedSystem19`
    on an explicit non-empty batch `batch : List (World19 f)`. -/
structure BoundResourcePremises19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState) (batch : List (World19 f))
    (fbPenaltyTicks holdOverheadTicks : Nat) : Prop where
  dagFitsBitWidth     :
    GroupE19.DAGWeightsAndBoxesFitBitWidth19 sys.arch.candBitWidth sys.arch.fanInBits
      sys.sharedDAG19 = true
  trunkFits           : GroupE19.TrunkFitsGrammarArch19 sys.arch sys.gTrunk
  activeRowsLen       : sys.activeGrammarRows.length = sys.arch.activeRows
  parentIdsLen        : sys.grammarParentIds.length = sys.arch.outDim
  rowWidthsMatch      : ∀ r ∈ sys.activeGrammarRows, r.2.length = sys.arch.outDim
  stepsPos            : 0 < sys.arch.stepsK
  grammarSliced       : sys.arch.activeRows < sys.arch.vocabTotal
  outDimPos           : 0 < sys.arch.outDim
  fanInCovered        : sys.arch.outDim ≤ 2 ^ sys.arch.fanInBits
  lnDimCovered        : sys.arch.outDim ≤ 2 ^ sys.arch.lnDimBits
  pruneMACLe          : sys.arch.prunedBodyMAC ≤ sys.arch.bodyMAC
  pruneWordsLe        : sys.arch.prunedBodyWords ≤ sys.arch.bodyWeightWords
  bitWidthNonWiden    : sys.arch.candBitWidth ≤ sys.arch.natBitWidth
  candWordPos         : 0 < sys.arch.candWordBytes
  wordBytesNonWiden   : sys.arch.candWordBytes ≤ sys.arch.natWordBytes
  natBitMinPos        : 0 < sys.band.natBitMin
  candFastLeDram      : sys.band.candFastMemMax ≤ sys.band.candDramMemMax
  gammaPos            : 0 < sys.gammaNum
  gammaLeDen          : sys.gammaNum ≤ sys.gammaDen
  isaRetention        : sys.gammaNum * sys.band.candBitMax ≤ sys.gammaDen * sys.band.natBitMin
  gainPos             : 0 < sys.perItemGain
  primaryEnvelopeFitsArch :
    leCostVec19 sys.primaryCaseCostUB19 (GroupE19.candUBFromGrammarArch19 sys.arch)
  netEliminatedClears :
    let wCandSq := sys.arch.candBitWidth * sys.arch.candBitWidth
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
        sys.arch.stepsK * (elimU * wCandSq)))
  primaryCaseGainClears :
    costVecCandModelTicksUB19 sys.band sys.primaryCaseCostUB19 + sys.perItemGain ≤
      costVecNatModelTicksLB19 sys.band sys.nativeCaseCostLB19
  fallbackPenaltyBounded :
    costVecCandModelTicksUB19 sys.band sys.fallbackFullCaseCostUB19 ≤
      costVecNatModelTicksLB19 sys.band sys.nativeCaseCostLB19 + fbPenaltyTicks
  holdOverheadBounded :
    costVecCandModelTicksUB19 sys.band sys.holdInspectionCost19 ≤
      costVecNatModelTicksLB19 sys.band sys.holdInspectionCost19 + holdOverheadTicks
  batchPrimaryAmortizesAll :
    sys.offlineModelTicksUB19 +
      GroupF19.countFb19 (runBatchRecords19 sys batch) * fbPenaltyTicks +
      GroupF19.countHold19 (runBatchRecords19 sys batch) * holdOverheadTicks <
    GroupF19.countPrim19 (runBatchRecords19 sys batch) * sys.perItemGain
  buildRamFits        : sys.arch.buildPeakBytes ≤ sys.ramCapBytes
  runRamFits          :
    (GroupE19.candOffFromGrammarArch19 sys.arch).assetBytes +
      (GroupE19.candUBFromGrammarArch19 sys.arch).lutBytes +
      sys.arch.runLiveWords * sys.arch.candWordBytes ≤ sys.ramCapBytes
  fastRamFits         : sys.arch.fastLiveWords * sys.arch.candWordBytes ≤ sys.band.fastCapBytes

/-- Named end-to-end six-group multi-step joint certificate on `BoundUnifiedSystem19` and `batch`. -/
structure EndToEndBoundCertificate19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (batch : List (World19 f)) : Prop where
  batchNonempty :
    0 < batch.length
  frontProvenanceAndBoxClean :
    ∀ w ∈ batch, ∀ pubLog : List (Nat × Int),
      GroupC19.VecInBoxes19 sys.front.outBoxes (derivedFrontVecAt19 sys w.xObs pubLog)
  cutsetSignedCapacityBound :
    ∀ (M : Nat) (pts : Fin M → Clocked.Input f × List (Nat × Int)),
      (∀ i : Fin M,
        (derivedCutRepAt19 sys (pts i).1 (pts i).2).dim = sys.cutDim ∧
        (derivedCutRepAt19 sys (pts i).1 (pts i).2).bitWidth = sys.cutBitWidth ∧
        inBitRange19 (derivedCutRepAt19 sys (pts i).1 (pts i).2) = true) →
      (∀ i j : Fin M, i ≠ j →
        derivedCutRepAt19 sys (pts i).1 (pts i).2 ≠
          derivedCutRepAt19 sys (pts j).1 (pts j).2) →
      M ≤ 2 ^ (sys.cutDim * sys.cutBitWidth)
  arrayFastDPSensitivityEqPathSum :
    IsTopologicalDAG19 sys.sharedDAG19 = true →
    ∀ src dst : Nat,
      GroupD19.dpSensitivityFast19 sys.sharedDAG19 src dst =
        GroupD19.pathSum19 sys.sharedDAG19 src dst
  multiStepCausalExecutionAndReplay :
    ∀ w : World19 f,
      let r := runBoundSystem19 sys w
      let s0 := derivedInitState19 sys w.xObs
      GroupF19.ValidTrajectory19 s0 r.record.traceEvents r.record.terminalState ∧
      r.record.terminalState.2.phase.isTerminal = true ∧
      GroupF19.countRepairs19 r.record.traceEvents ≤ 1 ∧
      (GroupF19.traceEnteredFallback19 r.record.traceEvents = true →
        r.record.terminalState.2.mode = .fallback ∧
        r.record.outcome ≠ .primarySuccess) ∧
      (∀ k, k < r.executedLog.length →
        (r.executedLog[k]?).map Prod.snd = some (w.receipts k)) ∧
      (∀ w2 : World19 f,
        w.xObs = w2.xObs →
        (∀ t, t < r.receiptsConsumed → w.receipts t = w2.receipts t) →
        runBoundSystem19 sys w = runBoundSystem19 sys w2) ∧
      (r.unverifiedDispatches ≠ [] →
        r.record.outcome = .faultOrBudgetAbort ∧
        r.record.releasedArtifact = none ∧
        r.record.workChecklist ≠ [] ∧
        r.record.terminalState.2.openObligations ≠ [] ∧
        ∀ entry ∈ r.unverifiedDispatches, (entry.2.1, entry.2.2) ∈ r.executedLog) ∧
      (r.record.outcome.isBusinessSuccess = true →
        r.record.terminalState.2.openObligations = [] ∧
        r.executedLog ≠ [] ∧
        ∃ tsFinal : TaskState,
          replayTaskLog19 (sys.trueTaskSpecOf w.xObs) (sys.authorityMaskOf w.xObs)
            (sys.initTaskStateOf w.xObs) r.executedLog = some tsFinal ∧
          (sys.trueTaskSpecOf w.xObs).terminalGoal tsFinal = true)
  fallbackUpperBoundDominatesNativeLB :
    leCostVec19 sys.nativeCaseCostLB19 sys.fallbackFullCaseCostUB19 ∧
    lowerBoundFallbackUnderbillGap19 10 100 500 = true
  solvableCasesExecuteViableTrueTask :
    ∀ w ∈ batch, SolvableInBoxCase19 sys w →
      ∃ (outArr0 : Array Int) (tsFinal : TaskState),
        derivedCheckedArrayOut19 sys w.xObs = some outArr0 ∧
        WellFormedDAG19 sys.arch.numInputs sys.sharedDAG19 = true ∧
        AllNodesInDomainBox19 sys.sharedDAG19 (derivedCutRep19 sys w.xObs).coords = true ∧
        outArr0.toList = evalMulti19 sys.sharedDAG19 (derivedCutRep19 sys w.xObs).coords ∧
        leCostVec19
          (CostVec19.add (CostVec19.scale sys.arch.stepsK sys.primaryStepCost19)
            ⟨0, sys.arch.condFallbackBitOps, sys.arch.condFallbackBytes, 0, 0,
             sys.arch.sharedToolCalls + sys.arch.candFallbackRescueCalls, sys.arch.humanFlag⟩)
          (GroupE19.candUBFromGrammarArch19 sys.arch) ∧
        leCostVec19 (runBoundSystem19 sys w).record.incurredCost sys.primaryCaseCostUB19 ∧
        leCostVec19 (runBoundSystem19 sys w).record.incurredCost
          (GroupE19.candUBFromGrammarArch19 sys.arch) ∧
        (runBoundSystem19 sys w).executedLog.length =
          (sys.initObligationsOf w.xObs).length ∧
        (runBoundSystem19 sys w).executedLog.length ≤ sys.arch.stepsK ∧
        (runBoundSystem19 sys w).record.terminalState.2.openObligations = [] ∧
        (∀ act ∈ (runBoundSystem19 sys w).executedActions,
          act ∈ sys.authorityMaskOf w.xObs) ∧
        replayTaskLog19 (sys.trueTaskSpecOf w.xObs) (sys.authorityMaskOf w.xObs)
          (sys.initTaskStateOf w.xObs) (runBoundSystem19 sys w).executedLog = some tsFinal ∧
        (sys.trueTaskSpecOf w.xObs).terminalGoal tsFinal = true ∧
        (runBoundSystem19 sys w).record.outcome = .primarySuccess
  undeterminedCasesHoldWithoutFabrication :
    ∀ w ∈ batch, UndeterminedHoldCase19 sys w →
      derivedSpecPermitsHold19 sys w.xObs = true ∧
      (runBoundSystem19 sys w).record.outcome = .lawfulHoldOrReview ∧
      (runBoundSystem19 sys w).record.releasedArtifact = none ∧
      (runBoundSystem19 sys w).executedLog = [] ∧
      leCostVec19 sys.holdInspectionCost19
        (GroupF19.batchTotalCost19 CostVec19.zero (runBatchRecords19 sys batch))
  sameBatchFourOutcomeConservation :
    (runBatchRecords19 sys batch).length = batch.length ∧
    batch.length =
      GroupF19.countPrim19 (runBatchRecords19 sys batch) +
      GroupF19.countFb19 (runBatchRecords19 sys batch) +
      GroupF19.countHold19 (runBatchRecords19 sys batch) +
      GroupF19.countAbort19 (runBatchRecords19 sys batch) ∧
    GroupF19.countAbort19 (runBatchRecords19 sys batch) = 0
  sameBatchModelCostDominance :
    0 < sys.arch.stepsK * GroupE19.eliminatedStepUnits19 sys.arch ∧
    (GroupE19.candUBFromGrammarArch19 sys.arch).bitOps <
      (GroupE19.natLBFromGrammarArch19 sys.arch).bitOps ∧
    (GroupE19.candOffFromGrammarArch19 sys.arch).assetBytes <
      (GroupE19.natLBFromGrammarArch19 sys.arch).memBytes ∧
    GroupE19.CostCertificateCriterion19 (sys.costCertForBatch19 batch) ∧
    batchCandTotalModelTicksUB19 sys batch < batchNatTotalModelTicksLB19 sys batch
  conditionalExternalSiliconDominance :
    ∀ (trAudit : ReceiptTransportAudit19 f)
      (obs : GroupE19.EmpiricalHardwareReadings19)
      (candOffMeasured : Nat)
      (caseCandMeasured caseNatMeasured : World19 f → Nat),
      ExternalReceiptTransportObligations19 sys batch trAudit →
      GroupE19.ExternalHardwareObligations19 sys.band obs →
      candOffMeasured ≤ sys.offlineModelTicksUB19 →
      (∀ w ∈ batch,
        caseCandMeasured w ≤ runCandModelTicksUB19 sys (runBoundSystem19 sys w).record) →
      (∀ w ∈ batch, caseNatModelTicksLB19 sys w ≤ caseNatMeasured w) →
      trAudit.layerTag = .engineeringEmpirical ∧
      obs.layerTag = .engineeringEmpirical ∧
      (∀ w ∈ batch, ∀ curT : Nat,
        curT < (runBoundSystem19 sys w).receiptsConsumed →
        trAudit.trustedChannelVerifyPassed w curT = true) ∧
      candOffMeasured + GroupE19.batchCaseCostSum19 caseCandMeasured batch <
        GroupE19.batchCaseCostSum19 caseNatMeasured batch

private theorem mem_runBatchRecords_incurred_le_total19 {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    {w : World19 f} {batch : List (World19 f)}
    (hMem : w ∈ batch) :
    leCostVec19 (runBoundSystem19 sys w).record.incurredCost
      (GroupF19.batchTotalCost19 CostVec19.zero (runBatchRecords19 sys batch)) := by
  unfold GroupF19.batchTotalCost19 runBatchRecords19
  induction batch with
  | nil => cases hMem
  | cons hd tl ih =>
    simp only [List.map_cons, GroupF19.sumBatchIncurredCost19]
    rcases List.mem_cons.mp hMem with rfl | hTail
    · unfold leCostVec19 CostVec19.add CostVec19.zero
      dsimp only
      omega
    · have hSub := ih hTail
      unfold leCostVec19 CostVec19.add CostVec19.zero at hSub ⊢
      dsimp only at hSub ⊢
      omega

/-- **Main Unified Six-Group Multi-Step End-to-End Batch Joint Theorem (`Closure19.endToEndJoint`)**:
    Closes all cross-group interface breakpoints on a single `BoundUnifiedSystem19` and a single
    non-empty batch `batch : List (World19 f)`:
    1. **History-Conditioned Single Composite Input Chain**: at every step `curT`,
       `(w.xObs, pubLog) -> sys.front.phi0 -> derivedCutRepAt19 -> evalMultiArrayChecked19`
       (zero free `repMap`, zero `Heads18.raw` bypass);
    2. **Multi-Step Guarded Transition, Fresh Receipt Cursor, Post-Dispatch Fault Retention &
       Step-Granular Cost Upper Bounds**: every case run produces a genuine `ValidTrajectory19`
       (zero external fuel, non-resettable repair bound `≤ 1`, monotone fallback latch), consumes
       fresh receipt `w.receipts k` at step `k` without ever resetting `s0` or reusing `w.receipts 0`,
       retains unknown-side-effect dispatch records and pending `workChecklist` on any post-dispatch
       receipt-binding fault (`unverifiedDispatches ≠ []`), bills every executed front, checked-DAG,
       receipt-gate, repair, full native rescue (`fallbackFullCaseCostUB19 ≥ nativeCaseCostLB19`),
       and terminal replay step dynamically, and verifies multi-step `replayTaskLog19`;
    3. **Same-Batch Ledger & Model-vs-External-Deployment Separation**: proves four-outcome
       conservation (`prim + fb + hold + abort = batch.length`, `abort = 0`) and summed per-case
       model cost dominance (`offlineBuild + \sum candUB(w) < \sum natLB(w)`) on the exact same
       `batch`, while keeping wire receipt-origin authentication and physical silicon wall-clock
       claims strictly inside the conditional implication under `ExternalReceiptTransportObligations19`
       and `GroupE19.ExternalHardwareObligations19`. -/
theorem endToEndJoint {f : Origin.Image} {TaskState : Type}
    (sys : BoundUnifiedSystem19 f TaskState)
    (batch : List (World19 f))
    (fbPenaltyTicks holdOverheadTicks : Nat)
    (hBatchPos : 0 < batch.length)
    (hSafeBudget :
      2 * (sys.epsUnreal + GroupB19.layerErrorBudget19 sys.layerSens sys.layerDeltas) <
        sys.deltaMargin)
    (hBatchCases :
      ∀ w ∈ batch,
        SolvableInBoxCase19 sys w ∨
        FallbackRecoverableCase19 sys w ∨
        UndeterminedHoldCase19 sys w)
    (hRes : BoundResourcePremises19 sys batch fbPenaltyTicks holdOverheadTicks) :
    EndToEndBoundCertificate19 sys batch := by
  have hFrontClean :
      ∀ w ∈ batch, ∀ pubLog : List (Nat × Int),
        GroupC19.VecInBoxes19 sys.front.outBoxes (derivedFrontVecAt19 sys w.xObs pubLog) := by
    intro w _ pubLog
    exact sys.front.boxSound w.xObs (sys.encodeStepHist pubLog)
  have hCutCap :
      ∀ (M : Nat) (pts : Fin M → Clocked.Input f × List (Nat × Int)),
        (∀ i : Fin M,
          (derivedCutRepAt19 sys (pts i).1 (pts i).2).dim = sys.cutDim ∧
          (derivedCutRepAt19 sys (pts i).1 (pts i).2).bitWidth = sys.cutBitWidth ∧
          inBitRange19 (derivedCutRepAt19 sys (pts i).1 (pts i).2) = true) →
        (∀ i j : Fin M, i ≠ j →
          derivedCutRepAt19 sys (pts i).1 (pts i).2 ≠
            derivedCutRepAt19 sys (pts j).1 (pts j).2) →
        M ≤ 2 ^ (sys.cutDim * sys.cutBitWidth) := by
    intro M pts hValid hDist
    exact GroupB19.cutRepSignedCardinalityBound19 sys.cutDim sys.cutBitWidth M
      (fun i => derivedCutRepAt19 sys (pts i).1 (pts i).2) hValid hDist
  have hFastDP :
      IsTopologicalDAG19 sys.sharedDAG19 = true →
      ∀ src dst : Nat,
        GroupD19.dpSensitivityFast19 sys.sharedDAG19 src dst =
          GroupD19.pathSum19 sys.sharedDAG19 src dst := by
    intro hTopo src dst
    exact (GroupD19.dpSensitivityArray19_eq_table_and_pathSum sys.sharedDAG19 hTopo src dst).2.2
  have hFbDomNat :
      leCostVec19 sys.nativeCaseCostLB19 sys.fallbackFullCaseCostUB19 ∧
      lowerBoundFallbackUnderbillGap19 10 100 500 = true :=
    ⟨nativeCaseCostLB19_le_fallbackFullCaseCostUB19 sys hRes.stepsPos, by decide⟩
  have hSolvableRun :
      ∀ w ∈ batch, SolvableInBoxCase19 sys w →
        ∃ (outArr0 : Array Int) (tsFinal : TaskState),
          derivedCheckedArrayOut19 sys w.xObs = some outArr0 ∧
          WellFormedDAG19 sys.arch.numInputs sys.sharedDAG19 = true ∧
          AllNodesInDomainBox19 sys.sharedDAG19 (derivedCutRep19 sys w.xObs).coords = true ∧
          outArr0.toList = evalMulti19 sys.sharedDAG19 (derivedCutRep19 sys w.xObs).coords ∧
          leCostVec19
            (CostVec19.add (CostVec19.scale sys.arch.stepsK sys.primaryStepCost19)
              ⟨0, sys.arch.condFallbackBitOps, sys.arch.condFallbackBytes, 0, 0,
               sys.arch.sharedToolCalls + sys.arch.candFallbackRescueCalls, sys.arch.humanFlag⟩)
            (GroupE19.candUBFromGrammarArch19 sys.arch) ∧
          leCostVec19 (runBoundSystem19 sys w).record.incurredCost sys.primaryCaseCostUB19 ∧
          leCostVec19 (runBoundSystem19 sys w).record.incurredCost
            (GroupE19.candUBFromGrammarArch19 sys.arch) ∧
          (runBoundSystem19 sys w).executedLog.length =
            (sys.initObligationsOf w.xObs).length ∧
          (runBoundSystem19 sys w).executedLog.length ≤ sys.arch.stepsK ∧
          (runBoundSystem19 sys w).record.terminalState.2.openObligations = [] ∧
          (∀ act ∈ (runBoundSystem19 sys w).executedActions,
            act ∈ sys.authorityMaskOf w.xObs) ∧
          replayTaskLog19 (sys.trueTaskSpecOf w.xObs) (sys.authorityMaskOf w.xObs)
            (sys.initTaskStateOf w.xObs) (runBoundSystem19 sys w).executedLog = some tsFinal ∧
          (sys.trueTaskSpecOf w.xObs).terminalGoal tsFinal = true ∧
          (runBoundSystem19 sys w).record.outcome = .primarySuccess := by
    intro w _ hSolv
    obtain ⟨outArr0, tsFinal, hChk0, hSize0, hWF0, hBox0, hEv0,
      hLenEq, hLenLeK, hOblEmpty, hActsAuth, hRep, hGoal, hOut, hCostLe, _⟩ :=
      solvableInBoxCase_executes_viable_primary19 sys w hSolv hSafeBudget
    have hArr0 :
        evalMultiArrayChecked19 sys.sharedDAG19 (derivedCutRep19 sys w.xObs).coords.toArray =
          some outArr0 := by
      unfold derivedCheckedArrayOut19 derivedCheckedArrayOutAt19 at hChk0
      dsimp only at hChk0
      cases hBit : inBitRange19 (derivedCutRepAt19 sys w.xObs []) with
      | false =>
        rw [hBit, if_neg (by decide)] at hChk0
        cases hChk0
      | true =>
        rw [hBit, if_pos rfl] at hChk0
        exact hChk0
    have hDagBound := (GroupE19.dagExecutionBoundedByGrammarArch19
      sys.arch sys.gTrunk sys.grammarParentIds sys.grammarScaleDiv
      sys.grammarBox sys.activeGrammarRows
      (derivedCutRep19 sys w.xObs).coords.toArray outArr0
      hArr0 hRes.dagFitsBitWidth hSize0 hRes.trunkFits
      hRes.activeRowsLen hRes.parentIdsLen hRes.rowWidthsMatch).2.2.2.2
    have hIncurredLeArch :
        leCostVec19 (runBoundSystem19 sys w).record.incurredCost
          (GroupE19.candUBFromGrammarArch19 sys.arch) :=
      leCostVec19_trans hCostLe hRes.primaryEnvelopeFitsArch
    exact ⟨outArr0, tsFinal, hChk0, hWF0, hBox0, hEv0, hDagBound, hCostLe, hIncurredLeArch,
      hLenEq, hLenLeK, hOblEmpty, hActsAuth, hRep, hGoal, hOut⟩
  have hHoldRun :
      ∀ w ∈ batch, UndeterminedHoldCase19 sys w →
        derivedSpecPermitsHold19 sys w.xObs = true ∧
        (runBoundSystem19 sys w).record.outcome = .lawfulHoldOrReview ∧
        (runBoundSystem19 sys w).record.releasedArtifact = none ∧
        (runBoundSystem19 sys w).executedLog = [] ∧
        leCostVec19 sys.holdInspectionCost19
          (GroupF19.batchTotalCost19 CostVec19.zero (runBatchRecords19 sys batch)) := by
    intro w hw hUndet
    obtain ⟨hPerm, hOut, hRel, hLog, hCost⟩ := undeterminedHoldCase_routes_to_hold19 sys w hUndet
    have hInTot := mem_runBatchRecords_incurred_le_total19 sys hw
    rw [hCost] at hInTot
    exact ⟨hPerm, hOut, hRel, hLog, hInTot⟩
  have hNoAbortW :
      ∀ w ∈ batch, (runBoundSystem19 sys w).record.outcome ≠ .faultOrBudgetAbort := by
    intro w hw
    rcases hBatchCases w hw with hSolv | hFb | hHold
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hOut, _, _⟩ :=
        solvableInBoxCase_executes_viable_primary19 sys w hSolv hSafeBudget
      rw [hOut]; decide
    · obtain ⟨_, hOr, _, _⟩ := fallbackRecoverableCase_outcome_and_cost19 sys w hFb
      rcases hOr with hP | hF
      · rw [hP]; decide
      · rw [hF]; decide
    · obtain ⟨_, hOut, _, _, _⟩ := undeterminedHoldCase_routes_to_hold19 sys w hHold
      rw [hOut]; decide
  have hNoAbortRec :
      ∀ r ∈ runBatchRecords19 sys batch, r.outcome ≠ .faultOrBudgetAbort := by
    intro r hr
    unfold runBatchRecords19 at hr
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hr
    exact hNoAbortW w hw
  have hLenEq : (runBatchRecords19 sys batch).length = batch.length := by
    unfold runBatchRecords19
    rw [List.length_map]
  have hFourCons :=
    (GroupF19.fourOutcomeLedgerConservation CostVec19.zero (runBatchRecords19 sys batch)).1
  rw [hLenEq] at hFourCons
  have hAbortZero : GroupF19.countAbort19 (runBatchRecords19 sys batch) = 0 :=
    countAbort19_eq_zero_of_no_abort (runBatchRecords19 sys batch) hNoAbortRec
  have hPrimCaseTick :
      ∀ w ∈ batch,
        (runBoundSystem19 sys w).record.outcome = .primarySuccess →
        runCandModelTicksUB19 sys (runBoundSystem19 sys w).record + sys.perItemGain ≤
          caseNatModelTicksLB19 sys w := by
    intro w hw hOutP
    rcases hBatchCases w hw with hSolv | hFb | hHold
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hCostLe, hNoHold⟩ :=
        solvableInBoxCase_executes_viable_primary19 sys w hSolv hSafeBudget
      have hMono := costVecCandModelTicksUB19_mono sys.band hRes.candFastLeDram hCostLe
      have hNoHoldNe : ¬ (derivedSpecPermitsHold19 sys w.xObs = true) := by
        rw [hNoHold]; decide
      unfold runCandModelTicksUB19 caseNatModelTicksLB19
      rw [if_neg hNoHoldNe]
      have hGain := hRes.primaryCaseGainClears
      omega
    · obtain ⟨hNoHold, _, hCostP, _⟩ := fallbackRecoverableCase_outcome_and_cost19 sys w hFb
      have hMono := costVecCandModelTicksUB19_mono sys.band hRes.candFastLeDram (hCostP hOutP)
      have hNoHoldNe : ¬ (derivedSpecPermitsHold19 sys w.xObs = true) := by
        rw [hNoHold]; decide
      unfold runCandModelTicksUB19 caseNatModelTicksLB19
      rw [if_neg hNoHoldNe]
      have hGain := hRes.primaryCaseGainClears
      omega
    · obtain ⟨_, hOutH, _, _, _⟩ := undeterminedHoldCase_routes_to_hold19 sys w hHold
      rw [hOutH] at hOutP
      cases hOutP
  have hFbCaseTick :
      ∀ w ∈ batch,
        (runBoundSystem19 sys w).record.outcome = .fallbackSuccess →
        runCandModelTicksUB19 sys (runBoundSystem19 sys w).record ≤
          caseNatModelTicksLB19 sys w + fbPenaltyTicks := by
    intro w hw hOutF
    rcases hBatchCases w hw with hSolv | hFb | hHold
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hOutP, _, _⟩ :=
        solvableInBoxCase_executes_viable_primary19 sys w hSolv hSafeBudget
      rw [hOutP] at hOutF
      cases hOutF
    · obtain ⟨hNoHold, _, _, hCostF⟩ := fallbackRecoverableCase_outcome_and_cost19 sys w hFb
      have hMono := costVecCandModelTicksUB19_mono sys.band hRes.candFastLeDram (hCostF hOutF).1
      have hNoHoldNe : ¬ (derivedSpecPermitsHold19 sys w.xObs = true) := by
        rw [hNoHold]; decide
      unfold runCandModelTicksUB19 caseNatModelTicksLB19
      rw [if_neg hNoHoldNe]
      have hPen := hRes.fallbackPenaltyBounded
      omega
    · obtain ⟨_, hOutH, _, _, _⟩ := undeterminedHoldCase_routes_to_hold19 sys w hHold
      rw [hOutH] at hOutF
      cases hOutF
  have hHoldCaseTick :
      ∀ w ∈ batch,
        (runBoundSystem19 sys w).record.outcome = .lawfulHoldOrReview →
        runCandModelTicksUB19 sys (runBoundSystem19 sys w).record ≤
          caseNatModelTicksLB19 sys w + holdOverheadTicks := by
    intro w hw hOutH
    rcases hBatchCases w hw with hSolv | hFb | hHold
    · obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hOutP, _, _⟩ :=
        solvableInBoxCase_executes_viable_primary19 sys w hSolv hSafeBudget
      rw [hOutP] at hOutH
      cases hOutH
    · obtain ⟨_, hOr, _, _⟩ := fallbackRecoverableCase_outcome_and_cost19 sys w hFb
      rcases hOr with hP | hF
      · rw [hP] at hOutH; cases hOutH
      · rw [hF] at hOutH; cases hOutH
    · obtain ⟨hPerm, _, _, _, hCostH⟩ := undeterminedHoldCase_routes_to_hold19 sys w hHold
      unfold runCandModelTicksUB19 caseNatModelTicksLB19
      rw [hCostH, if_pos hPerm]
      exact hRes.holdOverheadBounded
  have hBatchSumLe := batchPerCaseTicksAccounting19
    sys fbPenaltyTicks holdOverheadTicks batch
    hNoAbortW hPrimCaseTick hFbCaseTick hHoldCaseTick
  have hPrimLeBatch : GroupF19.countPrim19 (runBatchRecords19 sys batch) ≤ batch.length := by
    omega
  have hOfflineLtBatch :
      GroupE19.candOfflineTicks19 sys.band.candBitMax sys.band.candDramMemMax sys.band.certMax
        (GroupE19.candOffFromGrammarArch19 sys.arch) <
      batch.length * sys.perItemGain := by
    have h1 := hRes.batchPrimaryAmortizesAll
    unfold BoundUnifiedSystem19.offlineModelTicksUB19 at h1
    have h2 := Nat.mul_le_mul_right sys.perItemGain hPrimLeBatch
    omega
  have hStructCert := GroupE19.structuralGrammarDotSaving19
    sys.arch sys.band sys.gammaNum sys.gammaDen sys.perItemGain batch.length sys.ramCapBytes
    hBatchPos hRes.stepsPos hRes.grammarSliced hRes.outDimPos
    hRes.fanInCovered hRes.lnDimCovered hRes.pruneMACLe hRes.pruneWordsLe
    hRes.bitWidthNonWiden hRes.candWordPos hRes.wordBytesNonWiden
    hRes.natBitMinPos hRes.gammaPos hRes.gammaLeDen hRes.isaRetention
    hRes.gainPos hRes.netEliminatedClears hOfflineLtBatch
    hRes.buildRamFits hRes.runRamFits hRes.fastRamFits
  have hBatchModelStrict :
      batchCandTotalModelTicksUB19 sys batch < batchNatTotalModelTicksLB19 sys batch := by
    unfold batchCandTotalModelTicksUB19 batchNatTotalModelTicksLB19
    have hAmort := hRes.batchPrimaryAmortizesAll
    omega
  have hCondSilicon :
      ∀ (trAudit : ReceiptTransportAudit19 f)
        (obs : GroupE19.EmpiricalHardwareReadings19)
        (candOffMeasured : Nat)
        (caseCandMeasured caseNatMeasured : World19 f → Nat),
        ExternalReceiptTransportObligations19 sys batch trAudit →
        GroupE19.ExternalHardwareObligations19 sys.band obs →
        candOffMeasured ≤ sys.offlineModelTicksUB19 →
        (∀ w ∈ batch,
          caseCandMeasured w ≤ runCandModelTicksUB19 sys (runBoundSystem19 sys w).record) →
        (∀ w ∈ batch, caseNatModelTicksLB19 sys w ≤ caseNatMeasured w) →
        trAudit.layerTag = .engineeringEmpirical ∧
        obs.layerTag = .engineeringEmpirical ∧
        (∀ w ∈ batch, ∀ curT : Nat,
          curT < (runBoundSystem19 sys w).receiptsConsumed →
          trAudit.trustedChannelVerifyPassed w curT = true) ∧
        candOffMeasured + GroupE19.batchCaseCostSum19 caseCandMeasured batch <
          GroupE19.batchCaseCostSum19 caseNatMeasured batch := by
    intro trAudit obs candOffMeasured caseCandMeasured caseNatMeasured
      hExtTr hExtE hOffM hCandM hNatM
    have hDomBatch := GroupE19.batchListSummedCostDominance19
      batch candOffMeasured sys.offlineModelTicksUB19
      caseCandMeasured
      (fun w => runCandModelTicksUB19 sys (runBoundSystem19 sys w).record)
      (caseNatModelTicksLB19 sys)
      caseNatMeasured
      hBatchPos hOffM hCandM hNatM hBatchModelStrict
    exact ⟨hExtTr.empiricalTransportLayerTagged,
      hExtE.empiricalLayerTagged,
      fun w hw curT hCur => (hExtTr.consumedEnvelopesOriginAuthenticated w hw).2 curT hCur,
      hDomBatch.2⟩
  exact
    { batchNonempty                            := hBatchPos
      frontProvenanceAndBoxClean               := hFrontClean
      cutsetSignedCapacityBound                := hCutCap
      arrayFastDPSensitivityEqPathSum          := hFastDP
      multiStepCausalExecutionAndReplay        :=
        fun w => runBoundSystem19_multiStepExecutionLaw sys w
      fallbackUpperBoundDominatesNativeLB      := hFbDomNat
      solvableCasesExecuteViableTrueTask       := hSolvableRun
      undeterminedCasesHoldWithoutFabrication  := hHoldRun
      sameBatchFourOutcomeConservation         := ⟨hLenEq, hFourCons, hAbortZero⟩
      sameBatchModelCostDominance              :=
        ⟨hStructCert.2.2.1, hStructCert.2.2.2.1, hStructCert.2.2.2.2.1,
         hStructCert.2.2.2.2.2, hBatchModelStrict⟩
      conditionalExternalSiliconDominance      := hCondSilicon }

/-! ## 6. Single-Obligation (`K = 1`) 16-Case Statutory Deposit Synthetic Model Witness
    (`Closure19.nonVacuousConcreteInstance`) -/

/-- Explicit synthetic witness classification: certifies mathematical premise consistency and
    model-level batch cost-certificate dominance ONLY, with zero physical silicon telemetry claim. -/
def depositBatchWitnessKind19 : WitnessEpistemicKind19 :=
  .syntheticModelWitness

/-- Explicit obligation-horizon label for `concreteDepositSystem19` (`K = 1` single-obligation
    statutory deposit specialization; multi-step `K = 2` sequential & post-debit stateful
    reconciliation is proved in Section 7 `twoStepAndPostDebitStatefulClosure19`). -/
def depositSingleStepObligationCount19 : Nat := 1

/-- Clamps an integer into `[0, 30000]` so every front coordinate fits inside both
    `Cell18.Box ⟨0, 60000⟩` (`≤ 2^16 = 65536`) and signed 16-bit `[-32768, 32767]`. -/
def clampDepositCoord19 (x : Int) : Int :=
  if x < 0 then 0 else if 30000 < x then 30000 else x

private theorem clampDepositCoord19_in_box (x : Int) :
    (Cell18.Box.mk 0 60000).covers (clampDepositCoord19 x) := by
  unfold clampDepositCoord19 Cell18.Box.covers
  dsimp only
  split <;> (try split) <;> omega

/-- Causal controlled front extracting `(contractCap, paidDeposit)` from slots `1` and `2`
    of `inp.val.raw` into `[⟨0, 60000⟩, ⟨0, 60000⟩]`. -/
def depositControlledFrontPhi0 (inp : Clocked.Input GroupA19.sampleImg19)
    (_hist : List Int) : List Int :=
  [clampDepositCoord19 ((inp.val.raw[1]?).getD 0),
   clampDepositCoord19 ((inp.val.raw[2]?).getD 0)]

/-- Concrete 2-node trunk reading quantized cutset coordinates `0` (`contractCap`) and `1` (`paidDeposit`). -/
def depositBoundTrunk19 : MultiDAG19 :=
  [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [], op := .inputSlot 1, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 } ]

/-- Three grammar-permitted active output rows:
    - Row 0 (node `2`, head for viable action `0`): `2 * contractCap = 57200` (double-deposit return);
    - Row 1 (node `3`, statutory excess readout): `paidDeposit - contractCap = 1400`;
    - Row 2 (node `4`, head for non-viable action `1`): `-57200` (rejects triple-counting / illegal offset). -/
def depositBoundActiveRows19 : List (Int × List Int) :=
  [(0, [2, 0]), (0, [-1, 1]), (-57200, [0, 0])]

/-- Provenance-clean `GroupC19.ControlledFront19` executing the 2-coordinate trunk extraction DAG. -/
def depositControlledFront19 :
    GroupC19.ControlledFront19 (Clocked.Input GroupA19.sampleImg19) Int where
  phi0      := depositControlledFrontPhi0
  outBoxes  := [⟨0, 60000⟩, ⟨0, 60000⟩]
  dag       := depositBoundTrunk19
  tables    := []
  boxSound  := fun inp _hist =>
    .cons (clampDepositCoord19_in_box ((inp.val.raw[1]?).getD 0))
      (.cons (clampDepositCoord19_in_box ((inp.val.raw[2]?).getD 0)) .nil)
  topoSound := by decide

/-- Frozen stamp for statutory deposit matter `160`, version `1`, statute rule `586`. -/
def depositWitnessStamp19 : Panel.Stamp :=
  ⟨1001, 1, 586, 1, 1, 0⟩

/-- Statutory deposit rule (`ruleId = 586`, effective `[20210101, 20991231]`, mandatory keys `[1, 2]`). -/
def depositWitnessRule19 : StatuteRule19 where
  ruleId   := 586
  effFrom  := 20210101
  effTo    := 20991231
  authRank := 5
  reqKeys  := [1, 2]

/-- Dual non-offsetting deposit debt lines (`57,200` double-deposit return including base deposit,
    `1,400` excess return under independent basis). -/
def depositWitnessRawClaims19 : List ClaimDebt19 :=
  GroupA19.evalDepositDualClaims19 28600 30000 true 4200 1500

/-- Formal delivery debt lines carrying `distinctNoOffset = true` and `includesBaseDeposit = true`. -/
def depositWitnessArtifactDebts19 : List ClaimDebt19 :=
  [ { debtId                := 1
      principal             := 57200
      penaltyCap            := 28600
      acknowledgedReceipt   := 4200
      unacknowledgedReceipt := 0
      distinctNoOffset      := true
      includesBaseDeposit   := true
      hasExcessReturnBasis  := true },
    { debtId                := 2
      principal             := 1400
      penaltyCap            := 0
      acknowledgedReceipt   := 0
      unacknowledgedReceipt := 1500
      distinctNoOffset      := true
      includesBaseDeposit   := true
      hasExcessReturnBasis  := true } ]

/-- Causal per-input `RawObservation19` constructor: slot `0` of `inp.val.raw` encodes whether
    the deposit payment receipt (`claimKey = 2`) has been formally acknowledged (`1` = acknowledged
    solvable case; `0` = unacknowledged missing-evidence hold case). -/
def depositRawObsOf19 (inp : Clocked.Input GroupA19.sampleImg19) :
    GroupA19.RawObservation19 GroupA19.sampleImg19 :=
  let paidAck : Bool := decide (((inp.val.raw[0]?).getD 0) = 1)
  let evCap : EvidenceItem19 :=
    { evId         := 1
      sourceHash   := 501
      parentId     := none
      validStamp   := depositWitnessStamp19
      eventTime    := 20260110
      authRank     := 5
      claimKey     := 1
      claimVal     := 28600
      acknowledged := true }
  let evPaid : EvidenceItem19 :=
    { evId         := 2
      sourceHash   := 502
      parentId     := none
      validStamp   := depositWitnessStamp19
      eventTime    := 20260110
      authRank     := 5
      claimKey     := 2
      claimVal     := 30000
      acknowledged := paidAck }
  { pkt             := inp
    schema          := [(.evidence, .raw 1)]
    windowK         := 4
    stageTag        := .known 1
    caseTime        := 20260115
    knowledgeCutoff := 20260120
    expectedStamp   := depositWitnessStamp19
    rawEvidence     := [evCap, evPaid]
    rawClaims       := depositWitnessRawClaims19 }

/-- Artifact builder reading `returnAmount := outArr[2]` (`57200`) and `excessAmount := outArr[3]`
    (`1400`) directly from the checked DAG output array when viable action `0` was executed
    (and triple-counted `85800` if non-viable action `1` were ever selected, which
    `depositTerminalChecker19` independently kills!). -/
def buildDepositBoundArtifact19 (s : State19 GroupA19.sampleImg19)
    (_ts : Bool) (pubLog : List (Nat × Int)) (outArr : Array Int) : GroupF19.Artifact19 :=
  let chosenAct : Nat :=
    match pubLog with
    | (act, _) :: _ => act
    | [] => 1
  let retVal : Int :=
    if chosenAct = 0 then
      match outArr[2]? with
      | some v => v
      | none => 57200
    else
      85800
  let excVal : Int :=
    match outArr[3]? with
    | some v => v
    | none => 1400
  { matterId      := s.2.matterId
    matterVersion := s.2.matterVersion
    runId         := s.2.runId
    role          := .lhFormalDelivery
    effectiveCap  := 28600
    excessAmount  := excVal
    returnAmount  := retVal
    penaltyAmount := 28600
    debtLines     := depositWitnessArtifactDebts19
    checkedKeys   := [1, 2] }

/-- Grammar-sliced operator architecture (`V = 512 -> u_act = 3`, widened `dotAccBits = 34`,
    `offlineBuildBitOps = 2,000,000` so `N = 1` is unamortized while `N = 16` is amortized, with
    explicit headroom covering Stage 1–3 intake, controlled front, receipt gate, and replay checks). -/
def depositBoundArch19 : GroupE19.GrammarDotArch19 where
  numInputs               := 2
  stepsK                  := 2
  vocabTotal              := 512
  activeRows              := 3
  outDim                  := 2
  fanInBits               := 1
  lnDimBits               := 1
  bodyMAC                 := 32
  prunedBodyMAC           := 0
  bodyWeightWords         := 32
  prunedBodyWords         := 0
  lnBlocks                := 0
  natBitWidth             := 16
  candBitWidth            := 16
  natWordBytes            := 2
  candWordBytes           := 2
  trunkDotRows            := 8
  roundCostCoeff          := 2
  lutCallsPerStep         := 0
  lutCostCoeff            := 4
  lutWords                := 0
  trunkSlotMoveWords      := 64
  trunkCertOps            := 80
  guardBitOpsPerStep      := 4096
  condFallbackBitOps      := 4096
  condFallbackBytes       := 256
  sharedToolCalls         := 1
  candFallbackRescueCalls := 0
  humanFlag               := 0
  offlineBuildBitOps      := 2000000
  offlineBuildBytes       := 200
  offlineCertOps          := 50
  buildPeakBytes          := 4096
  runLiveWords            := 64
  fastLiveWords           := 32

/-- Roofline hardware interval band for the synthetic model-cost certificate. -/
def depositBoundBand19 : GroupE19.HardwareBand19 where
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

/-- Observable step receipt envelope decoder for matter `160`, version `1`, run `1`:
    marks wire envelope fault payload `-999` as `authActive = false` (triggering post-dispatch
    receipt-binding halt) while normal payloads decode within the authorization window.
    (Physical wire origin authenticity is governed by `ExternalReceiptTransportObligations19`.) -/
def depositReceiptMetaOf19 (_inp : Clocked.Input GroupA19.sampleImg19)
    (curT : Nat) (rawPayload : Int) : StepReceiptMeta19 where
  matterId      := 160
  matterVersion := 1
  runId         := 1
  stamp         := depositWitnessStamp19
  authActive    := decide (rawPayload ≠ -999)
  obsTime       := 20260115 + (curT : Int)

/-- Single-obligation (`K = 1`) bound statutory deposit system `concreteDepositSystem19`. -/
def concreteDepositSystem19 : BoundUnifiedSystem19 GroupA19.sampleImg19 Bool where
  rawObsOf                     := depositRawObsOf19
  statuteRule                  := depositWitnessRule19
  revokedIds                   := []
  transferOnlyIds              := []
  matterIdOf                   := fun _ => 160
  matterVersionOf              := fun _ => 1
  subjectsOf                   := fun _ => [101, 202]
  relationsOf                  := fun _ => [(586, 101, 202)]
  initObligationsOf            := fun _ => [1]
  authorityMaskOf              := fun _ => [0, 1]
  stampOf                      := fun _ => depositWitnessStamp19
  authExpiryOf                 := fun _ => 20260131
  receiptMetaOf                := depositReceiptMetaOf19
  actionRegOf                  := fun _ => ⟨0, by decide⟩
  encodeStepHist               := fun _ => []
  front                        := depositControlledFront19
  cutDim                       := 2
  cutBitWidth                  := 16
  quantScaleDiv                := 1
  gTrunk                       := depositBoundTrunk19
  grammarParentIds             := [0, 1]
  grammarScaleDiv              := 1
  grammarBox                   := ⟨0, 60000⟩
  activeGrammarRows            := depositBoundActiveRows19
  actionMenu                   := [0, 1]
  headNodeOfAction             := fun act => if act = 0 then 2 else 4
  trueTaskSpecOf               := fun _ => twoActionCouplingSpec19
  initTaskStateOf              := fun _ => false
  muStarAtOf                   := fun _ _ _ act => if act = 0 then 57200 else -57200
  muArchAtOf                   := fun _ _ act => if act = 0 then 57200 else -57200
  epsUnreal                    := 0
  deltaMargin                  := 114400
  layerSens                    := [1]
  layerDeltas                  := [0]
  nativeSolver19               := fun _ _ _ => 0
  buildArtifactOf              := buildDepositBoundArtifact19
  domainStatutoryCheck19       := fun _ art =>
    GroupF19.depositTerminalChecker19 160 1 28600 30000 [1, 2] art
  arch                         := depositBoundArch19
  band                         := depositBoundBand19
  holdInspectionCost19         := ⟨8, 144, 36, 0, 14, 0, 1⟩
  extraFallbackStepOverheadUB19 := CostVec19.zero
  gammaNum                     := 1
  gammaDen                     := 1
  perItemGain                  := 450000
  ramCapBytes                  := 65536

/-- Solvable acknowledged deposit case (`slot 0 = 1`, `contractCap = 28600`, `paidDeposit = 30000`). -/
def solvableDepositWorld19 : World19 GroupA19.sampleImg19 where
  xObs        := GroupA19.mkSampleInput19 1 [28600, 30000] ⟨by omega, by omega⟩
  yGold       := 57200
  teacherPriv := 57200
  receipts    := fun _ => 0

/-- Missing-evidence unacknowledged deposit case (`slot 0 = 0`, missing acknowledgement on key `2`). -/
def missingEvidenceHoldWorld19 : World19 GroupA19.sampleImg19 where
  xObs        := GroupA19.mkSampleInput19 0 [28600, 30000] ⟨by omega, by omega⟩
  yGold       := 0
  teacherPriv := 0
  receipts    := fun _ => 0

/-- Explicit 16-case mixed statutory deposit batch (`14` solvable `K = 1` cases + `2`
    missing-evidence lawful hold cases, `batch.length = 16`). -/
def syntheticDepositBatch16 : List (World19 GroupA19.sampleImg19) :=
  List.replicate 14 solvableDepositWorld19 ++ List.replicate 2 missingEvidenceHoldWorld19

private theorem solvableDepositWorld19_arrayEval :
    ∃ outArr : Array Int,
      evalMultiArrayChecked19 concreteDepositSystem19.sharedDAG19
        (derivedCutRep19 concreteDepositSystem19 solvableDepositWorld19.xObs).coords.toArray =
        some outArr ∧
      outArr.toList = [28600, 30000, 57200, 1400, -57200] := by
  have hCoords :
      (derivedCutRep19 concreteDepositSystem19 solvableDepositWorld19.xObs).coords =
        [28600, 30000] := by
    decide
  rw [hCoords]
  have hListEval :
      evalMultiChecked19 concreteDepositSystem19.sharedDAG19 [28600, 30000] =
        some [28600, 30000, 57200, 1400, -57200] := by
    decide
  let inArr := ([28600, 30000] : List Int).toArray
  have hInToList : inArr.toList = [28600, 30000] := rfl
  have hBridge := evalMultiArrayChecked19_toList_eq concreteDepositSystem19.sharedDAG19 inArr
  rw [hInToList, hListEval] at hBridge
  cases hRun : evalMultiArrayChecked19 concreteDepositSystem19.sharedDAG19 inArr with
  | none =>
    rw [hRun] at hBridge
    cases hBridge
  | some outArr =>
    rw [hRun] at hBridge
    simp only [Option.map_some, Option.some.injEq] at hBridge
    exact ⟨outArr, rfl, hBridge⟩

private theorem solvableDepositWorld19_isSolvable :
    SolvableInBoxCase19 concreteDepositSystem19 solvableDepositWorld19 := by
  obtain ⟨outArr, hArr, hOutList⟩ := solvableDepositWorld19_arrayEval
  have hBit :
      inBitRange19 (derivedCutRepAt19 concreteDepositSystem19 solvableDepositWorld19.xObs []) =
        true := by
    decide
  have hChk0 :
      derivedCheckedArrayOutAt19 concreteDepositSystem19 solvableDepositWorld19.xObs [] =
        some outArr := by
    unfold derivedCheckedArrayOutAt19
    dsimp only
    rw [if_pos hBit]
    exact hArr
  have hCoords :
      (derivedCutRep19 concreteDepositSystem19 solvableDepositWorld19.xObs).coords =
        [28600, 30000] := by
    decide
  have hInSize :
      (derivedCutRepAt19 concreteDepositSystem19 solvableDepositWorld19.xObs []).coords.toArray.size =
        concreteDepositSystem19.arch.numInputs := by
    change (derivedCutRep19 concreteDepositSystem19 solvableDepositWorld19.xObs).coords.toArray.toList.length = 2
    have hToL :
        (derivedCutRep19 concreteDepositSystem19 solvableDepositWorld19.xObs).coords.toArray.toList =
          (derivedCutRep19 concreteDepositSystem19 solvableDepositWorld19.xObs).coords := by
      simp
    rw [hToL, hCoords]
    rfl
  have hOutSize : outArr.size = 5 := by
    change outArr.toList.length = 5
    rw [hOutList]
    rfl
  have hHeadsIn : allActionHeadsInBounds19 concreteDepositSystem19 outArr = true := by
    unfold allActionHeadsInBounds19
    rw [hOutSize]
    decide
  have hAt2 : outArr[2]? = some 57200 := by
    have h : outArr[2]? = outArr.toList[2]? := by simp
    rw [h, hOutList]
    rfl
  have hAt3 : outArr[3]? = some 1400 := by
    have h : outArr[3]? = outArr.toList[3]? := by simp
    rw [h, hOutList]
    rfl
  have hAt4 : outArr[4]? = some (-57200) := by
    have h : outArr[4]? = outArr.toList[4]? := by simp
    rw [h, hOutList]
    rfl
  have hScore0 : derivedHeadScore19 concreteDepositSystem19 outArr 0 = 57200 := by
    unfold derivedHeadScore19
    have hH : concreteDepositSystem19.headNodeOfAction 0 = 2 := rfl
    rw [hH, hAt2]
  have hScore1 : derivedHeadScore19 concreteDepositSystem19 outArr 1 = -57200 := by
    unfold derivedHeadScore19
    have hH : concreteDepositSystem19.headNodeOfAction 1 = 4 := rfl
    rw [hH, hAt4]
  have hMenu :
      derivedLegalMenuAt19 concreteDepositSystem19 solvableDepositWorld19.xObs false = [0, 1] := by
    decide
  have hViab :
      derivedViableMenuAt19 concreteDepositSystem19 solvableDepositWorld19.xObs false 0 = [0] := by
    decide
  have hInit1 :
      (derivedInitState19 concreteDepositSystem19 solvableDepositWorld19.xObs).1 =
        solvableDepositWorld19.xObs := rfl
  have hLen0 : ([] : List Nat).length = 0 := rfl
  refine ⟨⟨[(1, 28600), (2, 30000)], depositWitnessRawClaims19, by decide⟩,
    by decide, by decide, ?_⟩
  change PrimaryStepsSucceed19 concreteDepositSystem19 solvableDepositWorld19
    (derivedInitState19 concreteDepositSystem19 solvableDepositWorld19.xObs)
    [1] (derivedInitState19 concreteDepositSystem19 solvableDepositWorld19.xObs) false 0 [] #[]
  refine ⟨⟨hBit, ⟨outArr, hArr, hInSize, hHeadsIn, ?_⟩,
    by rw [hInit1, hMenu]; decide, ?_, ?_⟩, by decide, by decide, ?_⟩
  · intro act hMem
    rw [hInit1, hMenu] at hMem
    rcases List.mem_cons.mp hMem with rfl | hTail
    · rw [hScore0]; decide
    · rcases List.mem_cons.mp hTail with rfl | hNil
      · rw [hScore1]; decide
      · cases hNil
  · intro b hbLegal hbNotViable
    rw [hInit1, hMenu] at hbLegal
    rw [hInit1, hLen0, hViab] at hbNotViable ⊢
    rcases List.mem_cons.mp hbLegal with rfl | hTail
    · exact False.elim (hbNotViable List.mem_cons_self)
    · rcases List.mem_cons.mp hTail with rfl | hNil
      · exact ⟨0, List.mem_cons_self, by decide⟩
      · cases hNil
  · intro act hMem
    rw [hInit1, hMenu] at hMem
    rcases List.mem_cons.mp hMem with rfl | hTail
    · decide
    · rcases List.mem_cons.mp hTail with rfl | hNil
      · decide
      · cases hNil
  · intro outArr' hOutEq aCand hCandViable
    rw [hInit1, hChk0] at hOutEq
    have hArrEq : outArr' = outArr := (Option.some.inj hOutEq).symm
    rw [hArrEq]
    rw [hInit1, hLen0, hViab] at hCandViable
    rcases List.mem_cons.mp hCandViable with rfl | hNil
    · have hArt :
          concreteDepositSystem19.buildArtifactOf
            (finalizeTerminalState19
              (applyObligationStepState19
                (derivedInitState19 concreteDepositSystem19 solvableDepositWorld19.xObs) [] 0
                (solvableDepositWorld19.receipts 0)) 9 [])
            ((concreteDepositSystem19.trueTaskSpecOf
              (derivedInitState19 concreteDepositSystem19 solvableDepositWorld19.xObs).1).transition
              false 0 (solvableDepositWorld19.receipts 0))
            ([] ++ [(0, solvableDepositWorld19.receipts 0)]) outArr =
          buildDepositBoundArtifact19
            (finalizeTerminalState19
              (applyObligationStepState19
                (derivedInitState19 concreteDepositSystem19 solvableDepositWorld19.xObs) [] 0 0) 9 [])
            true [(0, 0)] #[0, 0, 57200, 1400] := by
        change buildDepositBoundArtifact19
          (finalizeTerminalState19
            (applyObligationStepState19
              (derivedInitState19 concreteDepositSystem19 solvableDepositWorld19.xObs) [] 0 0) 9 [])
          true [(0, 0)] outArr = _
        unfold buildDepositBoundArtifact19
        rw [hAt2, hAt3]
        rfl
      dsimp only [PrimaryStepsSucceed19]
      rw [hArt]
      decide
    · cases hNil

private theorem missingEvidenceHoldWorld19_isUndetermined :
    UndeterminedHoldCase19 concreteDepositSystem19 missingEvidenceHoldWorld19 := by
  intro facts claims
  have hDet :
      derivedDetStatus19 concreteDepositSystem19 missingEvidenceHoldWorld19.xObs =
        .missingRequired [2] := by
    decide
  rw [hDet]
  intro hEq
  cases hEq

private theorem mem_replicate_eq19 {α : Type} {n : Nat} {a x : α}
    (h : x ∈ List.replicate n a) : x = a := by
  induction n with
  | zero => cases h
  | succ k ih =>
    simp only [List.replicate] at h
    rcases List.mem_cons.mp h with rfl | hTail
    · rfl
    · exact ih hTail

private theorem map_append_local19 {α β : Type} (fn : α → β) (xs ys : List α) :
    (xs ++ ys).map fn = xs.map fn ++ ys.map fn := by
  induction xs with
  | nil => rfl
  | cons x tl ih => simp only [List.cons_append, List.map_cons, ih]

private theorem countOutcome19_append19 {f : Origin.Image}
    (tag : OutcomeTag19) (rs1 rs2 : List (GroupF19.RunRecord19 f)) :
    GroupF19.countOutcome19 tag (rs1 ++ rs2) =
      GroupF19.countOutcome19 tag rs1 + GroupF19.countOutcome19 tag rs2 := by
  induction rs1 with
  | nil => simp [GroupF19.countOutcome19]
  | cons r tl ih =>
    simp only [List.cons_append, GroupF19.countOutcome19, ih]
    omega

private theorem countOutcome19_map_replicate19 {f : Origin.Image} {W : Type}
    (fn : W → GroupF19.RunRecord19 f) (tag : OutcomeTag19) (w : W) (n : Nat) :
    GroupF19.countOutcome19 tag ((List.replicate n w).map fn) =
      if (fn w).outcome = tag then n else 0 := by
  induction n with
  | zero =>
    simp only [List.replicate, List.map, GroupF19.countOutcome19]
    split <;> rfl
  | succ k ih =>
    simp only [List.replicate, List.map_cons, GroupF19.countOutcome19, ih]
    split <;> omega

/-- **Single-Obligation (`K = 1`) Synthetic 16-Case Statutory Deposit Batch Model-Satisfiability
    Witness (`Closure19.nonVacuousConcreteInstance`)**:
    Explicitly labeled `depositBatchWitnessKind19 = .syntheticModelWitness` and
    `depositSingleStepObligationCount19 = 1` (`initObligationsOf = [1]`, never claiming physical
    silicon timing or multi-step coverage beyond `K = 1`; multi-step `K = 2` sequential & post-debit
    recovery is proved in `twoStepAndPostDebitStatefulClosure19`). Instantiates `Closure19.endToEndJoint`
    on `concreteDepositSystem19` and `syntheticDepositBatch16` (`14` solvable deposit cases +
    `2` missing-evidence holds = `16`), proving:
    1. All premises of `Closure19.endToEndJoint` are simultaneously inhabited without vacuity;
    2. Across `xObs -> front.phi0 -> derivedCutRep19 -> evalMultiArrayChecked19 -> argmaxMenu19`,
       solvable cases output `[28600, 30000, 57200, 1400, -57200]`, execute `executedLog = [(0, 0)]`,
       discharge `openObligations = []`, and satisfy `GroupA19.SatisfiesTrueTask19 = true` and
       `depositTerminalChecker19 = true`;
    3. Exact 16-case four-outcome ledger: `countPrim19 = 14`, `countFb19 = 0`, `countHold19 = 2`,
       `countAbort19 = 0` (`14 + 0 + 2 + 0 = 16`), with both holds emitting `releasedArtifact = none`
       and `workChecklist = [2]` while keeping their non-zero inspection cost in `batchTotalCost19`;
    4. Honest amortization contrast on the exact same system: at single-case `N = 1`, offline build
       cost is NOT yet amortized (`batchNatTotalModelTicksLB19 < batchCandTotalModelTicksUB19`),
       whereas across the 16-case mixed batch `N = 16`, summed candidate model cost strictly beats
       native (`batchCandTotalModelTicksUB19 < batchNatTotalModelTicksLB19`) and satisfies
       `CostCertificateCriterion19`. -/
theorem nonVacuousConcreteInstance :
    depositBatchWitnessKind19 = .syntheticModelWitness ∧
    (concreteDepositSystem19.initObligationsOf solvableDepositWorld19.xObs).length =
      depositSingleStepObligationCount19 ∧
    syntheticDepositBatch16.length = 16 ∧
    (∃ outArr : Array Int,
      derivedCheckedArrayOut19 concreteDepositSystem19 solvableDepositWorld19.xObs =
        some outArr ∧
      outArr.toList = [28600, 30000, 57200, 1400, -57200]) ∧
    (runBoundSystem19 concreteDepositSystem19 solvableDepositWorld19).executedLog = [(0, 0)] ∧
    (runBoundSystem19 concreteDepositSystem19 solvableDepositWorld19).executedAction = some 0 ∧
    GroupA19.SatisfiesTrueTask19 twoActionCouplingSpec19 false [0] = true ∧
    (runBoundSystem19 concreteDepositSystem19 missingEvidenceHoldWorld19).record.outcome =
      .lawfulHoldOrReview ∧
    (runBoundSystem19 concreteDepositSystem19 missingEvidenceHoldWorld19).record.releasedArtifact =
      none ∧
    (runBoundSystem19 concreteDepositSystem19 missingEvidenceHoldWorld19).record.workChecklist =
      [2] ∧
    GroupF19.countPrim19 (runBatchRecords19 concreteDepositSystem19 syntheticDepositBatch16) = 14 ∧
    GroupF19.countFb19 (runBatchRecords19 concreteDepositSystem19 syntheticDepositBatch16) = 0 ∧
    GroupF19.countHold19 (runBatchRecords19 concreteDepositSystem19 syntheticDepositBatch16) = 2 ∧
    GroupF19.countAbort19 (runBatchRecords19 concreteDepositSystem19 syntheticDepositBatch16) = 0 ∧
    batchNatTotalModelTicksLB19 concreteDepositSystem19 [solvableDepositWorld19] <
      batchCandTotalModelTicksUB19 concreteDepositSystem19 [solvableDepositWorld19] ∧
    batchCandTotalModelTicksUB19 concreteDepositSystem19 syntheticDepositBatch16 <
      batchNatTotalModelTicksLB19 concreteDepositSystem19 syntheticDepositBatch16 ∧
    GroupE19.CostCertificateCriterion19
      (concreteDepositSystem19.costCertForBatch19 syntheticDepositBatch16) := by
  have hSolvExec := solvableInBoxCase_executes_viable_primary19
    concreteDepositSystem19 solvableDepositWorld19 solvableDepositWorld19_isSolvable (by decide)
  obtain ⟨outArr, tsFinal, hChkOut, _, _, _, hOutEqEval, hLogLen, _, _, _,
    hReplayOk, hGoalOk, hSolvOut, _hSolvCostLe, hSolvNoHold⟩ := hSolvExec
  have hCoords :
      (derivedCutRep19 concreteDepositSystem19 solvableDepositWorld19.xObs).coords =
        [28600, 30000] := by
    decide
  have hEvalVals :
      evalMulti19 concreteDepositSystem19.sharedDAG19 [28600, 30000] =
        [28600, 30000, 57200, 1400, -57200] := by
    decide
  have hOutToList : outArr.toList = [28600, 30000, 57200, 1400, -57200] := by
    rw [hOutEqEval, hCoords, hEvalVals]
  have hAtIdx := (runBoundSystem19_multiStepExecutionLaw
    concreteDepositSystem19 solvableDepositWorld19).2.2.2.2.1
  have hExecLogEq :
      (runBoundSystem19 concreteDepositSystem19 solvableDepositWorld19).executedLog = [(0, 0)] := by
    cases hL : (runBoundSystem19 concreteDepositSystem19 solvableDepositWorld19).executedLog with
    | nil =>
      rw [hL] at hLogLen
      cases hLogLen
    | cons p0 tl =>
      cases tl with
      | cons _ _ =>
        rw [hL] at hLogLen
        cases hLogLen
      | nil =>
        rcases p0 with ⟨act0, rcpt0⟩
        have hR0 := hAtIdx 0 (by rw [hL]; dsimp only [List.length]; omega)
        rw [hL] at hR0
        change some rcpt0 = some 0 at hR0
        have hRcptZero : rcpt0 = 0 := Option.some.inj hR0
        subst hRcptZero
        rw [hL] at hReplayOk
        by_cases hA0 : act0 = 0
        · subst hA0
          rfl
        · unfold replayTaskLog19 at hReplayOk
          have hTs0 : concreteDepositSystem19.initTaskStateOf solvableDepositWorld19.xObs = false := rfl
          rw [hTs0] at hReplayOk
          cases hIf : (decide (act0 ∈ concreteDepositSystem19.authorityMaskOf
              solvableDepositWorld19.xObs) &&
            (concreteDepositSystem19.trueTaskSpecOf
              solvableDepositWorld19.xObs).stepLegal false act0) with
          | false =>
            have hIfNe : ¬ ((decide (act0 ∈ concreteDepositSystem19.authorityMaskOf
                solvableDepositWorld19.xObs) &&
              (concreteDepositSystem19.trueTaskSpecOf
                solvableDepositWorld19.xObs).stepLegal false act0) = true) := by
              rw [hIf]; decide
            rw [if_neg hIfNe] at hReplayOk
            cases hReplayOk
          | true =>
            rw [if_pos hIf] at hReplayOk
            unfold replayTaskLog19 at hReplayOk
            have hTsFalse :
                (concreteDepositSystem19.trueTaskSpecOf solvableDepositWorld19.xObs).transition
                  false act0 0 = false := by
              change decide (act0 = 0) = false
              exact Bool.eq_false_iff.mpr (fun ht => hA0 (of_decide_eq_true ht))
            rw [hTsFalse] at hReplayOk
            have hGoalFalse : tsFinal = false := (Option.some.inj hReplayOk).symm
            subst hGoalFalse
            cases hGoalOk
  have hExecZero :
      (runBoundSystem19 concreteDepositSystem19 solvableDepositWorld19).executedAction = some 0 := by
    unfold BoundCaseRun19.executedAction
    rw [hExecLogEq]
  have hHoldInfo := undeterminedHoldCase_routes_to_hold19
    concreteDepositSystem19 missingEvidenceHoldWorld19 missingEvidenceHoldWorld19_isUndetermined
  have hHoldChecklist :
      (runBoundSystem19 concreteDepositSystem19 missingEvidenceHoldWorld19).record.workChecklist =
        [2] := by
    have hDetMiss :
        derivedDetStatus19 concreteDepositSystem19 missingEvidenceHoldWorld19.xObs =
          .missingRequired [2] := by
      decide
    have hRouteMiss :
        GroupF19.stage3Route19
          (derivedDetStatus19 concreteDepositSystem19 missingEvidenceHoldWorld19.xObs) none =
        .escalateHumanHold [2] 1 := by
      rw [hDetMiss]; rfl
    rw [runBoundSystem19_of_escalateHold
      concreteDepositSystem19 missingEvidenceHoldWorld19 [2] 1 hRouteMiss]
  let recFn := fun w => (runBoundSystem19 concreteDepositSystem19 w).record
  have hCountTag : ∀ tag : OutcomeTag19,
      GroupF19.countOutcome19 tag
        (runBatchRecords19 concreteDepositSystem19 syntheticDepositBatch16) =
      (if OutcomeTag19.primarySuccess = tag then 14 else 0) +
      (if OutcomeTag19.lawfulHoldOrReview = tag then 2 else 0) := by
    intro tag
    unfold runBatchRecords19 syntheticDepositBatch16
    rw [map_append_local19, countOutcome19_append19,
        countOutcome19_map_replicate19 recFn tag solvableDepositWorld19 14,
        countOutcome19_map_replicate19 recFn tag missingEvidenceHoldWorld19 2]
    dsimp only [recFn]
    rw [hSolvOut, hHoldInfo.2.1]
  have hPrim14 :
      GroupF19.countPrim19
        (runBatchRecords19 concreteDepositSystem19 syntheticDepositBatch16) = 14 :=
    hCountTag .primarySuccess
  have hFb0 :
      GroupF19.countFb19
        (runBatchRecords19 concreteDepositSystem19 syntheticDepositBatch16) = 0 :=
    hCountTag .fallbackSuccess
  have hHold2 :
      GroupF19.countHold19
        (runBatchRecords19 concreteDepositSystem19 syntheticDepositBatch16) = 2 :=
    hCountTag .lawfulHoldOrReview
  have hAbort0 :
      GroupF19.countAbort19
        (runBatchRecords19 concreteDepositSystem19 syntheticDepositBatch16) = 0 :=
    hCountTag .faultOrBudgetAbort
  have hUnamortizedN1 :
      batchNatTotalModelTicksLB19 concreteDepositSystem19 [solvableDepositWorld19] <
        batchCandTotalModelTicksUB19 concreteDepositSystem19 [solvableDepositWorld19] := by
    have hNatSingleLtOff :
        costVecNatModelTicksLB19 concreteDepositSystem19.band
          concreteDepositSystem19.nativeCaseCostLB19 <
        concreteDepositSystem19.offlineModelTicksUB19 := by
      decide
    have hNoHoldNe :
        ¬ (derivedSpecPermitsHold19 concreteDepositSystem19 solvableDepositWorld19.xObs = true) := by
      rw [hSolvNoHold]; decide
    simp only [batchNatTotalModelTicksLB19, batchCandTotalModelTicksUB19,
      GroupE19.batchCaseCostSum19]
    unfold caseNatModelTicksLB19
    rw [if_neg hNoHoldNe]
    omega
  have hCases :
      ∀ w ∈ syntheticDepositBatch16,
        SolvableInBoxCase19 concreteDepositSystem19 w ∨
        FallbackRecoverableCase19 concreteDepositSystem19 w ∨
        UndeterminedHoldCase19 concreteDepositSystem19 w := by
    intro w hw
    unfold syntheticDepositBatch16 at hw
    rcases List.mem_append.mp hw with hLeft | hRight
    · rw [mem_replicate_eq19 hLeft]
      exact Or.inl solvableDepositWorld19_isSolvable
    · rw [mem_replicate_eq19 hRight]
      exact Or.inr (Or.inr missingEvidenceHoldWorld19_isUndetermined)
  have hRes :
      BoundResourcePremises19 concreteDepositSystem19 syntheticDepositBatch16 2700000 100 := by
    refine
      { dagFitsBitWidth := by decide
        trunkFits := by
          unfold GroupE19.TrunkFitsGrammarArch19 GroupE19.dagNodesCost19
            GroupE19.dagNodeArrayCost19 GroupE19.dotWidenedAccBits19
            CostVec19.add CostVec19.zero concreteDepositSystem19
            depositBoundArch19 depositBoundTrunk19
          dsimp only
          decide
        activeRowsLen := rfl
        parentIdsLen := rfl
        rowWidthsMatch := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hT1
          · rfl
          · rcases List.mem_cons.mp hT1 with rfl | hT2
            · rfl
            · rcases List.mem_cons.mp hT2 with rfl | hNil
              · rfl
              · cases hNil
        stepsPos := by decide
        grammarSliced := by decide
        outDimPos := by decide
        fanInCovered := by decide
        lnDimCovered := by decide
        pruneMACLe := by decide
        pruneWordsLe := by decide
        bitWidthNonWiden := by decide
        candWordPos := by decide
        wordBytesNonWiden := by decide
        natBitMinPos := by decide
        candFastLeDram := by decide
        gammaPos := by decide
        gammaLeDen := by decide
        isaRetention := by decide
        gainPos := by decide
        primaryEnvelopeFitsArch := by decide
        netEliminatedClears := by
          unfold GroupE19.retainedStepUnits19 GroupE19.eliminatedStepUnits19
            GroupE19.addedStepBitOps19 GroupE19.candUBFromGrammarArch19
            GroupE19.effLutMemUnit19 GroupE19.dotWidenedAccBits19
            GroupE19.layerNormWidenedAccBits19
            concreteDepositSystem19 depositBoundArch19 depositBoundBand19
          dsimp only
          have hFits : (0 ≤ 4096) := by omega
          rw [if_pos hFits]
          omega
        primaryCaseGainClears := by decide
        fallbackPenaltyBounded := by decide
        holdOverheadBounded := by decide
        batchPrimaryAmortizesAll := by
          rw [hPrim14, hFb0, hHold2]
          unfold BoundUnifiedSystem19.offlineModelTicksUB19
            GroupE19.candOfflineTicks19 GroupE19.candOffFromGrammarArch19
            concreteDepositSystem19 depositBoundArch19 depositBoundBand19
          dsimp only
          omega
        buildRamFits := by decide
        runRamFits := by
          unfold GroupE19.candOffFromGrammarArch19 GroupE19.candUBFromGrammarArch19
            concreteDepositSystem19 depositBoundArch19
          dsimp only
          omega
        fastRamFits := by decide }
  have hJoint := endToEndJoint
    concreteDepositSystem19 syntheticDepositBatch16 2700000 100
    (by decide) (by decide) hCases hRes
  exact ⟨rfl,
    rfl,
    by decide,
    ⟨outArr, hChkOut, hOutToList⟩,
    hExecLogEq,
    hExecZero,
    by decide,
    hHoldInfo.2.1,
    hHoldInfo.2.2.1,
    hHoldChecklist,
    hPrim14,
    hFb0,
    hHold2,
    hAbort0,
    hUnamortizedN1,
    hJoint.sameBatchModelCostDominance.2.2.2.2,
    hJoint.sameBatchModelCostDominance.2.2.2.1⟩

/-! ## 7. Two-Step Sequential (`0 --a--> 1 --b--> 2`) & Post-Debit Failed-Receipt Stateful
    Reconciliation Witness (`Closure19.twoStepAndPostDebitStatefulClosure19`) -/

/-- State-dependent step legality for the 4-state legal escrow payment & settlement task:
    - State `0` (`init_undebited`): allows `0` (`debitEscrowA`) or distraction `3` (`prematureCloseD`);
    - State `1` (`debited_pending_settle`): allows `1` (`settleReleaseB`) or distraction `3`;
      strictly forbids `0` (`twoStepStepLegal19 1 0 = false` — no duplicate debit!);
    - State `2` (`settled_terminal`): terminal goal state;
    - State `3` (`debited_rcpt_failed`): post-debit failed-receipt state; strictly forbids `0`
      (`twoStepStepLegal19 3 0 = false` — anti-double-payment!) and allows ONLY `2`
      (`reconcileAfterFaultC`). -/
def twoStepStepLegal19 : Nat → Nat → Bool
  | 0, 0 => true
  | 0, 3 => true
  | 1, 1 => true
  | 1, 3 => true
  | 3, 2 => true
  | _, _ => false

/-- Multi-step receipt-dependent transition function for the 4-state payment & settlement task:
    - `0 --(debitEscrowA = 0, rcpt = 1)--> 1` (`debited_pending_settle`);
    - `0 --(debitEscrowA = 0, rcpt ≠ 1)--> 3` (`debited_rcpt_failed`, side-effect recorded!);
    - `1 --(settleReleaseB = 1, rcpt = 1)--> 2` (`settled_terminal`);
    - `3 --(reconcileAfterFaultC = 2, rcpt = 1)--> 2` (`settled_terminal` via fresh receipt). -/
def twoStepTransition19 (ts act : Nat) (rcpt : Int) : Nat :=
  match ts, act with
  | 0, 0 => if rcpt = 1 then 1 else 3
  | 1, 1 => if rcpt = 1 then 2 else 1
  | 3, 2 => if rcpt = 1 then 2 else 3
  | _, _ => ts

/-- Multi-step legal payment & settlement task specification (`terminalGoal` holds ONLY at `2`). -/
def twoStepPaymentSpec19 : GroupA19.TrueTaskSpec19 Nat Nat Int where
  admissibleReceipts := [1]
  stepLegal          := twoStepStepLegal19
  transition         := twoStepTransition19
  terminalGoal       := fun ts => decide (ts = 2)

/-- Counts occurrences of `targetAct` in a causal `(action, receipt)` execution log. -/
def countActionInLog19 (targetAct : Nat) : List (Nat × Int) → Nat
  | [] => 0
  | (act, _) :: rest => (if act = targetAct then 1 else 0) + countActionInLog19 targetAct rest

/-- Encodes causal step history length into `[pubLog.length]` for `twoStepControlledFrontPhi0`. -/
def twoStepEncodeHist19 (pubLog : List (Nat × Int)) : List Int :=
  [(pubLog.length : Int)]

/-- History-conditioned causal front:
    - At step `0` (`pubLog = []`, `hist = [0]`): projects `[escrowAmount, 0]`;
    - At step `1` (`pubLog ≠ []`, `hist = [1]`): projects `[0, escrowAmount]`. -/
def twoStepControlledFrontPhi0 (inp : Clocked.Input GroupA19.sampleImg19)
    (hist : List Int) : List Int :=
  let amt := clampDepositCoord19 ((inp.val.raw[1]?).getD 0)
  let stepCode := (hist[0]?).getD 0
  if stepCode = 0 then
    [amt, clampDepositCoord19 0]
  else
    [clampDepositCoord19 0, amt]

/-- Three active grammar head rows for the 2-step shared `MultiDAG19`:
    - Row 0 (node `2`, head for `debitEscrowA = 0`): `x0 - x1` (`+10000` at step 0, `-10000` at step 1);
    - Row 1 (node `3`, head for `settleReleaseB = 1`): `-x0 + x1` (`-10000` at step 0, `+10000` at step 1);
    - Row 2 (node `4`, head for distraction/non-primary actions `2, 3`): `-5000`. -/
def twoStepActiveRows19 : List (Int × List Int) :=
  [(0, [1, -1]), (0, [-1, 1]), (-5000, [0, 0])]

/-- History-conditioned `GroupC19.ControlledFront19` executing the 2-coordinate trunk extraction DAG. -/
def twoStepControlledFront19 :
    GroupC19.ControlledFront19 (Clocked.Input GroupA19.sampleImg19) Int where
  phi0      := twoStepControlledFrontPhi0
  outBoxes  := [⟨0, 60000⟩, ⟨0, 60000⟩]
  dag       := depositBoundTrunk19
  tables    := []
  boxSound  := fun inp hist => by
    unfold twoStepControlledFrontPhi0
    dsimp only
    by_cases h0 : (hist[0]?).getD 0 = 0
    · rw [if_pos h0]
      exact .cons (clampDepositCoord19_in_box _) (.cons (clampDepositCoord19_in_box 0) .nil)
    · rw [if_neg h0]
      exact .cons (clampDepositCoord19_in_box 0) (.cons (clampDepositCoord19_in_box _) .nil)
  topoSound := by decide

/-- Stateful fallback solver: inspects current `TaskState` (`0 -> debit 0`, `1 -> settle 1`,
    `3 -> reconcile 2` without ever re-debiting in state `3`). -/
def twoStepNativeSolver19 (_inp : Clocked.Input GroupA19.sampleImg19)
    (ts : Nat) (_pubLog : List (Nat × Int)) : Nat :=
  if ts = 0 then 0
  else if ts = 1 then 1
  else if ts = 3 then 2
  else 3

/-- Multi-step settlement artifact recording exact debit multiplicity (`countActionInLog19 0 * 10000`),
    settled release amount (`10000` iff `ts = 2`), and executed transition count (`pubLog.length`). -/
def buildTwoStepArtifact19 (s : State19 GroupA19.sampleImg19)
    (ts : Nat) (pubLog : List (Nat × Int)) (_outArr : Array Int) : GroupF19.Artifact19 :=
  let debitedTotal : Int := (countActionInLog19 0 pubLog : Int) * 10000
  let settledTotal : Int := if ts = 2 then 10000 else 0
  { matterId      := s.2.matterId
    matterVersion := s.2.matterVersion
    runId         := s.2.runId
    role          := .lhFormalDelivery
    effectiveCap  := debitedTotal
    excessAmount  := (pubLog.length : Int)
    returnAmount  := settledTotal
    penaltyAmount := 10000
    debtLines     := depositWitnessArtifactDebts19
    checkedKeys   := [1, 2] }

/-- Anti-double-payment statutory settlement checker: requires formal delivery role, exact single
    debit (`effectiveCap = 10000`, rejecting `0` or double-debited `20000`), settled terminal
    release (`returnAmount = 10000`), and 2-step completion (`excessAmount = 2`). -/
def twoStepDomainCheck19 (_inp : Clocked.Input GroupA19.sampleImg19)
    (art : GroupF19.Artifact19) : Bool :=
  decide (art.matterId = 160 ∧
          art.matterVersion = 1 ∧
          art.role = .lhFormalDelivery ∧
          art.effectiveCap = 10000 ∧
          art.returnAmount = 10000 ∧
          art.excessAmount = 2)

/-- History-conditioned ideal/architecture score profile for `twoStepPaymentSystem19`. -/
def twoStepMuProfile19 (_inp : Clocked.Input GroupA19.sampleImg19)
    (pubLog : List (Nat × Int)) (act : Nat) : Int :=
  if pubLog.isEmpty then
    if act = 0 then 10000 else if act = 1 then -10000 else -5000
  else
    if act = 0 then -10000 else if act = 1 then 10000 else -5000

/-- Complete two-obligation (`K = 2`, `initObligationsOf = [1, 2]`) bound multi-step payment and
    settlement system instantiating the exact same `BoundUnifiedSystem19` carrier. -/
def twoStepPaymentSystem19 : BoundUnifiedSystem19 GroupA19.sampleImg19 Nat where
  rawObsOf              := depositRawObsOf19
  statuteRule           := depositWitnessRule19
  revokedIds            := []
  transferOnlyIds       := []
  matterIdOf            := fun _ => 160
  matterVersionOf       := fun _ => 1
  subjectsOf            := fun _ => [301, 302]
  relationsOf           := fun _ => [(587, 301, 302)]
  initObligationsOf     := fun _ => [1, 2]
  authorityMaskOf       := fun _ => [0, 1, 2, 3]
  stampOf               := fun _ => depositWitnessStamp19
  authExpiryOf          := fun _ => 20260131
  receiptMetaOf         := depositReceiptMetaOf19
  actionRegOf           := fun _ => ⟨0, by decide⟩
  encodeStepHist        := twoStepEncodeHist19
  front                 := twoStepControlledFront19
  cutDim                := 2
  cutBitWidth           := 16
  quantScaleDiv         := 1
  gTrunk                := depositBoundTrunk19
  grammarParentIds      := [0, 1]
  grammarScaleDiv       := 1
  grammarBox            := ⟨0, 60000⟩
  activeGrammarRows     := twoStepActiveRows19
  actionMenu            := [0, 1, 2, 3]
  headNodeOfAction      := fun act => if act = 0 then 2 else if act = 1 then 3 else 4
  trueTaskSpecOf        := fun _ => twoStepPaymentSpec19
  initTaskStateOf       := fun _ => 0
  muStarAtOf            := fun inp _ts pubLog act => twoStepMuProfile19 inp pubLog act
  muArchAtOf            := twoStepMuProfile19
  epsUnreal             := 0
  deltaMargin           := 15000
  layerSens             := [1]
  layerDeltas           := [0]
  nativeSolver19        := twoStepNativeSolver19
  buildArtifactOf       := buildTwoStepArtifact19
  domainStatutoryCheck19       := twoStepDomainCheck19
  arch                         := depositBoundArch19
  band                         := depositBoundBand19
  holdInspectionCost19         := ⟨8, 144, 36, 0, 14, 0, 1⟩
  extraFallbackStepOverheadUB19 := ⟨50, 40000, 128, 0, 16, 0, 0⟩
  gammaNum                     := 1
  gammaDen                     := 1
  perItemGain                  := 450000
  ramCapBytes                  := 65536

/-- Diagnostic faulty fallback variant attempting duplicate debit (`nativeSolver19 := 0`)
    after a failed step-0 debit receipt; blocked by `twoStepStepLegal19 3 0 = false`. -/
def doubleDebitAttemptSystem19 : BoundUnifiedSystem19 GroupA19.sampleImg19 Nat :=
  { twoStepPaymentSystem19 with
    nativeSolver19 := fun _ _ _ => 0 }

/-- Normal 2-step payment world (`escrow = 10000`, `w.receipts 0 = 1`, `w.receipts 1 = 1`). -/
def twoStepNormalWorld19 : World19 GroupA19.sampleImg19 where
  xObs        := GroupA19.mkSampleInput19 1 [10000, 10000] ⟨by omega, by omega⟩
  yGold       := 10000
  teacherPriv := 10000
  receipts    := fun _ => 1

/-- Post-debit failed-receipt recovery world:
    - Step `0` (`curT = 0`) dispatches `debitEscrowA = 0` and receives error receipt `w.receipts 0 = -1`
      transitioning `0 -> 3` (`debited_rcpt_failed`);
    - Step `1` (`curT = 1`) in latched fallback consumes fresh confirmation receipt `w.receipts 1 = 1`
      on `reconcileAfterFaultC = 2` transitioning `3 -> 2` (`settled_terminal`). -/
def twoStepPostDebitFailWorld19 : World19 GroupA19.sampleImg19 where
  xObs        := GroupA19.mkSampleInput19 1 [10000, 10000] ⟨by omega, by omega⟩
  yGold       := 10000
  teacherPriv := 10000
  receipts    := fun t => if t = 0 then -1 else 1

/-- Persistent receipt-failure diagnostic world (`w.receipts 0 = -1` AND `w.receipts 1 = -1`),
    proving step-1 recovery genuinely depends on fresh receipt `w.receipts 1` and fails closed
    when `w.receipts 1` also fails. -/
def twoStepPostDebitBothFailWorld19 : World19 GroupA19.sampleImg19 where
  xObs        := GroupA19.mkSampleInput19 1 [10000, 10000] ⟨by omega, by omega⟩
  yGold       := 10000
  teacherPriv := 10000
  receipts    := fun _ => -1

/-- Post-dispatch receipt-binding fault diagnostic world (`w.receipts 0 = -999`), where external
    debit action `0` has ALREADY been dispatched at `curT = 0` and the incoming receipt fails
    envelope authentication (`checked.1 = false`), verifying retention of unknown-side-effect
    logs (`executedLog = [(0, -999)]`, `unverifiedDispatches = [(0, 0, -999)]`) and pending
    human-verification checklist (`workChecklist = [1, 2]`, `openObligations = [1, 2]`). -/
def twoStepPostDispatchBindErrWorld19 : World19 GroupA19.sampleImg19 where
  xObs        := GroupA19.mkSampleInput19 1 [10000, 10000] ⟨by omega, by omega⟩
  yGold       := 10000
  teacherPriv := 10000
  receipts    := fun t => if t = 0 then -999 else 1

/-- Missing-evidence lawful hold world on the 2-step system (`slot 0 = 0`). -/
def twoStepMissingHoldWorld19 : World19 GroupA19.sampleImg19 where
  xObs        := GroupA19.mkSampleInput19 0 [10000, 10000] ⟨by omega, by omega⟩
  yGold       := 0
  teacherPriv := 0
  receipts    := fun _ => 1

/-- Explicit 16-case mixed 2-step batch (`13` normal 2-step primary cases + `1` post-debit
    failed-receipt stateful fallback case + `2` missing-evidence hold cases = `16` cases). -/
def syntheticTwoStepBatch16 : List (World19 GroupA19.sampleImg19) :=
  List.replicate 13 twoStepNormalWorld19 ++
    List.replicate 1 twoStepPostDebitFailWorld19 ++
    List.replicate 2 twoStepMissingHoldWorld19

private theorem twoStepStep0_arrayEval :
    ∃ outArr0 : Array Int,
      evalMultiArrayChecked19 twoStepPaymentSystem19.sharedDAG19
        (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs []).coords.toArray =
        some outArr0 ∧
      outArr0.toList = [10000, 0, 10000, -10000, -5000] := by
  have hCoords0 :
      (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs []).coords =
        [10000, 0] := by
    decide
  rw [hCoords0]
  have hList0 :
      evalMultiChecked19 twoStepPaymentSystem19.sharedDAG19 [10000, 0] =
        some [10000, 0, 10000, -10000, -5000] := by
    decide
  let inArr0 := ([10000, 0] : List Int).toArray
  have hInToL : inArr0.toList = [10000, 0] := rfl
  have hBridge := evalMultiArrayChecked19_toList_eq twoStepPaymentSystem19.sharedDAG19 inArr0
  rw [hInToL, hList0] at hBridge
  cases hRun : evalMultiArrayChecked19 twoStepPaymentSystem19.sharedDAG19 inArr0 with
  | none =>
    rw [hRun] at hBridge; cases hBridge
  | some outArr0 =>
    rw [hRun] at hBridge
    simp only [Option.map_some, Option.some.injEq] at hBridge
    exact ⟨outArr0, rfl, hBridge⟩

private theorem twoStepStep1_arrayEval :
    ∃ outArr1 : Array Int,
      evalMultiArrayChecked19 twoStepPaymentSystem19.sharedDAG19
        (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs [(0, 1)]).coords.toArray =
        some outArr1 ∧
      outArr1.toList = [0, 10000, -10000, 10000, -5000] := by
  have hCoords1 :
      (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs [(0, 1)]).coords =
        [0, 10000] := by
    decide
  rw [hCoords1]
  have hList1 :
      evalMultiChecked19 twoStepPaymentSystem19.sharedDAG19 [0, 10000] =
        some [0, 10000, -10000, 10000, -5000] := by
    decide
  let inArr1 := ([0, 10000] : List Int).toArray
  have hInToL : inArr1.toList = [0, 10000] := rfl
  have hBridge := evalMultiArrayChecked19_toList_eq twoStepPaymentSystem19.sharedDAG19 inArr1
  rw [hInToL, hList1] at hBridge
  cases hRun : evalMultiArrayChecked19 twoStepPaymentSystem19.sharedDAG19 inArr1 with
  | none =>
    rw [hRun] at hBridge; cases hBridge
  | some outArr1 =>
    rw [hRun] at hBridge
    simp only [Option.map_some, Option.some.injEq] at hBridge
    exact ⟨outArr1, rfl, hBridge⟩

private theorem twoStepNormalWorld19_isSolvable :
    SolvableInBoxCase19 twoStepPaymentSystem19 twoStepNormalWorld19 := by
  obtain ⟨outArr0, hArr0, hList0⟩ := twoStepStep0_arrayEval
  obtain ⟨outArr1, hArr1, hList1⟩ := twoStepStep1_arrayEval
  have hBit0 :
      inBitRange19 (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs []) =
        true := by
    decide
  have hBit1 :
      inBitRange19 (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs [(0, 1)]) =
        true := by
    decide
  have hChk0 :
      derivedCheckedArrayOutAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs [] =
        some outArr0 := by
    unfold derivedCheckedArrayOutAt19
    dsimp only
    rw [if_pos hBit0]
    exact hArr0
  have hChk1 :
      derivedCheckedArrayOutAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs [(0, 1)] =
        some outArr1 := by
    unfold derivedCheckedArrayOutAt19
    dsimp only
    rw [if_pos hBit1]
    exact hArr1
  have hCoords0 :
      (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs []).coords =
        [10000, 0] := by
    decide
  have hCoords1 :
      (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs [(0, 1)]).coords =
        [0, 10000] := by
    decide
  have hInSize0 :
      (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs []).coords.toArray.size =
        twoStepPaymentSystem19.arch.numInputs := by
    change (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs []).coords.toArray.toList.length = 2
    have hToL :
        (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs []).coords.toArray.toList =
          (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs []).coords := by
      simp
    rw [hToL, hCoords0]
    rfl
  have hInSize1 :
      (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs [(0, 1)]).coords.toArray.size =
        twoStepPaymentSystem19.arch.numInputs := by
    change (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs [(0, 1)]).coords.toArray.toList.length = 2
    have hToL :
        (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs [(0, 1)]).coords.toArray.toList =
          (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs [(0, 1)]).coords := by
      simp
    rw [hToL, hCoords1]
    rfl
  have hOutSize0 : outArr0.size = 5 := by
    change outArr0.toList.length = 5; rw [hList0]; rfl
  have hOutSize1 : outArr1.size = 5 := by
    change outArr1.toList.length = 5; rw [hList1]; rfl
  have hHeads0 : allActionHeadsInBounds19 twoStepPaymentSystem19 outArr0 = true := by
    unfold allActionHeadsInBounds19; rw [hOutSize0]; decide
  have hHeads1 : allActionHeadsInBounds19 twoStepPaymentSystem19 outArr1 = true := by
    unfold allActionHeadsInBounds19; rw [hOutSize1]; decide
  have h0At2 : outArr0[2]? = some 10000 := by
    have h : outArr0[2]? = outArr0.toList[2]? := by simp
    rw [h, hList0]; rfl
  have h0At4 : outArr0[4]? = some (-5000) := by
    have h : outArr0[4]? = outArr0.toList[4]? := by simp
    rw [h, hList0]; rfl
  have h1At3 : outArr1[3]? = some 10000 := by
    have h : outArr1[3]? = outArr1.toList[3]? := by simp
    rw [h, hList1]; rfl
  have h1At4 : outArr1[4]? = some (-5000) := by
    have h : outArr1[4]? = outArr1.toList[4]? := by simp
    rw [h, hList1]; rfl
  have hSc0_0 : derivedHeadScore19 twoStepPaymentSystem19 outArr0 0 = 10000 := by
    unfold derivedHeadScore19
    have hH : twoStepPaymentSystem19.headNodeOfAction 0 = 2 := rfl
    rw [hH, h0At2]
  have hSc0_3 : derivedHeadScore19 twoStepPaymentSystem19 outArr0 3 = -5000 := by
    unfold derivedHeadScore19
    have hH : twoStepPaymentSystem19.headNodeOfAction 3 = 4 := rfl
    rw [hH, h0At4]
  have hSc1_1 : derivedHeadScore19 twoStepPaymentSystem19 outArr1 1 = 10000 := by
    unfold derivedHeadScore19
    have hH : twoStepPaymentSystem19.headNodeOfAction 1 = 3 := rfl
    rw [hH, h1At3]
  have hSc1_3 : derivedHeadScore19 twoStepPaymentSystem19 outArr1 3 = -5000 := by
    unfold derivedHeadScore19
    have hH : twoStepPaymentSystem19.headNodeOfAction 3 = 4 := rfl
    rw [hH, h1At4]
  have hMenu0 : derivedLegalMenuAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs 0 = [0, 3] := by
    decide
  have hViab0 :
      derivedViableMenuAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs 0 1 = [0] := by
    decide
  have hMenu1 : derivedLegalMenuAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs 1 = [1, 3] := by
    decide
  have hViab1 :
      derivedViableMenuAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs 1 0 = [1] := by
    decide
  have hInit1 :
      (derivedInitState19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs).1 =
        twoStepNormalWorld19.xObs := rfl
  have hLen1 : ([2] : List Nat).length = 1 := rfl
  have hLen0 : ([] : List Nat).length = 0 := rfl
  have hArtIgnore :
      ∀ s ts log arr,
        twoStepPaymentSystem19.buildArtifactOf s ts log arr =
          buildTwoStepArtifact19 s ts log #[] :=
    fun _ _ _ _ => rfl
  refine ⟨⟨[(1, 28600), (2, 30000)], depositWitnessRawClaims19, by decide⟩,
    by decide, by decide, ?_⟩
  change PrimaryStepsSucceed19 twoStepPaymentSystem19 twoStepNormalWorld19
    (derivedInitState19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs) [1, 2]
    (derivedInitState19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs) 0 0 [] #[]
  refine ⟨⟨hBit0, ⟨outArr0, hArr0, hInSize0, hHeads0, ?_⟩,
    by rw [hInit1, hMenu0]; decide, ?_, ?_⟩, by decide, by decide, ?_⟩
  · intro act hMem
    rw [hInit1, hMenu0] at hMem
    rcases List.mem_cons.mp hMem with rfl | hTail
    · rw [hSc0_0]; decide
    · rcases List.mem_cons.mp hTail with rfl | hNil
      · rw [hSc0_3]; decide
      · cases hNil
  · intro b hbLegal hbNotViable
    rw [hInit1, hMenu0] at hbLegal
    rw [hInit1, hLen1, hViab0] at hbNotViable ⊢
    rcases List.mem_cons.mp hbLegal with rfl | hTail
    · exact False.elim (hbNotViable List.mem_cons_self)
    · rcases List.mem_cons.mp hTail with rfl | hNil
      · exact ⟨0, List.mem_cons_self, by decide⟩
      · cases hNil
  · intro act hMem
    rw [hInit1, hMenu0] at hMem
    rcases List.mem_cons.mp hMem with rfl | hTail
    · decide
    · rcases List.mem_cons.mp hTail with rfl | hNil
      · decide
      · cases hNil
  · intro _outArr0' _hEq0 aCand0 hCand0
    rw [hInit1, hLen1, hViab0] at hCand0
    rcases List.mem_cons.mp hCand0 with rfl | hNil0
    · change PrimaryStepsSucceed19 twoStepPaymentSystem19 twoStepNormalWorld19
        (derivedInitState19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs) [2]
        (applyObligationStepState19
          (derivedInitState19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs) [2] 0 1)
        1 1 [(0, 1)] _outArr0'
      refine ⟨⟨hBit1, ⟨outArr1, hArr1, hInSize1, hHeads1, ?_⟩,
        by rw [hInit1, hMenu1]; decide, ?_, ?_⟩, by decide, by decide, ?_⟩
      · intro act hMem
        rw [hInit1, hMenu1] at hMem
        rcases List.mem_cons.mp hMem with rfl | hTail
        · rw [hSc1_1]; decide
        · rcases List.mem_cons.mp hTail with rfl | hNil
          · rw [hSc1_3]; decide
          · cases hNil
      · intro b hbLegal hbNotViable
        rw [hInit1, hMenu1] at hbLegal
        rw [hInit1, hLen0, hViab1] at hbNotViable ⊢
        rcases List.mem_cons.mp hbLegal with rfl | hTail
        · exact False.elim (hbNotViable List.mem_cons_self)
        · rcases List.mem_cons.mp hTail with rfl | hNil
          · exact ⟨1, List.mem_cons_self, by decide⟩
          · cases hNil
      · intro act hMem
        rw [hInit1, hMenu1] at hMem
        rcases List.mem_cons.mp hMem with rfl | hTail
        · decide
        · rcases List.mem_cons.mp hTail with rfl | hNil
          · decide
          · cases hNil
      · intro _outArr1' _hEq1 aCand1 hCand1
        rw [hInit1, hLen0, hViab1] at hCand1
        rcases List.mem_cons.mp hCand1 with rfl | hNil1
        · dsimp only [PrimaryStepsSucceed19]
          rw [hArtIgnore]
          decide
        · cases hNil1
    · cases hNil0

private def twoStepFailInitState19 : State19 GroupA19.sampleImg19 :=
  derivedInitState19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19.xObs

private def twoStepFailPostStep1FbState19 : State19 GroupA19.sampleImg19 :=
  latchFallbackState19
    (consumeRepairBudgetState19 (applyObligationStepState19 twoStepFailInitState19 [2] 0 (-1)))

private theorem twoStepPostDebitFailWorld19_traceAndFallback :
    FallbackRecoverableCase19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19 ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19).record.outcome =
      .fallbackSuccess ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19).executedLog =
      [(0, -1), (2, 1)] ∧
    GroupF19.countRepairs19
      (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19).record.traceEvents = 1 ∧
    costVecNatModelTicksLB19 twoStepPaymentSystem19.band
        twoStepPaymentSystem19.nativeCaseCostLB19 <
      runCandModelTicksUB19 twoStepPaymentSystem19
        (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19).record ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDebitBothFailWorld19).record.outcome =
      .faultOrBudgetAbort ∧
    (runBoundSystem19 doubleDebitAttemptSystem19 twoStepPostDebitFailWorld19).record.outcome =
      .faultOrBudgetAbort ∧
    (runBoundSystem19 doubleDebitAttemptSystem19 twoStepPostDebitFailWorld19).executedLog =
      [(0, -1)] ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19).record.outcome =
      .faultOrBudgetAbort ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19).record.releasedArtifact =
      none ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19).executedLog =
      [(0, -999)] ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19).unverifiedDispatches =
      [(0, 0, -999)] ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19).record.workChecklist =
      [1, 2] ∧
    (runBoundSystem19 twoStepPaymentSystem19
      twoStepPostDispatchBindErrWorld19).record.terminalState.2.openObligations = [1, 2] := by
  obtain ⟨outArr0, hArr0, hList0⟩ := twoStepStep0_arrayEval
  have hBit0 :
      inBitRange19
        (derivedCutRepAt19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19.xObs []) = true := by
    decide
  have hChk0 :
      derivedCheckedArrayOutAt19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19.xObs [] =
        some outArr0 := by
    unfold derivedCheckedArrayOutAt19
    dsimp only
    rw [if_pos hBit0]
    exact hArr0
  have hChk0Both :
      derivedCheckedArrayOutAt19 twoStepPaymentSystem19 twoStepPostDebitBothFailWorld19.xObs [] =
        some outArr0 := hChk0
  have hChk0Dbl :
      derivedCheckedArrayOutAt19 doubleDebitAttemptSystem19 twoStepPostDebitFailWorld19.xObs [] =
        some outArr0 := hChk0
  have hChk0Bind :
      derivedCheckedArrayOutAt19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19.xObs [] =
        some outArr0 := hChk0
  have hOutSize0 : outArr0.size = 5 := by
    change outArr0.toList.length = 5; rw [hList0]; rfl
  have hHeads0 : allActionHeadsInBounds19 twoStepPaymentSystem19 outArr0 = true := by
    unfold allActionHeadsInBounds19; rw [hOutSize0]; decide
  have hHeads0Dbl : allActionHeadsInBounds19 doubleDebitAttemptSystem19 outArr0 = true := hHeads0
  have h0At2 : outArr0[2]? = some 10000 := by
    have h : outArr0[2]? = outArr0.toList[2]? := by simp
    rw [h, hList0]; rfl
  have h0At4 : outArr0[4]? = some (-5000) := by
    have h : outArr0[4]? = outArr0.toList[4]? := by simp
    rw [h, hList0]; rfl
  have hSc0_0 : derivedHeadScore19 twoStepPaymentSystem19 outArr0 0 = 10000 := by
    unfold derivedHeadScore19
    have hH : twoStepPaymentSystem19.headNodeOfAction 0 = 2 := rfl
    rw [hH, h0At2]
  have hSc0_3 : derivedHeadScore19 twoStepPaymentSystem19 outArr0 3 = -5000 := by
    unfold derivedHeadScore19
    have hH : twoStepPaymentSystem19.headNodeOfAction 3 = 4 := rfl
    rw [hH, h0At4]
  have hArg0 :
      argmaxMenu19 (derivedHeadScore19 twoStepPaymentSystem19 outArr0) 0 [3] = 0 := by
    simp only [argmaxMenu19]
    rw [hSc0_0, hSc0_3]
    decide
  have hArg0Dbl :
      argmaxMenu19 (derivedHeadScore19 doubleDebitAttemptSystem19 outArr0) 0 [3] = 0 := hArg0
  have hMenu0 :
      derivedLegalMenuAt19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19.xObs 0 = [0, 3] := by
    decide
  have hMenu0Both :
      derivedLegalMenuAt19 twoStepPaymentSystem19 twoStepPostDebitBothFailWorld19.xObs 0 =
        [0, 3] := hMenu0
  have hMenu0Dbl :
      derivedLegalMenuAt19 doubleDebitAttemptSystem19 twoStepPostDebitFailWorld19.xObs 0 =
        [0, 3] := hMenu0
  have hMenu0Bind :
      derivedLegalMenuAt19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19.xObs 0 =
        [0, 3] := hMenu0
  have hDetOk :
      derivedDetStatus19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19.xObs =
        .determined [(1, 28600), (2, 30000)] depositWitnessRawClaims19 := by
    decide
  have hFbRec : FallbackRecoverableCase19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19 := by
    refine ⟨⟨[(1, 28600), (2, 30000)], depositWitnessRawClaims19, hDetOk⟩, by decide, ?_⟩
    change PrimaryOrFallbackSucceeds19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19
      twoStepFailInitState19 [1, 2] twoStepFailInitState19 0 0 [] #[]
    have hInit1 : twoStepFailInitState19.1 = twoStepPostDebitFailWorld19.xObs := rfl
    refine Or.inr ⟨outArr0, 0, [3], ?_, hHeads0, ?_, by decide, ?_⟩
    · rw [hInit1]; exact hChk0
    · rw [hInit1]; exact hMenu0
    · dsimp only
      rw [hArg0]
      have hNotAdm :
          ¬ (decide (twoStepPostDebitFailWorld19.receipts 0 ∈
            (twoStepPaymentSystem19.trueTaskSpecOf
              twoStepFailInitState19.1).admissibleReceipts) = true) := by
        decide
      rw [if_neg hNotAdm]
      have hRepPos0 :
          0 < (applyObligationStepState19 twoStepFailInitState19 [2] 0
            (twoStepPostDebitFailWorld19.receipts 0)).2.repairRemaining := by
        decide
      rw [if_pos hRepPos0]
      refine ⟨by decide, by decide, by decide, ?_⟩
      unfold FallbackStepsSucceed19
      decide
  have hRunFail1 :
      runBoundSystem19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19 =
        addStepCost19
          (CostVec19.add twoStepPaymentSystem19.baseSharedCaseCost19
            twoStepPaymentSystem19.intakeAndDetStepCost19)
          (addStepCost19 twoStepPaymentSystem19.primarySingleStepFullUB19
            (prependTraceEvent19 (.obligationStep ⟨0, by decide⟩ (-1))
              (addStepCost19 twoStepPaymentSystem19.repairEventCost19
                (prependTraceEvent19 (.internalRepair 7)
                  (prependTraceEvent19 (.fallbackSwitch 7)
                    (runFallbackSteps19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19
                      twoStepFailInitState19 [2] twoStepFailPostStep1FbState19 3 1 [(0, -1)])))))) := by
    rw [runBoundSystem19_of_determined twoStepPaymentSystem19 twoStepPostDebitFailWorld19
      [(1, 28600), (2, 30000)] depositWitnessRawClaims19 hDetOk]
    dsimp only
    apply congrArg (addStepCost19 _)
    change runPrimarySteps19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19
      twoStepFailInitState19 [1, 2] twoStepFailInitState19 0 0 [] #[] = _
    unfold runPrimarySteps19
    have hInit1 : twoStepFailInitState19.1 = twoStepPostDebitFailWorld19.xObs := rfl
    rw [hInit1, hChk0]
    dsimp only
    rw [if_pos hHeads0, hMenu0]
    dsimp only
    rw [hArg0]
    rfl
  have hDetOkBoth :
      derivedDetStatus19 twoStepPaymentSystem19 twoStepPostDebitBothFailWorld19.xObs =
        .determined [(1, 28600), (2, 30000)] depositWitnessRawClaims19 := hDetOk
  have hRunBothFail :
      runBoundSystem19 twoStepPaymentSystem19 twoStepPostDebitBothFailWorld19 =
        addStepCost19
          (CostVec19.add twoStepPaymentSystem19.baseSharedCaseCost19
            twoStepPaymentSystem19.intakeAndDetStepCost19)
          (addStepCost19 twoStepPaymentSystem19.primarySingleStepFullUB19
            (prependTraceEvent19 (.obligationStep ⟨0, by decide⟩ (-1))
              (addStepCost19 twoStepPaymentSystem19.repairEventCost19
                (prependTraceEvent19 (.internalRepair 7)
                  (prependTraceEvent19 (.fallbackSwitch 7)
                    (runFallbackSteps19 twoStepPaymentSystem19 twoStepPostDebitBothFailWorld19
                      twoStepFailInitState19 [2] twoStepFailPostStep1FbState19 3 1 [(0, -1)])))))) := by
    rw [runBoundSystem19_of_determined twoStepPaymentSystem19 twoStepPostDebitBothFailWorld19
      [(1, 28600), (2, 30000)] depositWitnessRawClaims19 hDetOkBoth]
    dsimp only
    apply congrArg (addStepCost19 _)
    change runPrimarySteps19 twoStepPaymentSystem19 twoStepPostDebitBothFailWorld19
      twoStepFailInitState19 [1, 2] twoStepFailInitState19 0 0 [] #[] = _
    unfold runPrimarySteps19
    have hInit1 : twoStepFailInitState19.1 = twoStepPostDebitBothFailWorld19.xObs := rfl
    rw [hInit1, hChk0Both]
    dsimp only
    rw [if_pos hHeads0, hMenu0Both]
    dsimp only
    rw [hArg0]
    rfl
  have hDetOkDbl :
      derivedDetStatus19 doubleDebitAttemptSystem19 twoStepPostDebitFailWorld19.xObs =
        .determined [(1, 28600), (2, 30000)] depositWitnessRawClaims19 := hDetOk
  have hRunDoubleDebit :
      runBoundSystem19 doubleDebitAttemptSystem19 twoStepPostDebitFailWorld19 =
        addStepCost19
          (CostVec19.add doubleDebitAttemptSystem19.baseSharedCaseCost19
            doubleDebitAttemptSystem19.intakeAndDetStepCost19)
          (addStepCost19 doubleDebitAttemptSystem19.primarySingleStepFullUB19
            (prependTraceEvent19 (.obligationStep ⟨0, by decide⟩ (-1))
              (addStepCost19 doubleDebitAttemptSystem19.repairEventCost19
                (prependTraceEvent19 (.internalRepair 7)
                  (prependTraceEvent19 (.fallbackSwitch 7)
                    (runFallbackSteps19 doubleDebitAttemptSystem19 twoStepPostDebitFailWorld19
                      twoStepFailInitState19 [2] twoStepFailPostStep1FbState19 3 1 [(0, -1)])))))) := by
    rw [runBoundSystem19_of_determined doubleDebitAttemptSystem19 twoStepPostDebitFailWorld19
      [(1, 28600), (2, 30000)] depositWitnessRawClaims19 hDetOkDbl]
    dsimp only
    apply congrArg (addStepCost19 _)
    change runPrimarySteps19 doubleDebitAttemptSystem19 twoStepPostDebitFailWorld19
      twoStepFailInitState19 [1, 2] twoStepFailInitState19 0 0 [] #[] = _
    unfold runPrimarySteps19
    have hInit1 : twoStepFailInitState19.1 = twoStepPostDebitFailWorld19.xObs := rfl
    rw [hInit1, hChk0Dbl]
    dsimp only
    rw [if_pos hHeads0Dbl, hMenu0Dbl]
    dsimp only
    rw [hArg0Dbl]
    rfl
  have hBindChkFalse :
      ¬ ((GroupF19.processIncomingReceipt19
          (fun st payload => applyObligationStepState19 st [2] 0 payload)
          twoStepFailInitState19
          (twoStepPaymentSystem19.authExpiryOf twoStepPostDispatchBindErrWorld19.xObs)
          (mkStepIncomingReceipt19 twoStepPaymentSystem19 twoStepFailInitState19 0
            (twoStepPostDispatchBindErrWorld19.receipts 0))).1 = true) := by
    decide
  have hDetOkBind :
      derivedDetStatus19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19.xObs =
        .determined [(1, 28600), (2, 30000)] depositWitnessRawClaims19 := hDetOk
  have hRunBindErr :
      runBoundSystem19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19 =
        addStepCost19
          (CostVec19.add twoStepPaymentSystem19.baseSharedCaseCost19
            twoStepPaymentSystem19.intakeAndDetStepCost19)
          (prependTraceEvent19 (.fallbackSwitch 6)
            (mkPostDispatchBindingHalt19 twoStepPaymentSystem19
              (latchFallbackState19 twoStepFailInitState19)
              [1, 2] twoStepPaymentSystem19.primarySingleStepFullUB19 0 0 (-999) [])) := by
    rw [runBoundSystem19_of_determined twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19
      [(1, 28600), (2, 30000)] depositWitnessRawClaims19 hDetOkBind]
    dsimp only
    apply congrArg (addStepCost19 _)
    change runPrimarySteps19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19
      twoStepFailInitState19 [1, 2] twoStepFailInitState19 0 0 [] #[] = _
    unfold runPrimarySteps19
    have hInit1 : twoStepFailInitState19.1 = twoStepPostDispatchBindErrWorld19.xObs := rfl
    rw [hInit1, hChk0Bind]
    dsimp only
    rw [if_pos hHeads0, hMenu0Bind]
    dsimp only
    rw [hArg0, if_neg hBindChkFalse]
    rfl
  refine ⟨hFbRec, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hRunFail1]; decide
  · rw [hRunFail1]; decide
  · rw [hRunFail1]; decide
  · rw [hRunFail1]; decide
  · rw [hRunBothFail]; decide
  · rw [hRunDoubleDebit]; decide
  · rw [hRunDoubleDebit]; decide
  · rw [hRunBindErr]; rfl
  · rw [hRunBindErr]; rfl
  · rw [hRunBindErr]; rfl
  · rw [hRunBindErr]; rfl
  · rw [hRunBindErr]; rfl
  · rw [hRunBindErr]; rfl

private theorem twoStepMissingHoldWorld19_isUndetermined :
    UndeterminedHoldCase19 twoStepPaymentSystem19 twoStepMissingHoldWorld19 := by
  intro facts claims
  have hDet :
      derivedDetStatus19 twoStepPaymentSystem19 twoStepMissingHoldWorld19.xObs =
        .missingRequired [2] := by
    decide
  rw [hDet]
  intro hEq
  cases hEq

/-- **Multi-Step Sequential (`0 --a--> 1 --b--> 2`) & Post-Debit Failed-Receipt Stateful
    Reconciliation Theorem (`Closure19.twoStepAndPostDebitStatefulClosure19`)**:
    Instantiates the **exact same** `BoundUnifiedSystem19`, `runBoundSystem19`, and
    `Closure19.endToEndJoint` on `twoStepPaymentSystem19` (`K = 2`, `initObligationsOf = [1, 2]`),
    explicitly tagged `depositBatchWitnessKind19 = .syntheticModelWitness`, proving:
    1. **Single-Step Insufficiency & Two-Step Necessity**: from initial state `0`, neither single-step
       `[0]` (`debitEscrowA`) nor `[1]` (`settleReleaseB`) satisfies `GroupA19.SatisfiesTrueTask19`,
       whereas 2-step `[0, 1]` satisfies `GroupA19.SatisfiesTrueTask19 = true`;
    2. **Genuine Two-Step Primary Causal Execution**: on normal receipts `(1, 1)`, `runBoundSystem19`
       evolves `0 --(0, 1)--> 1 --(1, 1)--> 2` across `t = 0, 1`, consuming `2` distinct receipts,
       discharging `openObligations` to `[]`, and completing in `.primarySuccess` with
       `executedLog = [(0, 1), (1, 1)]`;
    3. **Post-Debit Failed-Receipt Stateful Recovery & Anti-Double-Payment**: when step `0` dispatches
       `debitEscrowA = 0` and receives failed receipt `w.receipts 0 = -1` transitioning `0 -> 3`:
       - Duplicate debit is strictly illegal (`twoStepStepLegal19 3 0 = false`), and a duplicate-debit
         fallback variant (`doubleDebitAttemptSystem19`) fails closed to `.faultOrBudgetAbort` with
         total debit count `1` (never `2`!);
       - `twoStepPaymentSystem19` preserves `ts = 3` and cursor `curT = 1` (zero reset to `s0`,
         zero reuse of `w.receipts 0`), consumes `1` non-resettable repair budget (`countRepairs19 = 1`),
         executes `reconcileAfterFaultC = 2` on **fresh receipt `w.receipts 1 = 1`** (`3 -> 2`), and
         completes in `.fallbackSuccess` with `executedLog = [(0, -1), (2, 1)]` (exact `1` debit),
         whereas persistent receipt failure `(-1, -1)` fails closed to `.faultOrBudgetAbort`;
    4. **Post-Dispatch Receipt-Binding Fault Retention & True Fallback Rescue Upper Bound**:
       when step `0` dispatches `debitEscrowA = 0` and encounters an unauthenticated/mismatched
       receipt envelope (`twoStepPostDispatchBindErrWorld19`, `w.receipts 0 = -999`), the system
       halts fail-closed (`.faultOrBudgetAbort`, `releasedArtifact = none`) while retaining
       `executedLog = [(0, -999)]`, `unverifiedDispatches = [(0, 0, -999)]`, and pending human
       reconciliation obligations `workChecklist = [1, 2]` (`openObligations = [1, 2]`); meanwhile
       fallback rescue upper-bound billing satisfies `leCostVec19 nativeCaseCostLB19 fallbackFullCaseCostUB19`,
       `lowerBoundFallbackUnderbillGap19 10 100 500 = true`, and strictly exceeds `nativeCaseCostLB19`
       ticks on `twoStepPostDebitFailWorld19`;
    5. **Unified 16-Case Mixed Two-Step Batch Closure**: across `syntheticTwoStepBatch16`
       (`13` normal 2-step primary + `1` post-debit failed-receipt fallback + `2` missing-evidence
       holds = `16` cases), `Closure19.endToEndJoint` certifies `13 + 1 + 2 + 0 = 16`,
       `batchCandTotalModelTicksUB19 < batchNatTotalModelTicksLB19`, and `CostCertificateCriterion19`. -/
theorem twoStepAndPostDebitStatefulClosure19 :
    depositBatchWitnessKind19 = .syntheticModelWitness ∧
    GroupA19.SatisfiesTrueTask19 twoStepPaymentSpec19 0 [0] = false ∧
    GroupA19.SatisfiesTrueTask19 twoStepPaymentSpec19 0 [1] = false ∧
    GroupA19.SatisfiesTrueTask19 twoStepPaymentSpec19 0 [0, 1] = true ∧
    twoStepStepLegal19 1 0 = false ∧
    twoStepStepLegal19 3 0 = false ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepNormalWorld19).record.outcome =
      .primarySuccess ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepNormalWorld19).executedLog =
      [(0, 1), (1, 1)] ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepNormalWorld19).receiptsConsumed = 2 ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepNormalWorld19).record.terminalState.2.openObligations =
      [] ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19).record.outcome =
      .fallbackSuccess ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19).executedLog =
      [(0, -1), (2, 1)] ∧
    countActionInLog19 0
      (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19).executedLog = 1 ∧
    GroupF19.countRepairs19
      (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19).record.traceEvents = 1 ∧
    leCostVec19 twoStepPaymentSystem19.nativeCaseCostLB19
      twoStepPaymentSystem19.fallbackFullCaseCostUB19 ∧
    lowerBoundFallbackUnderbillGap19 10 100 500 = true ∧
    costVecNatModelTicksLB19 twoStepPaymentSystem19.band
        twoStepPaymentSystem19.nativeCaseCostLB19 <
      runCandModelTicksUB19 twoStepPaymentSystem19
        (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDebitFailWorld19).record ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDebitBothFailWorld19).record.outcome =
      .faultOrBudgetAbort ∧
    (runBoundSystem19 doubleDebitAttemptSystem19 twoStepPostDebitFailWorld19).record.outcome =
      .faultOrBudgetAbort ∧
    countActionInLog19 0
      (runBoundSystem19 doubleDebitAttemptSystem19 twoStepPostDebitFailWorld19).executedLog = 1 ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19).record.outcome =
      .faultOrBudgetAbort ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19).record.releasedArtifact =
      none ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19).executedLog =
      [(0, -999)] ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19).unverifiedDispatches =
      [(0, 0, -999)] ∧
    (runBoundSystem19 twoStepPaymentSystem19 twoStepPostDispatchBindErrWorld19).record.workChecklist =
      [1, 2] ∧
    (runBoundSystem19 twoStepPaymentSystem19
      twoStepPostDispatchBindErrWorld19).record.terminalState.2.openObligations = [1, 2] ∧
    syntheticTwoStepBatch16.length = 16 ∧
    GroupF19.countPrim19 (runBatchRecords19 twoStepPaymentSystem19 syntheticTwoStepBatch16) = 13 ∧
    GroupF19.countFb19 (runBatchRecords19 twoStepPaymentSystem19 syntheticTwoStepBatch16) = 1 ∧
    GroupF19.countHold19 (runBatchRecords19 twoStepPaymentSystem19 syntheticTwoStepBatch16) = 2 ∧
    GroupF19.countAbort19 (runBatchRecords19 twoStepPaymentSystem19 syntheticTwoStepBatch16) = 0 ∧
    batchCandTotalModelTicksUB19 twoStepPaymentSystem19 syntheticTwoStepBatch16 <
      batchNatTotalModelTicksLB19 twoStepPaymentSystem19 syntheticTwoStepBatch16 ∧
    GroupE19.CostCertificateCriterion19
      (twoStepPaymentSystem19.costCertForBatch19 syntheticTwoStepBatch16) := by
  obtain ⟨outArr0, hArr0, hList0⟩ := twoStepStep0_arrayEval
  obtain ⟨outArr1, hArr1, hList1⟩ := twoStepStep1_arrayEval
  have hBit0 :
      inBitRange19 (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs []) =
        true := by
    decide
  have hBit1 :
      inBitRange19 (derivedCutRepAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs [(0, 1)]) =
        true := by
    decide
  have hChk0 :
      derivedCheckedArrayOutAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs [] =
        some outArr0 := by
    unfold derivedCheckedArrayOutAt19; dsimp only; rw [if_pos hBit0]; exact hArr0
  have hChk1 :
      derivedCheckedArrayOutAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs [(0, 1)] =
        some outArr1 := by
    unfold derivedCheckedArrayOutAt19; dsimp only; rw [if_pos hBit1]; exact hArr1
  have hOutSize0 : outArr0.size = 5 := by
    change outArr0.toList.length = 5; rw [hList0]; rfl
  have hOutSize1 : outArr1.size = 5 := by
    change outArr1.toList.length = 5; rw [hList1]; rfl
  have hHeads0 : allActionHeadsInBounds19 twoStepPaymentSystem19 outArr0 = true := by
    unfold allActionHeadsInBounds19; rw [hOutSize0]; decide
  have hHeads1 : allActionHeadsInBounds19 twoStepPaymentSystem19 outArr1 = true := by
    unfold allActionHeadsInBounds19; rw [hOutSize1]; decide
  have h0At2 : outArr0[2]? = some 10000 := by
    have h : outArr0[2]? = outArr0.toList[2]? := by simp
    rw [h, hList0]; rfl
  have h0At4 : outArr0[4]? = some (-5000) := by
    have h : outArr0[4]? = outArr0.toList[4]? := by simp
    rw [h, hList0]; rfl
  have h1At3 : outArr1[3]? = some 10000 := by
    have h : outArr1[3]? = outArr1.toList[3]? := by simp
    rw [h, hList1]; rfl
  have h1At4 : outArr1[4]? = some (-5000) := by
    have h : outArr1[4]? = outArr1.toList[4]? := by simp
    rw [h, hList1]; rfl
  have hSc0_0 : derivedHeadScore19 twoStepPaymentSystem19 outArr0 0 = 10000 := by
    unfold derivedHeadScore19
    have hH : twoStepPaymentSystem19.headNodeOfAction 0 = 2 := rfl
    rw [hH, h0At2]
  have hSc0_3 : derivedHeadScore19 twoStepPaymentSystem19 outArr0 3 = -5000 := by
    unfold derivedHeadScore19
    have hH : twoStepPaymentSystem19.headNodeOfAction 3 = 4 := rfl
    rw [hH, h0At4]
  have hSc1_1 : derivedHeadScore19 twoStepPaymentSystem19 outArr1 1 = 10000 := by
    unfold derivedHeadScore19
    have hH : twoStepPaymentSystem19.headNodeOfAction 1 = 3 := rfl
    rw [hH, h1At3]
  have hSc1_3 : derivedHeadScore19 twoStepPaymentSystem19 outArr1 3 = -5000 := by
    unfold derivedHeadScore19
    have hH : twoStepPaymentSystem19.headNodeOfAction 3 = 4 := rfl
    rw [hH, h1At4]
  have hArg0 :
      argmaxMenu19 (derivedHeadScore19 twoStepPaymentSystem19 outArr0) 0 [3] = 0 := by
    simp only [argmaxMenu19]
    rw [hSc0_0, hSc0_3]; decide
  have hArg1 :
      argmaxMenu19 (derivedHeadScore19 twoStepPaymentSystem19 outArr1) 1 [3] = 1 := by
    simp only [argmaxMenu19]
    rw [hSc1_1, hSc1_3]; decide
  have hMenu0 :
      derivedLegalMenuAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs 0 = [0, 3] := by
    decide
  have hMenu1 :
      derivedLegalMenuAt19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs 1 = [1, 3] := by
    decide
  have hDetNorm :
      derivedDetStatus19 twoStepPaymentSystem19 twoStepNormalWorld19.xObs =
        .determined [(1, 28600), (2, 30000)] depositWitnessRawClaims19 := by
    decide
  have hNormalRunEq :
      runBoundSystem19 twoStepPaymentSystem19 twoStepNormalWorld19 =
        addStepCost19
          (CostVec19.add twoStepPaymentSystem19.baseSharedCaseCost19
            twoStepPaymentSystem19.intakeAndDetStepCost19)
          (addStepCost19 twoStepPaymentSystem19.primarySingleStepFullUB19
            (prependTraceEvent19 (.obligationStep ⟨0, by decide⟩ 1)
              (addStepCost19 twoStepPaymentSystem19.primarySingleStepFullUB19
                (prependTraceEvent19 (.obligationStep ⟨0, by decide⟩ 1)
                  (runPrimarySteps19 twoStepPaymentSystem19 twoStepNormalWorld19
                    twoStepFailInitState19 []
                    (applyObligationStepState19
                      (applyObligationStepState19 twoStepFailInitState19 [2] 0 1) [] 1 1)
                    2 2 [(0, 1), (1, 1)] outArr1))))) := by
    rw [runBoundSystem19_of_determined twoStepPaymentSystem19 twoStepNormalWorld19
      [(1, 28600), (2, 30000)] depositWitnessRawClaims19 hDetNorm]
    dsimp only
    apply congrArg (addStepCost19 _)
    change runPrimarySteps19 twoStepPaymentSystem19 twoStepNormalWorld19
      twoStepFailInitState19 [1, 2] twoStepFailInitState19 0 0 [] #[] = _
    conv => lhs; unfold runPrimarySteps19
    have hInit1 : twoStepFailInitState19.1 = twoStepNormalWorld19.xObs := rfl
    rw [hInit1, hChk0]
    dsimp only
    rw [if_pos hHeads0, hMenu0]
    dsimp only
    rw [hArg0]
    change addStepCost19 twoStepPaymentSystem19.primarySingleStepFullUB19
      (prependTraceEvent19 (.obligationStep ⟨0, by decide⟩ 1)
        (runPrimarySteps19 twoStepPaymentSystem19 twoStepNormalWorld19
          twoStepFailInitState19 [2]
          (applyObligationStepState19 twoStepFailInitState19 [2] 0 1) 1 1 [(0, 1)] outArr0)) = _
    apply congrArg (addStepCost19 _)
    apply congrArg (prependTraceEvent19 _)
    conv => lhs; unfold runPrimarySteps19
    rw [hInit1, hChk1]
    dsimp only
    rw [if_pos hHeads1, hMenu1]
    dsimp only
    rw [hArg1]
    rfl
  have hArtIgnore :
      ∀ s ts log arr,
        twoStepPaymentSystem19.buildArtifactOf s ts log arr =
          buildTwoStepArtifact19 s ts log #[] :=
    fun _ _ _ _ => rfl
  have hAcc2 :
      derivedTerminalAccept19 twoStepPaymentSystem19 twoStepFailInitState19
        (finalizeTerminalState19
          (applyObligationStepState19
            (applyObligationStepState19 twoStepFailInitState19 [2] 0 1) [] 1 1) 9 [])
        [(0, 1), (1, 1)]
        (stampFormalArtifact19 twoStepFailInitState19
          (twoStepPaymentSystem19.buildArtifactOf
            (finalizeTerminalState19
              (applyObligationStepState19
                (applyObligationStepState19 twoStepFailInitState19 [2] 0 1) [] 1 1) 9 [])
            2 [(0, 1), (1, 1)] outArr1)) = true := by
    rw [hArtIgnore]
    decide
  have hNormOut :
      (runBoundSystem19 twoStepPaymentSystem19 twoStepNormalWorld19).record.outcome =
        .primarySuccess := by
    rw [hNormalRunEq]
    unfold runPrimarySteps19
    dsimp only
    rw [if_pos hAcc2]
    rfl
  have hNormLog :
      (runBoundSystem19 twoStepPaymentSystem19 twoStepNormalWorld19).executedLog =
        [(0, 1), (1, 1)] := by
    rw [hNormalRunEq]
    unfold runPrimarySteps19
    dsimp only
    rw [if_pos hAcc2]
    rfl
  have hNormConsumed :
      (runBoundSystem19 twoStepPaymentSystem19 twoStepNormalWorld19).receiptsConsumed = 2 := by
    rw [hNormalRunEq]
    unfold runPrimarySteps19
    dsimp only
    rw [if_pos hAcc2]
    rfl
  have hNormOblEmpty :
      (runBoundSystem19 twoStepPaymentSystem19 twoStepNormalWorld19).record.terminalState.2.openObligations =
        [] := by
    rw [hNormalRunEq]
    unfold runPrimarySteps19
    dsimp only
    rw [if_pos hAcc2]
    rfl
  obtain ⟨hFbRecCase, hFailOut, hFailLog, hFailRep, hFailCostGtNat,
    hBothOut, hDblOut, hDblLog,
    hBindOut, hBindRel, hBindLog, hBindUnv, hBindChk, hBindObl⟩ :=
    twoStepPostDebitFailWorld19_traceAndFallback
  have hHoldInfo := undeterminedHoldCase_routes_to_hold19
    twoStepPaymentSystem19 twoStepMissingHoldWorld19 twoStepMissingHoldWorld19_isUndetermined
  let recFn := fun w => (runBoundSystem19 twoStepPaymentSystem19 w).record
  have hCountTag : ∀ tag : OutcomeTag19,
      GroupF19.countOutcome19 tag
        (runBatchRecords19 twoStepPaymentSystem19 syntheticTwoStepBatch16) =
      (if OutcomeTag19.primarySuccess = tag then 13 else 0) +
      (if OutcomeTag19.fallbackSuccess = tag then 1 else 0) +
      (if OutcomeTag19.lawfulHoldOrReview = tag then 2 else 0) := by
    intro tag
    unfold runBatchRecords19 syntheticTwoStepBatch16
    rw [map_append_local19, map_append_local19,
        countOutcome19_append19, countOutcome19_append19,
        countOutcome19_map_replicate19 recFn tag twoStepNormalWorld19 13,
        countOutcome19_map_replicate19 recFn tag twoStepPostDebitFailWorld19 1,
        countOutcome19_map_replicate19 recFn tag twoStepMissingHoldWorld19 2]
    dsimp only [recFn]
    rw [hNormOut, hFailOut, hHoldInfo.2.1]
  have hPrim13 :
      GroupF19.countPrim19
        (runBatchRecords19 twoStepPaymentSystem19 syntheticTwoStepBatch16) = 13 :=
    hCountTag .primarySuccess
  have hFb1 :
      GroupF19.countFb19
        (runBatchRecords19 twoStepPaymentSystem19 syntheticTwoStepBatch16) = 1 :=
    hCountTag .fallbackSuccess
  have hHold2 :
      GroupF19.countHold19
        (runBatchRecords19 twoStepPaymentSystem19 syntheticTwoStepBatch16) = 2 :=
    hCountTag .lawfulHoldOrReview
  have hAbort0 :
      GroupF19.countAbort19
        (runBatchRecords19 twoStepPaymentSystem19 syntheticTwoStepBatch16) = 0 :=
    hCountTag .faultOrBudgetAbort
  have hCases :
      ∀ w ∈ syntheticTwoStepBatch16,
        SolvableInBoxCase19 twoStepPaymentSystem19 w ∨
        FallbackRecoverableCase19 twoStepPaymentSystem19 w ∨
        UndeterminedHoldCase19 twoStepPaymentSystem19 w := by
    intro w hw
    unfold syntheticTwoStepBatch16 at hw
    rcases List.mem_append.mp hw with hLeft12 | hHoldSeg
    · rcases List.mem_append.mp hLeft12 with hNormSeg | hFbSeg
      · rw [mem_replicate_eq19 hNormSeg]
        exact Or.inl twoStepNormalWorld19_isSolvable
      · rw [mem_replicate_eq19 hFbSeg]
        exact Or.inr (Or.inl hFbRecCase)
    · rw [mem_replicate_eq19 hHoldSeg]
      exact Or.inr (Or.inr twoStepMissingHoldWorld19_isUndetermined)
  have hRes :
      BoundResourcePremises19 twoStepPaymentSystem19 syntheticTwoStepBatch16 2700000 100 := by
    refine
      { dagFitsBitWidth := by decide
        trunkFits := by
          unfold GroupE19.TrunkFitsGrammarArch19 GroupE19.dagNodesCost19
            GroupE19.dagNodeArrayCost19 GroupE19.dotWidenedAccBits19
            CostVec19.add CostVec19.zero twoStepPaymentSystem19
            depositBoundArch19 depositBoundTrunk19
          dsimp only
          decide
        activeRowsLen := rfl
        parentIdsLen := rfl
        rowWidthsMatch := by
          intro r hr
          rcases List.mem_cons.mp hr with rfl | hT1
          · rfl
          · rcases List.mem_cons.mp hT1 with rfl | hT2
            · rfl
            · rcases List.mem_cons.mp hT2 with rfl | hNil
              · rfl
              · cases hNil
        stepsPos := by decide
        grammarSliced := by decide
        outDimPos := by decide
        fanInCovered := by decide
        lnDimCovered := by decide
        pruneMACLe := by decide
        pruneWordsLe := by decide
        bitWidthNonWiden := by decide
        candWordPos := by decide
        wordBytesNonWiden := by decide
        natBitMinPos := by decide
        candFastLeDram := by decide
        gammaPos := by decide
        gammaLeDen := by decide
        isaRetention := by decide
        gainPos := by decide
        primaryEnvelopeFitsArch := by decide
        netEliminatedClears := by
          unfold GroupE19.retainedStepUnits19 GroupE19.eliminatedStepUnits19
            GroupE19.addedStepBitOps19 GroupE19.candUBFromGrammarArch19
            GroupE19.effLutMemUnit19 GroupE19.dotWidenedAccBits19
            GroupE19.layerNormWidenedAccBits19
            twoStepPaymentSystem19 depositBoundArch19 depositBoundBand19
          dsimp only
          have hFits : (0 ≤ 4096) := by omega
          rw [if_pos hFits]
          omega
        primaryCaseGainClears := by decide
        fallbackPenaltyBounded := by decide
        holdOverheadBounded := by decide
        batchPrimaryAmortizesAll := by
          rw [hPrim13, hFb1, hHold2]
          unfold BoundUnifiedSystem19.offlineModelTicksUB19
            GroupE19.candOfflineTicks19 GroupE19.candOffFromGrammarArch19
            twoStepPaymentSystem19 depositBoundArch19 depositBoundBand19
          dsimp only
          omega
        buildRamFits := by decide
        runRamFits := by
          unfold GroupE19.candOffFromGrammarArch19 GroupE19.candUBFromGrammarArch19
            twoStepPaymentSystem19 depositBoundArch19
          dsimp only
          omega
        fastRamFits := by decide }
  have hJoint := endToEndJoint
    twoStepPaymentSystem19 syntheticTwoStepBatch16 2700000 100
    (by decide) (by decide) hCases hRes
  exact ⟨rfl,
    by decide,
    by decide,
    by decide,
    by decide,
    by decide,
    hNormOut,
    hNormLog,
    hNormConsumed,
    hNormOblEmpty,
    hFailOut,
    hFailLog,
    by rw [hFailLog]; decide,
    hFailRep,
    hJoint.fallbackUpperBoundDominatesNativeLB.1,
    hJoint.fallbackUpperBoundDominatesNativeLB.2,
    hFailCostGtNat,
    hBothOut,
    hDblOut,
    by rw [hDblLog]; decide,
    hBindOut,
    hBindRel,
    hBindLog,
    hBindUnv,
    hBindChk,
    hBindObl,
    by decide,
    hPrim13,
    hFb1,
    hHold2,
    hAbort0,
    hJoint.sameBatchModelCostDominance.2.2.2.2,
    hJoint.sameBatchModelCostDominance.2.2.2.1⟩

end Closure19
