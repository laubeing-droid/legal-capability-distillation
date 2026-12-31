import Closure19

namespace TeacherSufficiency20

open LegalAnonymizer.Spec.DistillationBound
open Spine19

/-!
# Wave-2 Module `TeacherSufficiency20`: White-Box Open Text Transformer Task-Sufficient Readout Slicing, Certified Low-Rank Residual Compilation, and Black-Box / Full-Rank Impossibility Boundaries

All definitions and theorems operate strictly within bare Lean 4.30.0 `Init` + `Closure19`:
1. Open authorized white-box text Transformer specification (`OpenTextTransformerSpec20`) and
   executable $O(u_{\mathrm{act}} D)$ legal output subspace slicer (`extractLegalReadoutSlice20`),
   proving unconditionally zero structural residual (`= 0`, not assumed!), exact legal `argmax`
   equivalence, composable `MultiDAG19` well-formedness (`wellFormedDAGFrom19 = true`), and exact
   elimination of $(V - u_{\mathrm{act}}) D$ MACs and weight reads.
2. Executable $O(m n r)$ integer low-rank factorization residual certificate compiler
   (`certifyLowRankFactorization20`), converting black-box non-realizability assumptions into a
   deterministic white-box operator-norm bound $\Delta_{\mathrm{lr}}(W, A, B, M)$ that is proved
   both sound and tight (`↔` exact extremal box attainment), together with MAC/byte savings when
   $r(m + n) < m n$ and half-margin legal decision stability.
3. Hard Counterexample 1 (`blackBoxPolynomialQueryUnidentifiable20`): with $< V^S$ black-box
   input-output queries (covering all polynomial query budgets $Q < V^S$), two explicit white-box
   1-layer ReLU-FFN text Transformers produce bit-identical outputs on 100% of queried sequences
   yet make opposite legal decisions on an unqueried statutory exception trigger phrase.
4. Hard Counterexample 2 (`fullRankOrthogonalTaskIncompressible20`): unconditional general-rank
   Siegel pigeonhole + Levy-Desplanques diagonal-dominance proof that for EVERY rank $r < m$ and
   ALL unbounded integer factor matrices $(A \in \mathbb{Z}^{m \times r}, B \in \mathbb{Z}^{r \times m})$,
   any full-rank diagonal/orthogonal legal task separation matrix with scale $\Delta > 0$ incurs
   worst-case box error $\ge \Delta \cdot M$ on $[-M, M]^m$.
-/

/-! ## Section 1: Open White-Box Text Transformer Specification & Executable Legal Readout Subspace Slicing -/

/-- Per-layer integer weights of an open white-box text Transformer block. -/
structure TransformerLayerWeights20 where
  dModel     : Nat
  numHeads   : Nat
  headDim    : Nat
  ffnDim     : Nat
  wQ         : List (List Int)
  wK         : List (List Int)
  wV         : List (List Int)
  wO         : List (List Int)
  ln1Gamma   : List Int
  ln1Beta    : List Int
  ln2Gamma   : List Int
  ln2Beta    : List Int
  lnEpsFloor : Nat
  wGate      : List (List Int)
  wUp        : List (List Int)
  wDown      : List (List Int)
  deriving DecidableEq

/-- Complete white-box open text Transformer parameter specification:
    vocabulary size `vocabSize` ($V$), context limit `maxSeqLen` ($S_{\max}$), hidden dimension
    `dModel` ($D$), `numLayers` ($L$) stacked attention/norm/FFN blocks, embedding table $E$,
    final LayerNorm parameters, and full-vocabulary readout matrix $W_{\mathrm{out}} \in \mathbb{Z}^{V \times D}$
    with bias $b_{\mathrm{out}} \in \mathbb{Z}^V$ and post-dot rounding divisor `scaleDivOut`. -/
structure OpenTextTransformerSpec20 where
  vocabSize       : Nat
  maxSeqLen       : Nat
  dModel          : Nat
  numLayers       : Nat
  tokenEmbedTable : List (List Int)
  layers          : List TransformerLayerWeights20
  finalLnGamma    : List Int
  finalLnBeta     : List Int
  finalLnEpsFloor : Nat
  wOut            : List (List Int)
  bOut            : List Int
  scaleDivOut     : Nat
  deriving DecidableEq

/-- Structural dimension and positive-divisor check for an open white-box Transformer specification. -/
def WellFormedOpenTransformer20 (spec : OpenTextTransformerSpec20) : Bool :=
  decide (0 < spec.scaleDivOut) &&
  decide (spec.tokenEmbedTable.length = spec.vocabSize) &&
  spec.tokenEmbedTable.all (fun row => decide (row.length = spec.dModel)) &&
  decide (spec.layers.length = spec.numLayers) &&
  decide (spec.wOut.length = spec.vocabSize) &&
  spec.wOut.all (fun row => decide (row.length = spec.dModel)) &&
  decide (spec.bOut.length = spec.vocabSize)

/-- Single affine readout row evaluation matching `Spine19.evalMultiOp19 (.affineDot scaleDiv bias row)`. -/
def evalAffineReadoutRow20 (scaleDiv : Nat) (bias : Int) (row : List Int) (hidden : List Int) : Int :=
  Delta.nearest (effScale19 scaleDiv) (bias + dotInt row hidden)

/-- Safe lookup of row `tok` from `spec.wOut`. -/
def fullReadoutRowWeights20 (spec : OpenTextTransformerSpec20) (tok : Nat) : List Int :=
  (spec.wOut[tok]?).getD []

/-- Safe lookup of bias `tok` from `spec.bOut`. -/
def fullReadoutRowBias20 (spec : OpenTextTransformerSpec20) (tok : Nat) : Int :=
  (spec.bOut[tok]?).getD 0

/-- Full-vocabulary teacher logit at vocabulary index `tok` given final hidden vector `hidden`. -/
def evalFullTeacherLogitAt20 (spec : OpenTextTransformerSpec20) (hidden : List Int) (tok : Nat) : Int :=
  evalAffineReadoutRow20 spec.scaleDivOut (fullReadoutRowBias20 spec tok) (fullReadoutRowWeights20 spec tok) hidden

/-- Full $V$-dimensional teacher vocabulary logit vector. -/
def evalFullTeacherReadoutList20 (spec : OpenTextTransformerSpec20) (hidden : List Int) : List Int :=
  (rangeFrom19 0 spec.vocabSize).map (evalFullTeacherLogitAt20 spec hidden)

/-- Admissibility check for a restricted legal task active token list $U_{\mathrm{law}} \subset \{0, \dots, V-1\}$
    with $|U_{\mathrm{law}}| = u_{\mathrm{act}} < V$. -/
def ValidLegalTokenSlice20 (vocabSize : Nat) (uLaw : List Nat) : Bool :=
  decide (uLaw.length < vocabSize) &&
  uLaw.all (fun tok => decide (tok < vocabSize))

/-- Compiled restricted legal readout operator $W_{U_{\mathrm{law}}} \in \mathbb{Z}^{u_{\mathrm{act}} \times D}$
    together with explicit extraction step count and online MAC / weight-read savings accounting. -/
structure LegalReadoutSlice20 where
  vocabSize             : Nat
  dModel                : Nat
  scaleDivOut           : Nat
  activeTokens          : List Nat
  slicedWeights         : List (List Int)
  slicedBiases          : List Int
  extractWeightReads    : Nat
  onlineActiveMacs      : Nat
  eliminatedMacs        : Nat
  eliminatedWeightWords : Nat
  deriving DecidableEq

/-- Executable finite extraction algorithm 1 ($O(u_{\mathrm{act}} D)$ weight reads):
    extracts the exact task-sufficient legal output subspace $W_{U_{\mathrm{law}}}$ directly from
    white-box `spec.wOut` and `spec.bOut`. -/
def extractLegalReadoutSlice20 (spec : OpenTextTransformerSpec20) (uLaw : List Nat) :
    LegalReadoutSlice20 :=
  let uAct := uLaw.length
  { vocabSize             := spec.vocabSize
    dModel                := spec.dModel
    scaleDivOut           := spec.scaleDivOut
    activeTokens          := uLaw
    slicedWeights         := uLaw.map (fullReadoutRowWeights20 spec)
    slicedBiases          := uLaw.map (fullReadoutRowBias20 spec)
    extractWeightReads    := uAct * spec.dModel
    onlineActiveMacs      := uAct * spec.dModel
    eliminatedMacs        := (spec.vocabSize - uAct) * spec.dModel
    eliminatedWeightWords := (spec.vocabSize - uAct) * spec.dModel }

/-- Evaluation of sliced legal logit slot `actIdx` ($0 \le \mathrm{actIdx} < u_{\mathrm{act}}$). -/
def evalSlicedLegalLogitAt20 (slice : LegalReadoutSlice20) (hidden : List Int) (actIdx : Nat) : Int :=
  evalAffineReadoutRow20 slice.scaleDivOut
    ((slice.slicedBiases[actIdx]?).getD 0)
    ((slice.slicedWeights[actIdx]?).getD [])
    hidden

private theorem getElem?_map_local20 {α β : Type} (f : α → β) :
    ∀ (xs : List α) (k : Nat),
      (xs.map f)[k]? = match xs[k]? with | some x => some (f x) | none => none
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => getElem?_map_local20 f rest k

private theorem getElem?_mem_local20 {α : Type} :
    ∀ (xs : List α) (k : Nat) (v : α), xs[k]? = some v → v ∈ xs
  | [], k, _, h => by cases k <;> cases h
  | x :: _, 0, v, h => by
    have hv : x = v := Option.some.inj h
    subst hv
    exact List.mem_cons_self
  | _ :: rest, k + 1, v, h =>
    List.mem_cons_of_mem _ (getElem?_mem_local20 rest k v h)

private theorem getElem?_some_of_lt_local20 {α : Type} :
    ∀ (xs : List α) (k : Nat), k < xs.length → ∃ v : α, xs[k]? = some v
  | [], _, h => by simp at h
  | x :: _, 0, _ => ⟨x, rfl⟩
  | _ :: rest, k + 1, h => by
    simp only [List.length_cons] at h
    exact getElem?_some_of_lt_local20 rest k (by omega)

/-- Exact task-subspace sufficiency & MAC-elimination theorem for `extractLegalReadoutSlice20`:
    (1) On every active legal output action `(actIdx, tok)` (`uLaw[actIdx]? = some tok`), the
        extracted $u_{\mathrm{act}}$-row operator agrees **identically** with the $V$-row teacher
        readout (`structural residual = 0`, proved unconditionally from the extraction construction);
    (2) Extraction touches exactly $u_{\mathrm{act}} \cdot D$ weight entries, online active MACs
        plus eliminated MACs conserve $V \cdot D$, and whenever $D > 0$ both eliminated MACs and
        eliminated weight reads are strictly positive ($(V - u_{\mathrm{act}}) D > 0$). -/
theorem extractLegalReadoutSlice20_zeroResidualAndSavings
    (spec : OpenTextTransformerSpec20) (uLaw : List Nat) (hidden : List Int)
    (hValid : ValidLegalTokenSlice20 spec.vocabSize uLaw = true) :
    let slice := extractLegalReadoutSlice20 spec uLaw
    (∀ (actIdx tok : Nat), uLaw[actIdx]? = some tok →
      evalSlicedLegalLogitAt20 slice hidden actIdx = evalFullTeacherLogitAt20 spec hidden tok ∧
      iabs (evalSlicedLegalLogitAt20 slice hidden actIdx - evalFullTeacherLogitAt20 spec hidden tok) = 0) ∧
    slice.extractWeightReads = uLaw.length * spec.dModel ∧
    slice.onlineActiveMacs + slice.eliminatedMacs = spec.vocabSize * spec.dModel ∧
    slice.onlineActiveMacs + slice.eliminatedWeightWords = spec.vocabSize * spec.dModel ∧
    (0 < spec.dModel → 0 < slice.eliminatedMacs ∧ 0 < slice.eliminatedWeightWords) := by
  simp only [ValidLegalTokenSlice20, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hValid
  rcases hValid with ⟨hLtV, _⟩
  dsimp only
  refine ⟨?_, rfl, ?_, ?_, ?_⟩
  · intro actIdx tok hAt
    have hEqVal :
        evalSlicedLegalLogitAt20 (extractLegalReadoutSlice20 spec uLaw) hidden actIdx =
          evalFullTeacherLogitAt20 spec hidden tok := by
      unfold evalSlicedLegalLogitAt20 extractLegalReadoutSlice20 evalFullTeacherLogitAt20
      dsimp only
      rw [getElem?_map_local20 (fullReadoutRowBias20 spec) uLaw actIdx,
          getElem?_map_local20 (fullReadoutRowWeights20 spec) uLaw actIdx,
          hAt]
      rfl
    refine ⟨hEqVal, ?_⟩
    rw [hEqVal, Int.sub_self]
    rfl
  · simp only [extractLegalReadoutSlice20]
    rw [← Nat.add_mul]
    exact congrArg (fun t => t * spec.dModel) (by omega)
  · simp only [extractLegalReadoutSlice20]
    rw [← Nat.add_mul]
    exact congrArg (fun t => t * spec.dModel) (by omega)
  · intro hDPos
    simp only [extractLegalReadoutSlice20]
    have hPos : 0 < (spec.vocabSize - uLaw.length) * spec.dModel :=
      scale_mul_pos (by omega) hDPos
    exact ⟨hPos, hPos⟩

/-- Greedy argmax equivalence between the $u_{\mathrm{act}}$-row sliced readout and the full $V$-row
    white-box Transformer readout over every legal action index menu `menu`. -/
theorem extractLegalReadoutSlice20_preservesLegalArgmax
    (spec : OpenTextTransformerSpec20) (uLaw : List Nat) (hidden : List Int)
    (menu : List Nat) (winIdx : Nat)
    (hMenuValid : ∀ k ∈ menu, k < uLaw.length)
    (hWinMem : winIdx ∈ menu) :
    let slice := extractLegalReadoutSlice20 spec uLaw
    (∀ k ∈ menu, evalSlicedLegalLogitAt20 slice hidden k ≤ evalSlicedLegalLogitAt20 slice hidden winIdx) ↔
    (∀ k ∈ menu,
      evalFullTeacherLogitAt20 spec hidden ((uLaw[k]?).getD 0) ≤
      evalFullTeacherLogitAt20 spec hidden ((uLaw[winIdx]?).getD 0)) := by
  dsimp only
  obtain ⟨winTok, hWinAt⟩ := getElem?_some_of_lt_local20 uLaw winIdx (hMenuValid winIdx hWinMem)
  have hWinEq :
      evalSlicedLegalLogitAt20 (extractLegalReadoutSlice20 spec uLaw) hidden winIdx =
        evalFullTeacherLogitAt20 spec hidden ((uLaw[winIdx]?).getD 0) := by
    unfold evalSlicedLegalLogitAt20 extractLegalReadoutSlice20 evalFullTeacherLogitAt20
    dsimp only
    rw [getElem?_map_local20 (fullReadoutRowBias20 spec) uLaw winIdx,
        getElem?_map_local20 (fullReadoutRowWeights20 spec) uLaw winIdx,
        hWinAt]
    rfl
  constructor
  · intro hSliced k hk
    obtain ⟨kTok, hkAt⟩ := getElem?_some_of_lt_local20 uLaw k (hMenuValid k hk)
    have hkEq :
        evalSlicedLegalLogitAt20 (extractLegalReadoutSlice20 spec uLaw) hidden k =
          evalFullTeacherLogitAt20 spec hidden ((uLaw[k]?).getD 0) := by
      unfold evalSlicedLegalLogitAt20 extractLegalReadoutSlice20 evalFullTeacherLogitAt20
      dsimp only
      rw [getElem?_map_local20 (fullReadoutRowBias20 spec) uLaw k,
          getElem?_map_local20 (fullReadoutRowWeights20 spec) uLaw k,
          hkAt]
      rfl
    have hCmp := hSliced k hk
    rw [hkEq, hWinEq] at hCmp
    exact hCmp
  · intro hFull k hk
    obtain ⟨kTok, hkAt⟩ := getElem?_some_of_lt_local20 uLaw k (hMenuValid k hk)
    have hkEq :
        evalSlicedLegalLogitAt20 (extractLegalReadoutSlice20 spec uLaw) hidden k =
          evalFullTeacherLogitAt20 spec hidden ((uLaw[k]?).getD 0) := by
      unfold evalSlicedLegalLogitAt20 extractLegalReadoutSlice20 evalFullTeacherLogitAt20
      dsimp only
      rw [getElem?_map_local20 (fullReadoutRowBias20 spec) uLaw k,
          getElem?_map_local20 (fullReadoutRowWeights20 spec) uLaw k,
          hkAt]
      rfl
    have hCmp := hFull k hk
    rw [← hkEq, ← hWinEq] at hCmp
    exact hCmp

/-- Builds a single `MultiNode19` `.affineDot` head node for one sliced legal readout row. -/
def mkSlicedReadoutNode20 (inParents : List Nat) (inBoxes : List Cell18.Box)
    (scaleDiv : Nat) (bias : Int) (row : List Int) : MultiNode19 :=
  { parents   := inParents
    op        := .affineDot scaleDiv bias row
    domainBox := inBoxes
    localDef  := scaleDiv / 2
    jacobian  := row
    hessian2  := 0 }

/-- Recursive emitter compiling `(slicedWeights, slicedBiases)` into composable `MultiDAG19` head nodes. -/
def compileReadoutRowsAux20 (inParents : List Nat) (inBoxes : List Cell18.Box) (scaleDiv : Nat) :
    List (List Int) → List Int → MultiDAG19
  | [], _ => []
  | row :: rTail, [] =>
    mkSlicedReadoutNode20 inParents inBoxes scaleDiv 0 row ::
      compileReadoutRowsAux20 inParents inBoxes scaleDiv rTail []
  | row :: rTail, b :: bTail =>
    mkSlicedReadoutNode20 inParents inBoxes scaleDiv b row ::
      compileReadoutRowsAux20 inParents inBoxes scaleDiv rTail bTail

/-- Compiles `LegalReadoutSlice20` into a composable `MultiDAG19` head block attached to hidden-state
    parent node indices `inParents`. -/
def compileSlicedReadoutToDAG20 (inParents : List Nat) (inBoxes : List Cell18.Box)
    (slice : LegalReadoutSlice20) : MultiDAG19 :=
  compileReadoutRowsAux20 inParents inBoxes slice.scaleDivOut slice.slicedWeights slice.slicedBiases

private theorem compileReadoutRowsAux20_length (inParents : List Nat) (inBoxes : List Cell18.Box)
    (scaleDiv : Nat) :
    ∀ (rows : List (List Int)) (biases : List Int),
      (compileReadoutRowsAux20 inParents inBoxes scaleDiv rows biases).length = rows.length
  | [], _ => rfl
  | _ :: rTail, [] => by
    simp only [compileReadoutRowsAux20, List.length_cons]
    rw [compileReadoutRowsAux20_length inParents inBoxes scaleDiv rTail []]
  | _ :: rTail, _ :: bTail => by
    simp only [compileReadoutRowsAux20, List.length_cons]
    rw [compileReadoutRowsAux20_length inParents inBoxes scaleDiv rTail bTail]

private theorem compileReadoutRowsAux20_wellFormed (numInputs : Nat)
    (inParents : List Nat) (inBoxes : List Cell18.Box) (scaleDiv dModel : Nat)
    (hScalePos : 0 < scaleDiv)
    (hParLen : inParents.length = dModel)
    (hBoxLen : inBoxes.length = dModel) :
    ∀ (rows : List (List Int)) (biases : List Int) (baseIdx : Nat),
      (∀ p ∈ inParents, p < baseIdx) →
      (∀ row ∈ rows, row.length = dModel) →
      wellFormedDAGFrom19 numInputs baseIdx
        (compileReadoutRowsAux20 inParents inBoxes scaleDiv rows biases) = true
  | [], _, _, _, _ => rfl
  | row :: rTail, [], baseIdx, hParLt, hRowLen => by
    have hCurLen : row.length = dModel := hRowLen row (List.mem_cons_self)
    have hNodeWf : WellFormedNode19 numInputs baseIdx
        (mkSlicedReadoutNode20 inParents inBoxes scaleDiv 0 row) = true := by
      simp only [WellFormedNode19, mkSlicedReadoutNode20, WellFormedOpArity19,
        Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨hParLt, ?_⟩, ?_⟩, ⟨hScalePos, ?_⟩⟩
      · rw [hBoxLen, hParLen]
      · rw [hCurLen, hParLen]
      · rw [hParLen, hCurLen]
    simp only [compileReadoutRowsAux20, wellFormedDAGFrom19, hNodeWf, Bool.true_and]
    exact compileReadoutRowsAux20_wellFormed numInputs inParents inBoxes scaleDiv dModel
      hScalePos hParLen hBoxLen rTail [] (baseIdx + 1)
      (fun p hp => by have hlt := hParLt p hp; omega)
      (fun r hr => hRowLen r (List.mem_cons_of_mem _ hr))
  | row :: rTail, b :: bTail, baseIdx, hParLt, hRowLen => by
    have hCurLen : row.length = dModel := hRowLen row (List.mem_cons_self)
    have hNodeWf : WellFormedNode19 numInputs baseIdx
        (mkSlicedReadoutNode20 inParents inBoxes scaleDiv b row) = true := by
      simp only [WellFormedNode19, mkSlicedReadoutNode20, WellFormedOpArity19,
        Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
      refine ⟨⟨⟨hParLt, ?_⟩, ?_⟩, ⟨hScalePos, ?_⟩⟩
      · rw [hBoxLen, hParLen]
      · rw [hCurLen, hParLen]
      · rw [hParLen, hCurLen]
    simp only [compileReadoutRowsAux20, wellFormedDAGFrom19, hNodeWf, Bool.true_and]
    exact compileReadoutRowsAux20_wellFormed numInputs inParents inBoxes scaleDiv dModel
      hScalePos hParLen hBoxLen rTail bTail (baseIdx + 1)
      (fun p hp => by have hlt := hParLt p hp; omega)
      (fun r hr => hRowLen r (List.mem_cons_of_mem _ hr))

private theorem compileSlicedMap_getElem? (spec : OpenTextTransformerSpec20)
    (inParents : List Nat) (inBoxes : List Cell18.Box) :
    ∀ (uLaw : List Nat) (k : Nat),
      (compileReadoutRowsAux20 inParents inBoxes spec.scaleDivOut
        (uLaw.map (fullReadoutRowWeights20 spec))
        (uLaw.map (fullReadoutRowBias20 spec)))[k]? =
      match uLaw[k]? with
      | some tok =>
        some (mkSlicedReadoutNode20 inParents inBoxes spec.scaleDivOut
          (fullReadoutRowBias20 spec tok) (fullReadoutRowWeights20 spec tok))
      | none => none
  | [], _ => rfl
  | _ :: _, 0 => rfl
  | _ :: rest, k + 1 => compileSlicedMap_getElem? spec inParents inBoxes rest k

/-- Composable `MultiDAG19` well-formedness and operator-evaluation soundness of the extracted
    legal readout slice `compileSlicedReadoutToDAG20` (ready for `TransformerStackDAG20` / `Closure20`). -/
theorem compileSlicedReadoutToDAG20_wellFormed_and_sound
    (spec : OpenTextTransformerSpec20) (uLaw : List Nat)
    (numInputs baseIdx : Nat) (inParents : List Nat) (inBoxes : List Cell18.Box)
    (inputs hidden : List Int)
    (hWfSpec : WellFormedOpenTransformer20 spec = true)
    (hValidSlice : ValidLegalTokenSlice20 spec.vocabSize uLaw = true)
    (hParLen : inParents.length = spec.dModel)
    (hBoxLen : inBoxes.length = spec.dModel)
    (hParLt : ∀ p ∈ inParents, p < baseIdx) :
    let slice := extractLegalReadoutSlice20 spec uLaw
    let headNodes := compileSlicedReadoutToDAG20 inParents inBoxes slice
    headNodes.length = uLaw.length ∧
    wellFormedDAGFrom19 numInputs baseIdx headNodes = true ∧
    (∀ (actIdx tok : Nat), uLaw[actIdx]? = some tok →
      ∃ node : MultiNode19,
        headNodes[actIdx]? = some node ∧
        node.parents = inParents ∧
        evalMultiOp19 inputs node.op hidden = evalFullTeacherLogitAt20 spec hidden tok) := by
  simp only [WellFormedOpenTransformer20, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hWfSpec
  rcases hWfSpec with ⟨⟨⟨⟨⟨⟨hScalePos, _⟩, _⟩, _⟩, hWOutLen⟩, hWOutRows⟩, _⟩
  simp only [ValidLegalTokenSlice20, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hValidSlice
  rcases hValidSlice with ⟨_, hTokBounds⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · unfold compileSlicedReadoutToDAG20 extractLegalReadoutSlice20
    dsimp only
    rw [compileReadoutRowsAux20_length, List.length_map]
  · unfold compileSlicedReadoutToDAG20 extractLegalReadoutSlice20
    dsimp only
    apply compileReadoutRowsAux20_wellFormed numInputs inParents inBoxes spec.scaleDivOut spec.dModel
      hScalePos hParLen hBoxLen _ _ baseIdx hParLt
    intro row hRowMem
    obtain ⟨tok, hTokMem, rfl⟩ := List.mem_map.mp hRowMem
    have hTokLt : tok < spec.wOut.length := by
      rw [hWOutLen]
      exact hTokBounds tok hTokMem
    obtain ⟨wRow, hwAt⟩ := getElem?_some_of_lt_local20 spec.wOut tok hTokLt
    unfold fullReadoutRowWeights20
    rw [hwAt]
    exact hWOutRows wRow (getElem?_mem_local20 spec.wOut tok wRow hwAt)
  · intro actIdx tok hAt
    refine ⟨mkSlicedReadoutNode20 inParents inBoxes spec.scaleDivOut
      (fullReadoutRowBias20 spec tok) (fullReadoutRowWeights20 spec tok), ?_, rfl, ?_⟩
    · unfold compileSlicedReadoutToDAG20 extractLegalReadoutSlice20
      dsimp only
      rw [compileSlicedMap_getElem? spec inParents inBoxes uLaw actIdx, hAt]
    · unfold mkSlicedReadoutNode20 evalMultiOp19 evalFullTeacherLogitAt20 evalAffineReadoutRow20
      rfl

/-! ## Section 2: Executable $O(m n r)$ Low-Rank Factorization Residual Certificate Compiler (`certifyLowRankFactorization20`) -/

/-- Exact integer matrix carrier $\mathbb{Z}^{m \times n}$. -/
abbrev MatInt20 (m n : Nat) := Fin m → Fin n → Int

/-- Conversion from computable nested list table `List (List Int)` to `MatInt20 m n`. -/
def matFromLists20 (m n : Nat) (rows : List (List Int)) : MatInt20 m n :=
  fun i j => (((rows[i.val]?).getD [])[j.val]?).getD 0

/-- Indexed finite integer sum $\sum_{i \in \mathrm{Fin}\,n} f(i)$. -/
def finSumInt20 : (n : Nat) → (Fin n → Int) → Int
  | 0, _ => 0
  | k + 1, f => finSumInt20 k (fun i => f ⟨i.val, by omega⟩) + f ⟨k, by omega⟩

/-- Non-negative indexed finite maximum $\max_{i \in \mathrm{Fin}\,m} f(i)$ (`0` when `m = 0`). -/
def finMaxInt20 : (m : Nat) → (Fin m → Int) → Int
  | 0, _ => 0
  | k + 1, f =>
    let sub := finMaxInt20 k (fun i => f ⟨i.val, by omega⟩)
    let cur := f ⟨k, by omega⟩
    if sub ≤ cur then cur else sub

private theorem finSumInt20_zero :
    ∀ (n : Nat) (f : Fin n → Int), (∀ i : Fin n, f i = 0) → finSumInt20 n f = 0
  | 0, _, _ => rfl
  | k + 1, f, h => by
    simp only [finSumInt20]
    rw [finSumInt20_zero k (fun i => f ⟨i.val, by omega⟩) (fun i => h ⟨i.val, by omega⟩),
        h ⟨k, by omega⟩]
    rfl

private theorem finSumInt20_congr :
    ∀ (n : Nat) (f g : Fin n → Int), (∀ i : Fin n, f i = g i) → finSumInt20 n f = finSumInt20 n g
  | 0, _, _, _ => rfl
  | k + 1, f, g, h => by
    simp only [finSumInt20]
    rw [finSumInt20_congr k _ _ (fun i => h ⟨i.val, by omega⟩), h ⟨k, by omega⟩]

private theorem finSumInt20_add :
    ∀ (n : Nat) (f g : Fin n → Int),
      finSumInt20 n (fun i => f i + g i) = finSumInt20 n f + finSumInt20 n g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [finSumInt20]
    rw [finSumInt20_add k (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)]
    omega

private theorem finSumInt20_sub :
    ∀ (n : Nat) (f g : Fin n → Int),
      finSumInt20 n (fun i => f i - g i) = finSumInt20 n f - finSumInt20 n g
  | 0, _, _ => rfl
  | k + 1, f, g => by
    simp only [finSumInt20]
    rw [finSumInt20_sub k (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)]
    omega

private theorem finSumInt20_mul_right :
    ∀ (n : Nat) (f : Fin n → Int) (c : Int),
      finSumInt20 n (fun i => f i * c) = finSumInt20 n f * c
  | 0, _, c => by simp only [finSumInt20, Int.zero_mul]
  | k + 1, f, c => by
    simp only [finSumInt20, Int.add_mul]
    rw [finSumInt20_mul_right k (fun i => f ⟨i.val, by omega⟩) c]

private theorem finSumInt20_mul_left :
    ∀ (n : Nat) (c : Int) (f : Fin n → Int),
      finSumInt20 n (fun i => c * f i) = c * finSumInt20 n f
  | 0, c, _ => by simp only [finSumInt20, Int.mul_zero]
  | k + 1, c, f => by
    simp only [finSumInt20, Int.mul_add]
    rw [finSumInt20_mul_left k c (fun i => f ⟨i.val, by omega⟩)]

private theorem finSumInt20_le :
    ∀ (n : Nat) (f g : Fin n → Int),
      (∀ i : Fin n, f i ≤ g i) → finSumInt20 n f ≤ finSumInt20 n g
  | 0, _, _, _ => Int.le_refl 0
  | k + 1, f, g, h => by
    simp only [finSumInt20]
    have hPrev := finSumInt20_le k (fun i => f ⟨i.val, by omega⟩) (fun i => g ⟨i.val, by omega⟩)
      (fun i => h ⟨i.val, by omega⟩)
    have hLast := h ⟨k, by omega⟩
    omega

private theorem finSumInt20_const_le :
    ∀ (n : Nat) (f : Fin n → Int) (cap : Int),
      (∀ i : Fin n, f i ≤ cap) → finSumInt20 n f ≤ (n : Int) * cap
  | 0, _, cap, _ => by simp only [finSumInt20]; rw [Int.zero_mul]; exact Int.le_refl 0
  | k + 1, f, cap, h => by
    simp only [finSumInt20]
    have hPrev := finSumInt20_const_le k (fun i => f ⟨i.val, by omega⟩) cap
      (fun i => h ⟨i.val, by omega⟩)
    have hLast := h ⟨k, by omega⟩
    have hCast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hCast, Int.add_mul, Int.one_mul]
    omega

private theorem iabs_finSumInt20_le :
    ∀ (n : Nat) (f : Fin n → Int),
      iabs (finSumInt20 n f) ≤ finSumInt20 n (fun i => iabs (f i))
  | 0, _ => by simp [finSumInt20, iabs]
  | k + 1, f => by
    simp only [finSumInt20]
    have hTri := iabs_add_le (finSumInt20 k (fun i => f ⟨i.val, by omega⟩)) (f ⟨k, by omega⟩)
    have hPrev := iabs_finSumInt20_le k (fun i => f ⟨i.val, by omega⟩)
    omega

private theorem finSumInt20_swap :
    ∀ (m n : Nat) (g : Fin m → Fin n → Int),
      finSumInt20 m (fun i => finSumInt20 n (fun j => g i j)) =
        finSumInt20 n (fun j => finSumInt20 m (fun i => g i j))
  | 0, n, _ => by
    simp only [finSumInt20]
    exact (finSumInt20_zero n _ (fun _ => rfl)).symm
  | k + 1, n, g => by
    simp only [finSumInt20]
    rw [finSumInt20_swap k n (fun i j => g ⟨i.val, by omega⟩ j)]
    exact (finSumInt20_add n
      (fun j => finSumInt20 k (fun i => g ⟨i.val, by omega⟩ j))
      (fun j => g ⟨k, by omega⟩ j)).symm

private theorem finSumInt20_indicator :
    ∀ (n : Nat) (target : Fin n) (val : Int),
      finSumInt20 n (fun j => if target.val = j.val then val else 0) = val
  | 0, target, _ => Fin.elim0 target
  | k + 1, target, val => by
    simp only [finSumInt20]
    by_cases hLast : target.val = k
    · rw [if_pos hLast]
      have hZero : finSumInt20 k (fun i => if target.val = i.val then val else 0) = 0 := by
        apply finSumInt20_zero k
        intro i
        have hne : target.val ≠ i.val := by have hi := i.isLt; omega
        exact if_neg hne
      rw [hZero]
      omega
    · rw [if_neg hLast]
      let tPrev : Fin k := ⟨target.val, by have ht := target.isLt; omega⟩
      have hRec := finSumInt20_indicator k tPrev val
      change finSumInt20 k (fun i => if tPrev.val = i.val then val else 0) + 0 = val
      rw [hRec]
      omega

private theorem finSumInt20_split_at (n : Nat) (idx : Fin n) (f : Fin n → Int) :
    finSumInt20 n f =
      f idx + finSumInt20 n (fun j => if idx.val = j.val then 0 else f j) := by
  have hPoint : finSumInt20 n f =
      finSumInt20 n (fun j =>
        (if idx.val = j.val then f idx else 0) +
        (if idx.val = j.val then 0 else f j)) := by
    apply finSumInt20_congr n
    intro j
    by_cases hEq : idx.val = j.val
    · have hj : idx = j := Fin.ext hEq
      rw [if_pos hEq, if_pos hEq, hj]
      omega
    · rw [if_neg hEq, if_neg hEq]
      omega
  rw [hPoint, finSumInt20_add, finSumInt20_indicator n idx (f idx)]

private theorem finMaxInt20_nonneg :
    ∀ (m : Nat) (f : Fin m → Int), (∀ i : Fin m, 0 ≤ f i) → 0 ≤ finMaxInt20 m f
  | 0, _, _ => Int.le_refl 0
  | k + 1, f, h => by
    simp only [finMaxInt20]
    have hSub := finMaxInt20_nonneg k (fun i => f ⟨i.val, by omega⟩) (fun i => h ⟨i.val, by omega⟩)
    have hCur := h ⟨k, by omega⟩
    split <;> omega

private theorem le_finMaxInt20 :
    ∀ (m : Nat) (f : Fin m → Int) (i : Fin m), f i ≤ finMaxInt20 m f
  | 0, _, i => Fin.elim0 i
  | k + 1, f, i => by
    simp only [finMaxInt20]
    by_cases hLast : i.val = k
    · have hiEq : i = ⟨k, by omega⟩ := Fin.ext hLast
      rw [hiEq]
      split <;> omega
    · let iPrev : Fin k := ⟨i.val, by have hi := i.isLt; omega⟩
      have hSub := le_finMaxInt20 k (fun u => f ⟨u.val, by omega⟩) iPrev
      have hValEq : f ⟨iPrev.val, by omega⟩ = f i := congrArg f (Fin.ext rfl)
      rw [hValEq] at hSub
      split <;> omega

private theorem finMaxInt20_attained :
    ∀ (m : Nat), 1 ≤ m → ∀ (f : Fin m → Int), (∀ i : Fin m, 0 ≤ f i) →
      ∃ iStar : Fin m, finMaxInt20 m f = f iStar
  | 0, hm, _, _ => by omega
  | 1, _, f, hNonneg => by
    refine ⟨⟨0, by omega⟩, ?_⟩
    simp only [finMaxInt20]
    have h0 := hNonneg ⟨0, by omega⟩
    rw [if_pos h0]
  | k + 2, _, f, hNonneg => by
    simp only [finMaxInt20]
    by_cases hCmp :
        finMaxInt20 (k + 1) (fun i => f ⟨i.val, by omega⟩) ≤ f ⟨k + 1, by omega⟩
    · rw [if_pos hCmp]
      exact ⟨⟨k + 1, by omega⟩, rfl⟩
    · rw [if_neg hCmp]
      obtain ⟨subStar, hSubEq⟩ := finMaxInt20_attained (k + 1) (by omega)
        (fun i => f ⟨i.val, by omega⟩) (fun i => hNonneg ⟨i.val, by omega⟩)
      exact ⟨⟨subStar.val, by omega⟩, hSubEq⟩

/-- Matrix-vector product $(W x)_i = \sum_{j \in \mathrm{Fin}\,n} W_{i,j} x_j$. -/
def matVecMul20 {m n : Nat} (W : MatInt20 m n) (x : Fin n → Int) : Fin m → Int :=
  fun i => finSumInt20 n (fun j => W i j * x j)

/-- Matrix-matrix product $(A B)_{i,j} = \sum_{q \in \mathrm{Fin}\,r} A_{i,q} B_{q,j}$. -/
def matMul20 {m r n : Nat} (A : MatInt20 m r) (B : MatInt20 r n) : MatInt20 m n :=
  fun i j => finSumInt20 r (fun q => A i q * B q j)

/-- Exact associativity $((AB)x)_i = (A(Bx))_i$ justifying two-stage low-rank execution. -/
theorem matMul20_assoc_vec {m r n : Nat}
    (A : MatInt20 m r) (B : MatInt20 r n) (x : Fin n → Int) (i : Fin m) :
    matVecMul20 (matMul20 A B) x i = matVecMul20 A (matVecMul20 B x) i := by
  unfold matVecMul20 matMul20
  have h1 : finSumInt20 n (fun j => finSumInt20 r (fun q => A i q * B q j) * x j) =
      finSumInt20 n (fun j => finSumInt20 r (fun q => A i q * (B q j * x j))) := by
    apply finSumInt20_congr n
    intro j
    rw [← finSumInt20_mul_right]
    apply finSumInt20_congr r
    intro q
    exact Int.mul_assoc (A i q) (B q j) (x j)
  rw [h1, finSumInt20_swap n r]
  apply finSumInt20_congr r
  intro q
  exact finSumInt20_mul_left n (A i q) (fun j => B q j * x j)

/-- Row-$i$ $\ell_1$ residual norm $\sum_{j=0}^{n-1} |W_{i,j} - (AB)_{i,j}|$. -/
def rowResidualL1_20 {m r n : Nat} (W : MatInt20 m n) (A : MatInt20 m r) (B : MatInt20 r n)
    (i : Fin m) : Int :=
  finSumInt20 n (fun j => iabs (W i j - matMul20 A B i j))

private theorem rowResidualL1_20_nonneg {m r n : Nat}
    (W : MatInt20 m n) (A : MatInt20 m r) (B : MatInt20 r n) (i : Fin m) :
    0 ≤ rowResidualL1_20 W A B i := by
  unfold rowResidualL1_20
  have hZero : (0 : Int) = finSumInt20 n (fun _ => 0) :=
    (finSumInt20_zero n _ (fun _ => rfl)).symm
  rw [hZero]
  exact finSumInt20_le n _ _ (fun j => iabs_nonneg (W i j - matMul20 A B i j))

/-- Output certificate of `certifyLowRankFactorization20` containing the exact computed box residual
    bound `deltaLR = max_i (sum_j |W_{i,j} - (AB)_{i,j}|) * M` and $O(m n r)$ operation/storage counts. -/
structure LowRankFactorCert20 where
  rowsM               : Nat
  rankR               : Nat
  colsN               : Nat
  boxRadius           : Nat
  maxRowL1            : Int
  deltaLR             : Int
  certifyOps          : Nat
  denseMacs           : Nat
  factoredMacs        : Nat
  denseWeightWords    : Nat
  factoredWeightWords : Nat
  deriving DecidableEq

/-- Executable finite extraction/certification algorithm 2 ($O(m n r)$ arithmetic steps):
    computes the exact deterministic $\ell_\infty \to \ell_\infty$ operator-norm residual bound
    $\Delta_{\mathrm{lr}}(W, A, B, M) = \bigl(\max_i \sum_j |W_{i,j} - (AB)_{i,j}|\bigr) \cdot M$
    directly from white-box integer weights $(W, A, B)$ and input box $[-M, M]^n$. -/
def certifyLowRankFactorization20 {m r n : Nat}
    (W : MatInt20 m n) (A : MatInt20 m r) (B : MatInt20 r n) (M : Nat) :
    LowRankFactorCert20 :=
  let maxL1 := finMaxInt20 m (rowResidualL1_20 W A B)
  { rowsM               := m
    rankR               := r
    colsN               := n
    boxRadius           := M
    maxRowL1            := maxL1
    deltaLR             := maxL1 * (M : Int)
    certifyOps          := m * n * (r + 2)
    denseMacs           := m * n
    factoredMacs        := r * (m + n)
    denseWeightWords    := m * n
    factoredWeightWords := r * (m + n) }

/-- Soundness of `certifyLowRankFactorization20`: for every vector $x \in [-M, M]^n$, two-stage
    low-rank evaluation $A(Bx)$ deviates from dense $Wx$ by at most the white-box computed bound
    `cert.deltaLR` in every coordinate (replacing black-box `epsUnreal` assumptions). -/
theorem certifyLowRankFactorization20_sound {m r n : Nat}
    (W : MatInt20 m n) (A : MatInt20 m r) (B : MatInt20 r n) (M : Nat)
    (x : Fin n → Int) (hBox : ∀ j : Fin n, iabs (x j) ≤ (M : Int)) :
    let cert := certifyLowRankFactorization20 W A B M
    0 ≤ cert.deltaLR ∧
    ∀ i : Fin m, iabs (matVecMul20 W x i - matVecMul20 A (matVecMul20 B x) i) ≤ cert.deltaLR := by
  dsimp only
  have hMaxNonneg : 0 ≤ finMaxInt20 m (rowResidualL1_20 W A B) :=
    finMaxInt20_nonneg m _ (rowResidualL1_20_nonneg W A B)
  refine ⟨Int.mul_nonneg hMaxNonneg (by omega : 0 ≤ (M : Int)), ?_⟩
  intro i
  rw [← matMul20_assoc_vec A B x i]
  unfold matVecMul20
  rw [← finSumInt20_sub]
  have hDiff : finSumInt20 n (fun j => W i j * x j - matMul20 A B i j * x j) =
      finSumInt20 n (fun j => (W i j - matMul20 A B i j) * x j) := by
    apply finSumInt20_congr n
    intro j
    exact (Int.sub_mul (W i j) (matMul20 A B i j) (x j)).symm
  rw [hDiff]
  have hTri := iabs_finSumInt20_le n (fun j => (W i j - matMul20 A B i j) * x j)
  have hTermBound : finSumInt20 n (fun j => iabs ((W i j - matMul20 A B i j) * x j)) ≤
      rowResidualL1_20 W A B i * (M : Int) := by
    unfold rowResidualL1_20
    rw [← finSumInt20_mul_right]
    apply finSumInt20_le n
    intro j
    rw [iabs_mul]
    exact Int.mul_le_mul_of_nonneg_left (hBox j) (iabs_nonneg (W i j - matMul20 A B i j))
  have hRowLeMax : rowResidualL1_20 W A B i * (M : Int) ≤
      finMaxInt20 m (rowResidualL1_20 W A B) * (M : Int) :=
    Int.mul_le_mul_of_nonneg_right (le_finMaxInt20 m (rowResidualL1_20 W A B) i)
      (by omega : 0 ≤ (M : Int))
  exact Int.le_trans hTri (Int.le_trans hTermBound hRowLeMax)

/-- Extremal sign-vector witness achieving exact equality with `rowResidualL1_20 W A B i * M` on `[-M, M]^n`. -/
def extremalBoxVector20 {m r n : Nat}
    (W : MatInt20 m n) (A : MatInt20 m r) (B : MatInt20 r n) (M : Nat) (i : Fin m) :
    Fin n → Int :=
  fun j => if 0 ≤ W i j - matMul20 A B i j then (M : Int) else -(M : Int)

private theorem extremalBoxVector20_inBox {m r n : Nat}
    (W : MatInt20 m n) (A : MatInt20 m r) (B : MatInt20 r n) (M : Nat) (i : Fin m)
    (j : Fin n) :
    iabs (extremalBoxVector20 W A B M i j) ≤ (M : Int) := by
  unfold extremalBoxVector20 iabs
  split <;> split <;> omega

private theorem extremalBoxVector20_attains_row {m r n : Nat}
    (W : MatInt20 m n) (A : MatInt20 m r) (B : MatInt20 r n) (M : Nat) (i : Fin m) :
    matVecMul20 W (extremalBoxVector20 W A B M i) i -
      matVecMul20 A (matVecMul20 B (extremalBoxVector20 W A B M i)) i =
      rowResidualL1_20 W A B i * (M : Int) := by
  rw [← matMul20_assoc_vec A B (extremalBoxVector20 W A B M i) i]
  unfold matVecMul20 rowResidualL1_20
  rw [← finSumInt20_sub, ← finSumInt20_mul_right]
  apply finSumInt20_congr n
  intro j
  rw [← Int.sub_mul]
  unfold extremalBoxVector20
  by_cases hNonneg : 0 ≤ W i j - matMul20 A B i j
  · rw [if_pos hNonneg]
    have hAbs : iabs (W i j - matMul20 A B i j) = W i j - matMul20 A B i j := by
      unfold iabs
      rw [if_pos hNonneg]
    rw [hAbs]
  · rw [if_neg hNonneg]
    have hAbs : iabs (W i j - matMul20 A B i j) = -(W i j - matMul20 A B i j) := by
      unfold iabs
      rw [if_neg hNonneg]
    rw [hAbs]
    omega

/-- Exactness (`↔` Necessary & Sufficient) of `certifyLowRankFactorization20`:
    for any non-empty output dimension `1 <= m`, there exists an explicit vector `xExt in [-M, M]^n`
    achieving `cert.deltaLR` with exact equality, so uniform error `<= tau` on `[-M, M]^n` holds
    **if and only if (`↔`)** `cert.deltaLR <= tau`. -/
theorem certifyLowRankFactorization20_exactBoxIff {m r n : Nat}
    (hm : 1 ≤ m) (W : MatInt20 m n) (A : MatInt20 m r) (B : MatInt20 r n) (M : Nat) :
    let cert := certifyLowRankFactorization20 W A B M
    (∃ (xExt : Fin n → Int) (iExt : Fin m),
      (∀ j : Fin n, iabs (xExt j) ≤ (M : Int)) ∧
      iabs (matVecMul20 W xExt iExt - matVecMul20 A (matVecMul20 B xExt) iExt) = cert.deltaLR) ∧
    (∀ tau : Int,
      (∀ x : Fin n → Int, (∀ j : Fin n, iabs (x j) ≤ (M : Int)) →
        ∀ i : Fin m, iabs (matVecMul20 W x i - matVecMul20 A (matVecMul20 B x) i) ≤ tau) ↔
      cert.deltaLR ≤ tau) := by
  dsimp only
  obtain ⟨iExt, hMaxEq⟩ := finMaxInt20_attained m hm (rowResidualL1_20 W A B)
    (rowResidualL1_20_nonneg W A B)
  let xExt := extremalBoxVector20 W A B M iExt
  have hAttain :
      iabs (matVecMul20 W xExt iExt - matVecMul20 A (matVecMul20 B xExt) iExt) =
        (certifyLowRankFactorization20 W A B M).deltaLR := by
    have hVal := extremalBoxVector20_attains_row W A B M iExt
    dsimp only [xExt]
    rw [hVal]
    have hNonnegProd : 0 ≤ rowResidualL1_20 W A B iExt * (M : Int) :=
      Int.mul_nonneg (rowResidualL1_20_nonneg W A B iExt) (by omega : 0 ≤ (M : Int))
    have hAbsPos : iabs (rowResidualL1_20 W A B iExt * (M : Int)) =
        rowResidualL1_20 W A B iExt * (M : Int) := by
      unfold iabs
      rw [if_pos hNonnegProd]
    rw [hAbsPos]
    unfold certifyLowRankFactorization20
    dsimp only
    rw [hMaxEq]
  refine ⟨⟨xExt, iExt, extremalBoxVector20_inBox W A B M iExt, hAttain⟩, ?_⟩
  intro tau
  constructor
  · intro hAll
    have hInst := hAll xExt (extremalBoxVector20_inBox W A B M iExt) iExt
    rw [hAttain] at hInst
    exact hInst
  · intro hLe x hBox i
    have hSnd := (certifyLowRankFactorization20_sound W A B M x hBox).2 i
    exact Int.le_trans hSnd hLe

/-- Resource-saving and half-margin legal decision stability theorem for `certifyLowRankFactorization20`:
    (1) Whenever $r (m + n) < m n$ and `0 < bytesPerWord`, two-stage factored execution strictly
        reduces online MACs by $m n - r(m + n) > 0$ and strictly reduces stored parameter bytes;
    (2) Whenever the white-box certified residual `cert.deltaLR` plus downstream DAG quantization
        budget `layerErrorBudget19 sens deltas` satisfies `2 * (cert.deltaLR + budget) < deltaMargin`,
        greedy maximization over the quantized factored scores guarantees zero legal decision flip. -/
theorem certifyLowRankFactorization20_savingsAndMarginStability {m r n : Nat}
    (W : MatInt20 m n) (A : MatInt20 m r) (B : MatInt20 r n) (M bytesPerWord : Nat)
    (hRankSave : r * (m + n) < m * n) (hBytesPos : 0 < bytesPerWord)
    (menu acceptable : List (Fin m)) (hSub : ∀ a ∈ acceptable, a ∈ menu)
    (x : Fin n → Int) (hBox : ∀ j : Fin n, iabs (x j) ≤ (M : Int))
    (muHat : Fin m → Int) (deltaMargin : Int) (sens deltas : List Nat)
    (hMargin : ∀ b ∈ menu, b ∉ acceptable →
      ∃ a ∈ acceptable, deltaMargin ≤ matVecMul20 W x a - matVecMul20 W x b)
    (hDag : ∀ u ∈ menu,
      iabs (muHat u - matVecMul20 A (matVecMul20 B x) u) ≤ GroupB19.layerErrorBudget19 sens deltas)
    (hSafe : 2 * ((certifyLowRankFactorization20 W A B M).deltaLR +
      GroupB19.layerErrorBudget19 sens deltas) < deltaMargin) :
    let cert := certifyLowRankFactorization20 W A B M
    cert.factoredMacs < cert.denseMacs ∧
    cert.denseMacs - cert.factoredMacs = m * n - r * (m + n) ∧
    cert.factoredWeightWords * bytesPerWord < cert.denseWeightWords * bytesPerWord ∧
    (∀ uHat ∈ menu, (∀ v ∈ menu, muHat v ≤ muHat uHat) → uHat ∈ acceptable) := by
  dsimp only
  have hBytesLt : (r * (m + n)) * bytesPerWord < (m * n) * bytesPerWord := by
    have hLe : (r * (m + n) + 1) * bytesPerWord ≤ (m * n) * bytesPerWord :=
      Nat.mul_le_mul_right bytesPerWord (by omega : r * (m + n) + 1 ≤ m * n)
    rw [Nat.add_mul] at hLe
    have hOne : 1 * bytesPerWord = bytesPerWord := by omega
    rw [hOne] at hLe
    omega
  have hCertSound := (certifyLowRankFactorization20_sound W A B M x hBox).2
  have hUnrealSym : ∀ u ∈ menu,
      iabs (matVecMul20 A (matVecMul20 B x) u - matVecMul20 W x u) ≤
        (certifyLowRankFactorization20 W A B M).deltaLR := by
    intro u _
    rw [iabs_sub_comm]
    exact hCertSound u
  have hStab := (GroupB19.layerwiseErrorBudgetDecisionStability19 menu acceptable hSub
    (matVecMul20 W x) (matVecMul20 A (matVecMul20 B x)) muHat
    (certifyLowRankFactorization20 W A B M).deltaLR deltaMargin sens deltas
    hMargin hUnrealSym hDag hSafe).2
  exact ⟨hRankSave, rfl, hBytesLt, hStab⟩

/-! ## Section 3: Shared $d$-Cube Bijection Infrastructure & Hard Counterexample 1 (`blackBoxPolynomialQueryUnidentifiable20`) -/

private theorem zero_mul_nat20 (b : Nat) : 0 * b = 0 := by
  induction b with
  | zero => rfl
  | succ k ih => rw [Nat.mul_succ, ih]

private theorem one_mul_nat20 (b : Nat) : 1 * b = b := by
  omega

private theorem lt_of_lt_eq_nat20 {a b c : Nat} (hLt : a < b) (hEq : b = c) : a < c := by
  subst hEq
  exact hLt

private def splitProdFin20 : {A B : Nat} → Fin (A * B) → Fin A × Fin B
  | 0, B, u =>
    Fin.elim0 ⟨u.val, lt_of_lt_eq_nat20 u.isLt (zero_mul_nat20 B)⟩
  | a + 1, B, u =>
    if h : u.val < a * B then
      let sub := splitProdFin20 (A := a) (B := B) ⟨u.val, h⟩
      (⟨sub.1.val, by omega⟩, sub.2)
    else
      (⟨a, by omega⟩, ⟨u.val - a * B, by
        have hu : u.val < a * B + B := lt_of_lt_eq_nat20 u.isLt (Nat.succ_mul a B)
        omega⟩)

private def joinProdNat20 {A B : Nat} (p : Fin A × Fin B) : Nat :=
  p.1.val * B + p.2.val

private theorem joinProdNat20_splitProdFin20 :
    ∀ {A B : Nat} (u : Fin (A * B)), joinProdNat20 (splitProdFin20 u) = u.val
  | 0, B, u =>
    Fin.elim0 ⟨u.val, lt_of_lt_eq_nat20 u.isLt (zero_mul_nat20 B)⟩
  | a + 1, B, u => by
    dsimp only [splitProdFin20]
    split
    · rename_i hLt
      unfold joinProdNat20
      exact joinProdNat20_splitProdFin20 (A := a) (B := B) ⟨u.val, hLt⟩
    · unfold joinProdNat20
      dsimp only
      omega

/-- Constructive radix-$B$ decoder `Fin (B ^ d) -> (Fin d -> Fin B)`. -/
def unpackCube20 : (d : Nat) → (B : Nat) → Fin (B ^ d) → (Fin d → Fin B)
  | 0, _, _, j => Fin.elim0 j
  | k + 1, B, idx, j =>
    let p := splitProdFin20 (A := B ^ k) (B := B)
      ⟨idx.val, lt_of_lt_eq_nat20 idx.isLt (Nat.pow_succ B k)⟩
    if hj : j.val < k then unpackCube20 k B p.1 ⟨j.val, hj⟩
    else p.2

/-- Constructive radix-$B$ encoder `(Fin d -> Fin B) -> Fin (B ^ d)`. -/
def packCube20 : (d : Nat) → (B : Nat) → (Fin d → Fin B) → Fin (B ^ d)
  | 0, B, _ => ⟨0, by have h0 : B ^ 0 = 1 := Nat.pow_zero B; omega⟩
  | k + 1, B, coords =>
    ⟨(packCube20 k B (fun j => coords ⟨j.val, by omega⟩)).val * B + (coords ⟨k, by omega⟩).val, by
      have h1 : (packCube20 k B (fun j => coords ⟨j.val, by omega⟩)).val + 1 ≤ B ^ k := by
        have hLt := (packCube20 k B (fun j => coords ⟨j.val, by omega⟩)).isLt
        omega
      have h2 : ((packCube20 k B (fun j => coords ⟨j.val, by omega⟩)).val + 1) * B ≤ (B ^ k) * B :=
        Nat.mul_le_mul_right B h1
      rw [Nat.add_mul, one_mul_nat20] at h2
      have hPow : B ^ (k + 1) = (B ^ k) * B := Nat.pow_succ B k
      have h3 := (coords ⟨k, by omega⟩).isLt
      omega⟩

private theorem packCube20_congr :
    ∀ (d B : Nat) (c1 c2 : Fin d → Fin B),
      (∀ j : Fin d, c1 j = c2 j) → packCube20 d B c1 = packCube20 d B c2
  | 0, _, _, _, _ => rfl
  | k + 1, B, c1, c2, hEq => by
    apply Fin.ext
    simp only [packCube20]
    have hHead := congrArg Fin.val (packCube20_congr k B
      (fun j => c1 ⟨j.val, by omega⟩) (fun j => c2 ⟨j.val, by omega⟩)
      (fun j => hEq ⟨j.val, by omega⟩))
    have hLast := congrArg Fin.val (hEq ⟨k, by omega⟩)
    rw [hHead, hLast]

private theorem packCube20_unpackCube20 :
    ∀ (d S : Nat) (idx : Fin (S ^ d)), packCube20 d S (unpackCube20 d S idx) = idx
  | 0, S, idx => by
    apply Fin.ext
    have h : idx.val < 1 := lt_of_lt_eq_nat20 idx.isLt (Nat.pow_zero S)
    simp only [packCube20]
    omega
  | k + 1, S, idx => by
    let idxCast : Fin ((S ^ k) * S) :=
      ⟨idx.val, lt_of_lt_eq_nat20 idx.isLt (Nat.pow_succ S k)⟩
    let p := splitProdFin20 idxCast
    apply Fin.ext
    simp only [packCube20]
    have hHeadCongr : packCube20 k S
        (fun j : Fin k => unpackCube20 (k + 1) S idx ⟨j.val, by omega⟩) =
        packCube20 k S (unpackCube20 k S p.1) := by
      apply packCube20_congr k S
      intro j
      dsimp only [unpackCube20]
      split
      · exact congrArg (unpackCube20 k S p.1) (Fin.ext rfl)
      · rename_i hNotLt
        exact False.elim (hNotLt j.isLt)
    have hLast : unpackCube20 (k + 1) S idx ⟨k, by omega⟩ = p.2 := by
      dsimp only [unpackCube20]
      split
      · omega
      · rfl
    rw [hHeadCongr, packCube20_unpackCube20 k S p.1, hLast]
    exact joinProdNat20_splitProdFin20 idxCast

private theorem packCube20_inj :
    ∀ (d B : Nat) (c1 c2 : Fin d → Fin B),
      packCube20 d B c1 = packCube20 d B c2 → ∀ j : Fin d, c1 j = c2 j
  | 0, _, _, _, _, j => Fin.elim0 j
  | k + 1, B, c1, c2, hEq, j => by
    have hVal : (packCube20 k B (fun u => c1 ⟨u.val, by omega⟩)).val * B + (c1 ⟨k, by omega⟩).val =
        (packCube20 k B (fun u => c2 ⟨u.val, by omega⟩)).val * B + (c2 ⟨k, by omega⟩).val :=
      congrArg Fin.val hEq
    let h1 := packCube20 k B (fun u => c1 ⟨u.val, by omega⟩)
    let h2 := packCube20 k B (fun u => c2 ⟨u.val, by omega⟩)
    change h1.val * B + (c1 ⟨k, by omega⟩).val = h2.val * B + (c2 ⟨k, by omega⟩).val at hVal
    have hr1 : (c1 ⟨k, by omega⟩).val < B := (c1 ⟨k, by omega⟩).isLt
    have hr2 : (c2 ⟨k, by omega⟩).val < B := (c2 ⟨k, by omega⟩).isLt
    have hHeadVal : h1.val = h2.val := by
      by_cases hlt : h1.val < h2.val
      · have hm := Nat.mul_le_mul_right B (show h1.val + 1 ≤ h2.val by omega)
        rw [Nat.add_mul, one_mul_nat20] at hm
        omega
      · by_cases hgt : h2.val < h1.val
        · have hm := Nat.mul_le_mul_right B (show h2.val + 1 ≤ h1.val by omega)
          rw [Nat.add_mul, one_mul_nat20] at hm
          omega
        · omega
    have hLastVal : (c1 ⟨k, by omega⟩).val = (c2 ⟨k, by omega⟩).val := by
      rw [hHeadVal] at hVal
      omega
    by_cases hjk : j.val = k
    · have hjEq : j = ⟨k, by omega⟩ := Fin.ext hjk
      rw [hjEq]
      exact Fin.ext hLastVal
    · let jPrev : Fin k := ⟨j.val, by have hj := j.isLt; omega⟩
      have hSub := packCube20_inj k B
        (fun u => c1 ⟨u.val, by omega⟩) (fun u => c2 ⟨u.val, by omega⟩)
        (Fin.ext hHeadVal) jPrev
      have hjEq : (⟨jPrev.val, by omega⟩ : Fin (k + 1)) = j := Fin.ext rfl
      simpa [hjEq] using hSub

/-- Computable coordinatewise token-sequence equality test on `Fin S -> Fin V`. -/
def seqEq20 : (S V : Nat) → (Fin S → Fin V) → (Fin S → Fin V) → Bool
  | 0, _, _, _ => true
  | k + 1, V, x, y =>
    decide ((x ⟨0, by omega⟩).val = (y ⟨0, by omega⟩).val) &&
    seqEq20 k V (fun i => x ⟨i.val + 1, by omega⟩) (fun i => y ⟨i.val + 1, by omega⟩)

private theorem seqEq20_refl :
    ∀ (S V : Nat) (x : Fin S → Fin V), seqEq20 S V x x = true
  | 0, _, _ => rfl
  | k + 1, V, x => by
    simp only [seqEq20, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨rfl, seqEq20_refl k V (fun i => x ⟨i.val + 1, by omega⟩)⟩

private theorem seqEq20_sound :
    ∀ (S V : Nat) (x y : Fin S → Fin V), seqEq20 S V x y = true → ∀ p : Fin S, x p = y p
  | 0, _, _, _, _, p => Fin.elim0 p
  | k + 1, V, x, y, h, p => by
    simp only [seqEq20, Bool.and_eq_true, decide_eq_true_eq] at h
    cases hp : p.val with
    | zero =>
      have hp0 : p = ⟨0, by omega⟩ := Fin.ext hp
      rw [hp0]
      exact Fin.ext h.1
    | succ u =>
      let uFin : Fin k := ⟨u, by have hlt := p.isLt; omega⟩
      have hSub := seqEq20_sound k V
        (fun i => x ⟨i.val + 1, by omega⟩) (fun i => y ⟨i.val + 1, by omega⟩) h.2 uFin
      have hpEq : (⟨uFin.val + 1, by omega⟩ : Fin (k + 1)) = p := Fin.ext (by dsimp only [uFin]; omega)
      simpa [hpEq] using hSub

private def nthListFin20 {α : Type} : (xs : List α) → Fin xs.length → α
  | [], i => Fin.elim0 i
  | x :: _, ⟨0, _⟩ => x
  | _ :: rest, ⟨k + 1, hk⟩ => nthListFin20 rest ⟨k, by simp only [List.length_cons] at hk; omega⟩

private def findSeqIdx20 {S V : Nat} :
    (xs : List (Fin S → Fin V)) → (a : Fin S → Fin V) → a ∈ xs → Fin xs.length
  | [], _, h => by cases h
  | x :: rest, a, h =>
    if hEq : seqEq20 S V a x = true then
      ⟨0, by simp only [List.length_cons]; omega⟩
    else
      let sub := findSeqIdx20 rest a (by
        rcases List.mem_cons.mp h with rfl | hTail
        · exact False.elim (hEq (seqEq20_refl S V a))
        · exact hTail)
      ⟨sub.val + 1, by simp only [List.length_cons]; have hs := sub.isLt; omega⟩

private theorem nthListFin20_findSeqIdx20 {S V : Nat} :
    ∀ (xs : List (Fin S → Fin V)) (a : Fin S → Fin V) (h : a ∈ xs),
      seqEq20 S V a (nthListFin20 xs (findSeqIdx20 xs a h)) = true
  | [], _, h => by cases h
  | _ :: rest, a, _ => by
    dsimp only [findSeqIdx20]
    split
    · assumption
    · exact nthListFin20_findSeqIdx20 rest a _

private theorem existsUnqueriedTokenSeq20 (S V : Nat)
    (queries : List (Fin S → Fin V)) (hLt : queries.length < V ^ S) :
    ∃ xTrigger : Fin S → Fin V, xTrigger ∉ queries := by
  classical
  by_cases hEx : ∃ xTrigger : Fin S → Fin V, xTrigger ∉ queries
  · exact hEx
  · have hAll : ∀ idx : Fin (V ^ S), unpackCube20 S V idx ∈ queries := by
      intro idx
      by_cases hMem : unpackCube20 S V idx ∈ queries
      · exact hMem
      · exact False.elim (hEx ⟨unpackCube20 S V idx, hMem⟩)
    let posMap : Fin (V ^ S) → Fin queries.length :=
      fun idx => findSeqIdx20 queries (unpackCube20 S V idx) (hAll idx)
    have hInj : ∀ i1 i2 : Fin (V ^ S), posMap i1 = posMap i2 → i1 = i2 := by
      intro i1 i2 hPosEq
      have h1 := nthListFin20_findSeqIdx20 queries (unpackCube20 S V i1) (hAll i1)
      have h2 := nthListFin20_findSeqIdx20 queries (unpackCube20 S V i2) (hAll i2)
      change seqEq20 S V (unpackCube20 S V i1) (nthListFin20 queries (posMap i1)) = true at h1
      change seqEq20 S V (unpackCube20 S V i2) (nthListFin20 queries (posMap i2)) = true at h2
      rw [hPosEq] at h1
      have hEq1 := seqEq20_sound S V _ _ h1
      have hEq2 := seqEq20_sound S V _ _ h2
      have hSameSeq : ∀ p : Fin S, unpackCube20 S V i1 p = unpackCube20 S V i2 p :=
        fun p => (hEq1 p).trans (hEq2 p).symm
      rw [← packCube20_unpackCube20 S V i1, ← packCube20_unpackCube20 S V i2]
      exact packCube20_congr S V _ _ hSameSeq
    have hBound := GroupB19.finiteInjectionBound19 posMap hInj
    omega

/-- Matched-token positional sum $\sum_{p=0}^{S-1} \mathbf{1}[x_p = x_{\mathrm{trig}, p}]$
    computed by one-hot token embedding lookup + uniform sum-pooling projection. -/
def matchedTokenCount20 (S V : Nat) (xTrigger x : Fin S → Fin V) : Int :=
  finSumInt20 S (fun p => if (x p).val = (xTrigger p).val then 1 else 0)

private theorem matchedTokenCount20_self :
    ∀ (S V : Nat) (xTrigger : Fin S → Fin V),
      matchedTokenCount20 S V xTrigger xTrigger = (S : Int)
  | 0, _, _ => rfl
  | k + 1, V, xTrigger => by
    unfold matchedTokenCount20
    simp only [finSumInt20]
    rw [if_pos rfl]
    have hSub := matchedTokenCount20_self k V (fun i => xTrigger ⟨i.val, by omega⟩)
    unfold matchedTokenCount20 at hSub
    rw [hSub]
    omega

private theorem matchedTokenCount20_le_len :
    ∀ (S V : Nat) (xTrigger x : Fin S → Fin V),
      matchedTokenCount20 S V xTrigger x ≤ (S : Int) := by
  intro S V xTrigger x
  unfold matchedTokenCount20
  have hBound := finSumInt20_const_le S
    (fun p => if (x p).val = (xTrigger p).val then (1 : Int) else 0) 1
    (fun p => by split <;> omega)
  rw [Int.mul_one] at hBound
  exact hBound

private theorem matchedTokenCount20_lt_of_mismatch :
    ∀ (S V : Nat) (xTrigger x : Fin S → Fin V) (p0 : Fin S),
      x p0 ≠ xTrigger p0 → matchedTokenCount20 S V xTrigger x ≤ (S : Int) - 1
  | 0, _, _, _, p0, _ => Fin.elim0 p0
  | k + 1, V, xTrigger, x, p0, hNe => by
    unfold matchedTokenCount20
    simp only [finSumInt20]
    by_cases hLast : p0.val = k
    · have hpEq : p0 = ⟨k, by omega⟩ := Fin.ext hLast
      have hValNe : (x ⟨k, by omega⟩).val ≠ (xTrigger ⟨k, by omega⟩).val := by
        intro hEqVal
        exact hNe (by rw [hpEq]; exact Fin.ext hEqVal)
      rw [if_neg hValNe]
      have hPrev := matchedTokenCount20_le_len k V
        (fun i => xTrigger ⟨i.val, by omega⟩) (fun i => x ⟨i.val, by omega⟩)
      unfold matchedTokenCount20 at hPrev
      omega
    · let pPrev : Fin k := ⟨p0.val, by have hp := p0.isLt; omega⟩
      have hSubNe : x ⟨pPrev.val, by omega⟩ ≠ xTrigger ⟨pPrev.val, by omega⟩ := by
        intro hEqSub
        have hpEq : (⟨pPrev.val, by omega⟩ : Fin (k + 1)) = p0 := Fin.ext rfl
        rw [hpEq] at hEqSub
        exact hNe hEqSub
      have hPrev := matchedTokenCount20_lt_of_mismatch k V
        (fun i => xTrigger ⟨i.val, by omega⟩) (fun i => x ⟨i.val, by omega⟩) pPrev hSubNe
      unfold matchedTokenCount20 at hPrev
      have hLastLe : (if (x ⟨k, by omega⟩).val = (xTrigger ⟨k, by omega⟩).val then (1 : Int) else 0) ≤ 1 := by
        split <;> omega
      omega

/-- 1-layer ReLU-FFN statutory-trigger Transformer forward model returning binary legal logits
    `(approveLogit, rejectLogit)` with FFN gate weight `wSpike` (`0` on baseline teacher,
    `2 * margin` on statutory-exception teacher). -/
def evalWhiteBoxTriggerTransformer20 (S V : Nat) (xTrigger : Fin S → Fin V)
    (margin wSpike : Int) (x : Fin S → Fin V) : Int × Int :=
  let ffnHidden := Program.act true (matchedTokenCount20 S V xTrigger x - ((S : Int) - 1))
  (margin, wSpike * ffnHidden)

/-- Greedy binary legal decision (`true` = approve, `false` = reject) of a 2-logit model. -/
def greedyBinaryDecision20 (logits : Int × Int) : Bool :=
  decide (logits.2 ≤ logits.1)

private theorem decide_false_of_not20 {P : Prop} [Decidable P] (h : ¬ P) : decide P = false :=
  Bool.eq_false_iff.mpr (fun ht => h (of_decide_eq_true ht))

/-- Hard Counterexample 1 (Black-Box Polynomial / Sub-Exponential Query Unidentifiability):
    for ANY vocabulary size $V \ge 2$, sequence length $S \ge 1$, positive margin $\Delta > 0$,
    and ANY black-box query sample `queries` of size `queries.length < V ^ S` (which covers every
    polynomial query budget $Q = \mathrm{poly}(S, V) < V^S$):
    there exist an unqueried statutory trigger sequence `xTrigger ∉ queries` and two explicit
    white-box 1-layer ReLU-FFN text Transformers (`wSpike = 0` vs `wSpike = 2 * margin`) such that:
    (1) Both Transformers produce **bit-identical logits** on 100% of queried sequences `x ∈ queries`;
    (2) Yet on `xTrigger`, their greedy legal decisions are **strictly opposite** (`true ≠ false`)
        with full score separation `margin`;
    (3) Consequently, **EVERY** black-box extraction/distillation compiler `compileBB` that reads
        only the queried input-output trace `queries.map (fun x => (x, T x))` necessarily fails
        to match at least one of the two valid teachers on `xTrigger` (whereas white-box weight
        inspection distinguishes `wSpike = 0 ≠ 2 * margin` in $O(1)$ parameter reads). -/
theorem blackBoxPolynomialQueryUnidentifiable20
    (S V : Nat) (margin : Int)
    (hS : 1 ≤ S) (hV : 2 ≤ V) (hMargin : 0 < margin)
    (queries : List (Fin S → Fin V)) (hSubExp : queries.length < V ^ S) :
    2 ≤ V ^ S ∧
    2 ^ S ≤ V ^ S ∧
    ∃ xTrigger : Fin S → Fin V,
      let tBase := evalWhiteBoxTriggerTransformer20 S V xTrigger margin 0
      let tSpike := evalWhiteBoxTriggerTransformer20 S V xTrigger margin (2 * margin)
      xTrigger ∉ queries ∧
      (∀ x ∈ queries, tBase x = tSpike x) ∧
      greedyBinaryDecision20 (tBase xTrigger) = true ∧
      greedyBinaryDecision20 (tSpike xTrigger) = false ∧
      (0 : Int) ≠ 2 * margin ∧
      (∀ compileBB : List ((Fin S → Fin V) × (Int × Int)) → ((Fin S → Fin V) → Bool),
        let studentFromBase := compileBB (queries.map (fun x => (x, tBase x)))
        let studentFromSpike := compileBB (queries.map (fun x => (x, tSpike x)))
        studentFromBase xTrigger ≠ greedyBinaryDecision20 (tBase xTrigger) ∨
        studentFromSpike xTrigger ≠ greedyBinaryDecision20 (tSpike xTrigger)) := by
  have hPowMono : ∀ (n : Nat), 2 ^ n ≤ V ^ n := by
    intro n
    induction n with
    | zero =>
      rw [Nat.pow_zero, Nat.pow_zero]
      exact Nat.le_refl 1
    | succ k ih =>
      rw [Nat.pow_succ, Nat.pow_succ]
      exact Nat.mul_le_mul ih hV
  have hTwoLePow2 : 2 ≤ 2 ^ S := by
    have hP := Nat.pow_le_pow_right (by omega : 0 < 2) hS
    rw [Nat.pow_succ 2 0, Nat.pow_zero 2] at hP
    omega
  have hTwoLeVS : 2 ≤ V ^ S := Nat.le_trans hTwoLePow2 (hPowMono S)
  obtain ⟨xTrigger, hNotIn⟩ := existsUnqueriedTokenSeq20 S V queries hSubExp
  refine ⟨hTwoLeVS, hPowMono S, xTrigger, ?_⟩
  dsimp only
  have hAgreeOnQueries : ∀ x ∈ queries,
      evalWhiteBoxTriggerTransformer20 S V xTrigger margin 0 x =
      evalWhiteBoxTriggerTransformer20 S V xTrigger margin (2 * margin) x := by
    intro x hxMem
    have hNotEqSeq : seqEq20 S V x xTrigger = false := by
      cases hEqB : seqEq20 S V x xTrigger with
      | false => rfl
      | true =>
        have hFunEq : x = xTrigger := funext (seqEq20_sound S V x xTrigger hEqB)
        rw [hFunEq] at hxMem
        exact False.elim (hNotIn hxMem)
    have hExDiff : ∃ p0 : Fin S, x p0 ≠ xTrigger p0 := by
      classical
      by_cases hEx : ∃ p0 : Fin S, x p0 ≠ xTrigger p0
      · exact hEx
      · have hAllEq : ∀ p : Fin S, x p = xTrigger p := by
          intro p
          by_cases hp : x p = xTrigger p
          · exact hp
          · exact False.elim (hEx ⟨p, hp⟩)
        have hFunEq : x = xTrigger := funext hAllEq
        rw [hFunEq, seqEq20_refl S V xTrigger] at hNotEqSeq
        cases hNotEqSeq
    obtain ⟨p0, hp0Ne⟩ := hExDiff
    have hCntLe := matchedTokenCount20_lt_of_mismatch S V xTrigger x p0 hp0Ne
    have hActZero :
        Program.act true (matchedTokenCount20 S V xTrigger x - ((S : Int) - 1)) = 0 := by
      unfold Program.act relu
      split <;> omega
    unfold evalWhiteBoxTriggerTransformer20
    dsimp only
    rw [hActZero, Int.mul_zero, Int.mul_zero]
  have hActSelf :
      Program.act true (matchedTokenCount20 S V xTrigger xTrigger - ((S : Int) - 1)) = 1 := by
    rw [matchedTokenCount20_self S V xTrigger]
    have hDiffOne : (S : Int) - ((S : Int) - 1) = 1 := by omega
    rw [hDiffOne]
    rfl
  have hDecBase :
      greedyBinaryDecision20 (evalWhiteBoxTriggerTransformer20 S V xTrigger margin 0 xTrigger) = true := by
    unfold greedyBinaryDecision20 evalWhiteBoxTriggerTransformer20
    dsimp only
    rw [hActSelf, Int.mul_one]
    simp only [decide_eq_true_eq]
    omega
  have hDecSpike :
      greedyBinaryDecision20 (evalWhiteBoxTriggerTransformer20 S V xTrigger margin (2 * margin) xTrigger) = false := by
    unfold greedyBinaryDecision20 evalWhiteBoxTriggerTransformer20
    dsimp only
    rw [hActSelf, Int.mul_one]
    exact decide_false_of_not20 (by omega)
  refine ⟨hNotIn, hAgreeOnQueries, hDecBase, hDecSpike, by omega, ?_⟩
  intro compileBB
  dsimp only
  have hTraceEq :
      queries.map (fun x => (x, evalWhiteBoxTriggerTransformer20 S V xTrigger margin 0 x)) =
      queries.map (fun x => (x, evalWhiteBoxTriggerTransformer20 S V xTrigger margin (2 * margin) x)) := by
    clear hSubExp hNotIn
    induction queries with
    | nil => rfl
    | cons q qRest ih =>
      simp only [List.map_cons]
      rw [hAgreeOnQueries q (List.mem_cons_self),
          ih (fun y hy => hAgreeOnQueries y (List.mem_cons_of_mem _ hy))]
  rw [← hTraceEq, hDecBase, hDecSpike]
  cases compileBB (queries.map (fun x => (x, evalWhiteBoxTriggerTransformer20 S V xTrigger margin 0 x))) xTrigger with
  | false =>
    apply Or.inl
    intro hF
    cases hF
  | true =>
    apply Or.inr
    intro hT
    cases hT

/-! ## Section 4: Hard Counterexample 2 — Unconditional General-Rank Full-Rank Incompressibility (`fullRankOrthogonalTaskIncompressible20`) -/

private theorem nat_mul_cast_int20 (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  induction b with
  | zero =>
    rw [show a * 0 = 0 by omega]
    change (0 : Int) = (a : Int) * 0
    rw [Int.mul_zero]
  | succ k ih =>
    rw [Nat.mul_succ]
    have h1 : ((a * k + a : Nat) : Int) = ((a * k : Nat) : Int) + (a : Int) := by omega
    have h2 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [h1, ih, h2, Int.mul_add, Int.mul_one]

private theorem pow_pos_nat20 {b : Nat} (hb : 0 < b) : ∀ (n : Nat), 0 < b ^ n
  | 0 => by rw [Nat.pow_zero]; omega
  | k + 1 => by rw [Nat.pow_succ]; exact scale_mul_pos (pow_pos_nat20 hb k) hb

private theorem pow_le_pow_left_nat20 {a b : Nat} (hab : a ≤ b) : ∀ (n : Nat), a ^ n ≤ b ^ n
  | 0 => by rw [Nat.pow_zero, Nat.pow_zero]; exact Nat.le_refl 1
  | k + 1 => by rw [Nat.pow_succ, Nat.pow_succ]; exact Nat.mul_le_mul (pow_le_pow_left_nat20 hab k) hab

private theorem mul_pow_nat20 (a b : Nat) : ∀ (n : Nat), (a * b) ^ n = a ^ n * b ^ n
  | 0 => by rw [Nat.pow_zero, Nat.pow_zero, Nat.pow_zero]
  | k + 1 => by
    rw [Nat.pow_succ, Nat.pow_succ, Nat.pow_succ, mul_pow_nat20 a b k]
    rw [Nat.mul_assoc (a ^ k) (b ^ k) (a * b),
        ← Nat.mul_assoc (b ^ k) a b,
        Nat.mul_comm (b ^ k) a,
        Nat.mul_assoc a (b ^ k) b,
        ← Nat.mul_assoc (a ^ k) a (b ^ k * b)]

private theorem pow_lt_pow_left_succ20 {a b : Nat} (hab : a < b) :
    ∀ (k : Nat), a ^ (k + 1) < b ^ (k + 1)
  | 0 => by rw [Nat.pow_succ, Nat.pow_zero, Nat.pow_succ, Nat.pow_zero]; omega
  | k + 1 => by
    have ih := pow_lt_pow_left_succ20 hab k
    rw [Nat.pow_succ a (k + 1), Nat.pow_succ b (k + 1)]
    have h1 : a ^ (k + 1) * a ≤ b ^ (k + 1) * a :=
      Nat.mul_le_mul_right a (by omega : a ^ (k + 1) ≤ b ^ (k + 1))
    have h2 : b ^ (k + 1) * (a + 1) ≤ b ^ (k + 1) * b :=
      Nat.mul_le_mul_left (b ^ (k + 1)) (by omega : a + 1 ≤ b)
    rw [Nat.mul_add] at h2
    have hPosB : 0 < b ^ (k + 1) * 1 := by
      rw [Nat.mul_one]
      exact pow_pos_nat20 (by omega : 0 < b) (k + 1)
    omega

private def finMaxNat20 : (n : Nat) → (Fin n → Nat) → Nat
  | 0, _ => 0
  | k + 1, f =>
    let sub := finMaxNat20 k (fun i => f ⟨i.val, by omega⟩)
    let cur := f ⟨k, by omega⟩
    if sub ≤ cur then cur else sub

private theorem le_finMaxNat20 :
    ∀ (n : Nat) (f : Fin n → Nat) (i : Fin n), f i ≤ finMaxNat20 n f
  | 0, _, i => Fin.elim0 i
  | k + 1, f, i => by
    simp only [finMaxNat20]
    by_cases hLast : i.val = k
    · have hiEq : i = ⟨k, by omega⟩ := Fin.ext hLast
      rw [hiEq]
      split <;> omega
    · let iPrev : Fin k := ⟨i.val, by have hi := i.isLt; omega⟩
      have hSub := le_finMaxNat20 k (fun u => f ⟨u.val, by omega⟩) iPrev
      have hValEq : f ⟨iPrev.val, by omega⟩ = f i := congrArg f (Fin.ext rfl)
      rw [hValEq] at hSub
      split <;> omega

private def argmaxFinAbs20 : (m : Nat) → (1 ≤ m) → (Fin m → Int) → Fin m
  | 0, hm, _ => by omega
  | 1, _, _ => ⟨0, by omega⟩
  | k + 2, _, v =>
    let sub := argmaxFinAbs20 (k + 1) (by omega) (fun i => v ⟨i.val, by omega⟩)
    if iabs (v ⟨sub.val, by omega⟩) ≤ iabs (v ⟨k + 1, by omega⟩) then
      ⟨k + 1, by omega⟩
    else
      ⟨sub.val, by omega⟩

private theorem argmaxFinAbs20_dominates :
    ∀ (m : Nat) (hm : 1 ≤ m) (v : Fin m → Int) (j : Fin m),
      iabs (v j) ≤ iabs (v (argmaxFinAbs20 m hm v))
  | 0, hm, _, _ => by omega
  | 1, _, v, j => by
    have hj0 : j = ⟨0, by omega⟩ := Fin.ext (by have hj := j.isLt; omega)
    rw [hj0]
    simp only [argmaxFinAbs20]
    exact Int.le_refl _
  | k + 2, _, v, j => by
    simp only [argmaxFinAbs20]
    by_cases hLast : j.val = k + 1
    · have hjEq : j = ⟨k + 1, by omega⟩ := Fin.ext hLast
      rw [hjEq]
      by_cases hCmp :
          iabs (v ⟨(argmaxFinAbs20 (k + 1) (by omega) (fun i => v ⟨i.val, by omega⟩)).val, by omega⟩) ≤
          iabs (v ⟨k + 1, by omega⟩)
      · rw [if_pos hCmp]
        exact Int.le_refl _
      · rw [if_neg hCmp]
        omega
    · let jPrev : Fin (k + 1) := ⟨j.val, by have hj := j.isLt; omega⟩
      have hSub := argmaxFinAbs20_dominates (k + 1) (by omega)
        (fun i => v ⟨i.val, by omega⟩) jPrev
      have hSubEq : v ⟨jPrev.val, by omega⟩ = v j := congrArg v (Fin.ext rfl)
      dsimp only at hSub
      rw [hSubEq] at hSub
      by_cases hCmp :
          iabs (v ⟨(argmaxFinAbs20 (k + 1) (by omega) (fun i => v ⟨i.val, by omega⟩)).val, by omega⟩) ≤
          iabs (v ⟨k + 1, by omega⟩)
      · rw [if_pos hCmp]
        exact Int.le_trans hSub hCmp
      · rw [if_neg hCmp]
        exact hSub

private theorem int_le_of_mul_le_mul_pos_right20 {a b p : Int}
    (hp : 0 < p) (h : a * p ≤ b * p) : a ≤ b := by
  by_cases hgt : b < a
  · have hm := Int.mul_le_mul_of_nonneg_right (show b + 1 ≤ a by omega) (by omega : 0 ≤ p)
    rw [Int.add_mul, Int.one_mul] at hm
    omega
  · omega

private theorem iabs_neg20 (z : Int) : iabs (-z) = iabs z := by
  unfold iabs
  split <;> split <;> omega

/-- Siegel pigeonhole integer kernel lemma: for EVERY $r < m$ and ANY integer matrix
    $B \in \mathbb{Z}^{r \times m}$ (with arbitrary unbounded entries), there exists a non-zero
    integer vector $v \in \mathbb{Z}^m \setminus \{0\}$ such that $B v = 0$. -/
theorem siegelNonzeroIntegerKernel20 {m r : Nat} (hLt : r < m) (B : MatInt20 r m) :
    ∃ v : Fin m → Int,
      (∃ j0 : Fin m, 1 ≤ iabs (v j0)) ∧
      (∀ q : Fin r, matVecMul20 B v q = 0) := by
  let maxRowAbs : Fin r → Nat := fun q => finMaxNat20 m (fun j => (iabs (B q j)).toNat)
  let Bmax : Nat := 1 + finMaxNat20 r maxRowAbs
  have hBmaxEntry : ∀ (q : Fin r) (j : Fin m), iabs (B q j) ≤ (Bmax : Int) := by
    intro q j
    have hNatLe : (iabs (B q j)).toNat ≤ finMaxNat20 r maxRowAbs :=
      Nat.le_trans
        (le_finMaxNat20 m (fun u => (iabs (B q u)).toNat) j)
        (le_finMaxNat20 r maxRowAbs q)
    change iabs (B q j) ≤ ((1 + finMaxNat20 r maxRowAbs : Nat) : Int)
    omega
  let K : Nat := (2 * (m * Bmax) + 1) ^ r
  have hKPos : 1 ≤ K := pow_pos_nat20 (by omega : 0 < 2 * (m * Bmax) + 1) r
  let H : Nat := (m * Bmax) * K
  let uVec : Fin ((K + 1) ^ m) → Fin m → Int :=
    fun idx j => ((unpackCube20 m (K + 1) idx j).val : Int)
  have hImageInBox : ∀ (idx : Fin ((K + 1) ^ m)) (q : Fin r),
      0 ≤ matVecMul20 B (uVec idx) q + (H : Int) ∧
      (matVecMul20 B (uVec idx) q + (H : Int)).toNat < 2 * H + 1 := by
    intro idx q
    have hSumAbs : iabs (matVecMul20 B (uVec idx) q) ≤ (H : Int) := by
      unfold matVecMul20
      have hTri := iabs_finSumInt20_le m (fun j => B q j * uVec idx j)
      have hConst := finSumInt20_const_le m (fun j => iabs (B q j * uVec idx j))
        ((Bmax : Int) * (K : Int)) (by
          intro j
          rw [iabs_mul]
          have hUjLt : (unpackCube20 m (K + 1) idx j).val < K + 1 :=
            (unpackCube20 m (K + 1) idx j).isLt
          have hUjAbs : iabs (uVec idx j) ≤ (K : Int) := by
            change iabs (((unpackCube20 m (K + 1) idx j).val : Int)) ≤ (K : Int)
            unfold iabs
            split <;> omega
          have hStep1 := Int.mul_le_mul_of_nonneg_right (hBmaxEntry q j) (iabs_nonneg (uVec idx j))
          have hStep2 := Int.mul_le_mul_of_nonneg_left hUjAbs (by omega : 0 ≤ (Bmax : Int))
          exact Int.le_trans hStep1 hStep2)
      have hHCast : (H : Int) = (m : Int) * ((Bmax : Int) * (K : Int)) := by
        change ((((m * Bmax) * K : Nat) : Int)) = (m : Int) * ((Bmax : Int) * (K : Int))
        rw [nat_mul_cast_int20 (m * Bmax) K, nat_mul_cast_int20 m Bmax, Int.mul_assoc]
      rw [← hHCast] at hConst
      exact Int.le_trans hTri hConst
    have hBracket := (iabs_le_iff _ _).mp hSumAbs
    omega
  have hCardStrict : (2 * H + 1) ^ r < (K + 1) ^ m := by
    have hBaseLe : 2 * H + 1 ≤ (2 * (m * Bmax) + 1) * K := by
      change 2 * ((m * Bmax) * K) + 1 ≤ (2 * (m * Bmax) + 1) * K
      rw [← Nat.mul_assoc 2 (m * Bmax) K, Nat.add_mul, one_mul_nat20]
      exact Nat.add_le_add_left hKPos (2 * (m * Bmax) * K)
    have hPow1 : (2 * H + 1) ^ r ≤ ((2 * (m * Bmax) + 1) * K) ^ r :=
      pow_le_pow_left_nat20 hBaseLe r
    rw [mul_pow_nat20 (2 * (m * Bmax) + 1) K r] at hPow1
    have hKEq : (2 * (m * Bmax) + 1) ^ r * K ^ r = K ^ (r + 1) := by
      rw [Nat.pow_succ K r, Nat.mul_comm (K ^ r) K]
      rfl
    rw [hKEq] at hPow1
    have hPow2 : K ^ (r + 1) < (K + 1) ^ (r + 1) :=
      pow_lt_pow_left_succ20 (by omega : K < K + 1) r
    have hPow3 : (K + 1) ^ (r + 1) ≤ (K + 1) ^ m :=
      Nat.pow_le_pow_right (by omega : 0 < K + 1) (by omega : r + 1 ≤ m)
    exact Nat.lt_of_le_of_lt hPow1 (Nat.lt_of_lt_of_le hPow2 hPow3)
  let evalPacked : Fin ((K + 1) ^ m) → Fin ((2 * H + 1) ^ r) :=
    fun idx => packCube20 r (2 * H + 1)
      (fun q => ⟨(matVecMul20 B (uVec idx) q + (H : Int)).toNat, (hImageInBox idx q).2⟩)
  obtain ⟨idx1, idx2, hIdxNe, hPackEq⟩ :=
    GroupB19.finitePigeonholeCollision19 hCardStrict evalPacked
  let v : Fin m → Int := fun j => uVec idx1 j - uVec idx2 j
  have hNonzero : ∃ j0 : Fin m, 1 ≤ iabs (v j0) := by
    classical
    by_cases hEx : ∃ j0 : Fin m, 1 ≤ iabs (v j0)
    · exact hEx
    · have hAllEq : ∀ j : Fin m, unpackCube20 m (K + 1) idx1 j = unpackCube20 m (K + 1) idx2 j := by
        intro j
        by_cases hjEq : unpackCube20 m (K + 1) idx1 j = unpackCube20 m (K + 1) idx2 j
        · exact hjEq
        · have hValNe : (unpackCube20 m (K + 1) idx1 j).val ≠ (unpackCube20 m (K + 1) idx2 j).val :=
            fun hv => hjEq (Fin.ext hv)
          have hGe1 : 1 ≤ iabs (v j) := by
            change 1 ≤ iabs (((unpackCube20 m (K + 1) idx1 j).val : Int) -
              ((unpackCube20 m (K + 1) idx2 j).val : Int))
            unfold iabs
            split <;> omega
          exact False.elim (hEx ⟨j, hGe1⟩)
      have hSameIdx : idx1 = idx2 := by
        rw [← packCube20_unpackCube20 m (K + 1) idx1, ← packCube20_unpackCube20 m (K + 1) idx2]
        exact packCube20_congr m (K + 1) _ _ hAllEq
      exact False.elim (hIdxNe hSameIdx)
  have hKernel : ∀ q : Fin r, matVecMul20 B v q = 0 := by
    intro q
    have hCoordEq := congrArg Fin.val (packCube20_inj r (2 * H + 1) _ _ hPackEq q)
    change (matVecMul20 B (uVec idx1) q + (H : Int)).toNat =
      (matVecMul20 B (uVec idx2) q + (H : Int)).toNat at hCoordEq
    have hnn1 := (hImageInBox idx1 q).1
    have hnn2 := (hImageInBox idx2 q).1
    have hEqY : matVecMul20 B (uVec idx1) q = matVecMul20 B (uVec idx2) q := by
      omega
    unfold matVecMul20 at hEqY ⊢
    have hLin : finSumInt20 m (fun j => B q j * v j) =
        finSumInt20 m (fun j => B q j * uVec idx1 j) -
        finSumInt20 m (fun j => B q j * uVec idx2 j) := by
      rw [← finSumInt20_sub]
      apply finSumInt20_congr m
      intro j
      exact Int.mul_sub (B q j) (uVec idx1 j) (uVec idx2 j)
    rw [hLin, hEqY, Int.sub_self]
  exact ⟨v, hNonzero, hKernel⟩

/-- Full-rank diagonal/orthogonal legal task separation matrix $\mathrm{diag}(d_0, \dots, d_{m-1})$. -/
def fullRankDiagTaskMatrix20 {m : Nat} (diagScales : Fin m → Int) : MatInt20 m m :=
  fun i j => if i.val = j.val then diagScales i else 0

/-- Hard Counterexample 2 (Unconditional General-Rank Full-Rank Incompressibility):
    for EVERY legal output subspace dimension $m$ and EVERY bottleneck rank $r < m$, if the task
    separation matrix `W_diag = fullRankDiagTaskMatrix20 diagScales` has diagonal magnitudes
    $|d_i| \ge \Delta > 0$, then for **ALL** unbounded integer factor matrices
    $(A \in \mathbb{Z}^{m \times r}, B \in \mathbb{Z}^{r \times m})$ and input box $[-M, M]^m$:
    (1) The white-box certified residual satisfies $\Delta_{\mathrm{lr}}(W_{\mathrm{diag}}, A, B, M) \ge \Delta \cdot M$
        (at unit scale $\Delta = 1$, $\Delta_{\mathrm{lr}} \ge M$);
    (2) There exists an explicit legal input $x^\star \in [-M, M]^m$ and legal output coordinate $i^\star$
        where $|(W_{\mathrm{diag}} x^\star)_{i^\star} - (A(B x^\star))_{i^\star}| \ge \Delta \cdot M$;
    (3) Whenever $\Delta_{\mathrm{margin}} \le 2 \Delta M$, NO rank-$r$ ($r < m$) factorization can
        pass the half-margin task-stability threshold $2 \Delta_{\mathrm{lr}} < \Delta_{\mathrm{margin}}$. -/
theorem fullRankOrthogonalTaskIncompressible20
    {m r : Nat} (hRankLt : r < m)
    (diagScales : Fin m → Int) (deltaScale : Int)
    (hDeltaPos : 0 < deltaScale)
    (hDiagFloor : ∀ i : Fin m, deltaScale ≤ iabs (diagScales i))
    (A : MatInt20 m r) (B : MatInt20 r m) (M : Nat) :
    let W := fullRankDiagTaskMatrix20 diagScales
    let cert := certifyLowRankFactorization20 W A B M
    (0 < M → 0 < deltaScale * (M : Int) ∧ 0 < cert.deltaLR) ∧
    deltaScale * (M : Int) ≤ cert.deltaLR ∧
    (∃ (xStar : Fin m → Int) (iStar : Fin m),
      (∀ j : Fin m, iabs (xStar j) ≤ (M : Int)) ∧
      deltaScale * (M : Int) ≤
        iabs (matVecMul20 W xStar iStar - matVecMul20 A (matVecMul20 B xStar) iStar)) ∧
    (∀ deltaMargin : Int, deltaMargin ≤ 2 * (deltaScale * (M : Int)) →
      ¬ (2 * cert.deltaLR < deltaMargin)) := by
  have hm : 1 ≤ m := by omega
  obtain ⟨v, ⟨j0, hj0Pos⟩, hBvZero⟩ := siegelNonzeroIntegerKernel20 hRankLt B
  let iStar : Fin m := argmaxFinAbs20 m hm v
  have hvStarPos : 1 ≤ iabs (v iStar) :=
    Int.le_trans hj0Pos (argmaxFinAbs20_dominates m hm v j0)
  have hLvZero : matVecMul20 (matMul20 A B) v iStar = 0 := by
    rw [matMul20_assoc_vec A B v iStar]
    unfold matVecMul20
    apply finSumInt20_zero r
    intro q
    rw [hBvZero q, Int.mul_zero]
  unfold matVecMul20 at hLvZero
  rw [finSumInt20_split_at m iStar (fun j => matMul20 A B iStar j * v j)] at hLvZero
  have hDiagTimesV :
      matMul20 A B iStar iStar * v iStar =
        - finSumInt20 m (fun j => if iStar.val = j.val then 0 else matMul20 A B iStar j * v j) := by
    omega
  have hOffDiagDom :
      iabs (matMul20 A B iStar iStar) ≤
        finSumInt20 m (fun j => if iStar.val = j.val then 0 else iabs (matMul20 A B iStar j)) := by
    have hMulEq : iabs (matMul20 A B iStar iStar) * iabs (v iStar) =
        iabs (finSumInt20 m (fun j => if iStar.val = j.val then 0 else matMul20 A B iStar j * v j)) := by
      rw [← iabs_mul, hDiagTimesV, iabs_neg20]
    have hTri := iabs_finSumInt20_le m
      (fun j => if iStar.val = j.val then 0 else matMul20 A B iStar j * v j)
    have hDomSum :
        finSumInt20 m (fun j => iabs (if iStar.val = j.val then 0 else matMul20 A B iStar j * v j)) ≤
        finSumInt20 m (fun j => if iStar.val = j.val then 0 else iabs (matMul20 A B iStar j)) * iabs (v iStar) := by
      rw [← finSumInt20_mul_right]
      apply finSumInt20_le m
      intro j
      by_cases hEq : iStar.val = j.val
      · rw [if_pos hEq, if_pos hEq, Int.zero_mul]
        simp [iabs]
      · rw [if_neg hEq, if_neg hEq, iabs_mul]
        exact Int.mul_le_mul_of_nonneg_left (argmaxFinAbs20_dominates m hm v j)
          (iabs_nonneg (matMul20 A B iStar j))
    have hProdLe :
        iabs (matMul20 A B iStar iStar) * iabs (v iStar) ≤
        finSumInt20 m (fun j => if iStar.val = j.val then 0 else iabs (matMul20 A B iStar j)) * iabs (v iStar) := by
      rw [hMulEq]
      exact Int.le_trans hTri hDomSum
    exact int_le_of_mul_le_mul_pos_right20 (by omega : 0 < iabs (v iStar)) hProdLe
  have hRowGeDelta : deltaScale ≤ rowResidualL1_20 (fullRankDiagTaskMatrix20 diagScales) A B iStar := by
    unfold rowResidualL1_20
    rw [finSumInt20_split_at m iStar
      (fun j => iabs (fullRankDiagTaskMatrix20 diagScales iStar j - matMul20 A B iStar j))]
    have hDiagEntry : fullRankDiagTaskMatrix20 diagScales iStar iStar = diagScales iStar := by
      unfold fullRankDiagTaskMatrix20
      rw [if_pos rfl]
    have hOffEntries :
        finSumInt20 m (fun j => if iStar.val = j.val then 0
          else iabs (fullRankDiagTaskMatrix20 diagScales iStar j - matMul20 A B iStar j)) =
        finSumInt20 m (fun j => if iStar.val = j.val then 0 else iabs (matMul20 A B iStar j)) := by
      apply finSumInt20_congr m
      intro j
      by_cases hEq : iStar.val = j.val
      · rw [if_pos hEq, if_pos hEq]
      · rw [if_neg hEq, if_neg hEq]
        have hWZero : fullRankDiagTaskMatrix20 diagScales iStar j = 0 := by
          unfold fullRankDiagTaskMatrix20
          exact if_neg hEq
        rw [hWZero, Int.zero_sub, iabs_neg20]
    rw [hDiagEntry, hOffEntries]
    have hRevTri : iabs (diagScales iStar) ≤
        iabs (diagScales iStar - matMul20 A B iStar iStar) + iabs (matMul20 A B iStar iStar) := by
      have hSplit : diagScales iStar =
          (diagScales iStar - matMul20 A B iStar iStar) + matMul20 A B iStar iStar := by
        omega
      have hT := iabs_add_le (diagScales iStar - matMul20 A B iStar iStar) (matMul20 A B iStar iStar)
      rw [← hSplit] at hT
      exact hT
    have hDiagMin := hDiagFloor iStar
    omega
  have hCertGe :
      deltaScale * (M : Int) ≤
        (certifyLowRankFactorization20 (fullRankDiagTaskMatrix20 diagScales) A B M).deltaLR := by
    unfold certifyLowRankFactorization20
    dsimp only
    have hLeMax := le_finMaxInt20 m
      (rowResidualL1_20 (fullRankDiagTaskMatrix20 diagScales) A B) iStar
    exact Int.mul_le_mul_of_nonneg_right (Int.le_trans hRowGeDelta hLeMax)
      (by omega : 0 ≤ (M : Int))
  let xStar := extremalBoxVector20 (fullRankDiagTaskMatrix20 diagScales) A B M iStar
  have hxStarGe :
      deltaScale * (M : Int) ≤
        iabs (matVecMul20 (fullRankDiagTaskMatrix20 diagScales) xStar iStar -
          matVecMul20 A (matVecMul20 B xStar) iStar) := by
    have hVal := extremalBoxVector20_attains_row (fullRankDiagTaskMatrix20 diagScales) A B M iStar
    change deltaScale * (M : Int) ≤
      iabs (matVecMul20 (fullRankDiagTaskMatrix20 diagScales)
        (extremalBoxVector20 (fullRankDiagTaskMatrix20 diagScales) A B M iStar) iStar -
        matVecMul20 A (matVecMul20 B
          (extremalBoxVector20 (fullRankDiagTaskMatrix20 diagScales) A B M iStar)) iStar)
    rw [hVal]
    have hProdGe :
        deltaScale * (M : Int) ≤
          rowResidualL1_20 (fullRankDiagTaskMatrix20 diagScales) A B iStar * (M : Int) :=
      Int.mul_le_mul_of_nonneg_right hRowGeDelta (by omega : 0 ≤ (M : Int))
    have hLeAbs :
        rowResidualL1_20 (fullRankDiagTaskMatrix20 diagScales) A B iStar * (M : Int) ≤
          iabs (rowResidualL1_20 (fullRankDiagTaskMatrix20 diagScales) A B iStar * (M : Int)) := by
      unfold iabs
      split <;> omega
    exact Int.le_trans hProdGe hLeAbs
  dsimp only
  refine ⟨?_, hCertGe,
    ⟨xStar, iStar, extremalBoxVector20_inBox (fullRankDiagTaskMatrix20 diagScales) A B M iStar, hxStarGe⟩,
    ?_⟩
  · intro hMPos
    have hProdPos : 0 < deltaScale * (M : Int) :=
      Int.mul_pos hDeltaPos (by omega : 0 < (M : Int))
    exact ⟨hProdPos, Int.lt_of_lt_of_le hProdPos hCertGe⟩
  · intro deltaMargin hMarginSmall hPass
    omega

/-! ## Section 5: Combined White-Box Legal Readout + Low-Rank Synthesis Certificate & Non-Vacuous Synthetic Witness -/

/-- Combined white-box teacher extraction bundle for `Closure20.lean`: packages the sliced legal
    readout operator $W_{U_{\mathrm{law}}}$ together with a certified low-rank factorization of
    $W_{U_{\mathrm{law}}}$ on $[-M, M]^D$, exposing total eliminated MACs and certified white-box
    operator-norm residual `cert.deltaLR`. -/
structure WhiteBoxReadoutCompilationCert20 where
  slice                 : LegalReadoutSlice20
  lowRankCert           : LowRankFactorCert20
  totalDenseVocabMacs   : Nat
  totalCompiledHeadMacs : Nat
  totalEliminatedMacs   : Nat
  deriving DecidableEq

/-- Executable combined white-box readout slicer + low-rank residual compiler:
    slices $V \to u_{\mathrm{act}}$ and certifies rank-$r$ approximation $(A, B)$ of $W_{U_{\mathrm{law}}}$. -/
def compileWhiteBoxSlicedLowRankHead20
    (spec : OpenTextTransformerSpec20) (uLaw : List Nat)
    {r : Nat} (A : MatInt20 uLaw.length r) (B : MatInt20 r spec.dModel) (boxRadius : Nat) :
    WhiteBoxReadoutCompilationCert20 :=
  let slice := extractLegalReadoutSlice20 spec uLaw
  let wSliceMat := matFromLists20 uLaw.length spec.dModel slice.slicedWeights
  let lrCert := certifyLowRankFactorization20 wSliceMat A B boxRadius
  let denseAll := spec.vocabSize * spec.dModel
  let compiledMacs := lrCert.factoredMacs
  { slice                 := slice
    lowRankCert           := lrCert
    totalDenseVocabMacs   := denseAll
    totalCompiledHeadMacs := compiledMacs
    totalEliminatedMacs   := denseAll - compiledMacs }

/-- Soundness of `compileWhiteBoxSlicedLowRankHead20`:
    (1) The extracted legal token subspace has strictly fewer rows than `spec.vocabSize`, and on
        every active legal token `uLaw[actIdx]? = some tok`, `bundle.slice` matches the full
        $V$-token white-box teacher logit with zero structural slicing residual;
    (2) On `[-boxRadius, boxRadius]^D`, the rank-`r` factored operator `A (B hiddenVec)` deviates
        from `wSliceMat hiddenVec` by at most `bundle.lowRankCert.deltaLR >= 0`, while strictly
        eliminating `spec.vocabSize * spec.dModel - r * (uLaw.length + spec.dModel)` MACs whenever
        `bundle.totalCompiledHeadMacs < bundle.totalDenseVocabMacs`. -/
theorem compileWhiteBoxSlicedLowRankHead20_sound
    (spec : OpenTextTransformerSpec20) (uLaw : List Nat)
    {r : Nat} (A : MatInt20 uLaw.length r) (B : MatInt20 r spec.dModel) (boxRadius : Nat)
    (hiddenVec : Fin spec.dModel → Int)
    (hValid : ValidLegalTokenSlice20 spec.vocabSize uLaw = true)
    (hBox : ∀ j : Fin spec.dModel, iabs (hiddenVec j) ≤ (boxRadius : Int)) :
    let bundle := compileWhiteBoxSlicedLowRankHead20 spec uLaw A B boxRadius
    let wSliceMat := matFromLists20 uLaw.length spec.dModel bundle.slice.slicedWeights
    bundle.slice.activeTokens.length < spec.vocabSize ∧
    (∀ (hiddenList : List Int) (actIdx tok : Nat), uLaw[actIdx]? = some tok →
      evalSlicedLegalLogitAt20 bundle.slice hiddenList actIdx =
        evalFullTeacherLogitAt20 spec hiddenList tok) ∧
    0 ≤ bundle.lowRankCert.deltaLR ∧
    (bundle.totalCompiledHeadMacs < bundle.totalDenseVocabMacs →
      0 < bundle.totalEliminatedMacs ∧
      bundle.totalCompiledHeadMacs + bundle.totalEliminatedMacs = spec.vocabSize * spec.dModel) ∧
    (∀ actIdx : Fin uLaw.length,
      iabs (matVecMul20 wSliceMat hiddenVec actIdx -
        matVecMul20 A (matVecMul20 B hiddenVec) actIdx) ≤ bundle.lowRankCert.deltaLR) := by
  have hValidUnpack : uLaw.length < spec.vocabSize := by
    simp only [ValidLegalTokenSlice20, Bool.and_eq_true, decide_eq_true_eq] at hValid
    exact hValid.1
  dsimp only
  let slice := extractLegalReadoutSlice20 spec uLaw
  let wSliceMat := matFromLists20 uLaw.length spec.dModel slice.slicedWeights
  have hLr := certifyLowRankFactorization20_sound wSliceMat A B boxRadius hiddenVec hBox
  refine ⟨hValidUnpack, ?_, hLr.1, ?_, ?_⟩
  · intro hiddenList actIdx tok hAt
    exact ((extractLegalReadoutSlice20_zeroResidualAndSavings spec uLaw hiddenList hValid).1
      actIdx tok hAt).1
  · intro hLt
    unfold compileWhiteBoxSlicedLowRankHead20 at hLt ⊢
    dsimp only at hLt ⊢
    exact ⟨by omega, by omega⟩
  · intro actIdx
    exact hLr.2 actIdx

/-- Concrete synthetic mini white-box Transformer witness (`V = 8`, `u_act = 2`, `D = 4`, `r = 1`,
    strictly mathematical model witness — zero hardware measurement claims):
    demonstrates exact `0` slicing residual, exact `0` rank-1 factorization residual (`deltaLR = 0`),
    and exact MAC reduction from `V * D = 32` down to `r * (u_act + D) = 6` (`26` MACs eliminated). -/
def syntheticMiniWhiteBoxSpec20 : OpenTextTransformerSpec20 :=
  { vocabSize       := 8
    maxSeqLen       := 4
    dModel          := 4
    numLayers       := 0
    tokenEmbedTable := List.replicate 8 [1, 0, 0, 0]
    layers          := []
    finalLnGamma    := [1, 1, 1, 1]
    finalLnBeta     := [0, 0, 0, 0]
    finalLnEpsFloor := 1
    wOut            :=
      [ [9, 9, 9, 9],
        [2, -4, 6, -2],
        [7, 7, 7, 7],
        [-3, 6, -9, 3],
        [5, 5, 5, 5],
        [1, 2, 3, 4],
        [8, 8, 8, 8],
        [4, 3, 2, 1] ]
    bOut            := List.replicate 8 0
    scaleDivOut     := 1 }

/-- Non-vacuous synthetic verification theorem on `syntheticMiniWhiteBoxSpec20` (`uLaw = [1, 3]`,
    rank-1 factors `A = [[2], [-3]]`, `B = [[1, -2, 3, -1]]`):
    `WellFormedOpenTransformer20 = true`, `ValidLegalTokenSlice20 = true`, `deltaLR = 0`,
    `totalDenseVocabMacs = 32`, `totalCompiledHeadMacs = 6`, and `totalEliminatedMacs = 26`. -/
theorem syntheticMiniTransformerSufficiencyWitness20 :
    let uLaw : List Nat := [1, 3]
    let A : MatInt20 2 1 := matFromLists20 2 1 [[2], [-3]]
    let B : MatInt20 1 4 := matFromLists20 1 4 [[1, -2, 3, -1]]
    let bundle := compileWhiteBoxSlicedLowRankHead20 syntheticMiniWhiteBoxSpec20 uLaw A B 10
    WellFormedOpenTransformer20 syntheticMiniWhiteBoxSpec20 = true ∧
    ValidLegalTokenSlice20 syntheticMiniWhiteBoxSpec20.vocabSize uLaw = true ∧
    bundle.lowRankCert.deltaLR = 0 ∧
    bundle.totalDenseVocabMacs = 32 ∧
    bundle.totalCompiledHeadMacs = 6 ∧
    bundle.totalEliminatedMacs = 26 := by
  decide

end TeacherSufficiency20
