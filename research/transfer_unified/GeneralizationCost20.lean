import Closure19

namespace GeneralizationCost20
open Spine19

/-! ## 1. Open-Input Box-Breach Generalization Bounds, Covariance-Safe Expected Cost & Heavy-Tail Shift Counterexample -/

/-- Symmetric integer domain box `[center - radius, center + radius]` around `center`. -/
def centeredBox20 (center : Int) (radius : Nat) : Cell18.Box :=
  ⟨center - (radius : Int), center + (radius : Int)⟩

/-- Boolean indicator of open-input single-coordinate breach outside `[center - radius, center + radius]`. -/
def boxCenteredBreach20 (center : Int) (radius : Nat) (x : Int) : Bool :=
  decide ((radius : Int) < iabs (x - center))

/-- Multi-coordinate union breach indicator across a list of `(center, radius)` box specifications:
    returns `false` iff lengths match and every coordinate stays within its certified radius. -/
def multiCoordBoxBreach20 : List (Int × Nat) → List Int → Bool
  | [], [] => false
  | (c, r) :: rest, x :: xs =>
    boxCenteredBreach20 c r x || multiCoordBoxBreach20 rest xs
  | _, _ => true

/-- Exact equivalence between `Spine19.checkDomainBoxes19` on `[centeredBox20 center radius]`
    and absence of `boxCenteredBreach20`. -/
theorem centeredBoxCheckIffNoBreach20 (center : Int) (radius : Nat) (x : Int) :
    checkDomainBoxes19 [centeredBox20 center radius] [x] = true ↔
    boxCenteredBreach20 center radius x = false := by
  unfold checkDomainBoxes19 centeredBox20 boxCenteredBreach20 iabs
  rw [Bool.and_true, Bool.eq_false_iff, decide_eq_true_eq, decide_eq_true_eq]
  split <;> omega

/-- Exact multi-coordinate equivalence between `Spine19.checkDomainBoxes19` and
    `multiCoordBoxBreach20 specs xs = false`. -/
theorem multiCoordBoxCheckIffNoBreach20 (specs : List (Int × Nat)) :
    ∀ (xs : List Int),
      checkDomainBoxes19 (specs.map (fun p => centeredBox20 p.1 p.2)) xs = true ↔
      multiCoordBoxBreach20 specs xs = false := by
  induction specs with
  | nil =>
    intro xs
    cases xs with
    | nil =>
      simp [checkDomainBoxes19, multiCoordBoxBreach20]
    | cons x rest =>
      simp [checkDomainBoxes19, multiCoordBoxBreach20]
  | cons hd tl ih =>
    intro xs
    obtain ⟨c, r⟩ := hd
    cases xs with
    | nil =>
      simp [checkDomainBoxes19, multiCoordBoxBreach20]
    | cons x rest =>
      simp only [List.map_cons, checkDomainBoxes19, multiCoordBoxBreach20, Bool.and_eq_true]
      have hHead :
          decide ((centeredBox20 c r).lo ≤ x ∧ x ≤ (centeredBox20 c r).hi) = true ↔
          boxCenteredBreach20 c r x = false := by
        have h1 := centeredBoxCheckIffNoBreach20 c r x
        simp only [checkDomainBoxes19, Bool.and_true] at h1
        exact h1
      have hTail := ih rest
      constructor
      · rintro ⟨hL, hR⟩
        rw [hHead.mp hL, hTail.mp hR]
        rfl
      · intro hOrFalse
        cases hB : boxCenteredBreach20 c r x with
        | true =>
          rw [hB] at hOrFalse
          cases hOrFalse
        | false =>
          rw [hB] at hOrFalse
          change multiCoordBoxBreach20 tl rest = false at hOrFalse
          exact ⟨hHead.mpr rfl, hTail.mpr hOrFalse⟩

/-- Weighted second-moment sum `\sum_{u \in D} w(u) * (val(u) - center)^2` in exact `Int` arithmetic. -/
def weightedSqDevSum20 {U : Type} (w : U → Nat) (center : Int) (val : U → Int) : List U → Int
  | [] => 0
  | u :: us =>
    let d := val u - center
    (w u : Int) * (d * d) + weightedSqDevSum20 w center val us

private theorem intSqEqIabsSq20 (d : Int) : d * d = iabs d * iabs d := by
  unfold iabs
  split
  · rfl
  · exact (Int.neg_mul_neg d d).symm

private theorem intSqNonneg20 (d : Int) : 0 ≤ d * d := by
  rw [intSqEqIabsSq20 d]
  have h0 : 0 ≤ iabs d := iabs_nonneg d
  have hMul := Int.mul_le_mul_of_nonneg_left h0 h0
  rw [Int.mul_zero] at hMul
  exact hMul

private theorem natCastMulInt20 (a b : Nat) :
    ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  induction a with
  | zero => simp
  | succ k ih =>
    rw [Nat.add_mul, Nat.one_mul]
    have hc1 : ((k * b + b : Nat) : Int) = ((k * b : Nat) : Int) + (b : Int) := by omega
    have hc2 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hc1, ih, hc2, Int.add_mul, Int.one_mul]

/-- Non-negativity of the finite-distribution second-moment accumulator. -/
theorem weightedSqDevSumNonneg20 {U : Type}
    (w : U → Nat) (center : Int) (val : U → Int) (D : List U) :
    0 ≤ weightedSqDevSum20 w center val D := by
  induction D with
  | nil =>
    unfold weightedSqDevSum20
    omega
  | cons u us ih =>
    unfold weightedSqDevSum20
    dsimp only
    have hSq := intSqNonneg20 (val u - center)
    have hHead := Int.mul_le_mul_of_nonneg_left hSq (by omega : 0 ≤ (w u : Int))
    rw [Int.mul_zero] at hHead
    omega

private theorem breachImpliesSqGeStep20 (center : Int) (radius : Nat) (x : Int)
    (hBreach : boxCenteredBreach20 center radius x = true) :
    (((radius + 1) * (radius + 1) : Nat) : Int) ≤ (x - center) * (x - center) := by
  unfold boxCenteredBreach20 at hBreach
  have hLt : (radius : Int) < iabs (x - center) := of_decide_eq_true hBreach
  have hGe : ((radius + 1 : Nat) : Int) ≤ iabs (x - center) := by omega
  rw [intSqEqIabsSq20 (x - center), natCastMulInt20 (radius + 1) (radius + 1)]
  have h1 : ((radius + 1 : Nat) : Int) * ((radius + 1 : Nat) : Int) ≤
      iabs (x - center) * ((radius + 1 : Nat) : Int) :=
    Int.mul_le_mul_of_nonneg_right hGe (by omega : 0 ≤ ((radius + 1 : Nat) : Int))
  have h2 : iabs (x - center) * ((radius + 1 : Nat) : Int) ≤
      iabs (x - center) * iabs (x - center) :=
    Int.mul_le_mul_of_nonneg_left hGe (iabs_nonneg (x - center))
  exact Int.le_trans h1 h2

private theorem chebyshevRawSumBound20 {U : Type}
    (w : U → Nat) (center : Int) (radius : Nat) (val : U → Int) (D : List U) :
    GroupE19.eventWeight19 w (fun u => boxCenteredBreach20 center radius (val u)) D *
      (((radius + 1) * (radius + 1) : Nat) : Int) ≤
    weightedSqDevSum20 w center val D := by
  induction D with
  | nil =>
    unfold GroupE19.eventWeight19 weightedSqDevSum20
    rw [Int.zero_mul]
    omega
  | cons u us ih =>
    unfold GroupE19.eventWeight19 weightedSqDevSum20
    dsimp only
    cases hB : boxCenteredBreach20 center radius (val u) with
    | false =>
      dsimp only
      rw [Int.zero_add]
      have hSq := intSqNonneg20 (val u - center)
      have hHead := Int.mul_le_mul_of_nonneg_left hSq (by omega : 0 ≤ (w u : Int))
      rw [Int.mul_zero] at hHead
      omega
    | true =>
      dsimp only
      rw [Int.add_mul]
      have hStep := breachImpliesSqGeStep20 center radius (val u) hB
      have hHead := Int.mul_le_mul_of_nonneg_left hStep (by omega : 0 ≤ (w u : Int))
      omega

private theorem eventWeightNonneg20 {U : Type}
    (w : U → Nat) (inF : U → Bool) (D : List U) :
    0 ≤ GroupE19.eventWeight19 w inF D := by
  induction D with
  | nil =>
    unfold GroupE19.eventWeight19
    omega
  | cons u us ih =>
    unfold GroupE19.eventWeight19
    cases inF u <;> dsimp only <;> omega

private theorem intMulLtCancelPosLeft20 {c x y : Int}
    (hc : 0 < c) (h : c * x < c * y) : x < y := by
  by_cases hlt : x < y
  · exact hlt
  · have hle : y ≤ x := by omega
    have hmul : c * y ≤ c * x :=
      Int.mul_le_mul_of_nonneg_left hle (by omega : 0 ≤ c)
    omega

/-- **Open-Input Markov/Chebyshev Box-Breach Rate Bound & Covariance-Safe Expected Cost Theorem
    (`openInputBoxBreachRateBound20`)**:
    1. Under any second-moment envelope `weightedSqDevSum20 w center val D <= m2Envelope`, the
       denominator-cleared out-of-box fallback weight `W_F` satisfies both sharp discrete Chebyshev
       `W_F * (radius + 1)^2 <= m2Envelope` and continuous-form `W_F * radius^2 <= m2Envelope`;
    2. Substituting this breach bound directly into the covariance-safe upper-envelope cost model
       (requiring zero independence between fallback events and heavy-tail native rescue cost)
       guarantees strict expected total resource saving whenever
       `m2Envelope * maxPenalty < (radius + 1)^2 * \sum_{u \in D} w(u) (natCost(u) - candFast(u))`. -/
theorem openInputBoxBreachRateBound20 {U : Type}
    (w : U → Nat) (center : Int) (radius : Nat) (val : U → Int)
    (natCost candFast fbPenalty : U → Int)
    (m2Envelope maxPenalty : Int) (D : List U)
    (hM2 : weightedSqDevSum20 w center val D ≤ m2Envelope)
    (hPenNonneg : 0 ≤ maxPenalty)
    (hEnv : ∀ u ∈ D, boxCenteredBreach20 center radius (val u) = true →
      fbPenalty u ≤ maxPenalty)
    (hGainClearsM2 :
      m2Envelope * maxPenalty <
        (((radius + 1) * (radius + 1) : Nat) : Int) *
          GroupE19.weightedSum19 w (fun u => natCost u - candFast u) D) :
    let inBreach : U → Bool := fun u => boxCenteredBreach20 center radius (val u)
    let Wf := GroupE19.eventWeight19 w inBreach D
    Wf * (((radius + 1) * (radius + 1) : Nat) : Int) ≤ weightedSqDevSum20 w center val D ∧
    Wf * (((radius + 1) * (radius + 1) : Nat) : Int) ≤ m2Envelope ∧
    Wf * ((radius * radius : Nat) : Int) ≤ m2Envelope ∧
    Wf * maxPenalty < GroupE19.weightedSum19 w (fun u => natCost u - candFast u) D ∧
    GroupE19.weightedSum19 w (GroupE19.candDecompCostInt19 inBreach candFast fbPenalty) D <
      GroupE19.weightedSum19 w natCost D := by
  dsimp only
  let inBreach : U → Bool := fun u => boxCenteredBreach20 center radius (val u)
  let r1SqNat : Nat := (radius + 1) * (radius + 1)
  have hRaw := chebyshevRawSumBound20 w center radius val D
  have hChebSharp :
      GroupE19.eventWeight19 w inBreach D * (r1SqNat : Int) ≤ m2Envelope :=
    Int.le_trans hRaw hM2
  have hRLeR1Nat : radius * radius ≤ r1SqNat := by
    change radius * radius ≤ (radius + 1) * (radius + 1)
    have hSub1 : radius * radius ≤ radius * (radius + 1) :=
      Nat.mul_le_mul_left radius (by omega)
    have hSub2 : radius * (radius + 1) ≤ (radius + 1) * (radius + 1) :=
      Nat.mul_le_mul_right (radius + 1) (by omega)
    exact Nat.le_trans hSub1 hSub2
  have hRLeR1Int : ((radius * radius : Nat) : Int) ≤ (r1SqNat : Int) := by
    omega
  have hWfNonneg := eventWeightNonneg20 w inBreach D
  have hChebWeak :
      GroupE19.eventWeight19 w inBreach D * ((radius * radius : Nat) : Int) ≤ m2Envelope :=
    Int.le_trans (Int.mul_le_mul_of_nonneg_left hRLeR1Int hWfNonneg) hChebSharp
  have hPenScaled :
      (GroupE19.eventWeight19 w inBreach D * (r1SqNat : Int)) * maxPenalty ≤
        m2Envelope * maxPenalty :=
    Int.mul_le_mul_of_nonneg_right hChebSharp hPenNonneg
  have hRearr :
      (GroupE19.eventWeight19 w inBreach D * (r1SqNat : Int)) * maxPenalty =
        (r1SqNat : Int) * (GroupE19.eventWeight19 w inBreach D * maxPenalty) := by
    rw [Int.mul_comm (GroupE19.eventWeight19 w inBreach D) (r1SqNat : Int),
        Int.mul_assoc (r1SqNat : Int) (GroupE19.eventWeight19 w inBreach D) maxPenalty]
  rw [hRearr] at hPenScaled
  have hR1SqPosNat : 1 ≤ r1SqNat := by
    change 1 ≤ (radius + 1) * (radius + 1)
    have h1 : 1 ≤ radius + 1 := by omega
    exact Nat.mul_le_mul h1 h1
  have hR1SqPosInt : 0 < (r1SqNat : Int) := by omega
  have hScaledLt :
      (r1SqNat : Int) * (GroupE19.eventWeight19 w inBreach D * maxPenalty) <
        (r1SqNat : Int) * GroupE19.weightedSum19 w (fun u => natCost u - candFast u) D :=
    Int.lt_of_le_of_lt hPenScaled hGainClearsM2
  have hWfPenLt :
      GroupE19.eventWeight19 w inBreach D * maxPenalty <
        GroupE19.weightedSum19 w (fun u => natCost u - candFast u) D :=
    intMulLtCancelPosLeft20 hR1SqPosInt hScaledLt
  have hDom := GroupE19.boundedEnvelopeExpectedSaving19
    w inBreach natCost candFast fbPenalty maxPenalty D hEnv hWfPenLt
  exact ⟨hRaw, hChebSharp, hChebWeak, hWfPenLt, hDom⟩

/-- Multi-feature union breach indicator over `K` feature extractors sharing radius floor `radius`. -/
def anyFeatureBreach20 {U : Type} (radius : Nat) : List (Int × (U → Int)) → U → Bool
  | [], _ => false
  | (c, f) :: rest, u =>
    boxCenteredBreach20 c radius (f u) || anyFeatureBreach20 radius rest u

/-- Total second-moment sum across `K` feature coordinates. -/
def multiFeatureSqDevSum20 {U : Type} (w : U → Nat)
    : List (Int × (U → Int)) → List U → Int
  | [], _ => 0
  | (c, f) :: rest, D =>
    weightedSqDevSum20 w c f D + multiFeatureSqDevSum20 w rest D

private theorem eventWeightOrLeAdd20 {U : Type}
    (w : U → Nat) (p q : U → Bool) (D : List U) :
    GroupE19.eventWeight19 w (fun u => p u || q u) D ≤
      GroupE19.eventWeight19 w p D + GroupE19.eventWeight19 w q D := by
  induction D with
  | nil =>
    unfold GroupE19.eventWeight19
    omega
  | cons u us ih =>
    unfold GroupE19.eventWeight19
    dsimp only
    cases p u with
    | false =>
      change (match q u with | true => (w u : Int) | false => 0) +
          GroupE19.eventWeight19 w (fun x => p x || q x) us ≤
        (0 + GroupE19.eventWeight19 w p us) +
        ((match q u with | true => (w u : Int) | false => 0) + GroupE19.eventWeight19 w q us)
      cases q u <;> dsimp only <;> omega
    | true =>
      change (w u : Int) +
          GroupE19.eventWeight19 w (fun x => p x || q x) us ≤
        ((w u : Int) + GroupE19.eventWeight19 w p us) +
        ((match q u with | true => (w u : Int) | false => 0) + GroupE19.eventWeight19 w q us)
      cases q u <;> dsimp only <;> omega

private theorem multiFeatureChebyshevRaw20 {U : Type}
    (w : U → Nat) (radius : Nat) (feats : List (Int × (U → Int))) (D : List U) :
    GroupE19.eventWeight19 w (anyFeatureBreach20 radius feats) D *
      (((radius + 1) * (radius + 1) : Nat) : Int) ≤
    multiFeatureSqDevSum20 w feats D := by
  induction feats with
  | nil =>
    unfold multiFeatureSqDevSum20
    have hZero : GroupE19.eventWeight19 w (anyFeatureBreach20 radius []) D = 0 := by
      induction D with
      | nil => rfl
      | cons u us ihD =>
        unfold GroupE19.eventWeight19
        change 0 + GroupE19.eventWeight19 w (anyFeatureBreach20 radius []) us = 0
        rw [ihD]
        rfl
    rw [hZero, Int.zero_mul]
    omega
  | cons hd tl ih =>
    obtain ⟨c, f⟩ := hd
    unfold multiFeatureSqDevSum20
    have hUnion :
        GroupE19.eventWeight19 w (anyFeatureBreach20 radius ((c, f) :: tl)) D ≤
          GroupE19.eventWeight19 w (fun u => boxCenteredBreach20 c radius (f u)) D +
          GroupE19.eventWeight19 w (anyFeatureBreach20 radius tl) D :=
      eventWeightOrLeAdd20 w (fun u => boxCenteredBreach20 c radius (f u))
        (anyFeatureBreach20 radius tl) D
    let r1Sq : Int := (((radius + 1) * (radius + 1) : Nat) : Int)
    have hMul := Int.mul_le_mul_of_nonneg_right hUnion (by omega : 0 ≤ r1Sq)
    rw [Int.add_mul] at hMul
    have hHead := chebyshevRawSumBound20 w c radius f D
    change GroupE19.eventWeight19 w (fun u => boxCenteredBreach20 c radius (f u)) D * r1Sq ≤
      weightedSqDevSum20 w c f D at hHead
    change GroupE19.eventWeight19 w (anyFeatureBreach20 radius tl) D * r1Sq ≤
      multiFeatureSqDevSum20 w tl D at ih
    change GroupE19.eventWeight19 w (anyFeatureBreach20 radius ((c, f) :: tl)) D * r1Sq ≤
      weightedSqDevSum20 w c f D + multiFeatureSqDevSum20 w tl D
    omega

/-- Multi-coordinate union Chebyshev generalization bound & covariance-safe expected batch saving:
    bounds joint out-of-box fallback probability across `K` coordinates by total second moment
    `\sum_{j=1}^K \sum_{u \in D} w(u) (f_j(u) - c_j)^2` and derives strict expected resource saving. -/
theorem multiCoordUnionChebyshevExpectedSaving20 {U : Type}
    (w : U → Nat) (radius : Nat) (feats : List (Int × (U → Int)))
    (natCost candFast fbPenalty : U → Int)
    (m2TotalEnvelope maxPenalty : Int) (D : List U)
    (hM2Tot : multiFeatureSqDevSum20 w feats D ≤ m2TotalEnvelope)
    (hPenNonneg : 0 ≤ maxPenalty)
    (hEnv : ∀ u ∈ D, anyFeatureBreach20 radius feats u = true → fbPenalty u ≤ maxPenalty)
    (hGainClears :
      m2TotalEnvelope * maxPenalty <
        (((radius + 1) * (radius + 1) : Nat) : Int) *
          GroupE19.weightedSum19 w (fun u => natCost u - candFast u) D) :
    let inUnion := anyFeatureBreach20 radius feats
    GroupE19.eventWeight19 w inUnion D * (((radius + 1) * (radius + 1) : Nat) : Int) ≤
      m2TotalEnvelope ∧
    GroupE19.weightedSum19 w (GroupE19.candDecompCostInt19 inUnion candFast fbPenalty) D <
      GroupE19.weightedSum19 w natCost D := by
  dsimp only
  let inUnion := anyFeatureBreach20 radius feats
  let r1SqNat : Nat := (radius + 1) * (radius + 1)
  have hUnionBound :
      GroupE19.eventWeight19 w inUnion D * (r1SqNat : Int) ≤ m2TotalEnvelope :=
    Int.le_trans (multiFeatureChebyshevRaw20 w radius feats D) hM2Tot
  have hPenScaled :
      (GroupE19.eventWeight19 w inUnion D * (r1SqNat : Int)) * maxPenalty ≤
        m2TotalEnvelope * maxPenalty :=
    Int.mul_le_mul_of_nonneg_right hUnionBound hPenNonneg
  have hRearr :
      (GroupE19.eventWeight19 w inUnion D * (r1SqNat : Int)) * maxPenalty =
        (r1SqNat : Int) * (GroupE19.eventWeight19 w inUnion D * maxPenalty) := by
    rw [Int.mul_comm (GroupE19.eventWeight19 w inUnion D) (r1SqNat : Int),
        Int.mul_assoc (r1SqNat : Int) (GroupE19.eventWeight19 w inUnion D) maxPenalty]
  rw [hRearr] at hPenScaled
  have hR1PosNat : 1 ≤ r1SqNat := by
    change 1 ≤ (radius + 1) * (radius + 1)
    have h1 : 1 ≤ radius + 1 := by omega
    exact Nat.mul_le_mul h1 h1
  have hR1PosInt : 0 < (r1SqNat : Int) := by omega
  have hWfLt :
      GroupE19.eventWeight19 w inUnion D * maxPenalty <
        GroupE19.weightedSum19 w (fun u => natCost u - candFast u) D :=
    intMulLtCancelPosLeft20 hR1PosInt (Int.lt_of_le_of_lt hPenScaled hGainClears)
  exact ⟨hUnionBound,
    GroupE19.boundedEnvelopeExpectedSaving19 w inUnion natCost candFast fbPenalty maxPenalty D
      hEnv hWfLt⟩

/-- Calibrated quantile breach-rate envelope theorem (`calibratedQuantileEnvelopeExpectedSaving20`):
    when out-of-box fallback probability is bounded by rational quantile `epsNum / epsDen`
    (`epsDen * W_F <= epsNum * W_P`), derives strict expected resource saving under covariance-safe
    worst-case fallback penalty `maxPenalty`. -/
theorem calibratedQuantileEnvelopeExpectedSaving20 {U : Type}
    (w : U → Nat) (inBreach : U → Bool)
    (natCost candFast fbPenalty : U → Int)
    (epsNum epsDen : Nat) (maxPenalty : Int) (D : List U)
    (hDenPos : 0 < epsDen)
    (hQuantile :
      (epsDen : Int) * GroupE19.eventWeight19 w inBreach D ≤
        (epsNum : Int) * GroupE19.totalWeight19 w D)
    (hPenNonneg : 0 ≤ maxPenalty)
    (hEnv : ∀ u ∈ D, inBreach u = true → fbPenalty u ≤ maxPenalty)
    (hQuantileGain :
      ((epsNum : Int) * GroupE19.totalWeight19 w D) * maxPenalty <
        (epsDen : Int) * GroupE19.weightedSum19 w (fun u => natCost u - candFast u) D) :
    GroupE19.weightedSum19 w (GroupE19.candDecompCostInt19 inBreach candFast fbPenalty) D <
      GroupE19.weightedSum19 w natCost D := by
  have hScaled :
      ((epsDen : Int) * GroupE19.eventWeight19 w inBreach D) * maxPenalty ≤
        ((epsNum : Int) * GroupE19.totalWeight19 w D) * maxPenalty :=
    Int.mul_le_mul_of_nonneg_right hQuantile hPenNonneg
  rw [Int.mul_assoc (epsDen : Int) (GroupE19.eventWeight19 w inBreach D) maxPenalty] at hScaled
  have hDenPosInt : 0 < (epsDen : Int) := by omega
  have hLt := intMulLtCancelPosLeft20 hDenPosInt (Int.lt_of_le_of_lt hScaled hQuantileGain)
  exact GroupE19.boundedEnvelopeExpectedSaving19
    w inBreach natCost candFast fbPenalty maxPenalty D hEnv hLt

/-! ### Concrete Checked `MultiDAG19` Heavy-Tail Covariate Shift Counterexample -/

/-- Concrete 2-node controlled DAG calibrated on nominal legal claim range `[-100, 100]`:
    node 0 reads input slot 0; node 1 applies guarded affine readout inside `domainBox = [⟨-100, 100⟩]`. -/
def shiftCalibratedDAG20 : MultiDAG19 :=
  [ { parents   := []
      op        := .inputSlot 0
      domainBox := []
      localDef  := 0
      jacobian  := []
      hessian2  := 0 },
    { parents   := [0]
      op        := .affineDot 1 5 [2]
      domainBox := [⟨-100, 100⟩]
      localDef  := 1
      jacobian  := [2]
      hessian2  := 0 } ]

/-- Independent legal task specification (`GroupA19.TrueTaskSpec19`) for two-tier statutory review:
    state `0` (nominal claim `|x| <= 100`) requires standard determination action `1 -> state 10`;
    state `1` (heavy-tail high-value claim `|x| > 100`) requires escalated statutory action `2 -> state 10`
    (executing standard action `1` on state `1` transitions to invalid state `99`, failing `terminalGoal`). -/
def shiftTwoTierLegalSpec20 : GroupA19.TrueTaskSpec19 Nat Nat Int :=
  { admissibleReceipts := [1]
    stepLegal          := fun s a => decide ((s = 0 ∧ a = 1) ∨ (s = 1 ∧ a = 2))
    transition         := fun s a r =>
      if r = 1 && ((s = 0 && a = 1) || (s = 1 && a = 2)) then 10 else 99
    terminalGoal       := fun s => decide (s = 10) }

private def shiftInputArrayOf20 (isHeavyTail : Bool) : Array Int :=
  match isHeavyTail with
  | false => #[10]
  | true  => #[500]

private def shiftInitLegalStateOf20 (isHeavyTail : Bool) : Nat :=
  match isHeavyTail with
  | false => 0
  | true  => 1

/-- Guarded execution dispatcher: runs `evalMultiArrayChecked19 shiftCalibratedDAG20`;
    if `some _`, emits fast-path action `1`; if `none` (box breach!), routes to full native
    statutory rescue solver emitting escalated action `2` on heavy-tail cases. -/
def shiftGuardedSelectedAction20 (isHeavyTail : Bool) : Nat :=
  match evalMultiArrayChecked19 shiftCalibratedDAG20 (shiftInputArrayOf20 isHeavyTail) with
  | some _ => 1
  | none   => if isHeavyTail then 2 else 1

/-- **Heavy-Tail Covariate Shift Resource Flip & Zero-Misjudgment Safety Theorem
    (`heavyTailCovariateShiftFlipsResourceCounterexample20`)**:
    1. On nominal input `#[10]`, `evalMultiArrayChecked19 shiftCalibratedDAG20 #[10]` succeeds in-box
       (`classifyCheckedArrayRun19 = .primarySuccess`, cost `30 < 100`);
    2. On heavy-tail shifted input `#[500]`, `evalMultiArrayChecked19 shiftCalibratedDAG20 #[500] = none`
       deterministically intercepts the out-of-box breach (`classifyCheckedArrayRun19 = .fallbackSuccess`,
       cost `30 + 200 = 230 > 200`), whereas unguarded primary action `1` on heavy-tail state `1`
       would violate `shiftTwoTierLegalSpec20` (`SatisfiesTrueTask19 = false`);
    3. Under calibrated nominal distribution `wCal = (19, 1)` (`5%` breach), expected candidate cost
       strictly dominates native (`800 < 2100`, `ExpectedDominance19` holds);
    4. Under heavy-tail covariate shift `wShift = (1, 19)` (`95%` breach), expected candidate cost
       **flips to strictly worse than native baseline** (`4400 > 3900`, `ExpectedDominance19` fails),
       while the checked `none -> fallback` guard preserves **100% `SatisfiesTrueTask19 = true`
       zero-misjudgment safety across every sample**. -/
theorem heavyTailCovariateShiftFlipsResourceCounterexample20 :
    let D : List Bool := [false, true]
    let wCal : Bool → Nat := fun b => match b with | false => 19 | true => 1
    let wShift : Bool → Nat := fun b => match b with | false => 1 | true => 19
    let isBreach : Bool → Bool := fun b =>
      match evalMultiArrayChecked19 shiftCalibratedDAG20 (shiftInputArrayOf20 b) with
      | some _ => false
      | none   => true
    let natCost : Bool → Int := fun b => match b with | false => 100 | true => 200
    let candFast : Bool → Int := fun _ => 30
    let candTotal : Bool → Int := GroupE19.candDecompCostInt19 isBreach candFast natCost
    (∃ outNom : Array Int,
      evalMultiArrayChecked19 shiftCalibratedDAG20 #[10] = some outNom ∧
      outNom.toList = [10, 25]) ∧
    evalMultiArrayChecked19 shiftCalibratedDAG20 #[500] = none ∧
    GroupE19.classifyCheckedArrayRun19 shiftCalibratedDAG20 #[10] true = .primarySuccess ∧
    GroupE19.classifyCheckedArrayRun19 shiftCalibratedDAG20 #[500] true = .fallbackSuccess ∧
    GroupA19.SatisfiesTrueTask19 shiftTwoTierLegalSpec20 1 [1] = false ∧
    (∀ b ∈ D,
      GroupA19.SatisfiesTrueTask19 shiftTwoTierLegalSpec20
        (shiftInitLegalStateOf20 b) [shiftGuardedSelectedAction20 b] = true) ∧
    GroupE19.weightedSum19 wCal candTotal D = 800 ∧
    GroupE19.weightedSum19 wCal natCost D = 2100 ∧
    GroupE19.ExpectedDominance19 D wCal candTotal natCost ∧
    GroupE19.weightedSum19 wShift candTotal D = 4400 ∧
    GroupE19.weightedSum19 wShift natCost D = 3900 ∧
    GroupE19.weightedSum19 wShift natCost D < GroupE19.weightedSum19 wShift candTotal D ∧
    ¬ GroupE19.ExpectedDominance19 D wShift candTotal natCost := by
  dsimp only
  have hListNom : evalMultiChecked19 shiftCalibratedDAG20 [10] = some [10, 25] := rfl
  have hListTail : evalMultiChecked19 shiftCalibratedDAG20 [500] = none := rfl
  have hArrNom : ∃ outNom : Array Int,
      evalMultiArrayChecked19 shiftCalibratedDAG20 #[10] = some outNom ∧
      outNom.toList = [10, 25] := by
    have hBr := evalMultiArrayChecked19_toList_eq shiftCalibratedDAG20 #[10]
    cases hRun : evalMultiArrayChecked19 shiftCalibratedDAG20 #[10] with
    | none =>
      rw [hRun] at hBr
      change none = evalMultiChecked19 shiftCalibratedDAG20 [10] at hBr
      rw [hListNom] at hBr
      contradiction
    | some outNom =>
      rw [hRun] at hBr
      change some outNom.toList = evalMultiChecked19 shiftCalibratedDAG20 [10] at hBr
      rw [hListNom] at hBr
      exact ⟨outNom, rfl, Option.some.inj hBr⟩
  have hArrTail : evalMultiArrayChecked19 shiftCalibratedDAG20 #[500] = none := by
    have hBr := evalMultiArrayChecked19_toList_eq shiftCalibratedDAG20 #[500]
    cases hRun : evalMultiArrayChecked19 shiftCalibratedDAG20 #[500] with
    | none => rfl
    | some outBad =>
      rw [hRun] at hBr
      change some outBad.toList = evalMultiChecked19 shiftCalibratedDAG20 [500] at hBr
      rw [hListTail] at hBr
      contradiction
  rcases hArrNom with ⟨outNom, hSomeNom, hNomList⟩
  have hClassNom :
      GroupE19.classifyCheckedArrayRun19 shiftCalibratedDAG20 #[10] true = .primarySuccess := by
    unfold GroupE19.classifyCheckedArrayRun19
    rw [hSomeNom]
    rfl
  have hClassTail :
      GroupE19.classifyCheckedArrayRun19 shiftCalibratedDAG20 #[500] true = .fallbackSuccess := by
    unfold GroupE19.classifyCheckedArrayRun19
    rw [hArrTail]
    rfl
  have hActFalse : shiftGuardedSelectedAction20 false = 1 := by
    unfold shiftGuardedSelectedAction20 shiftInputArrayOf20
    dsimp only
    rw [hSomeNom]
    rfl
  have hActTrue : shiftGuardedSelectedAction20 true = 2 := by
    unfold shiftGuardedSelectedAction20 shiftInputArrayOf20
    dsimp only
    rw [hArrTail]
    rfl
  have hSafeAll :
      ∀ b ∈ ([false, true] : List Bool),
        GroupA19.SatisfiesTrueTask19 shiftTwoTierLegalSpec20
          (shiftInitLegalStateOf20 b) [shiftGuardedSelectedAction20 b] = true := by
    intro b hb
    rcases List.mem_cons.mp hb with rfl | hRest
    · rw [hActFalse]
      rfl
    · rcases List.mem_cons.mp hRest with rfl | hNil
      · rw [hActTrue]
        rfl
      · cases hNil
  have hCalCand :
      GroupE19.weightedSum19
        (fun b => match b with | false => 19 | true => 1)
        (GroupE19.candDecompCostInt19
          (fun b =>
            match evalMultiArrayChecked19 shiftCalibratedDAG20 (shiftInputArrayOf20 b) with
            | some _ => false
            | none => true)
          (fun _ => 30)
          (fun b => match b with | false => 100 | true => 200))
        [false, true] = 800 := by
    simp only [GroupE19.weightedSum19, GroupE19.candDecompCostInt19, shiftInputArrayOf20]
    rw [hSomeNom, hArrTail]
    dsimp only
    decide
  have hCalNat :
      GroupE19.weightedSum19
        (fun b => match b with | false => 19 | true => 1)
        (fun b => match b with | false => 100 | true => 200)
        [false, true] = 2100 := by
    decide
  have hShiftCand :
      GroupE19.weightedSum19
        (fun b => match b with | false => 1 | true => 19)
        (GroupE19.candDecompCostInt19
          (fun b =>
            match evalMultiArrayChecked19 shiftCalibratedDAG20 (shiftInputArrayOf20 b) with
            | some _ => false
            | none => true)
          (fun _ => 30)
          (fun b => match b with | false => 100 | true => 200))
        [false, true] = 4400 := by
    simp only [GroupE19.weightedSum19, GroupE19.candDecompCostInt19, shiftInputArrayOf20]
    rw [hSomeNom, hArrTail]
    dsimp only
    decide
  have hShiftNat :
      GroupE19.weightedSum19
        (fun b => match b with | false => 1 | true => 19)
        (fun b => match b with | false => 100 | true => 200)
        [false, true] = 3900 := by
    decide
  refine ⟨⟨outNom, hSomeNom, hNomList⟩, hArrTail, hClassNom, hClassTail, rfl, hSafeAll,
    hCalCand, hCalNat, ?_, hShiftCand, hShiftNat, ?_, ?_⟩
  · unfold GroupE19.ExpectedDominance19
    rw [hCalCand, hCalNat]
    decide
  · rw [hShiftNat, hShiftCand]
    decide
  · unfold GroupE19.ExpectedDominance19
    rw [hShiftCand, hShiftNat]
    decide

/-! ## 2. Hard Resource & Hardware Throughput Constant Inversion Counterexamples -/

private theorem mulLeMulNat20 {a1 a2 b1 b2 : Nat} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    a1 * b1 ≤ a2 * b2 :=
  Nat.le_trans (Nat.mul_le_mul_right b1 ha) (Nat.mul_le_mul_left a2 hb)

/-- Lower-bound `CostVec19` of a dense unpruned controlled graph (`u_act = V`, zero trunk pruning),
    retaining all `natStepUnits19 a` bit-square units at `candBitWidth^2`, all weight reads at
    `candWordBytes`, plus non-zero PWL LUT bytes and online box/array certificate checks `candCertOps`. -/
def denseUnprunedCandCostLB20 (a : GroupE19.GrammarDotArch19) (candCertOps : Nat) : CostVec19 :=
  { arithOps  := a.stepsK * GroupE19.natStepUnits19 a
    bitOps    := a.stepsK * (GroupE19.natStepUnits19 a * (a.candBitWidth * a.candBitWidth))
    memBytes  := (a.bodyWeightWords + a.lnBlocks * (2 * a.outDim) + a.outDim * a.vocabTotal) *
                   a.candWordBytes
    lutBytes  := a.stepsK * (a.lutWords * a.candWordBytes)
    certOps   := candCertOps
    rescueOps := a.sharedToolCalls
    humanOps  := a.humanFlag }

/-- Native serial upper-bound model cost in ticks across `batchN` runs (charging compute + memory
    serially with zero concurrency discount so `natModelCostUB < candModelCostLB` holds in the
    strict dual rejection direction!). -/
def denseNativeSerialBatchUB20
    (θ : GroupE19.HardwareTheta19) (batchN : Nat) (vNatUB : CostVec19) : Nat :=
  batchN * (θ.natBitUnit * vNatUB.bitOps + θ.natMemUnit * vNatUB.memBytes +
    vNatUB.rescueOps * θ.rescueUnit)

/-- Controlled graph lower-bound model cost in ticks across `batchN` runs (charging compute, DRAM
    weights, Denning cache-aware LUT reads, online box/certificate checks, and shared rescue calls). -/
def denseControlledBatchLB20
    (θ : GroupE19.HardwareTheta19) (fastCapBytes batchN : Nat) (vCandLB : CostVec19) : Nat :=
  let lutUnit := GroupE19.effLutMemUnit19 fastCapBytes vCandLB.lutBytes
    θ.candFastMemUnit θ.candDramMemUnit
  batchN * (θ.candBitUnit * vCandLB.bitOps + θ.candDramMemUnit * vCandLB.memBytes +
    lutUnit * vCandLB.lutBytes + θ.certUnit * vCandLB.certOps +
    vCandLB.rescueOps * θ.rescueUnit)

/-- **Dense Unpruned Controlled Graph Strictly Costlier Theorem
    (`denseUnprunedControlledGraphStrictlyCostlier20`)**:
    When a controlled conversion performs NO vocabulary output-row slicing (`activeRows = vocabTotal`),
    NO low-rank/sequence trunk pruning (`prunedBodyMAC = 0`, `prunedBodyWords = 0`), and does NOT
    reduce bitwidth or word size (`natBitWidth <= candBitWidth`, `natWordBytes <= candWordBytes`),
    every structural elimination unit vanishes (`eliminatedStepUnits19 a = 0`), while added PWL LUT
    reads or online domain-box/array certificate checks make candidate model cost LOWER bound
    strictly exceed native model cost UPPER bound (`natModelCostUB < candModelCostLB`) for all `batchN >= 1`. -/
theorem denseUnprunedControlledGraphStrictlyCostlier20
    (a : GroupE19.GrammarDotArch19) (θ : GroupE19.HardwareTheta19)
    (fastCapBytes batchN candCertOps : Nat)
    (hBatchPos : 0 < batchN)
    (hNoVocabSlice : a.activeRows = a.vocabTotal)
    (hNoMacPrune : a.prunedBodyMAC = 0)
    (hNoWordPrune : a.prunedBodyWords = 0)
    (hBitNonShrink : a.natBitWidth ≤ a.candBitWidth)
    (hWordNonShrink : a.natWordBytes ≤ a.candWordBytes)
    (hBitRate : θ.natBitUnit ≤ θ.candBitUnit)
    (hMemRate : θ.natMemUnit ≤ θ.candDramMemUnit)
    (hFastLeDram : θ.candFastMemUnit ≤ θ.candDramMemUnit)
    (hControlOverheadPos :
      0 < θ.candFastMemUnit * (a.stepsK * (a.lutWords * a.candWordBytes)) +
        θ.certUnit * candCertOps) :
    let vNat := GroupE19.natLBFromGrammarArch19 a
    let vCandLB := denseUnprunedCandCostLB20 a candCertOps
    GroupE19.eliminatedStepUnits19 a = 0 ∧
    GroupE19.retainedStepUnits19 a = GroupE19.natStepUnits19 a ∧
    vNat.bitOps ≤ vCandLB.bitOps ∧
    vNat.memBytes ≤ vCandLB.memBytes ∧
    denseNativeSerialBatchUB20 θ batchN vNat <
      denseControlledBatchLB20 θ fastCapBytes batchN vCandLB := by
  dsimp only
  have hElimZero : GroupE19.eliminatedStepUnits19 a = 0 := by
    unfold GroupE19.eliminatedStepUnits19
    rw [hNoMacPrune, hNoVocabSlice]
    omega
  have hRetEq : GroupE19.retainedStepUnits19 a = GroupE19.natStepUnits19 a := by
    unfold GroupE19.retainedStepUnits19 GroupE19.natStepUnits19
    rw [hNoMacPrune, hNoVocabSlice]
    omega
  have hSqLe : a.natBitWidth * a.natBitWidth ≤ a.candBitWidth * a.candBitWidth :=
    mulLeMulNat20 hBitNonShrink hBitNonShrink
  have hStepBitsLe :
      GroupE19.natStepUnits19 a * (a.natBitWidth * a.natBitWidth) ≤
        GroupE19.natStepUnits19 a * (a.candBitWidth * a.candBitWidth) :=
    Nat.mul_le_mul_left (GroupE19.natStepUnits19 a) hSqLe
  have hBitsLe :
      (GroupE19.natLBFromGrammarArch19 a).bitOps ≤
        (denseUnprunedCandCostLB20 a candCertOps).bitOps :=
    Nat.mul_le_mul_left a.stepsK hStepBitsLe
  have hMemLe :
      (GroupE19.natLBFromGrammarArch19 a).memBytes ≤
        (denseUnprunedCandCostLB20 a candCertOps).memBytes := by
    unfold GroupE19.natLBFromGrammarArch19 denseUnprunedCandCostLB20
    dsimp only
    have hWordsGe :
        a.bodyWeightWords - a.prunedBodyWords ≤ a.bodyWeightWords := by
      rw [hNoWordPrune]
      omega
    exact Nat.le_trans
      (Nat.mul_le_mul_right a.natWordBytes
        (Nat.add_le_add_right
          (Nat.add_le_add_right hWordsGe (a.lnBlocks * (2 * a.outDim)))
          (a.outDim * a.vocabTotal)))
      (Nat.mul_le_mul_left
        (a.bodyWeightWords + a.lnBlocks * (2 * a.outDim) + a.outDim * a.vocabTotal)
        hWordNonShrink)
  refine ⟨hElimZero, hRetEq, hBitsLe, hMemLe, ?_⟩
  unfold denseNativeSerialBatchUB20 denseControlledBatchLB20
  dsimp only
  let vNat := GroupE19.natLBFromGrammarArch19 a
  let vCand := denseUnprunedCandCostLB20 a candCertOps
  have hBitTicks : θ.natBitUnit * vNat.bitOps ≤ θ.candBitUnit * vCand.bitOps :=
    mulLeMulNat20 hBitRate hBitsLe
  have hMemTicks : θ.natMemUnit * vNat.memBytes ≤ θ.candDramMemUnit * vCand.memBytes :=
    mulLeMulNat20 hMemRate hMemLe
  have hLutUnitGe :
      θ.candFastMemUnit ≤
        GroupE19.effLutMemUnit19 fastCapBytes vCand.lutBytes θ.candFastMemUnit θ.candDramMemUnit := by
    unfold GroupE19.effLutMemUnit19
    split <;> omega
  have hLutTicks :
      θ.candFastMemUnit * (a.stepsK * (a.lutWords * a.candWordBytes)) ≤
        GroupE19.effLutMemUnit19 fastCapBytes vCand.lutBytes θ.candFastMemUnit θ.candDramMemUnit *
          vCand.lutBytes :=
    Nat.mul_le_mul_right vCand.lutBytes hLutUnitGe
  have hResEq : vNat.rescueOps = vCand.rescueOps := rfl
  have hCertEq : vCand.certOps = candCertOps := rfl
  have hSingleStrict :
      (θ.natBitUnit * vNat.bitOps + θ.natMemUnit * vNat.memBytes +
        vNat.rescueOps * θ.rescueUnit) + 1 ≤
      (θ.candBitUnit * vCand.bitOps + θ.candDramMemUnit * vCand.memBytes +
        GroupE19.effLutMemUnit19 fastCapBytes vCand.lutBytes θ.candFastMemUnit θ.candDramMemUnit *
          vCand.lutBytes +
        θ.certUnit * vCand.certOps + vCand.rescueOps * θ.rescueUnit) := by
    rw [hResEq, hCertEq]
    omega
  have hBatchMul := Nat.mul_le_mul_left batchN hSingleStrict
  rw [Nat.mul_add, Nat.mul_one] at hBatchMul; dsimp only [vNat, vCand] at hBatchMul
  omega

/-- Concrete inhabited witness for `denseUnprunedControlledGraphStrictlyCostlier20`:
    `V = u_act = 4` unsliced legal head rows, `int16` (`16 = 16`), `256`-word PWL LUT + `32` box checks. -/
theorem denseUnprunedConcreteDAGCostlierWitness20 :
    let denseArch : GroupE19.GrammarDotArch19 :=
      { numInputs := 4, stepsK := 2, vocabTotal := 4, activeRows := 4, outDim := 8,
        fanInBits := 3, lnDimBits := 3, bodyMAC := 64, prunedBodyMAC := 0,
        bodyWeightWords := 64, prunedBodyWords := 0, lnBlocks := 1,
        natBitWidth := 16, candBitWidth := 16, natWordBytes := 2, candWordBytes := 2,
        trunkDotRows := 8, roundCostCoeff := 2, lutCallsPerStep := 8, lutCostCoeff := 4,
        lutWords := 256, trunkSlotMoveWords := 32, trunkCertOps := 32, guardBitOpsPerStep := 32,
        condFallbackBitOps := 0, condFallbackBytes := 0, sharedToolCalls := 1,
        candFallbackRescueCalls := 0, humanFlag := 0, offlineBuildBitOps := 1000,
        offlineBuildBytes := 500, offlineCertOps := 40, buildPeakBytes := 4096,
        runLiveWords := 64, fastLiveWords := 32 }
    let θ : GroupE19.HardwareTheta19 :=
      { natBitUnit := 1, natMemUnit := 10, candBitUnit := 1, candDramMemUnit := 10,
        candFastMemUnit := 2, certUnit := 5, rescueUnit := 50, dispatchTicks := 100 }
    GroupE19.eliminatedStepUnits19 denseArch = 0 ∧
    denseNativeSerialBatchUB20 θ 4 (GroupE19.natLBFromGrammarArch19 denseArch) <
      denseControlledBatchLB20 θ 65536 4 (denseUnprunedCandCostLB20 denseArch 32) := by
  dsimp only
  decide

/-! ### Tiled GEMM Throughput Constant (`kappaTile > 1`) Wall-Clock Inversion Counterexample -/

/-- Hardware throughput constant profile contrasting coalesced dense tiled GEMM execution against
    irregular pointer-chasing / scalar-guarded DAG + LUT execution (`kappaTile >= 1`). -/
structure TiledGemmHardwareConstant20 where
  natTiledBitPs      : Nat
  natTiledMemPs      : Nat
  kappaTile          : Nat
  candIrregularBitPs : Nat
  candIrregularMemPs : Nat
  deriving DecidableEq

/-- Native dense GEMM double-buffered overlap wall-clock UPPER bound (when memory transfers hide
    behind tiled compute or vice versa within documented overlap slack `overlapSlackPs`). -/
def natTiledOverlapWallClockUB20
    (hw : TiledGemmHardwareConstant20) (overlapSlackPs batchN : Nat) (vNat : CostVec19) : Nat :=
  batchN * (GroupE19.roofMax19 (hw.natTiledBitPs * vNat.bitOps) (hw.natTiledMemPs * vNat.memBytes) +
    overlapSlackPs)

/-- Native dense GEMM zero-overlap serial wall-clock UPPER bound (`compute + memory`). -/
def natTiledSerialWallClockUB20
    (hw : TiledGemmHardwareConstant20) (batchN : Nat) (vNat : CostVec19) : Nat :=
  batchN * (hw.natTiledBitPs * vNat.bitOps + hw.natTiledMemPs * vNat.memBytes)

/-- Candidate irregular DAG concurrent Roofline wall-clock LOWER bound (`max(compute, memory)`). -/
def candIrregularRooflineWallClockLB20
    (hw : TiledGemmHardwareConstant20) (batchN : Nat) (vCand : CostVec19) : Nat :=
  batchN * GroupE19.roofMax19
    (hw.candIrregularBitPs * vCand.bitOps)
    (hw.candIrregularMemPs * (vCand.memBytes + vCand.lutBytes))

/-- **Tiled GEMM Hardware Throughput Constant Inversion Counterexample
    (`tiledGemmThroughputConstantInversionCounterexample20`)**:
    Proves that even when a candidate controlled graph strictly reduces ALL abstract operation and
    data-volume metrics simultaneously to `60% < 100%` (`candArith = 60 < 100 = natArith`,
    `candBitOps = 60 < 100 = natBitOps`, `candMemBytes = 60 < 100 = natMemBytes`, `candLutBytes = 0`),
    under a realistic tiled-GEMM vs irregular-DAG hardware throughput constant `kappaTile = 4`:
    1. Single-run candidate physical wall-clock LOWER bound is `240`, strictly exceeding BOTH
       native double-buffered GEMM wall-clock UPPER bound `100` (`100 < 240`, `2.4x` slower!) AND
       native zero-overlap serial wall-clock UPPER bound `200` (`200 < 240`);
    2. Across EVERY batch size `batchN >= 1`, `natWallClockUB < candWallClockLB` holds universally,
       mathematically refuting the conflation of MACs, bit-ops, bytes, or unweighted algebraic ticks
       with real silicon wall-clock latency. -/
theorem tiledGemmThroughputConstantInversionCounterexample20 (batchN : Nat) (hBatch : 0 < batchN) :
    let natVec : CostVec19 := ⟨100, 100, 100, 0, 0, 0, 0⟩
    let candVec : CostVec19 := ⟨60, 60, 60, 0, 0, 0, 0⟩
    let hw : TiledGemmHardwareConstant20 :=
      { natTiledBitPs      := 1
        natTiledMemPs      := 1
        kappaTile          := 4
        candIrregularBitPs := 4
        candIrregularMemPs := 4 }
    1 < hw.kappaTile ∧
    hw.candIrregularBitPs = hw.kappaTile * hw.natTiledBitPs ∧
    hw.candIrregularMemPs = hw.kappaTile * hw.natTiledMemPs ∧
    candVec.arithOps < natVec.arithOps ∧
    candVec.bitOps < natVec.bitOps ∧
    candVec.memBytes + candVec.lutBytes < natVec.memBytes ∧
    natTiledOverlapWallClockUB20 hw 0 1 natVec = 100 ∧
    natTiledSerialWallClockUB20 hw 1 natVec = 200 ∧
    candIrregularRooflineWallClockLB20 hw 1 candVec = 240 ∧
    natTiledOverlapWallClockUB20 hw 0 batchN natVec <
      candIrregularRooflineWallClockLB20 hw batchN candVec ∧
    natTiledSerialWallClockUB20 hw batchN natVec <
      candIrregularRooflineWallClockLB20 hw batchN candVec := by
  dsimp only
  have h100Lt240 : batchN * 100 < batchN * 240 := by omega
  have h200Lt240 : batchN * 200 < batchN * 240 := by omega
  have hOvEq :
      natTiledOverlapWallClockUB20 ⟨1, 1, 4, 4, 4⟩ 0 batchN ⟨100, 100, 100, 0, 0, 0, 0⟩ =
        batchN * 100 := by
    unfold natTiledOverlapWallClockUB20 GroupE19.roofMax19
    dsimp only
    have hCmp : (1 * 100 ≤ 1 * 100) := by decide
    rw [if_pos hCmp]
    omega
  have hSerEq :
      natTiledSerialWallClockUB20 ⟨1, 1, 4, 4, 4⟩ batchN ⟨100, 100, 100, 0, 0, 0, 0⟩ =
        batchN * 200 := by
    unfold natTiledSerialWallClockUB20
    dsimp only
    omega
  have hCandEq :
      candIrregularRooflineWallClockLB20 ⟨1, 1, 4, 4, 4⟩ batchN ⟨60, 60, 60, 0, 0, 0, 0⟩ =
        batchN * 240 := by
    unfold candIrregularRooflineWallClockLB20 GroupE19.roofMax19
    dsimp only
    have hCmp : (4 * 60 ≤ 4 * (60 + 0)) := by decide
    rw [if_pos hCmp]
    omega
  refine ⟨by decide, rfl, rfl, by decide, by decide, by decide,
    by decide, by decide, by decide, ?_, ?_⟩
  · rw [hOvEq, hCandEq]
    exact h100Lt240
  · rw [hSerEq, hCandEq]
    exact h200Lt240

/-- Exact hardware-constant threshold characterization (`tiledThroughputBarrierIff20`):
    under irregular-kernel slowdown factor `kappaTile >= 1` (`candUnit = kappaTile * natUnit`,
    `0 < natUnit`), candidate compute time beats native compute time if and only if structural
    pruning clears `kappaTile * candOps < natOps`; in the inversion zone
    `candOps < natOps < kappaTile * candOps`, abstract operation saving coexists with strict
    wall-clock degradation. -/
theorem tiledThroughputBarrierIff20
    (natUnit kappaTile candOps natOps : Nat)
    (hNatUnitPos : 0 < natUnit) :
    ((kappaTile * natUnit) * candOps < natUnit * natOps ↔ kappaTile * candOps < natOps) ∧
    (candOps < natOps → natOps < kappaTile * candOps →
      candOps < natOps ∧ natUnit * natOps < (kappaTile * natUnit) * candOps) := by
  have hRewrite : (kappaTile * natUnit) * candOps = natUnit * (kappaTile * candOps) := by
    rw [Nat.mul_comm kappaTile natUnit, Nat.mul_assoc natUnit kappaTile candOps]
  refine ⟨?_, ?_⟩
  · rw [hRewrite]
    constructor
    · intro hLt
      by_cases hGoal : kappaTile * candOps < natOps
      · exact hGoal
      · have hGe : natOps ≤ kappaTile * candOps := by omega
        have hMul := Nat.mul_le_mul_left natUnit hGe
        omega
    · intro hSmall
      have hStep : kappaTile * candOps + 1 ≤ natOps := by omega
      have hMul := Nat.mul_le_mul_left natUnit hStep
      rw [Nat.mul_add, Nat.mul_one] at hMul
      omega
  · intro hOpSave hBelowBarrier
    refine ⟨hOpSave, ?_⟩
    rw [hRewrite]
    have hStep : natOps + 1 ≤ kappaTile * candOps := by omega
    have hMul := Nat.mul_le_mul_left natUnit hStep
    rw [Nat.mul_add, Nat.mul_one] at hMul
    omega

/-! ## 3. White-Box Compiled Controlled Graph: Same-Task Success Rate & Same-Batch Full-Accounting Dominance -/

/-- Complete white-box compiled Transformer-to-`MultiDAG19` structural reduction and 10-component
    cost specification:
    - Structural reductions: vocabulary readout slice (`activeLegalRows < vocabTotal`), verified
      low-rank FFN/projection + window/landmark attention reduction (`compiledBodyMAC <= denseBodyMAC`,
      `compiledWeightWords <= denseWeightWords`), non-widening fixed-point precision
      (`candBitWidth <= natBitWidth`, `candWordBytes <= natWordBytes`);
    - Full online + offline billing: controlled front quantization, `evalMultiArrayChecked19` slot
      reads/writes & domain-box checks, widened `dotAccBits` & binary-search `lnAccBits` LayerNorm,
      fast-cache PWL LUT reads, strict operation-bound receipt verification (`dispatchUid +
      actionCode + paramDigest`), terminal causal log replay, full-vocabulary (`vocabTotal` rows)
      native rescue on fallback, lawful hold inspection, and one-time white-box compilation cost. -/
structure WhiteBoxCompiledCostSpec20 where
  numInputs               : Nat
  stepsK                  : Nat
  hiddenDim               : Nat
  vocabTotal              : Nat
  activeLegalRows         : Nat
  fanInBits               : Nat
  lnDimBits               : Nat
  denseBodyMAC            : Nat
  compiledBodyMAC         : Nat
  denseWeightWords        : Nat
  compiledWeightWords     : Nat
  lnBlocks                : Nat
  natBitWidth             : Nat
  candBitWidth            : Nat
  natWordBytes            : Nat
  candWordBytes           : Nat
  trunkDotRows            : Nat
  roundCostCoeff          : Nat
  lutCallsPerStep         : Nat
  lutCostCoeff            : Nat
  lutWords                : Nat
  dagSlotMoveWords        : Nat
  dagBoxCertOps           : Nat
  guardBitOpsPerStep      : Nat
  frontQuantBitOpsStep    : Nat
  frontQuantWordsStep     : Nat
  frontQuantCertOpsStep   : Nat
  opReceiptBitOpsStep     : Nat
  opReceiptWordsStep      : Nat
  opReceiptCertOpsStep    : Nat
  replayBitOpsCase        : Nat
  replayWordsCase         : Nat
  replayCertOpsCase       : Nat
  repairStepCost          : CostVec19
  holdInspectionCost      : CostVec19
  extraRescueStepOverhead : CostVec19
  sharedToolCalls         : Nat
  humanFlag               : Nat
  offlineCompileBitOps    : Nat
  offlineCompileBytes     : Nat
  offlineCertOps          : Nat
  buildPeakBytes          : Nat
  runLiveWords            : Nat
  fastLiveWords           : Nat
  deriving DecidableEq

/-- Projects `WhiteBoxCompiledCostSpec20` to `GroupE19.GrammarDotArch19` for the primary compiled
    execution path (folding per-step front quantization, operation-bound receipt verification, and
    terminal replay verification into the structural upper-bound envelope, with `candFallbackRescueCalls = 0`
    on primary cases because fallback cases are billed separately at full `fallbackFullRescueCaseCostUB20`!). -/
def WhiteBoxCompiledCostSpec20.toPrimaryGrammarArch20
    (sp : WhiteBoxCompiledCostSpec20) : GroupE19.GrammarDotArch19 :=
  { numInputs               := sp.numInputs
    stepsK                  := sp.stepsK
    vocabTotal              := sp.vocabTotal
    activeRows              := sp.activeLegalRows
    outDim                  := sp.hiddenDim
    fanInBits               := sp.fanInBits
    lnDimBits               := sp.lnDimBits
    bodyMAC                 := sp.denseBodyMAC
    prunedBodyMAC           := sp.denseBodyMAC - sp.compiledBodyMAC
    bodyWeightWords         := sp.denseWeightWords
    prunedBodyWords         := sp.denseWeightWords - sp.compiledWeightWords
    lnBlocks                := sp.lnBlocks
    natBitWidth             := sp.natBitWidth
    candBitWidth            := sp.candBitWidth
    natWordBytes            := sp.natWordBytes
    candWordBytes           := sp.candWordBytes
    trunkDotRows            := sp.trunkDotRows
    roundCostCoeff          := sp.roundCostCoeff
    lutCallsPerStep         := sp.lutCallsPerStep
    lutCostCoeff            := sp.lutCostCoeff
    lutWords                := sp.lutWords
    trunkSlotMoveWords      := sp.dagSlotMoveWords + sp.frontQuantWordsStep + sp.opReceiptWordsStep
    trunkCertOps            := sp.dagBoxCertOps + sp.frontQuantCertOpsStep + sp.opReceiptCertOpsStep
    guardBitOpsPerStep      := sp.guardBitOpsPerStep + sp.frontQuantBitOpsStep + sp.opReceiptBitOpsStep
    condFallbackBitOps      := sp.replayBitOpsCase
    condFallbackBytes       := sp.replayWordsCase * sp.candWordBytes
    sharedToolCalls         := sp.sharedToolCalls
    candFallbackRescueCalls := 0
    humanFlag               := sp.humanFlag
    offlineBuildBitOps      := sp.offlineCompileBitOps
    offlineBuildBytes       := sp.offlineCompileBytes
    offlineCertOps          := sp.offlineCertOps
    buildPeakBytes          := sp.buildPeakBytes
    runLiveWords            := sp.runLiveWords
    fastLiveWords           := sp.fastLiveWords }

/-- Per-step front quantization and strict operation-bound receipt verification (`dispatchUid +
    actionCode + paramDigest`) cost vector. -/
def frontAndOpReceiptStepCost20 (sp : WhiteBoxCompiledCostSpec20) : CostVec19 :=
  { arithOps  := 8
    bitOps    := sp.frontQuantBitOpsStep + sp.opReceiptBitOpsStep
    memBytes  := (sp.frontQuantWordsStep + sp.opReceiptWordsStep) * sp.candWordBytes
    lutBytes  := 0
    certOps   := sp.frontQuantCertOpsStep + sp.opReceiptCertOpsStep
    rescueOps := 0
    humanOps  := 0 }

/-- Terminal causal log replay and statutory output check cost vector. -/
def terminalReplayCheckCost20 (sp : WhiteBoxCompiledCostSpec20) : CostVec19 :=
  { arithOps  := sp.stepsK + 4
    bitOps    := sp.replayBitOpsCase
    memBytes  := sp.replayWordsCase * sp.candWordBytes
    lutBytes  := 0
    certOps   := sp.replayCertOpsCase
    rescueOps := 0
    humanOps  := 0 }

/-- Complete primary-case `CostVec19` upper bound (including front quantization, widened-bitwidth
    checked `MultiDAG19` + fast LayerNorm + PWL LUT, operation-bound receipt verification, terminal
    replay check, and shared external tool dispatches). -/
def primaryCompiledCaseCostUB20 (sp : WhiteBoxCompiledCostSpec20) : CostVec19 :=
  let baseArchUB := GroupE19.candUBFromGrammarArch19 sp.toPrimaryGrammarArch20
  { baseArchUB with
    arithOps := baseArchUB.arithOps + sp.stepsK * 8 + (sp.stepsK + 4)
    certOps  := baseArchUB.certOps + sp.replayCertOpsCase }

/-- Irreducible native teacher per-case `CostVec19` lower bound (all `vocabTotal` rows, dense
    unpruned body MACs and weights, zero LUT/cert/rescue padding). -/
def nativeTeacherCaseCostLB20 (sp : WhiteBoxCompiledCostSpec20) : CostVec19 :=
  GroupE19.natLBFromGrammarArch19 sp.toPrimaryGrammarArch20

/-- One-time white-box compilation, low-rank residual certification, PWL knot synthesis, and static
    `WellFormedDAG19` verification `OfflineCost19` upper bound. -/
def whiteBoxOfflineCostUB20 (sp : WhiteBoxCompiledCostSpec20) : GroupE19.OfflineCost19 :=
  GroupE19.candOffFromGrammarArch19 sp.toPrimaryGrammarArch20

/-- One-time white-box offline compilation cost in model ticks on `HardwareBand19`. -/
def whiteBoxOfflineTicksUB20 (sp : WhiteBoxCompiledCostSpec20) (b : GroupE19.HardwareBand19) : Nat :=
  GroupE19.candOfflineTicks19 b.candBitMax b.candDramMemMax b.certMax (whiteBoxOfflineCostUB20 sp)

/-- Full-vocabulary (`vocabTotal` rows), unpruned (`denseBodyMAC`) native fallback rescue single-step
    `CostVec19` upper bound at native precision (`natBitWidth`, `natWordBytes`), charging `1` rescue call. -/
def fullVocabNativeRescueStepUB20 (sp : WhiteBoxCompiledCostSpec20) : CostVec19 :=
  let a := sp.toPrimaryGrammarArch20
  let wNatSq := sp.natBitWidth * sp.natBitWidth
  let natDotAcc := GroupE19.dotWidenedAccBits19 sp.natBitWidth sp.fanInBits
  let natDotAccSq := natDotAcc * natDotAcc
  let natLnAcc := GroupE19.layerNormWidenedAccBits19 sp.natBitWidth sp.lnDimBits
  let natLnAccSq := natLnAcc * natLnAcc
  let natU := GroupE19.natStepUnits19 a
  let natWeightWords := sp.denseWeightWords + sp.lnBlocks * (2 * sp.hiddenDim) +
    sp.hiddenDim * sp.vocabTotal
  let natActWords := sp.numInputs + sp.dagSlotMoveWords +
    sp.lnBlocks * (4 * sp.hiddenDim + 4) + sp.vocabTotal * (sp.hiddenDim + 1)
  CostVec19.add
    { arithOps  := natU + sp.trunkDotRows + sp.lnBlocks * (2 * sp.hiddenDim + 3 * natLnAcc) +
                   sp.vocabTotal + 8
      bitOps    := natU * wNatSq +
                   (sp.denseBodyMAC + sp.vocabTotal * sp.hiddenDim) * natDotAcc +
                   (sp.trunkDotRows + sp.vocabTotal) * (sp.roundCostCoeff * natDotAccSq) +
                   sp.lnBlocks * ((6 * sp.hiddenDim + 3 * natLnAcc) * natLnAccSq) +
                   sp.opReceiptBitOpsStep
      memBytes  := (natWeightWords + natActWords + sp.opReceiptWordsStep) * sp.natWordBytes
      lutBytes  := 0
      certOps   := sp.numInputs + sp.vocabTotal * (1 + sp.hiddenDim) + sp.opReceiptCertOpsStep + 2
      rescueOps := 1
      humanOps  := 0 }
    sp.extraRescueStepOverhead

/-- Full-accounting fallback-case `CostVec19` upper bound: charges the sunk primary attempt
    (`primaryCompiledCaseCostUB20 sp`), internal repair routing (`sp.repairStepCost`), `stepsK`
    full-vocabulary native rescue steps, and fallback terminal replay check! -/
def fallbackFullRescueCaseCostUB20 (sp : WhiteBoxCompiledCostSpec20) : CostVec19 :=
  CostVec19.add (primaryCompiledCaseCostUB20 sp)
    (CostVec19.add sp.repairStepCost
      (CostVec19.add
        (CostVec19.scale sp.stepsK (fullVocabNativeRescueStepUB20 sp))
        (terminalReplayCheckCost20 sp)))

/-- Proves that `fallbackFullRescueCaseCostUB20 sp` genuinely dominates `nativeTeacherCaseCostLB20 sp`
    componentwise across all 7 dimensions whenever `0 < sp.stepsK`, preventing fallback under-billing. -/
theorem nativeTeacherLB_le_fallbackFullRescueUB20 (sp : WhiteBoxCompiledCostSpec20)
    (hStepsPos : 0 < sp.stepsK) :
    leCostVec19 (nativeTeacherCaseCostLB20 sp) (fallbackFullRescueCaseCostUB20 sp) := by
  unfold nativeTeacherCaseCostLB20 fallbackFullRescueCaseCostUB20
    primaryCompiledCaseCostUB20 fullVocabNativeRescueStepUB20 terminalReplayCheckCost20
    GroupE19.natLBFromGrammarArch19 GroupE19.candUBFromGrammarArch19 GroupE19.natStepUnits19
    WhiteBoxCompiledCostSpec20.toPrimaryGrammarArch20
    leCostVec19 CostVec19.add CostVec19.scale
  dsimp only
  let natU := sp.denseBodyMAC + sp.lnBlocks * (6 * sp.hiddenDim) + sp.hiddenDim * sp.vocabTotal
  let wNatSq := sp.natBitWidth * sp.natBitWidth
  let natWW := sp.denseWeightWords + sp.lnBlocks * (2 * sp.hiddenDim) + sp.hiddenDim * sp.vocabTotal
  let natAW := sp.numInputs + sp.dagSlotMoveWords +
    sp.lnBlocks * (4 * sp.hiddenDim + 4) + sp.vocabTotal * (sp.hiddenDim + 1)
  have hArithLe :
      sp.stepsK * natU ≤
        sp.stepsK * (natU + sp.trunkDotRows +
          sp.lnBlocks * (2 * sp.hiddenDim + 3 * GroupE19.layerNormWidenedAccBits19 sp.natBitWidth sp.lnDimBits) +
          sp.vocabTotal + 8 + sp.extraRescueStepOverhead.arithOps) :=
    Nat.mul_le_mul_left sp.stepsK (by omega)
  have hBitLe :
      sp.stepsK * (natU * wNatSq) ≤
        sp.stepsK * (natU * wNatSq +
          (sp.denseBodyMAC + sp.vocabTotal * sp.hiddenDim) *
            GroupE19.dotWidenedAccBits19 sp.natBitWidth sp.fanInBits +
          (sp.trunkDotRows + sp.vocabTotal) *
            (sp.roundCostCoeff *
              (GroupE19.dotWidenedAccBits19 sp.natBitWidth sp.fanInBits *
               GroupE19.dotWidenedAccBits19 sp.natBitWidth sp.fanInBits)) +
          sp.lnBlocks *
            ((6 * sp.hiddenDim + 3 * GroupE19.layerNormWidenedAccBits19 sp.natBitWidth sp.lnDimBits) *
              (GroupE19.layerNormWidenedAccBits19 sp.natBitWidth sp.lnDimBits *
               GroupE19.layerNormWidenedAccBits19 sp.natBitWidth sp.lnDimBits)) +
          sp.opReceiptBitOpsStep + sp.extraRescueStepOverhead.bitOps) :=
    Nat.mul_le_mul_left sp.stepsK (by omega)
  have hMem1 :
      natWW * sp.natWordBytes ≤
        (natWW + natAW + sp.opReceiptWordsStep) * sp.natWordBytes +
          sp.extraRescueStepOverhead.memBytes := by
    have hm := Nat.mul_le_mul_right sp.natWordBytes
      (by omega : natWW ≤ natWW + natAW + sp.opReceiptWordsStep)
    omega
  have hMem2 :
      1 * ((natWW + natAW + sp.opReceiptWordsStep) * sp.natWordBytes +
        sp.extraRescueStepOverhead.memBytes) ≤
      sp.stepsK * ((natWW + natAW + sp.opReceiptWordsStep) * sp.natWordBytes +
        sp.extraRescueStepOverhead.memBytes) :=
    Nat.mul_le_mul_right _ hStepsPos
  rw [Nat.one_mul] at hMem2; dsimp only [natU, wNatSq, natWW, natAW] at hArithLe hBitLe hMem1 hMem2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega
  · omega

/-! ### Same-Batch Outcome Ledger, True-Task Success Dominance & Algebraic Resource Dominance -/

/-- Three active non-abort execution outcomes of a compiled controlled system on a batch case. -/
inductive CompiledBatchCaseKind20 where
  | primaryInBox
  | fallbackFullRescue
  | lawfulHold
  deriving DecidableEq

/-- Counts cases of a given `CompiledBatchCaseKind20` in `batch`. -/
def countCompiledKind20 {Case : Type}
    (classify : Case → CompiledBatchCaseKind20)
    (target : CompiledBatchCaseKind20) : List Case → Nat
  | [] => 0
  | c :: cs =>
    (if classify c = target then 1 else 0) + countCompiledKind20 classify target cs

/-- Counts cases on which an evaluator (`teacherOk` or `studentOk`) satisfies `TrueTaskSpec19`. -/
def countTrueTaskSuccess20 {Case : Type} (ok : Case → Bool) : List Case → Nat
  | [] => 0
  | c :: cs => (if ok c = true then 1 else 0) + countTrueTaskSuccess20 ok cs

/-- Exact same-batch conservation across primary, full-rescue fallback, and lawful hold cases. -/
theorem compiledBatchOutcomeConservation20 {Case : Type}
    (classify : Case → CompiledBatchCaseKind20) (batch : List Case) :
    countCompiledKind20 classify .primaryInBox batch +
    countCompiledKind20 classify .fallbackFullRescue batch +
    countCompiledKind20 classify .lawfulHold batch = batch.length := by
  induction batch with
  | nil => rfl
  | cons c cs ih =>
    unfold countCompiledKind20
    rw [List.length_cons]
    cases classify c with
    | primaryInBox =>
      rw [if_pos rfl,
          if_neg (by decide : ¬ (CompiledBatchCaseKind20.primaryInBox = .fallbackFullRescue)),
          if_neg (by decide : ¬ (CompiledBatchCaseKind20.primaryInBox = .lawfulHold))]
      omega
    | fallbackFullRescue =>
      rw [if_neg (by decide : ¬ (CompiledBatchCaseKind20.fallbackFullRescue = .primaryInBox)),
          if_pos rfl,
          if_neg (by decide : ¬ (CompiledBatchCaseKind20.fallbackFullRescue = .lawfulHold))]
      omega
    | lawfulHold =>
      rw [if_neg (by decide : ¬ (CompiledBatchCaseKind20.lawfulHold = .primaryInBox)),
          if_neg (by decide : ¬ (CompiledBatchCaseKind20.lawfulHold = .fallbackFullRescue)),
          if_pos rfl]
      omega

/-- Same-batch non-degraded true-task completion count (`teacherSuccess <= studentSuccess`),
    plus strict superiority (`teacherSuccess < studentSuccess`) whenever the guarded student
    corrects at least one teacher statutory violation in `batch`. -/
theorem studentTrueTaskSuccessDominatesTeacher20 {Case : Type}
    (teacherOk studentOk : Case → Bool) (batch : List Case)
    (hPointwise : ∀ c ∈ batch, teacherOk c = true → studentOk c = true) :
    countTrueTaskSuccess20 teacherOk batch ≤ countTrueTaskSuccess20 studentOk batch ∧
    ((∃ c ∈ batch, teacherOk c = false ∧ studentOk c = true) →
      countTrueTaskSuccess20 teacherOk batch < countTrueTaskSuccess20 studentOk batch) := by
  induction batch with
  | nil =>
    refine ⟨Nat.le_refl 0, ?_⟩
    rintro ⟨_, hMem, _⟩
    cases hMem
  | cons c cs ih =>
    have hTail := ih (fun x hx => hPointwise x (List.mem_cons_of_mem c hx))
    have hHeadImp := hPointwise c List.mem_cons_self
    unfold countTrueTaskSuccess20
    refine ⟨?_, ?_⟩
    · cases hT : teacherOk c with
      | false =>
        rw [if_neg (by decide : ¬ (false = true))]
        cases hS : studentOk c with
        | false =>
          rw [if_neg (by decide : ¬ (false = true))]
          have hSub := hTail.1
          omega
        | true =>
          rw [if_pos rfl]
          have hSub := hTail.1
          omega
      | true =>
        have hS : studentOk c = true := hHeadImp hT
        rw [if_pos rfl, if_pos hS]
        have hSub := hTail.1
        omega
    · rintro ⟨w, hwMem, hwT, hwS⟩
      rcases List.mem_cons.mp hwMem with rfl | hwTail
      · rw [if_neg (by rw [hwT]; decide), if_pos hwS]
        have hSub := hTail.1
        omega
      · have hStrictTail := hTail.2 ⟨w, hwTail, hwT, hwS⟩
        cases hT : teacherOk c with
        | false =>
          rw [if_neg (by decide : ¬ (false = true))]
          cases hS : studentOk c with
          | false =>
            rw [if_neg (by decide : ¬ (false = true))]
            omega
          | true =>
            rw [if_pos rfl]
            omega
        | true =>
          have hS : studentOk c = true := hHeadImp hT
          rw [if_pos rfl, if_pos hS]
          omega

/-- Per-case native baseline model lower-bound ticks on `batch` (matching `Closure19.caseNatModelTicksLB19`:
    `nativeTeacherCaseCostLB20` on determined tasks, `holdInspectionCost` on lawful-hold tasks). -/
def caseNativeTicksLB20 {Case : Type}
    (sp : WhiteBoxCompiledCostSpec20) (b : GroupE19.HardwareBand19)
    (classify : Case → CompiledBatchCaseKind20) (c : Case) : Nat :=
  match classify c with
  | .primaryInBox       => Closure19.costVecNatModelTicksLB19 b (nativeTeacherCaseCostLB20 sp)
  | .fallbackFullRescue => Closure19.costVecNatModelTicksLB19 b (nativeTeacherCaseCostLB20 sp)
  | .lawfulHold         => Closure19.costVecNatModelTicksLB19 b sp.holdInspectionCost

/-- Per-case candidate model upper-bound envelope ticks by outcome kind. -/
def caseCandEnvelopeTicksUB20 {Case : Type}
    (sp : WhiteBoxCompiledCostSpec20) (b : GroupE19.HardwareBand19)
    (classify : Case → CompiledBatchCaseKind20) (c : Case) : Nat :=
  match classify c with
  | .primaryInBox       => Closure19.costVecCandModelTicksUB19 b (primaryCompiledCaseCostUB20 sp)
  | .fallbackFullRescue => Closure19.costVecCandModelTicksUB19 b (fallbackFullRescueCaseCostUB20 sp)
  | .lawfulHold         => Closure19.costVecCandModelTicksUB19 b sp.holdInspectionCost

private theorem costVecCandModelTicksUB_mono20
    (b : GroupE19.HardwareBand19) {c1 c2 : CostVec19}
    (hFastLeDram : b.candFastMemMax ≤ b.candDramMemMax)
    (hLe : leCostVec19 c1 c2) :
    Closure19.costVecCandModelTicksUB19 b c1 ≤ Closure19.costVecCandModelTicksUB19 b c2 := by
  rcases hLe with ⟨_, hBit, hMem, hLut, hCert, hRes, _⟩
  unfold Closure19.costVecCandModelTicksUB19 GroupE19.candNonRescueSingle19
  dsimp only
  have hLutUnit :
      GroupE19.effLutMemUnit19 b.fastCapBytes c1.lutBytes b.candFastMemMax b.candDramMemMax ≤
      GroupE19.effLutMemUnit19 b.fastCapBytes c2.lutBytes b.candFastMemMax b.candDramMemMax := by
    unfold GroupE19.effLutMemUnit19
    split <;> split <;> omega
  have q1 := Nat.mul_le_mul_left b.candBitMax hBit
  have q2 := Nat.mul_le_mul_left b.candDramMemMax hMem
  have q3 := mulLeMulNat20 hLutUnit hLut
  have q4 := Nat.mul_le_mul_left b.certMax hCert
  have q5 := Nat.mul_le_mul_right b.rescueMax hRes
  omega

private theorem batchSummedGainDominanceAux20 {Case : Type}
    (classify : Case → CompiledBatchCaseKind20)
    (primUB primNatLB fbUB holdCandUB holdNatLB perGain fbPen holdPen : Nat)
    (hPrim : primUB + perGain ≤ primNatLB)
    (hFb : fbUB ≤ primNatLB + fbPen)
    (hHold : holdCandUB ≤ holdNatLB + holdPen)
    (batch : List Case) :
    GroupE19.batchCaseCostSum19 (fun c =>
        match classify c with
        | .primaryInBox       => primUB
        | .fallbackFullRescue => fbUB
        | .lawfulHold         => holdCandUB) batch +
      countCompiledKind20 classify .primaryInBox batch * perGain ≤
    GroupE19.batchCaseCostSum19 (fun c =>
        match classify c with
        | .primaryInBox       => primNatLB
        | .fallbackFullRescue => primNatLB
        | .lawfulHold         => holdNatLB) batch +
      countCompiledKind20 classify .fallbackFullRescue batch * fbPen +
      countCompiledKind20 classify .lawfulHold batch * holdPen := by
  induction batch with
  | nil =>
    simp [GroupE19.batchCaseCostSum19, countCompiledKind20]
  | cons c cs ih =>
    unfold GroupE19.batchCaseCostSum19 countCompiledKind20
    dsimp only
    cases classify c with
    | primaryInBox =>
      dsimp only
      rw [if_pos rfl,
          if_neg (by decide : ¬ (CompiledBatchCaseKind20.primaryInBox = .fallbackFullRescue)),
          if_neg (by decide : ¬ (CompiledBatchCaseKind20.primaryInBox = .lawfulHold)),
          Nat.add_mul 1 _ perGain, Nat.one_mul, Nat.zero_add, Nat.zero_add]
      omega
    | fallbackFullRescue =>
      dsimp only
      rw [if_neg (by decide : ¬ (CompiledBatchCaseKind20.fallbackFullRescue = .primaryInBox)),
          if_pos rfl,
          if_neg (by decide : ¬ (CompiledBatchCaseKind20.fallbackFullRescue = .lawfulHold)),
          Nat.zero_add, Nat.add_mul 1 _ fbPen, Nat.one_mul, Nat.zero_add]
      omega
    | lawfulHold =>
      dsimp only
      rw [if_neg (by decide : ¬ (CompiledBatchCaseKind20.lawfulHold = .primaryInBox)),
          if_neg (by decide : ¬ (CompiledBatchCaseKind20.lawfulHold = .fallbackFullRescue)),
          if_pos rfl,
          Nat.zero_add, Nat.zero_add, Nat.add_mul 1 _ holdPen, Nat.one_mul]
      omega

/-- Extended `EXT-5` external hardware calibration obligation (`CalibratedTiledSiliconObligations20`):
    combines `GroupE19.ExternalHardwareObligations19` with empirical verification of the tiled-GEMM
    vs irregular-DAG bit-rate ratio `gammaNum * measuredCandBitPs <= gammaDen * measuredNatTiledBitPs`
    on target silicon (kept strictly uninstantiated `: Prop` in mathematical proofs). -/
structure CalibratedTiledSiliconObligations20
    (b : GroupE19.HardwareBand19) (gammaNum gammaDen : Nat)
    (obs : GroupE19.EmpiricalHardwareReadings19) : Prop where
  baseHardwareObligations :
    GroupE19.ExternalHardwareObligations19 b obs
  tiledGemmRatioCalibrated :
    gammaNum * obs.measuredTheta.candBitUnit ≤ gammaDen * obs.measuredTheta.natBitUnit

private theorem mulLtCancelLeftPosNat20 {g x y : Nat} (hg : 0 < g) (h : g * x < g * y) : x < y := by
  cases g with
  | zero => exact False.elim (Nat.lt_irrefl 0 hg)
  | succ k =>
    by_cases hlt : x < y
    · exact hlt
    · have hge : y ≤ x := by omega
      have hmul := Nat.mul_le_mul_left (k + 1) hge
      omega

/-- Purely algebraic white-box structural derivation of primary-case strict bit-op reduction,
    asset-byte shrinkage, and `costVecCandModelTicksUB19 + perPrimaryGain <= costVecNatModelTicksLB19`
    from vocabulary slicing + low-rank/window pruning (`eliminatedStepUnits19 > 0`) without assuming
    candidate cost is smaller in the premise. -/
theorem whiteBoxStructuralEliminationClearsPrimaryGain20
    (sp : WhiteBoxCompiledCostSpec20) (b : GroupE19.HardwareBand19)
    (gammaNum gammaDen perPrimaryGain : Nat)
    (hSteps : 0 < sp.stepsK)
    (hVocabSlice : sp.activeLegalRows < sp.vocabTotal)
    (hHiddenPos : 0 < sp.hiddenDim)
    (hBodyPrune : sp.compiledBodyMAC ≤ sp.denseBodyMAC)
    (hWeightPrune : sp.compiledWeightWords ≤ sp.denseWeightWords)
    (hBitWidth : sp.candBitWidth ≤ sp.natBitWidth)
    (hCandWordPos : 0 < sp.candWordBytes)
    (hWordBytes : sp.candWordBytes ≤ sp.natWordBytes)
    (hLutFitsFast : (primaryCompiledCaseCostUB20 sp).lutBytes ≤ b.fastCapBytes)
    (hNatBitPos : 0 < b.natBitMin)
    (hRescueOrd : b.rescueMin ≤ b.rescueMax)
    (hGammaPos : 0 < gammaNum)
    (hGammaLe : gammaNum ≤ gammaDen)
    (hIsaTiledRetention : gammaNum * b.candBitMax ≤ gammaDen * b.natBitMin)
    (hGainPos : 0 < perPrimaryGain)
    (hWhiteBoxEliminationClears :
      let a := sp.toPrimaryGrammarArch20
      let wCandSq := sp.candBitWidth * sp.candBitWidth
      let wNatSq := sp.natBitWidth * sp.natBitWidth
      let retU := GroupE19.retainedStepUnits19 a
      let elimU := GroupE19.eliminatedStepUnits19 a
      let addedBits := sp.stepsK * GroupE19.addedStepBitOps19 a + sp.replayBitOpsCase
      let candV := primaryCompiledCaseCostUB20 sp
      let sysOverTicks := b.candDramMemMax * candV.memBytes +
        b.candFastMemMax * candV.lutBytes +
        b.certMax * candV.certOps + b.dispatchMax +
        sp.sharedToolCalls * (b.rescueMax - b.rescueMin)
      let isaTiledLoss := (gammaDen - gammaNum) * (b.natBitMin * (sp.stepsK * (retU * wCandSq)))
      isaTiledLoss + gammaDen * (b.natBitMin * addedBits) +
        gammaNum * (sysOverTicks + perPrimaryGain) ≤
      gammaNum * (b.natBitMin * (sp.stepsK * (retU * (wNatSq - wCandSq)) +
        sp.stepsK * (elimU * wCandSq)))) :
    let a := sp.toPrimaryGrammarArch20
    0 < sp.stepsK * GroupE19.eliminatedStepUnits19 a ∧
    (primaryCompiledCaseCostUB20 sp).bitOps < (nativeTeacherCaseCostLB20 sp).bitOps ∧
    (whiteBoxOfflineCostUB20 sp).assetBytes < (nativeTeacherCaseCostLB20 sp).memBytes ∧
    Closure19.costVecCandModelTicksUB19 b (primaryCompiledCaseCostUB20 sp) + perPrimaryGain ≤
      Closure19.costVecNatModelTicksLB19 b (nativeTeacherCaseCostLB20 sp) := by
  dsimp only
  let a := sp.toPrimaryGrammarArch20
  let wCandSq := sp.candBitWidth * sp.candBitWidth
  let wNatSq := sp.natBitWidth * sp.natBitWidth
  let retU := GroupE19.retainedStepUnits19 a
  let elimU := GroupE19.eliminatedStepUnits19 a
  let addedBits := sp.stepsK * GroupE19.addedStepBitOps19 a + sp.replayBitOpsCase
  let candV := primaryCompiledCaseCostUB20 sp
  let natV := nativeTeacherCaseCostLB20 sp
  have hElimPos : 0 < sp.stepsK * elimU := by
    unfold elimU GroupE19.eliminatedStepUnits19
    change 0 < sp.stepsK * ((sp.denseBodyMAC - sp.compiledBodyMAC) +
      sp.hiddenDim * (sp.vocabTotal - sp.activeLegalRows))
    have hRowDiff : 1 ≤ sp.vocabTotal - sp.activeLegalRows := by omega
    have hProd1 : 1 * 1 ≤ sp.hiddenDim * (sp.vocabTotal - sp.activeLegalRows) :=
      mulLeMulNat20 hHiddenPos hRowDiff
    have hProd2 : 1 * 1 ≤ sp.stepsK *
        ((sp.denseBodyMAC - sp.compiledBodyMAC) +
          sp.hiddenDim * (sp.vocabTotal - sp.activeLegalRows)) :=
      mulLeMulNat20 hSteps (by omega)
    omega
  have hBodyExact :
      sp.denseBodyMAC - (sp.denseBodyMAC - sp.compiledBodyMAC) = sp.compiledBodyMAC := by
    omega
  have hWeightExact :
      sp.denseWeightWords - (sp.denseWeightWords - sp.compiledWeightWords) =
        sp.compiledWeightWords := by
    omega
  have hSplit : retU + elimU = GroupE19.natStepUnits19 a := by
    unfold retU elimU GroupE19.retainedStepUnits19 GroupE19.eliminatedStepUnits19
      GroupE19.natStepUnits19
    change ((sp.denseBodyMAC - (sp.denseBodyMAC - sp.compiledBodyMAC)) +
        sp.lnBlocks * (6 * sp.hiddenDim) + sp.hiddenDim * sp.activeLegalRows) +
      ((sp.denseBodyMAC - sp.compiledBodyMAC) +
        sp.hiddenDim * (sp.vocabTotal - sp.activeLegalRows)) =
      sp.denseBodyMAC + sp.lnBlocks * (6 * sp.hiddenDim) + sp.hiddenDim * sp.vocabTotal
    rw [hBodyExact]
    have hHead : sp.hiddenDim * sp.activeLegalRows +
        sp.hiddenDim * (sp.vocabTotal - sp.activeLegalRows) =
        sp.hiddenDim * sp.vocabTotal := by
      rw [← Nat.mul_add]
      exact congrArg (fun t => sp.hiddenDim * t) (by omega)
    omega
  have hSqLe : wCandSq ≤ wNatSq := mulLeMulNat20 hBitWidth hBitWidth
  have hCandBitsEq : candV.bitOps = sp.stepsK * (retU * wCandSq) + addedBits := by
    change sp.stepsK * (retU * wCandSq + GroupE19.addedStepBitOps19 a) + sp.replayBitOpsCase =
      sp.stepsK * (retU * wCandSq) + (sp.stepsK * GroupE19.addedStepBitOps19 a + sp.replayBitOpsCase)
    rw [Nat.mul_add, Nat.add_assoc]
  have hNatBitsLB :
      sp.stepsK * (retU * wCandSq) +
        (sp.stepsK * (retU * (wNatSq - wCandSq)) + sp.stepsK * (elimU * wCandSq)) ≤
      natV.bitOps := by
    have hRetSplit : retU * wCandSq + retU * (wNatSq - wCandSq) = retU * wNatSq := by
      rw [← Nat.mul_add]
      exact congrArg (fun t => retU * t) (by omega : wCandSq + (wNatSq - wCandSq) = wNatSq)
    have hElimSq : elimU * wCandSq ≤ elimU * wNatSq :=
      Nat.mul_le_mul_left elimU hSqLe
    have hStepLe : (retU * wCandSq + retU * (wNatSq - wCandSq)) + elimU * wCandSq ≤
        GroupE19.natStepUnits19 a * wNatSq := by
      rw [hRetSplit, ← hSplit, Nat.add_mul]
      omega
    have hMulK := Nat.mul_le_mul_left sp.stepsK hStepLe
    rw [Nat.mul_add, Nat.mul_add] at hMulK
    change sp.stepsK * (retU * wCandSq) +
        (sp.stepsK * (retU * (wNatSq - wCandSq)) + sp.stepsK * (elimU * wCandSq)) ≤
      sp.stepsK * (GroupE19.natStepUnits19 a * wNatSq)
    omega
  let sysOverTicks := b.candDramMemMax * candV.memBytes +
    b.candFastMemMax * candV.lutBytes +
    b.certMax * candV.certOps + b.dispatchMax +
    sp.sharedToolCalls * (b.rescueMax - b.rescueMin)
  change (gammaDen - gammaNum) * (b.natBitMin * (sp.stepsK * (retU * wCandSq))) +
      gammaDen * (b.natBitMin * addedBits) +
      gammaNum * (sysOverTicks + perPrimaryGain) ≤
    gammaNum * (b.natBitMin * (sp.stepsK * (retU * (wNatSq - wCandSq)) +
      sp.stepsK * (elimU * wCandSq))) at hWhiteBoxEliminationClears
  have hBitStrict : candV.bitOps < natV.bitOps := by
    have hAddedScale : gammaNum * (b.natBitMin * addedBits) ≤
        gammaDen * (b.natBitMin * addedBits) :=
      Nat.mul_le_mul_right (b.natBitMin * addedBits) hGammaLe
    have hGainScale : 1 * 1 ≤ gammaNum * (sysOverTicks + perPrimaryGain) :=
      mulLeMulNat20 hGammaPos
        (Nat.lt_of_lt_of_le hGainPos (by omega : perPrimaryGain ≤ sysOverTicks + perPrimaryGain))
    have hScaledLt :
        gammaNum * (b.natBitMin * addedBits) <
        gammaNum * (b.natBitMin * (sp.stepsK * (retU * (wNatSq - wCandSq)) +
          sp.stepsK * (elimU * wCandSq))) := by
      omega
    have hC1 := mulLtCancelLeftPosNat20 hGammaPos hScaledLt
    have hC2 := mulLtCancelLeftPosNat20 hNatBitPos hC1
    omega
  have hAssetShrink : (whiteBoxOfflineCostUB20 sp).assetBytes < natV.memBytes := by
    change ((sp.denseWeightWords - (sp.denseWeightWords - sp.compiledWeightWords)) +
        sp.lnBlocks * (2 * sp.hiddenDim) + sp.hiddenDim * sp.activeLegalRows) * sp.candWordBytes <
      (sp.denseWeightWords + sp.lnBlocks * (2 * sp.hiddenDim) + sp.hiddenDim * sp.vocabTotal) *
        sp.natWordBytes
    rw [hWeightExact]
    have hWordsStrict :
        (sp.compiledWeightWords +
          sp.lnBlocks * (2 * sp.hiddenDim) + sp.hiddenDim * sp.activeLegalRows) + 1 ≤
        sp.denseWeightWords + sp.lnBlocks * (2 * sp.hiddenDim) + sp.hiddenDim * sp.vocabTotal := by
      have hHead : sp.hiddenDim * sp.activeLegalRows +
          sp.hiddenDim * (sp.vocabTotal - sp.activeLegalRows) =
          sp.hiddenDim * sp.vocabTotal := by
        rw [← Nat.mul_add]
        exact congrArg (fun t => sp.hiddenDim * t) (by omega)
      have hProd : 1 * 1 ≤ sp.hiddenDim * (sp.vocabTotal - sp.activeLegalRows) :=
        mulLeMulNat20 hHiddenPos (by omega)
      omega
    have hBytes1 := Nat.mul_le_mul_right sp.candWordBytes hWordsStrict
    rw [Nat.add_mul, Nat.one_mul] at hBytes1
    have hBytes2 := Nat.mul_le_mul_left
      (sp.denseWeightWords + sp.lnBlocks * (2 * sp.hiddenDim) + sp.hiddenDim * sp.vocabTotal)
      hWordBytes
    omega
  have hGammaSplit :
      gammaDen * (b.natBitMin * candV.bitOps) =
      gammaNum * (b.natBitMin * (sp.stepsK * (retU * wCandSq))) +
      (gammaDen - gammaNum) * (b.natBitMin * (sp.stepsK * (retU * wCandSq))) +
      gammaDen * (b.natBitMin * addedBits) := by
    have hGAdd : gammaNum + (gammaDen - gammaNum) = gammaDen := by omega
    rw [hCandBitsEq, Nat.mul_add, Nat.mul_add, ← hGAdd, Nat.add_mul]
    rw [hGAdd]
  have hNatScaledLB :
      gammaNum * (b.natBitMin * (sp.stepsK * (retU * wCandSq))) +
      gammaNum * (b.natBitMin * (sp.stepsK * (retU * (wNatSq - wCandSq)) +
        sp.stepsK * (elimU * wCandSq))) ≤
      gammaNum * (b.natBitMin * natV.bitOps) := by
    have m1 := Nat.mul_le_mul_left b.natBitMin hNatBitsLB
    rw [Nat.mul_add] at m1
    have m2 := Nat.mul_le_mul_left gammaNum m1
    rw [Nat.mul_add] at m2
    exact m2
  have hCleared :
      gammaDen * (b.natBitMin * candV.bitOps) + gammaNum * (sysOverTicks + perPrimaryGain) ≤
      gammaNum * (b.natBitMin * natV.bitOps) := by
    omega
  have hSingleArith := GroupE19.isaRetentionClearsArithThreshold19
    gammaNum gammaDen b.candBitMax b.natBitMin candV.bitOps sysOverTicks natV.bitOps perPrimaryGain
    hGammaPos hIsaTiledRetention hCleared
  have hSysEq : sysOverTicks =
      b.candDramMemMax * candV.memBytes + b.candFastMemMax * candV.lutBytes +
      b.certMax * candV.certOps + b.dispatchMax +
      sp.sharedToolCalls * (b.rescueMax - b.rescueMin) := rfl
  rw [hSysEq] at hSingleArith
  have hRoof := GroupE19.roofMax19_left (b.natBitMin * natV.bitOps) (b.natMemMin * natV.memBytes)
  have hLutFast :
      GroupE19.effLutMemUnit19 b.fastCapBytes candV.lutBytes b.candFastMemMax b.candDramMemMax =
        b.candFastMemMax := by
    unfold GroupE19.effLutMemUnit19
    rw [if_pos hLutFitsFast]
  have hSharedRescue :
      sp.sharedToolCalls * b.rescueMin + sp.sharedToolCalls * (b.rescueMax - b.rescueMin) =
        sp.sharedToolCalls * b.rescueMax := by
    rw [← Nat.mul_add]
    exact congrArg (fun t => sp.sharedToolCalls * t) (by omega)
  have hCandResEq : candV.rescueOps = sp.sharedToolCalls := rfl
  have hNatResEq : natV.rescueOps = sp.sharedToolCalls := rfl
  have hTicksGain :
      Closure19.costVecCandModelTicksUB19 b candV + perPrimaryGain ≤
        Closure19.costVecNatModelTicksLB19 b natV := by
    unfold Closure19.costVecCandModelTicksUB19 Closure19.costVecNatModelTicksLB19
      GroupE19.candNonRescueSingle19 GroupE19.natSingleRoofline19
    dsimp only
    rw [hLutFast, hCandResEq, hNatResEq, ← hSharedRescue]
    omega
  exact ⟨hElimPos, hBitStrict, hAssetShrink, hTicksGain⟩

/-- **Compiled White-Box Controlled Graph Same-Task Success Rate & Same-Batch Full-Accounting
    Strict Resource Dominance Theorem (`compiledControlledSameBatchResourceDominance20`)**:
    On a single non-empty batch `batch : List Case` (`0 < batch.length`) and a concrete compiled
    controlled graph `gCompiled = gTrunk ++ mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeLegalRowList`:
    1. **Checked In-Box Array Execution Integrity**: every primary case satisfies `WellFormedDAG19`,
       `AllNodesInDomainBox19`, exact value agreement with `evalMulti19`, and widened multi-precision
       (`dotAccBits`, `lnAccBits`) cost bounding;
    2. **Same-Batch Outcome Conservation & True-Task Non-Degradation**:
       `countPrimary + countFallback + countHold = batch.length`, and
       `countTrueTaskSuccess20 teacherOk batch <= countTrueTaskSuccess20 studentOk batch` (strict `<`
       whenever student's statutory guard corrects any teacher error);
    3. **Constructive Structural Resource Dominance**: purely from vocabulary readout slicing
       (`activeLegalRows < vocabTotal`), verified low-rank/window pruning (`compiledBodyMAC <= denseBodyMAC`),
       non-widening bitwidth (`candBitWidth <= natBitWidth`), fast-cache residency (`lutBytes <= fastCapBytes`),
       and batch amortization over `batch` — charging ALL 10 cost components (front quantization,
       checked array DAG, widened LayerNorm/dot rounding, PWL LUT, strict operation-bound receipt
       verification, causal replay, full-vocabulary fallback rescue, hold checks, and offline
       compilation) — derives strict bit-op saving, asset shrinkage, `MemGate19`, `HumanNonIncrease19`,
       and strict batch model cost dominance `offlineTicks + \sum candTicksUB < \sum natTicksLB`;
    4. **Conditional `EXT-5` Tiled-GEMM Silicon Wall-Clock Dominance**: whenever external target-machine
       telemetry satisfies `CalibratedTiledSiliconObligations20`, actual target-silicon wall-clock
       consumption across `batch` is strictly lower than native teacher wall-clock consumption. -/
theorem compiledControlledSameBatchResourceDominance20 {Case : Type}
    (sp : WhiteBoxCompiledCostSpec20) (b : GroupE19.HardwareBand19)
    (gTrunk : MultiDAG19)
    (parentIds : List Nat) (scaleDiv : Nat) (defaultBox : Cell18.Box)
    (activeLegalRowList : List (Int × List Int))
    (batch : List Case)
    (classify : Case → CompiledBatchCaseKind20)
    (cutInputs : Case → Array Int)
    (outArrOf : Case → Array Int)
    (incurredCost : Case → CostVec19)
    (teacherOk studentOk : Case → Bool)
    (gammaNum gammaDen perPrimaryGain fbExcessPenaltyTicks holdNetTicks ramCapBytes : Nat)
    (hBatchPos : 0 < batch.length)
    (hSteps : 0 < sp.stepsK)
    (hVocabSlice : sp.activeLegalRows < sp.vocabTotal)
    (hHiddenPos : 0 < sp.hiddenDim)
    (hFanCover : sp.hiddenDim ≤ 2 ^ sp.fanInBits)
    (hLnCover : sp.hiddenDim ≤ 2 ^ sp.lnDimBits)
    (hBodyPrune : sp.compiledBodyMAC ≤ sp.denseBodyMAC)
    (hWeightPrune : sp.compiledWeightWords ≤ sp.denseWeightWords)
    (hBitWidth : sp.candBitWidth ≤ sp.natBitWidth)
    (hCandWordPos : 0 < sp.candWordBytes)
    (hWordBytes : sp.candWordBytes ≤ sp.natWordBytes)
    (hFitBits :
      GroupE19.DAGWeightsAndBoxesFitBitWidth19 sp.candBitWidth sp.fanInBits
        (gTrunk ++ GroupE19.mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeLegalRowList) = true)
    (hTrunkFits : GroupE19.TrunkFitsGrammarArch19 sp.toPrimaryGrammarArch20 gTrunk)
    (hActLen : activeLegalRowList.length = sp.activeLegalRows)
    (hParLen : parentIds.length = sp.hiddenDim)
    (hRowWidths : ∀ r ∈ activeLegalRowList, r.2.length = sp.hiddenDim)
    (hLutFitsFast : (primaryCompiledCaseCostUB20 sp).lutBytes ≤ b.fastCapBytes)
    (hFastLeDram : b.candFastMemMax ≤ b.candDramMemMax)
    (hNatBitPos : 0 < b.natBitMin)
    (hRescueOrd : b.rescueMin ≤ b.rescueMax)
    (hGammaPos : 0 < gammaNum)
    (hGammaLe : gammaNum ≤ gammaDen)
    (hIsaTiledRetention : gammaNum * b.candBitMax ≤ gammaDen * b.natBitMin)
    (hGainPos : 0 < perPrimaryGain)
    (hWhiteBoxEliminationClears :
      let a := sp.toPrimaryGrammarArch20
      let wCandSq := sp.candBitWidth * sp.candBitWidth
      let wNatSq := sp.natBitWidth * sp.natBitWidth
      let retU := GroupE19.retainedStepUnits19 a
      let elimU := GroupE19.eliminatedStepUnits19 a
      let addedBits := sp.stepsK * GroupE19.addedStepBitOps19 a + sp.replayBitOpsCase
      let candV := primaryCompiledCaseCostUB20 sp
      let sysOverTicks := b.candDramMemMax * candV.memBytes +
        b.candFastMemMax * candV.lutBytes +
        b.certMax * candV.certOps + b.dispatchMax +
        sp.sharedToolCalls * (b.rescueMax - b.rescueMin)
      let isaTiledLoss := (gammaDen - gammaNum) * (b.natBitMin * (sp.stepsK * (retU * wCandSq)))
      isaTiledLoss + gammaDen * (b.natBitMin * addedBits) +
        gammaNum * (sysOverTicks + perPrimaryGain) ≤
      gammaNum * (b.natBitMin * (sp.stepsK * (retU * (wNatSq - wCandSq)) +
        sp.stepsK * (elimU * wCandSq))))
    (hFbPenaltyBound :
      Closure19.costVecCandModelTicksUB19 b (fallbackFullRescueCaseCostUB20 sp) ≤
        Closure19.costVecNatModelTicksLB19 b (nativeTeacherCaseCostLB20 sp) + fbExcessPenaltyTicks)
    (hHoldNetBound :
      Closure19.costVecCandModelTicksUB19 b sp.holdInspectionCost ≤
        Closure19.costVecNatModelTicksLB19 b sp.holdInspectionCost + holdNetTicks)
    (hPrimaryCases :
      ∀ c ∈ batch, classify c = .primaryInBox →
        (cutInputs c).size = sp.numInputs ∧
        evalMultiArrayChecked19
          (gTrunk ++ GroupE19.mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeLegalRowList)
          (cutInputs c) = some (outArrOf c) ∧
        leCostVec19 (incurredCost c) (primaryCompiledCaseCostUB20 sp) ∧
        studentOk c = true)
    (hFallbackCases :
      ∀ c ∈ batch, classify c = .fallbackFullRescue →
        leCostVec19 (incurredCost c) (fallbackFullRescueCaseCostUB20 sp) ∧
        studentOk c = true)
    (hHoldCases :
      ∀ c ∈ batch, classify c = .lawfulHold →
        leCostVec19 (incurredCost c) sp.holdInspectionCost ∧
        (teacherOk c = true → studentOk c = true))
    (hBatchAmortizesAll :
      whiteBoxOfflineTicksUB20 sp b +
        countCompiledKind20 classify .fallbackFullRescue batch * fbExcessPenaltyTicks +
        countCompiledKind20 classify .lawfulHold batch * holdNetTicks <
      countCompiledKind20 classify .primaryInBox batch * perPrimaryGain)
    (hBuildRam : sp.buildPeakBytes ≤ ramCapBytes)
    (hRunRam :
      (whiteBoxOfflineCostUB20 sp).assetBytes +
        (primaryCompiledCaseCostUB20 sp).lutBytes +
        sp.runLiveWords * sp.candWordBytes ≤ ramCapBytes)
    (hFastRam : sp.fastLiveWords * sp.candWordBytes ≤ b.fastCapBytes) :
    let gCompiled := gTrunk ++
      GroupE19.mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeLegalRowList
    sp.hiddenDim ≤ 2 ^ sp.fanInBits ∧
    sp.hiddenDim ≤ 2 ^ sp.lnDimBits ∧
    (∀ c ∈ batch, classify c = .primaryInBox →
      WellFormedDAG19 sp.numInputs gCompiled = true ∧
      AllNodesInDomainBox19 gCompiled (cutInputs c).toList = true ∧
      (outArrOf c).toList = evalMulti19 gCompiled (cutInputs c).toList) ∧
    countCompiledKind20 classify .primaryInBox batch +
      countCompiledKind20 classify .fallbackFullRescue batch +
      countCompiledKind20 classify .lawfulHold batch = batch.length ∧
    countTrueTaskSuccess20 teacherOk batch ≤ countTrueTaskSuccess20 studentOk batch ∧
    0 < sp.stepsK * GroupE19.eliminatedStepUnits19 sp.toPrimaryGrammarArch20 ∧
    (primaryCompiledCaseCostUB20 sp).bitOps < (nativeTeacherCaseCostLB20 sp).bitOps ∧
    (whiteBoxOfflineCostUB20 sp).assetBytes < (nativeTeacherCaseCostLB20 sp).memBytes ∧
    leCostVec19 (nativeTeacherCaseCostLB20 sp) (fallbackFullRescueCaseCostUB20 sp) ∧
    GroupE19.MemGate19 (whiteBoxOfflineCostUB20 sp) (primaryCompiledCaseCostUB20 sp)
      (sp.runLiveWords * sp.candWordBytes) (sp.fastLiveWords * sp.candWordBytes)
      ramCapBytes b.fastCapBytes ∧
    GroupE19.HumanNonIncrease19 (primaryCompiledCaseCostUB20 sp) (nativeTeacherCaseCostLB20 sp) ∧
    whiteBoxOfflineTicksUB20 sp b +
      GroupE19.batchCaseCostSum19
        (fun c => Closure19.costVecCandModelTicksUB19 b (incurredCost c)) batch <
      GroupE19.batchCaseCostSum19 (caseNativeTicksLB20 sp b classify) batch ∧
    (∀ (obs : GroupE19.EmpiricalHardwareReadings19)
       (candOffMeasured : Nat)
       (caseCandMeasured caseNatMeasured : Case → Nat),
       CalibratedTiledSiliconObligations20 b gammaNum gammaDen obs →
       candOffMeasured ≤ whiteBoxOfflineTicksUB20 sp b →
       (∀ c ∈ batch,
         caseCandMeasured c ≤ Closure19.costVecCandModelTicksUB19 b (incurredCost c)) →
       (∀ c ∈ batch, caseNativeTicksLB20 sp b classify c ≤ caseNatMeasured c) →
       obs.layerTag = .engineeringEmpirical ∧
       gammaNum * obs.measuredTheta.candBitUnit ≤ gammaDen * obs.measuredTheta.natBitUnit ∧
       candOffMeasured + GroupE19.batchCaseCostSum19 caseCandMeasured batch <
         GroupE19.batchCaseCostSum19 caseNatMeasured batch) := by
  dsimp only
  let gCompiled := gTrunk ++
    GroupE19.mkGrammarHeadNodes19 parentIds scaleDiv defaultBox activeLegalRowList
  have hCheckedPrim :
      ∀ c ∈ batch, classify c = .primaryInBox →
        WellFormedDAG19 sp.numInputs gCompiled = true ∧
        AllNodesInDomainBox19 gCompiled (cutInputs c).toList = true ∧
        (outArrOf c).toList = evalMulti19 gCompiled (cutInputs c).toList := by
    intro c hc hKind
    rcases hPrimaryCases c hc hKind with ⟨hSz, hEval, _, _⟩
    have hDag := GroupE19.dagExecutionBoundedByGrammarArch19
      sp.toPrimaryGrammarArch20 gTrunk parentIds scaleDiv defaultBox activeLegalRowList
      (cutInputs c) (outArrOf c) hEval hFitBits hSz hTrunkFits hActLen hParLen hRowWidths
    exact ⟨hDag.1, hDag.2.1, hDag.2.2.1⟩
  have hCons := compiledBatchOutcomeConservation20 classify batch
  have hTaskPointwise : ∀ c ∈ batch, teacherOk c = true → studentOk c = true := by
    intro c hc hT
    cases hK : classify c with
    | primaryInBox => exact (hPrimaryCases c hc hK).2.2.2
    | fallbackFullRescue => exact (hFallbackCases c hc hK).2
    | lawfulHold => exact (hHoldCases c hc hK).2 hT
  have hTaskDom := (studentTrueTaskSuccessDominatesTeacher20
    teacherOk studentOk batch hTaskPointwise).1
  have hStruct := whiteBoxStructuralEliminationClearsPrimaryGain20
    sp b gammaNum gammaDen perPrimaryGain
    hSteps hVocabSlice hHiddenPos hBodyPrune hWeightPrune
    hBitWidth hCandWordPos hWordBytes hLutFitsFast
    hNatBitPos hRescueOrd hGammaPos hGammaLe hIsaTiledRetention hGainPos
    hWhiteBoxEliminationClears
  have hFbGeNat := nativeTeacherLB_le_fallbackFullRescueUB20 sp hSteps
  have hMem :
      GroupE19.MemGate19 (whiteBoxOfflineCostUB20 sp) (primaryCompiledCaseCostUB20 sp)
        (sp.runLiveWords * sp.candWordBytes) (sp.fastLiveWords * sp.candWordBytes)
        ramCapBytes b.fastCapBytes :=
    ⟨hBuildRam, hRunRam, hFastRam⟩
  have hHum :
      GroupE19.HumanNonIncrease19
        (primaryCompiledCaseCostUB20 sp) (nativeTeacherCaseCostLB20 sp) :=
    Nat.le_refl sp.humanFlag
  have hEnvSum := batchSummedGainDominanceAux20
    classify
    (Closure19.costVecCandModelTicksUB19 b (primaryCompiledCaseCostUB20 sp))
    (Closure19.costVecNatModelTicksLB19 b (nativeTeacherCaseCostLB20 sp))
    (Closure19.costVecCandModelTicksUB19 b (fallbackFullRescueCaseCostUB20 sp))
    (Closure19.costVecCandModelTicksUB19 b sp.holdInspectionCost)
    (Closure19.costVecNatModelTicksLB19 b sp.holdInspectionCost)
    perPrimaryGain fbExcessPenaltyTicks holdNetTicks
    hStruct.2.2.2 hFbPenaltyBound hHoldNetBound batch
  change GroupE19.batchCaseCostSum19 (caseCandEnvelopeTicksUB20 sp b classify) batch +
      countCompiledKind20 classify .primaryInBox batch * perPrimaryGain ≤
    GroupE19.batchCaseCostSum19 (caseNativeTicksLB20 sp b classify) batch +
      countCompiledKind20 classify .fallbackFullRescue batch * fbExcessPenaltyTicks +
      countCompiledKind20 classify .lawfulHold batch * holdNetTicks at hEnvSum
  have hEnvStrict :
      whiteBoxOfflineTicksUB20 sp b +
        GroupE19.batchCaseCostSum19 (caseCandEnvelopeTicksUB20 sp b classify) batch <
      GroupE19.batchCaseCostSum19 (caseNativeTicksLB20 sp b classify) batch := by
    omega
  have hCaseIncurredLe :
      ∀ c ∈ batch,
        Closure19.costVecCandModelTicksUB19 b (incurredCost c) ≤
          caseCandEnvelopeTicksUB20 sp b classify c := by
    intro c hc
    unfold caseCandEnvelopeTicksUB20
    cases hK : classify c with
    | primaryInBox =>
      exact costVecCandModelTicksUB_mono20 b hFastLeDram (hPrimaryCases c hc hK).2.2.1
    | fallbackFullRescue =>
      exact costVecCandModelTicksUB_mono20 b hFastLeDram (hFallbackCases c hc hK).1
    | lawfulHold =>
      exact costVecCandModelTicksUB_mono20 b hFastLeDram (hHoldCases c hc hK).1
  have hBatchModelDom :
      whiteBoxOfflineTicksUB20 sp b +
        GroupE19.batchCaseCostSum19
          (fun c => Closure19.costVecCandModelTicksUB19 b (incurredCost c)) batch <
      GroupE19.batchCaseCostSum19 (caseNativeTicksLB20 sp b classify) batch :=
    (GroupE19.batchListSummedCostDominance19
      batch
      (whiteBoxOfflineTicksUB20 sp b)
      (whiteBoxOfflineTicksUB20 sp b)
      (fun c => Closure19.costVecCandModelTicksUB19 b (incurredCost c))
      (caseCandEnvelopeTicksUB20 sp b classify)
      (caseNativeTicksLB20 sp b classify)
      (caseNativeTicksLB20 sp b classify)
      hBatchPos
      (Nat.le_refl _)
      hCaseIncurredLe
      (fun _ _ => Nat.le_refl _)
      hEnvStrict).2
  refine ⟨hFanCover, hLnCover, hCheckedPrim, hCons, hTaskDom,
    hStruct.1, hStruct.2.1, hStruct.2.2.1, hFbGeNat, hMem, hHum, hBatchModelDom, ?_⟩
  intro obs candOffMeasured caseCandMeasured caseNatMeasured hTiledExt hOffM hCandM hNatM
  have hMeasuredDom :=
    (GroupE19.batchListSummedCostDominance19
      batch
      candOffMeasured
      (whiteBoxOfflineTicksUB20 sp b)
      caseCandMeasured
      (fun c => Closure19.costVecCandModelTicksUB19 b (incurredCost c))
      (caseNativeTicksLB20 sp b classify)
      caseNatMeasured
      hBatchPos
      hOffM
      hCandM
      hNatM
      hBatchModelDom).2
  exact ⟨hTiledExt.baseHardwareObligations.empiricalLayerTagged,
    hTiledExt.tiledGemmRatioCalibrated, hMeasuredDom⟩

/-! ### Chebyshev-Discharged Batch Amortization Bridge & Concrete 16-Case Synthetic Witness -/

/-- Bridges empirical/batch second-moment Chebyshev breach bound directly into batch amortization:
    when `countFallback * (radius + 1)^2 <= m2BatchSum` and `countHold = 0` (or bounded `holdCount`),
    sufficient `(radius + 1)^2`-scaled gross primary saving automatically discharges
    `hBatchAmortizesAll` without directly assuming `countFallback` is small. -/
theorem chebyshevDischargesBatchAmortization20 {Case : Type}
    (classify : Case → CompiledBatchCaseKind20)
    (batch : List Case)
    (radius m2BatchSum offlineTicks fbPen holdPen perGain : Nat)
    (hChebCount :
      countCompiledKind20 classify .fallbackFullRescue batch *
        ((radius + 1) * (radius + 1)) ≤ m2BatchSum)
    (hScaledAmortized :
      ((radius + 1) * (radius + 1)) *
        (offlineTicks + countCompiledKind20 classify .lawfulHold batch * holdPen) +
      m2BatchSum * fbPen <
      ((radius + 1) * (radius + 1)) *
        (countCompiledKind20 classify .primaryInBox batch * perGain)) :
    offlineTicks +
      countCompiledKind20 classify .fallbackFullRescue batch * fbPen +
      countCompiledKind20 classify .lawfulHold batch * holdPen <
    countCompiledKind20 classify .primaryInBox batch * perGain := by
  let r1Sq := (radius + 1) * (radius + 1)
  have hR1Pos : 1 ≤ r1Sq := by
    change 1 ≤ (radius + 1) * (radius + 1)
    have h1 : 1 ≤ radius + 1 := by omega
    exact Nat.mul_le_mul h1 h1
  have hFbScaled :
      (countCompiledKind20 classify .fallbackFullRescue batch * r1Sq) * fbPen ≤
        m2BatchSum * fbPen :=
    Nat.mul_le_mul_right fbPen hChebCount
  have hSwap :
      (countCompiledKind20 classify .fallbackFullRescue batch * r1Sq) * fbPen =
        r1Sq * (countCompiledKind20 classify .fallbackFullRescue batch * fbPen) := by
    rw [Nat.mul_comm (countCompiledKind20 classify .fallbackFullRescue batch) r1Sq,
        Nat.mul_assoc r1Sq (countCompiledKind20 classify .fallbackFullRescue batch) fbPen]
  rw [hSwap] at hFbScaled
  have hLhsCombined :
      r1Sq * (offlineTicks +
        countCompiledKind20 classify .fallbackFullRescue batch * fbPen +
        countCompiledKind20 classify .lawfulHold batch * holdPen) =
      r1Sq * (offlineTicks + countCompiledKind20 classify .lawfulHold batch * holdPen) +
        r1Sq * (countCompiledKind20 classify .fallbackFullRescue batch * fbPen) := by
    have hReord :
        offlineTicks +
          countCompiledKind20 classify .fallbackFullRescue batch * fbPen +
          countCompiledKind20 classify .lawfulHold batch * holdPen =
        (offlineTicks + countCompiledKind20 classify .lawfulHold batch * holdPen) +
          countCompiledKind20 classify .fallbackFullRescue batch * fbPen := by
      omega
    rw [hReord, Nat.mul_add]
  change r1Sq * (offlineTicks + countCompiledKind20 classify .lawfulHold batch * holdPen) +
      m2BatchSum * fbPen <
    r1Sq * (countCompiledKind20 classify .primaryInBox batch * perGain) at hScaledAmortized
  have hProdLt :
      r1Sq * (offlineTicks +
        countCompiledKind20 classify .fallbackFullRescue batch * fbPen +
        countCompiledKind20 classify .lawfulHold batch * holdPen) <
      r1Sq * (countCompiledKind20 classify .primaryInBox batch * perGain) := by
    rw [hLhsCombined]
    omega
  exact mulLtCancelLeftPosNat20 hR1Pos hProdLt

/-! ### Concrete 16-Case Non-Vacuous Synthetic Compilation & Same-Batch Dominance Witness -/

/-- Synthetic 3-archetype case carrier for the 16-item batch witness (`14` in-box primary cases,
    `1` out-of-box heavy-tail fallback rescue case, `1` statutory lawful-hold case). -/
inductive WitnessCase20 where
  | primaryNominal
  | primaryTeacherErrCorrected
  | fallbackOutBox
  | statutoryHold
  deriving DecidableEq

private def witnessSpec20 : WhiteBoxCompiledCostSpec20 :=
  { numInputs               := 2
    stepsK                  := 2
    hiddenDim               := 2
    vocabTotal              := 256
    activeLegalRows         := 2
    fanInBits               := 1
    lnDimBits               := 1
    denseBodyMAC            := 16
    compiledBodyMAC         := 4
    denseWeightWords        := 16
    compiledWeightWords     := 4
    lnBlocks                := 1
    natBitWidth             := 16
    candBitWidth            := 16
    natWordBytes            := 2
    candWordBytes           := 2
    trunkDotRows            := 2
    roundCostCoeff          := 2
    lutCallsPerStep         := 1
    lutCostCoeff            := 4
    lutWords                := 8
    dagSlotMoveWords        := 8
    dagBoxCertOps           := 8
    guardBitOpsPerStep      := 32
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
    offlineCompileBitOps    := 10000
    offlineCompileBytes     := 200
    offlineCertOps          := 50
    buildPeakBytes          := 4096
    runLiveWords            := 64
    fastLiveWords           := 32 }

private def witnessBand20 : GroupE19.HardwareBand19 :=
  { natBitMin      := 1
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
    fastCapBytes   := 4096 }

private def witnessBox20 : Cell18.Box := ⟨-1024, 1024⟩

private def witnessTrunk20 : MultiDAG19 :=
  [ { parents := [], op := .inputSlot 0, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 },
    { parents := [], op := .inputSlot 1, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 } ]

private def witnessActiveRows20 : List (Int × List Int) :=
  [(0, [3, -1]), (1, [-2, 4])]

private def witnessCompiledDAG20 : MultiDAG19 :=
  witnessTrunk20 ++ GroupE19.mkGrammarHeadNodes19 [0, 1] 1 witnessBox20 witnessActiveRows20

private def witnessBatch20 : List WitnessCase20 :=
  [ .primaryNominal, .primaryNominal, .primaryNominal, .primaryNominal,
    .primaryNominal, .primaryNominal, .primaryNominal, .primaryNominal,
    .primaryNominal, .primaryNominal, .primaryNominal, .primaryNominal,
    .primaryNominal, .primaryTeacherErrCorrected,
    .fallbackOutBox, .statutoryHold ]

private def witnessClassify20 : WitnessCase20 → CompiledBatchCaseKind20
  | .primaryNominal             => .primaryInBox
  | .primaryTeacherErrCorrected => .primaryInBox
  | .fallbackOutBox             => .fallbackFullRescue
  | .statutoryHold              => .lawfulHold

private def witnessInputs20 : WitnessCase20 → Array Int
  | .primaryNominal             => #[10, -5]
  | .primaryTeacherErrCorrected => #[10, -5]
  | .fallbackOutBox             => #[5000, -5]
  | .statutoryHold              => #[0, 0]

private def witnessIncurredCost20 : WitnessCase20 → CostVec19
  | .primaryNominal             => primaryCompiledCaseCostUB20 witnessSpec20
  | .primaryTeacherErrCorrected => primaryCompiledCaseCostUB20 witnessSpec20
  | .fallbackOutBox             => fallbackFullRescueCaseCostUB20 witnessSpec20
  | .statutoryHold              => witnessSpec20.holdInspectionCost

private def witnessTeacherOk20 : WitnessCase20 → Bool
  | .primaryNominal             => true
  | .primaryTeacherErrCorrected => false
  | .fallbackOutBox             => true
  | .statutoryHold              => false

private def witnessStudentOk20 : WitnessCase20 → Bool
  | .primaryNominal             => true
  | .primaryTeacherErrCorrected => true
  | .fallbackOutBox             => true
  | .statutoryHold              => false

/-- **Non-Vacuous Concrete 16-Case White-Box Compiled Witness
    (`compiledControlledResourceDominanceWitness20`)**:
    Explicitly tagged with `GroupE19.SyntheticModelTag19.syntheticModelWitness` (strictly proving
    simultaneous premise compatibility, never impersonating live workload or silicon telemetry):
    - `14` primary cases run `evalMultiArrayChecked19 witnessCompiledDAG20 #[10, -5] = some outArr`
      (`outArr.toList = [10, -5, 35, -39]`), including `1` case where the guarded student corrects
      an imperfect teacher error so `teacherSuccess = 14 < 15 = studentSuccess`;
    - `1` heavy-tail case `#[5000, -5]` triggers `evalMultiArrayChecked19 = none` and pays full
      256-row `fallbackFullRescueCaseCostUB20`;
    - `1` undetermined case holds lawfully (`statutoryHold`);
    - Total 16-case batch model cost (offline compile + all 16 cases) is strictly smaller than
      native teacher batch lower bound (`whiteBoxOfflineTicksUB20 + \sum candUB < \sum natLB`). -/
theorem compiledControlledResourceDominanceWitness20 :
    ∃ (tag : GroupE19.SyntheticModelTag19),
      tag = .syntheticModelWitness ∧
      evalMultiArrayChecked19 witnessCompiledDAG20 #[5000, -5] = none ∧
      countTrueTaskSuccess20 witnessTeacherOk20 witnessBatch20 = 14 ∧
      countTrueTaskSuccess20 witnessStudentOk20 witnessBatch20 = 15 ∧
      countTrueTaskSuccess20 witnessTeacherOk20 witnessBatch20 <
        countTrueTaskSuccess20 witnessStudentOk20 witnessBatch20 ∧
      whiteBoxOfflineTicksUB20 witnessSpec20 witnessBand20 +
        GroupE19.batchCaseCostSum19
          (fun c => Closure19.costVecCandModelTicksUB19 witnessBand20 (witnessIncurredCost20 c))
          witnessBatch20 <
        GroupE19.batchCaseCostSum19
          (caseNativeTicksLB20 witnessSpec20 witnessBand20 witnessClassify20)
          witnessBatch20 := by
  have hListOk : evalMultiChecked19 witnessCompiledDAG20 [10, -5] = some [10, -5, 35, -39] := rfl
  have hListNone : evalMultiChecked19 witnessCompiledDAG20 [5000, -5] = none := rfl
  have hArrOk : ∃ outGood : Array Int,
      evalMultiArrayChecked19 witnessCompiledDAG20 #[10, -5] = some outGood := by
    have hBr := evalMultiArrayChecked19_toList_eq witnessCompiledDAG20 #[10, -5]
    cases hRun : evalMultiArrayChecked19 witnessCompiledDAG20 #[10, -5] with
    | none =>
      rw [hRun] at hBr
      change none = evalMultiChecked19 witnessCompiledDAG20 [10, -5] at hBr
      rw [hListOk] at hBr
      contradiction
    | some outGood =>
      exact ⟨outGood, rfl⟩
  have hArrOutBox : evalMultiArrayChecked19 witnessCompiledDAG20 #[5000, -5] = none := by
    have hBr := evalMultiArrayChecked19_toList_eq witnessCompiledDAG20 #[5000, -5]
    cases hRun : evalMultiArrayChecked19 witnessCompiledDAG20 #[5000, -5] with
    | none => rfl
    | some outBad =>
      rw [hRun] at hBr
      change some outBad.toList = evalMultiChecked19 witnessCompiledDAG20 [5000, -5] at hBr
      rw [hListNone] at hBr
      contradiction
  rcases hArrOk with ⟨outGood, hSomeGood⟩
  have hFit : GroupE19.DAGWeightsAndBoxesFitBitWidth19 16 1 witnessCompiledDAG20 = true := rfl
  have hDom := compiledControlledSameBatchResourceDominance20
    witnessSpec20 witnessBand20 witnessTrunk20 [0, 1] 1 witnessBox20 witnessActiveRows20
    witnessBatch20 witnessClassify20 witnessInputs20 (fun _ => outGood)
    witnessIncurredCost20 witnessTeacherOk20 witnessStudentOk20
    1 1 150000 1400000 100 65536
    (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide) (by decide)
    hFit
    (by
      dsimp only [GroupE19.TrunkFitsGrammarArch19]
      decide)
    rfl rfl
    (by
      intro r hr
      rcases List.mem_cons.mp hr with rfl | htl
      · rfl
      · rcases List.mem_cons.mp htl with rfl | hnil
        · rfl
        · cases hnil)
    (by decide) (by decide) (by decide) (by decide)
    (by decide) (by decide) (by decide) (by decide)
    (by dsimp only; decide)
    (by decide)
    (by decide)
    (by
      intro c _ hK
      cases c with
      | primaryNominal =>
        exact ⟨rfl, hSomeGood, leCostVec19_refl _, rfl⟩
      | primaryTeacherErrCorrected =>
        exact ⟨rfl, hSomeGood, leCostVec19_refl _, rfl⟩
      | fallbackOutBox =>
        cases hK
      | statutoryHold =>
        cases hK)
    (by
      intro c _ hK
      cases c with
      | primaryNominal => cases hK
      | primaryTeacherErrCorrected => cases hK
      | fallbackOutBox => exact ⟨leCostVec19_refl _, rfl⟩
      | statutoryHold => cases hK)
    (by
      intro c _ hK
      cases c with
      | primaryNominal => cases hK
      | primaryTeacherErrCorrected => cases hK
      | fallbackOutBox => cases hK
      | statutoryHold => exact ⟨leCostVec19_refl _, fun h => h⟩)
    (by decide)
    (by decide)
    (by decide)
    (by decide)
  exact ⟨.syntheticModelWitness, rfl, hArrOutBox, by decide, by decide, by decide,
    hDom.2.2.2.2.2.2.2.2.2.2.2.1⟩

end GeneralizationCost20
