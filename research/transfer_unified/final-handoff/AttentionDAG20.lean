import Closure19

namespace AttentionDAG20
open LegalAnonymizer.Spec.DistillationBound
open Spine19

/-! ## 0. Pure-Init Arithmetic, `Interval.up` Monotonicity & DAG Composition Helpers -/

def maxInt20 (a b : Int) : Int :=
  if a ≤ b then b else a

private theorem decide_true20 {P : Prop} [Decidable P] (h : P) : decide P = true :=
  decide_eq_true_eq.mpr h

private theorem decide_false20 {P : Prop} [Decidable P] (h : ¬ P) : decide P = false := by
  cases hD : decide P with
  | false => rfl
  | true => exact False.elim (h (of_decide_eq_true hD))

private theorem list_map_append20 {α β : Type} (f : α → β) (xs ys : List α) :
    (xs ++ ys).map f = xs.map f ++ ys.map f := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.cons_append, List.map_cons, ih]

private theorem le_maxInt_left20 (a b : Int) : a ≤ maxInt20 a b := by
  unfold maxInt20
  split <;> omega

private theorem le_maxInt_right20 (a b : Int) : b ≤ maxInt20 a b := by
  unfold maxInt20
  split <;> omega

private theorem iabs_eq_of_nonneg20 {x : Int} (hx : 0 ≤ x) : iabs x = x := by
  unfold iabs
  split <;> omega

private theorem iabs_sub_le20 (a b : Int) : iabs (a - b) ≤ iabs a + iabs b := by
  have h1 := iabs_add_le a (-b)
  have hneg : iabs (-b) = iabs b := by
    unfold iabs
    split <;> split <;> omega
  rw [hneg] at h1
  have hsub : a - b = a + -b := by omega
  rw [hsub]
  exact h1

private theorem ediv_mono_pos20 {a b d : Int} (hd : 0 < d) (hab : a ≤ b) :
    a / d ≤ b / d := by
  have eqA := Int.emod_add_mul_ediv a d
  have eqB := Int.emod_add_mul_ediv b d
  have loA := Int.emod_nonneg a (by omega : d ≠ 0)
  have hiB := Int.emod_lt_of_pos b hd
  by_cases hle : a / d ≤ b / d
  · exact hle
  · have hgt : b / d + 1 ≤ a / d := by omega
    have hmul := Int.mul_le_mul_of_nonneg_left hgt (by omega : 0 ≤ d)
    rw [Int.mul_add, Int.mul_one] at hmul
    omega

private theorem interval_up_mono20 {r1 r2 d : Int} (hd : 0 < d) (hle : r1 ≤ r2) :
    Interval.up r1 d ≤ Interval.up r2 d := by
  unfold Interval.up
  exact ediv_mono_pos20 hd (by omega)

private theorem interval_up_nonneg20 {r d : Int} (hd : 0 < d) (hr : 0 ≤ r) :
    0 ≤ Interval.up r d := by
  have h0 : Interval.up 0 d = 0 := by
    unfold Interval.up
    have eq0 := Int.emod_add_mul_ediv (d - 1) d
    have lo0 := Int.emod_nonneg (d - 1) (by omega : d ≠ 0)
    have hi0 := Int.emod_lt_of_pos (d - 1) hd
    by_cases hqNeg : (d - 1) / d ≤ -1
    · have hm := Int.mul_le_mul_of_nonneg_left hqNeg (by omega : 0 ≤ d)
      rw [Int.mul_neg, Int.mul_one] at hm
      omega
    · by_cases hqPos : 1 ≤ (d - 1) / d
      · have hm := Int.mul_le_mul_of_nonneg_left hqPos (by omega : 0 ≤ d)
        rw [Int.mul_one] at hm
        omega
      · omega
  have hm := interval_up_mono20 hd hr
  rw [h0] at hm
  exact hm

private theorem nearest_nonneg20 {d x : Int} (hd : 0 < d) (hx : 0 ≤ x) :
    0 ≤ Delta.nearest d x := by
  have hgap := (iabs_le_iff _ _).mp (Interval.halfUnit d x hd)
  have hd2 : d / 2 < d := by
    have eqD := Int.emod_add_mul_ediv d 2
    have loD := Int.emod_nonneg d (by omega : (2 : Int) ≠ 0)
    omega
  by_cases hnn : 0 ≤ Delta.nearest d x
  · exact hnn
  · have hneg : Delta.nearest d x ≤ -1 := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hneg (by omega : 0 ≤ d)
    rw [Int.mul_neg, Int.mul_one] at hm
    omega

private theorem nearest_le_of_mul_le20 {d x b : Int} (hd : 0 < d) (hx : x ≤ d * b) :
    Delta.nearest d x ≤ b := by
  have hgap := (iabs_le_iff _ _).mp (Interval.halfUnit d x hd)
  have hd2 : d / 2 < d := by
    have eqD := Int.emod_add_mul_ediv d 2
    have loD := Int.emod_nonneg d (by omega : (2 : Int) ≠ 0)
    omega
  by_cases hle : Delta.nearest d x ≤ b
  · exact hle
  · have hgt : b + 1 ≤ Delta.nearest d x := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hgt (by omega : 0 ≤ d)
    rw [Int.mul_add, Int.mul_one] at hm
    omega

private theorem nearest_ge_of_mul_le20 {d x b : Int} (hd : 0 < d) (hx : d * b ≤ x) :
    b ≤ Delta.nearest d x := by
  have hgap := (iabs_le_iff _ _).mp (Interval.halfUnit d x hd)
  have hd2 : d / 2 < d := by
    have eqD := Int.emod_add_mul_ediv d 2
    have loD := Int.emod_nonneg d (by omega : (2 : Int) ≠ 0)
    omega
  by_cases hge : b ≤ Delta.nearest d x
  · exact hge
  · have hlt : Delta.nearest d x ≤ b - 1 := by omega
    have hm := Int.mul_le_mul_of_nonneg_left hlt (by omega : 0 ≤ d)
    rw [Int.mul_sub, Int.mul_one] at hm
    omega

private theorem nearest_iabs_le20 {d x b : Int} (hd : 0 < d)
    (hx : iabs x ≤ d * b) :
    iabs (Delta.nearest d x) ≤ b := by
  have hxb := (iabs_le_iff _ _).mp hx
  have hhi := nearest_le_of_mul_le20 hd hxb.2
  have hlo : -b ≤ Delta.nearest d x := by
    apply nearest_ge_of_mul_le20 hd
    rw [Int.mul_neg]
    exact hxb.1
  exact (iabs_le_iff _ _).mpr ⟨hlo, hhi⟩

private theorem mem_map_of_mem20 {α β : Type} (f : α → β) {x : α} {xs : List α}
    (h : x ∈ xs) : f x ∈ xs.map f := by
  induction xs with
  | nil =>
    cases h
  | cons y rest ih =>
    simp only [List.map_cons]
    rcases List.mem_cons.mp h with rfl | htail
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem (f y) (ih htail)

private theorem of_mem_map20 {α β : Type} (f : α → β) {y : β} {xs : List α}
    (h : y ∈ xs.map f) : ∃ x ∈ xs, f x = y := by
  induction xs with
  | nil =>
    simp at h
  | cons x rest ih =>
    simp only [List.map_cons] at h
    rcases List.mem_cons.mp h with rfl | htail
    · exact ⟨x, List.mem_cons_self, rfl⟩
    · obtain ⟨z, hz, hfz⟩ := ih htail
      exact ⟨z, List.mem_cons_of_mem x hz, hfz⟩

private theorem getElem?_append_left20 {α : Type} (xs ys : List α) :
    ∀ {i : Nat}, i < xs.length → (xs ++ ys)[i]? = xs[i]? := by
  induction xs with
  | nil =>
    intro i hi
    simp at hi
  | cons _ rest ih =>
    intro i hi
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.length_cons] at hi
      exact ih (by omega)

private theorem getElem?_append_right20 {α : Type} (xs ys : List α) :
    ∀ (k : Nat), (xs ++ ys)[xs.length + k]? = ys[k]? := by
  induction xs with
  | nil =>
    intro k
    simp
  | cons _ rest ih =>
    intro k
    simp only [List.length_cons, List.cons_append]
    rw [show rest.length + 1 + k = (rest.length + k) + 1 by omega]
    exact ih k

private theorem getElem?_append_at20 {α : Type} (xs : List α) (y : α) (ys : List α) :
    (xs ++ y :: ys)[xs.length]? = some y := by
  have h := getElem?_append_right20 xs (y :: ys) 0
  rw [Nat.add_zero] at h
  exact h

private theorem wellFormedDAGFrom19_append20 (numInputs base : Nat) (g1 g2 : MultiDAG19) :
    wellFormedDAGFrom19 numInputs base (g1 ++ g2) =
      (wellFormedDAGFrom19 numInputs base g1 &&
       wellFormedDAGFrom19 numInputs (base + g1.length) g2) := by
  induction g1 generalizing base with
  | nil =>
    simp [wellFormedDAGFrom19]
  | cons node rest ih =>
    simp only [List.cons_append, List.length_cons, wellFormedDAGFrom19, ih (base + 1)]
    rw [show base + (rest.length + 1) = (base + 1) + rest.length by omega]
    cases WellFormedNode19 numInputs base node <;> simp

private theorem map_getD_prefix_eq20 (inputs : List Int) (sub : MultiDAG19) (acc : List Int)
    (ps : List Nat) (hLt : ∀ p ∈ ps, p < acc.length) :
    ps.map (fun p => ((evalMultiLoop19 inputs sub acc)[p]?).getD 0) =
      ps.map (fun p => (acc[p]?).getD 0) := by
  induction ps with
  | nil => rfl
  | cons p rest ih =>
    have hp : p < acc.length := hLt p List.mem_cons_self
    have hpref := evalMultiLoop19_prefix inputs sub acc hp
    have htail := ih (fun q hq => hLt q (List.mem_cons_of_mem p hq))
    simp only [List.map_cons, hpref, htail]

/-! ## 1. Shifted-Softmax Reference Semantics, Constructive PWL Exponential & Positive Denominator -/

/-- Left-fold maximum accumulator matching the exact 3-node ReLU-maximum DAG gadget
    `cur + ReLU(s - cur)`. -/
def listMaxAux20 : Int → List Int → Int
  | cur, [] => cur
  | cur, s :: rest => listMaxAux20 (if cur ≤ s then s else cur) rest

/-- Total row-maximum over a non-empty list of visible attention scores (`0` on empty list). -/
def listMaxNonEmpty20 : List Int → Int
  | [] => 0
  | s :: rest => listMaxAux20 s rest

theorem reluMaxStep20_eq (cur s : Int) :
    cur + Program.act true (s - cur) = (if cur ≤ s then s else cur) := by
  simp only [Program.act, Controlled.relu, ↓reduceIte]
  split <;> split <;> omega

private theorem listMaxAux20_ge_cur (cur : Int) (xs : List Int) :
    cur ≤ listMaxAux20 cur xs := by
  induction xs generalizing cur with
  | nil =>
    exact Int.le_refl cur
  | cons s rest ih =>
    simp only [listMaxAux20]
    have hstep : cur ≤ (if cur ≤ s then s else cur) := by
      split <;> omega
    exact Int.le_trans hstep (ih (if cur ≤ s then s else cur))

private theorem listMaxAux20_ge_mem (cur : Int) (xs : List Int) :
    ∀ s ∈ xs, s ≤ listMaxAux20 cur xs := by
  induction xs generalizing cur with
  | nil =>
    intro _ hm
    cases hm
  | cons x rest ih =>
    intro s hs
    simp only [listMaxAux20]
    rcases List.mem_cons.mp hs with rfl | htail
    · have hx : s ≤ (if cur ≤ s then s else cur) := by
        split <;> omega
      exact Int.le_trans hx (listMaxAux20_ge_cur (if cur ≤ s then s else cur) rest)
    · exact ih (if cur ≤ x then x else cur) s htail

theorem listMaxNonEmpty20_ge_all {vis : List Int} :
    ∀ s ∈ vis, s ≤ listMaxNonEmpty20 vis := by
  cases vis with
  | nil =>
    intro _ hm
    cases hm
  | cons s0 rest =>
    intro s hs
    simp only [listMaxNonEmpty20]
    rcases List.mem_cons.mp hs with rfl | htail
    · exact listMaxAux20_ge_cur s rest
    · exact listMaxAux20_ge_mem s0 rest s htail

private theorem listMaxAux20_mem (cur : Int) (xs : List Int) :
    listMaxAux20 cur xs = cur ∨ listMaxAux20 cur xs ∈ xs := by
  induction xs generalizing cur with
  | nil =>
    exact Or.inl rfl
  | cons x rest ih =>
    simp only [listMaxAux20]
    rcases ih (if cur ≤ x then x else cur) with hEq | hIn
    · rw [hEq]
      by_cases hle : cur ≤ x
      · rw [if_pos hle]
        exact Or.inr List.mem_cons_self
      · rw [if_neg hle]
        exact Or.inl rfl
    · exact Or.inr (List.mem_cons_of_mem x hIn)

theorem listMaxNonEmpty20_mem {vis : List Int} (hNe : vis ≠ []) :
    listMaxNonEmpty20 vis ∈ vis := by
  cases vis with
  | nil =>
    exact False.elim (hNe rfl)
  | cons s0 rest =>
    simp only [listMaxNonEmpty20]
    rcases listMaxAux20_mem s0 rest with hEq | hIn
    · rw [hEq]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem s0 hIn

private theorem listMaxAux20_lipschitz {E : Int} {xs ys : List Int}
    (hClose : VecClose19 E xs ys) :
    ∀ (curX curY : Int), iabs (curX - curY) ≤ E →
      iabs (listMaxAux20 curX xs - listMaxAux20 curY ys) ≤ E := by
  induction hClose with
  | nil =>
    intro curX curY hcur
    exact hcur
  | @cons x y _ _ hxy _ ih =>
    intro curX curY hcur
    simp only [listMaxAux20]
    apply ih
    have hc := (iabs_le_iff _ _).mp hcur
    have hx := (iabs_le_iff _ _).mp hxy
    apply (iabs_le_iff _ _).mpr
    split <;> split <;> omega

theorem listMaxNonEmpty20_lipschitz {xs ys : List Int} {E : Int}
    (hNe : xs ≠ []) (hClose : VecClose19 E xs ys) :
    iabs (listMaxNonEmpty20 xs - listMaxNonEmpty20 ys) ≤ E := by
  cases hClose with
  | nil =>
    exact False.elim (hNe rfl)
  | @cons x y _ _ hxy htail =>
    simp only [listMaxNonEmpty20]
    exact listMaxAux20_lipschitz htail x y hxy

private theorem listSumInt_nonneg20 (xs : List Int) (h : ∀ x ∈ xs, 0 ≤ x) :
    0 ≤ listSumInt xs := by
  induction xs with
  | nil =>
    simp [listSumInt]
  | cons x rest ih =>
    simp only [listSumInt_cons]
    have hx := h x List.mem_cons_self
    have hr := ih (fun y hy => h y (List.mem_cons_of_mem x hy))
    omega

private theorem mem_le_listSumInt_of_nonneg20 {x : Int} {xs : List Int}
    (hMem : x ∈ xs) (hNonneg : ∀ y ∈ xs, 0 ≤ y) :
    x ≤ listSumInt xs := by
  induction xs with
  | nil =>
    cases hMem
  | cons hd tl ih =>
    simp only [listSumInt_cons]
    rcases List.mem_cons.mp hMem with rfl | htail
    · have htl := listSumInt_nonneg20 tl (fun y hy => hNonneg y (List.mem_cons_of_mem x hy))
      omega
    · have hhd := hNonneg hd List.mem_cons_self
      have hrec := ih htail (fun y hy => hNonneg y (List.mem_cons_of_mem hd hy))
      omega

private theorem listSumInt_le_len_mul20 (xs : List Int) (b : Int)
    (hAll : ∀ x ∈ xs, x ≤ b) :
    listSumInt xs ≤ (xs.length : Int) * b := by
  induction xs with
  | nil =>
    simp [listSumInt]
  | cons x rest ih =>
    simp only [listSumInt_cons, List.length_cons]
    have hx := hAll x List.mem_cons_self
    have hr := ih (fun y hy => hAll y (List.mem_cons_of_mem x hy))
    have hcast : ((rest.length + 1 : Nat) : Int) = (rest.length : Int) + 1 := by omega
    rw [hcast, Int.add_mul, Int.one_mul]
    omega

/-- Core Invariant Theorem: on any non-empty visible mask `vis ≠ []`, row-maximum shift
    `s - listMaxNonEmpty20 vis ≤ 0` attains `0` at an active key `sStar ∈ vis`, forcing the
    shifted-exponential denominator `zHat` to satisfy `zHat ≥ expScale ≥ 1` unconditionally
    (eliminating `0 / 0` singularity without assuming any external denominator floor) and
    matching `MultiOp19.layerNorm 1 expScale 1 0` without floor distortion. -/
theorem shiftedSoftmaxDenominatorStrictlyPositive20
    (vis : List Int) (expScale : Nat) (expHat : Int → Int)
    (hNe : vis ≠ [])
    (hScale : 1 ≤ expScale)
    (hNonneg : ∀ z : Int, z ≤ 0 → 0 ≤ expHat z)
    (hZero : (expScale : Int) ≤ expHat 0) :
    let sMax := listMaxNonEmpty20 vis
    let weights := vis.map (fun s => expHat (s - sMax))
    let zHat := listSumInt weights
    (∀ s ∈ vis, s - sMax ≤ 0) ∧
    (∃ sStar ∈ vis, sStar - sMax = 0) ∧
    (∀ w ∈ weights, 0 ≤ w) ∧
    (1 ≤ (expScale : Int) ∧ (expScale : Int) ≤ zHat ∧ 0 < zHat) ∧
    (∀ num : Int,
      layerNormDenom19 1 expScale [num, zHat] = zHat ∧
      evalMultiOp19 [] (.layerNorm 1 expScale 1 0) [num, zHat] = Delta.nearest zHat num) := by
  let sMax := listMaxNonEmpty20 vis
  have hShiftLe : ∀ s ∈ vis, s - sMax ≤ 0 := by
    intro s hs
    have hle := listMaxNonEmpty20_ge_all s hs
    dsimp only [sMax]
    omega
  have hMaxMem : sMax ∈ vis := listMaxNonEmpty20_mem hNe
  have hWeightsNonneg : ∀ w ∈ vis.map (fun s => expHat (s - sMax)), 0 ≤ w := by
    intro w hw
    obtain ⟨s, hs, hfs⟩ := of_mem_map20 (fun s => expHat (s - sMax)) hw
    rw [← hfs]
    exact hNonneg (s - sMax) (hShiftLe s hs)
  have hPeakMem : expHat 0 ∈ vis.map (fun s => expHat (s - sMax)) := by
    have hm : expHat (sMax - sMax) ∈ vis.map (fun s => expHat (s - sMax)) :=
      mem_map_of_mem20 (fun s => expHat (s - sMax)) hMaxMem
    rw [Int.sub_self] at hm
    exact hm
  have hPeakLeSum : expHat 0 ≤ listSumInt (vis.map (fun s => expHat (s - sMax))) :=
    mem_le_listSumInt_of_nonneg20 hPeakMem hWeightsNonneg
  let zHat := listSumInt (vis.map (fun s => expHat (s - sMax)))
  have hScaleLeZ : (expScale : Int) ≤ zHat := Int.le_trans hZero hPeakLeSum
  have hZPos : 0 < zHat := by omega
  refine ⟨hShiftLe, ⟨sMax, hMaxMem, Int.sub_self sMax⟩, hWeightsNonneg,
    ⟨by omega, hScaleLeZ, hZPos⟩, ?_⟩
  intro num
  have hScaleNe : expScale ≠ 0 := by omega
  have hEff : effScale19 expScale = (expScale : Int) := by
    unfold effScale19
    rw [if_neg hScaleNe]
  have hZAbs : iabs zHat = zHat := iabs_eq_of_nonneg20 (by omega)
  have hNotLt : ¬ (zHat < (expScale : Int)) := by omega
  have hDenEq : layerNormDenom19 1 expScale [num, zHat] = zHat := by
    unfold layerNormDenom19 layerNormRawMag19
    dsimp only
    rw [if_neg (by rw [hZAbs, hEff]; exact hNotLt), hZAbs, effScale19_one, Int.mul_one]
  refine ⟨hDenEq, ?_⟩
  unfold evalMultiOp19
  dsimp only
  rw [hDenEq, Int.one_mul, Int.zero_add]
  rfl

/-- Left endpoint `-R_exp = -(d_exp * mExp)` of the compact PWL exponential interval `[-R_exp, 0]`,
    where `d_exp = Cell18.den stepPred = stepPred + 1 ≥ 1`. -/
def expLeftEndpoint20 (stepPred mExp : Nat) : Int :=
  -(Cell18.den stepPred * (mExp : Int))

/-- Constructive PWL knot table for `exp` on `[-R_exp, 0]` derived directly from grid samples
    `expSample` at `a, a + d_exp, ..., 0`. -/
def compileExpKnots20 (stepPred mExp : Nat) (expSample : Int → Int) : Cell18.Knots :=
  let d := Cell18.den stepPred
  let a := expLeftEndpoint20 stepPred mExp
  Synth18.knots d a (expSample a) 0 (GroupC19.sampleTail19 expSample d a mExp)

/-- Constructive PWL bias `d_exp * expSample (-R_exp)` pairing with `compileExpKnots20`. -/
def compileExpBias20 (stepPred mExp : Nat) (expSample : Int → Int) : Int :=
  let d := Cell18.den stepPred
  let a := expLeftEndpoint20 stepPred mExp
  d * expSample a

/-- Direct PWL evaluator for shifted exponential nodes `.pwlUnary (stepPred + 1) bias knots`. -/
def evalExpPWL20 (stepPred mExp : Nat) (expSample : Int → Int) (u : Int) : Int :=
  evalPWL19 (stepPred + 1) (compileExpBias20 stepPred mExp expSample)
    (compileExpKnots20 stepPred mExp expSample) u

/-- Concrete self-contained integer decaying exponential sample generator on `(-∞, 0]`
    with exact peak `expScale` at `0` and exact `0` tail at/below `tailCutoff` (`tailCutoff < 0`),
    for direct white-box instantiation without external floating-point tables. -/
def concreteDecayingExpSample20 (expScale tau : Nat) (tailCutoff z : Int) : Int :=
  if 0 ≤ z then
    (expScale : Int)
  else if z ≤ tailCutoff then
    0
  else
    let tPos : Int := if tau = 0 then 1 else (tau : Int)
    Delta.nearest (tPos - z) ((expScale : Int) * tPos)

theorem concreteDecayingExpSample20_spec (expScale tau : Nat) (tailCutoff : Int)
    (hScale : 1 ≤ expScale) (hCut : tailCutoff < 0) :
    concreteDecayingExpSample20 expScale tau tailCutoff 0 = (expScale : Int) ∧
    concreteDecayingExpSample20 expScale tau tailCutoff tailCutoff = 0 ∧
    (∀ z : Int, z ≤ 0 →
      0 ≤ concreteDecayingExpSample20 expScale tau tailCutoff z ∧
      concreteDecayingExpSample20 expScale tau tailCutoff z ≤ (expScale : Int)) ∧
    1 ≤ concreteDecayingExpSample20 expScale tau tailCutoff 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · unfold concreteDecayingExpSample20
    rw [if_pos (Int.le_refl 0)]
  · unfold concreteDecayingExpSample20
    rw [if_neg (by omega : ¬ (0 ≤ tailCutoff)), if_pos (Int.le_refl tailCutoff)]
  · intro z hz
    unfold concreteDecayingExpSample20
    by_cases hz0 : 0 ≤ z
    · rw [if_pos hz0]
      omega
    · rw [if_neg hz0]
      by_cases hzt : z ≤ tailCutoff
      · rw [if_pos hzt]
        omega
      · rw [if_neg hzt]
        dsimp only
        let tPos : Int := if tau = 0 then 1 else (tau : Int)
        have htPos : 1 ≤ tPos := by
          dsimp only [tPos]
          split <;> omega
        have hDenPos : 0 < tPos - z := by omega
        have hNumNonneg : 0 ≤ (expScale : Int) * tPos :=
          Int.mul_nonneg (by omega) (by omega)
        have hLo := nearest_nonneg20 hDenPos hNumNonneg
        have hMulLe : (expScale : Int) * tPos ≤ (tPos - z) * (expScale : Int) := by
          rw [Int.mul_comm (tPos - z) (expScale : Int)]
          exact Int.mul_le_mul_of_nonneg_left (by omega : tPos ≤ tPos - z) (by omega : 0 ≤ (expScale : Int))
        have hHi := nearest_le_of_mul_le20 hDenPos hMulLe
        exact ⟨hLo, hHi⟩
  · unfold concreteDecayingExpSample20
    rw [if_pos (Int.le_refl 0)]
    omega

private theorem synthLast_sampleTail20 (fSample : Int → Int) (d : Int) :
    ∀ (m : Nat) (a : Int),
      Synth18.last (fSample a) (GroupC19.sampleTail19 fSample d a m) =
        fSample (Synth18.node d a m)
  | 0, _ => rfl
  | m + 1, a => by
    simp only [GroupC19.sampleTail19, Synth18.last, Synth18.node]
    exact synthLast_sampleTail20 fSample d m (a + d)
private theorem sampleTail19_length20 (fSample : Int → Int) (d : Int) :
    ∀ (m : Nat) (xCur : Int), (GroupC19.sampleTail19 fSample d xCur m).length = m
  | 0, _ => rfl
  | m + 1, xCur => by
    simp only [GroupC19.sampleTail19, List.length_cons,
      sampleTail19_length20 fSample d m (xCur + d)]

private theorem synth18_node_eq20 (d a : Int) (k : Nat) :
    Synth18.node d a k = a + d * (k : Int) := by
  induction k generalizing a with
  | zero =>
    simp [Synth18.node]
  | succ k ih =>
    rw [Synth18.node, ih (a + d)]
    have hcast : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hcast, Int.mul_add, Int.mul_one]
    omega

private theorem synth18_knots_inactive_left20 (d a z p u : Int) (ys : List Int)
    (hd : 0 < d) (hu : u ≤ a) :
    Cell18.pieces u (Synth18.knots d a z p ys) = 0 := by
  induction ys generalizing a z p with
  | nil => rfl
  | cons y rest ih =>
    have hstop : Program.act true (u - a) = 0 := by
      simp only [Program.act, Controlled.relu, ↓reduceIte]
      split <;> omega
    rw [Synth18.knots, Cell18.pieces, hstop, Int.mul_zero, Int.zero_add]
    exact ih (a + d) y (y - z) (by omega)

private theorem evalExpPWL20_eq_spline_run20 (stepPred mExp : Nat) (expSample : Int → Int)
    (u : Int) :
    evalExpPWL20 stepPred mExp expSample u =
      Cell18.run u 0 (GroupC19.compileConstructiveSpline19 stepPred
        (expLeftEndpoint20 stepPred mExp) mExp expSample) := by
  unfold evalExpPWL20 compileExpBias20 compileExpKnots20 GroupC19.compileConstructiveSpline19
  rw [evalPWL19_eq_cell18_run]
  rfl

private theorem split_sampleTail20_cell (fSample : Int → Int) (d : Int) :
    ∀ (m j : Nat) (a : Int), j < m →
      ∃ (l : List Int) (yNext : Int) (tail : List Int),
        GroupC19.sampleTail19 fSample d a m = l ++ yNext :: tail ∧
        l.length = j ∧
        Synth18.last (fSample a) l = fSample (Synth18.node d a j) ∧
        yNext = fSample (Synth18.node d a j + d)
  | 0, _, _, hj => by omega
  | m + 1, 0, a, _ =>
    ⟨[], fSample (a + d), GroupC19.sampleTail19 fSample d (a + d) m, rfl, rfl, rfl, rfl⟩
  | m + 1, j + 1, a, hj => by
    obtain ⟨l, yNext, tail, hEq, hLen, hLast, hNext⟩ :=
      split_sampleTail20_cell fSample d m j (a + d) (by omega)
    refine ⟨fSample (a + d) :: l, yNext, tail, ?_, ?_, ?_, ?_⟩
    · simp only [GroupC19.sampleTail19, List.cons_append, hEq]
    · simp only [List.length_cons, hLen]
    · simpa only [Synth18.last, Synth18.node] using hLast
    · have hNode : Synth18.node d (a + d) j = Synth18.node d a (j + 1) := rfl
      rw [← hNode]
      exact hNext

private theorem locate_in_exp_grid20 (stepPred mExp : Nat) (u : Int)
    (hLo : expLeftEndpoint20 stepPred mExp < u) (hHi : u ≤ 0) :
    let d := Cell18.den stepPred
    let a := expLeftEndpoint20 stepPred mExp
    ∃ (j : Nat) (t : Int),
      j < mExp ∧ 0 ≤ t ∧ t ≤ d ∧ u = Synth18.node d a j + t := by
  let d := Cell18.den stepPred
  let a := expLeftEndpoint20 stepPred mExp
  have hdPos : 0 < d := by unfold d Cell18.den; omega
  have hmPos : 0 < mExp := by
    by_cases hm0 : mExp = 0
    · subst hm0
      dsimp only [a, expLeftEndpoint20] at hLo
      rw [Int.mul_zero] at hLo
      omega
    · omega
  let diff := u - a - 1
  have hDiffNonneg : 0 ≤ diff := by dsimp only [diff]; omega
  let q := diff / d
  let r := diff % d
  have hDiv := Int.emod_add_mul_ediv diff d
  have hrLo := Int.emod_nonneg diff (by omega : d ≠ 0)
  have hrHi := Int.emod_lt_of_pos diff hdPos
  have hqNonneg : 0 ≤ q := by
    by_cases hq : 0 ≤ q
    · exact hq
    · have hqNeg : q ≤ -1 := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hqNeg (by omega : 0 ≤ d)
      rw [Int.mul_neg, Int.mul_one] at hm
      dsimp only [q] at hm
      omega
  have haEq : a + d * (mExp : Int) = 0 := by
    dsimp only [a, d, expLeftEndpoint20]
    omega
  have hDiffLt : diff < d * (mExp : Int) := by
    dsimp only [diff]
    omega
  have hqLtM : q < (mExp : Int) := by
    by_cases hlt : q < (mExp : Int)
    · exact hlt
    · have hge : (mExp : Int) ≤ q := by omega
      have hm := Int.mul_le_mul_of_nonneg_left hge (by omega : 0 ≤ d)
      dsimp only [q] at hm
      omega
  let j := q.toNat
  have hjCast : (j : Int) = q := by dsimp only [j]; omega
  have hjLt : j < mExp := by omega
  let t := r + 1
  refine ⟨j, t, hjLt, by dsimp only [t]; omega, by dsimp only [t]; omega, ?_⟩
  rw [synth18_node_eq20 d a j, hjCast]
  dsimp only [t, q, r, diff] at hDiv ⊢
  omega

/-- Constructive PWL exponential range, tail clamping, and peak calibration theorem:
    `evalExpPWL20` uses exactly `mExp` knots, clamps flat to `expSample (-R_exp)` on all
    `u ≤ -R_exp`, stays inside `[0, expScale]` across all `u ≤ 0`, hits `expScale` exactly at `0`,
    and guarantees `expScale ≤ zHat ≤ |vis| * expScale` for every non-empty visible row. -/
theorem constructiveExpPWL20_range_and_zero_exact
    (stepPred mExp expScale : Nat) (expSample : Int → Int) (vis : List Int)
    (hScale : 1 ≤ expScale)
    (hZero : expSample 0 = (expScale : Int))
    (hSampleRange : ∀ z : Int, z ≤ 0 → 0 ≤ expSample z ∧ expSample z ≤ (expScale : Int))
    (hVisNe : vis ≠ []) :
    let a := expLeftEndpoint20 stepPred mExp
    let expHat := evalExpPWL20 stepPred mExp expSample
    let sMax := listMaxNonEmpty20 vis
    let zHat := listSumInt (vis.map (fun s => expHat (s - sMax)))
    (compileExpKnots20 stepPred mExp expSample).length = mExp ∧
    expHat 0 = (expScale : Int) ∧
    (∀ u : Int, u ≤ a → expHat u = expSample a) ∧
    (∀ u : Int, u ≤ 0 → 0 ≤ expHat u ∧ expHat u ≤ (expScale : Int)) ∧
    ((expScale : Int) ≤ zHat ∧ zHat ≤ (vis.length : Int) * (expScale : Int) ∧ 0 < zHat) := by
  let d := Cell18.den stepPred
  let a := expLeftEndpoint20 stepPred mExp
  have hdPos : 0 < d := by unfold d Cell18.den; omega
  have haLeZero : a ≤ 0 := by
    dsimp only [a, expLeftEndpoint20]
    have hmul : 0 ≤ Cell18.den stepPred * (mExp : Int) :=
      Int.mul_nonneg (by unfold Cell18.den; omega) (by omega)
    omega
  have hLen : (compileExpKnots20 stepPred mExp expSample).length = mExp := by
    unfold compileExpKnots20
    dsimp only
    rw [Synth18.count, sampleTail19_length20]
  have hTailClamp : ∀ u : Int, u ≤ a → evalExpPWL20 stepPred mExp expSample u = expSample a := by
    intro u hu
    unfold evalExpPWL20 evalPWL19 compileExpBias20 compileExpKnots20
    rw [effScale19_succ]
    dsimp only
    have hinact := synth18_knots_inactive_left20 d a (expSample a) 0 u
      (GroupC19.sampleTail19 expSample d a mExp) hdPos hu
    dsimp only [d, a] at hinact
    rw [hinact, Int.add_zero]
    exact Interval.exactScale (Cell18.den stepPred) (expSample (expLeftEndpoint20 stepPred mExp)) hdPos
  have hAtZero : evalExpPWL20 stepPred mExp expSample 0 = (expScale : Int) := by
    have hNodeZero : Synth18.node (Cell18.den stepPred) (expLeftEndpoint20 stepPred mExp) mExp = 0 := by
      rw [synth18_node_eq20]
      unfold expLeftEndpoint20
      omega
    have hGrid := Synth18.grid stepPred (expLeftEndpoint20 stepPred mExp)
      (expSample (expLeftEndpoint20 stepPred mExp))
      (GroupC19.sampleTail19 expSample (Cell18.den stepPred)
        (expLeftEndpoint20 stepPred mExp) mExp) [] 0
    rw [List.append_nil, sampleTail19_length20, synthLast_sampleTail20, hNodeZero] at hGrid
    rw [evalExpPWL20_eq_spline_run20]
    unfold GroupC19.compileConstructiveSpline19
    dsimp only
    rw [hGrid, hZero]
  have hRange : ∀ u : Int, u ≤ 0 →
      0 ≤ evalExpPWL20 stepPred mExp expSample u ∧
      evalExpPWL20 stepPred mExp expSample u ≤ (expScale : Int) := by
    intro u hu
    by_cases hua : u ≤ a
    · rw [hTailClamp u hua]
      exact hSampleRange a haLeZero
    · have hgt : a < u := by omega
      obtain ⟨j, t, hjLt, htLo, htHi, huEq⟩ := locate_in_exp_grid20 stepPred mExp u hgt hu
      obtain ⟨l, yNext, tail, hSplit, hLenL, hLastEq, hNextEq⟩ :=
        split_sampleTail20_cell expSample d mExp j a hjLt
      rw [evalExpPWL20_eq_spline_run20]
      dsimp only [d, a] at hSplit hLastEq hNextEq
      rw [huEq, ← hLenL]
      unfold GroupC19.compileConstructiveSpline19
      dsimp only
      rw [hSplit, Synth18.segment stepPred (expLeftEndpoint20 stepPred mExp)
        (expSample (expLeftEndpoint20 stepPred mExp)) l yNext tail t 0 htLo htHi]
      rw [hLenL, hLastEq, hNextEq]
      let xj := Synth18.node (Cell18.den stepPred) (expLeftEndpoint20 stepPred mExp) j
      have hXjEq : xj = expLeftEndpoint20 stepPred mExp + Cell18.den stepPred * (j : Int) :=
        synth18_node_eq20 (Cell18.den stepPred) (expLeftEndpoint20 stepPred mExp) j
      have hj1Le : (j : Int) + 1 ≤ (mExp : Int) := by omega
      have hMulJ := Int.mul_le_mul_of_nonneg_left hj1Le
        (by unfold Cell18.den; omega : 0 ≤ Cell18.den stepPred)
      rw [Int.mul_add, Int.mul_one] at hMulJ
      have hXj1Le0 : xj + Cell18.den stepPred ≤ 0 := by
        unfold expLeftEndpoint20 at hXjEq
        omega
      have hXjLe0 : xj ≤ 0 := by
        unfold Cell18.den at hXj1Le0
        omega
      obtain ⟨hy0Lo, hy0Hi⟩ := hSampleRange xj hXjLe0
      obtain ⟨hy1Lo, hy1Hi⟩ := hSampleRange (xj + Cell18.den stepPred) hXj1Le0
      let dVal := Cell18.den stepPred
      have hRew : dVal * expSample xj + (expSample (xj + dVal) - expSample xj) * t =
          (dVal - t) * expSample xj + t * expSample (xj + dVal) := by
        rw [Int.sub_mul, Int.sub_mul,
            Int.mul_comm (expSample (xj + dVal)) t, Int.mul_comm (expSample xj) t]
        omega
      change 0 ≤ Delta.nearest dVal (dVal * expSample xj + (expSample (xj + dVal) - expSample xj) * t) ∧
        Delta.nearest dVal (dVal * expSample xj + (expSample (xj + dVal) - expSample xj) * t) ≤ (expScale : Int)
      rw [hRew]
      have hdValPos : 0 < dVal := by unfold dVal Cell18.den; omega
      have htHiD : t ≤ dVal := htHi
      have hTerm0Lo : 0 ≤ (dVal - t) * expSample xj :=
        Int.mul_nonneg (by omega) hy0Lo
      have hTerm1Lo : 0 ≤ t * expSample (xj + dVal) :=
        Int.mul_nonneg htLo hy1Lo
      have hTerm0Hi : (dVal - t) * expSample xj ≤ (dVal - t) * (expScale : Int) :=
        Int.mul_le_mul_of_nonneg_left hy0Hi (by omega : 0 ≤ dVal - t)
      have hTerm1Hi : t * expSample (xj + dVal) ≤ t * (expScale : Int) :=
        Int.mul_le_mul_of_nonneg_left hy1Hi htLo
      have hSumHi : (dVal - t) * expSample xj + t * expSample (xj + dVal) ≤ dVal * (expScale : Int) := by
        have hComb : (dVal - t) * (expScale : Int) + t * (expScale : Int) = dVal * (expScale : Int) := by
          rw [← Int.add_mul]
          have hdt : dVal - t + t = dVal := by omega
          rw [hdt]
        omega
      exact ⟨nearest_nonneg20 hdValPos (by omega), nearest_le_of_mul_le20 hdValPos hSumHi⟩
  have hPosDen := shiftedSoftmaxDenominatorStrictlyPositive20 vis expScale
    (evalExpPWL20 stepPred mExp expSample) hVisNe hScale
    (fun z hz => (hRange z hz).1) (by rw [hAtZero]; exact Int.le_refl _)
  have hUpperDen : listSumInt (vis.map (fun s =>
      evalExpPWL20 stepPred mExp expSample (s - listMaxNonEmpty20 vis))) ≤
      (vis.length : Int) * (expScale : Int) := by
    have hMapLen : (vis.map (fun s =>
        evalExpPWL20 stepPred mExp expSample (s - listMaxNonEmpty20 vis))).length = vis.length := by
      rw [List.length_map]
    rw [← hMapLen]
    apply listSumInt_le_len_mul20 _ (expScale : Int)
    intro w hw
    obtain ⟨s, hs, hfs⟩ := of_mem_map20
      (fun s => evalExpPWL20 stepPred mExp expSample (s - listMaxNonEmpty20 vis)) hw
    rw [← hfs]
    have hsLe : s - listMaxNonEmpty20 vis ≤ 0 := hPosDen.1 s hs
    exact (hRange (s - listMaxNonEmpty20 vis) hsLe).2
  exact ⟨hLen, hAtZero, hTailClamp, hRange, ⟨hPosDen.2.2.2.1.2.1, hUpperDen, hPosDen.2.2.2.1.2.2⟩⟩

/-- Closed-form PWL exponential kernel error envelope across all `u ≤ 0`:
    unifies interior spline discretization error on `[-R_exp, 0]` (step `d_exp = stepPred + 1`,
    sample quantization `etaExp`, Lipschitz slope `LExp`) and far-tail truncation `epsTail`
    beyond `-R_exp = -mExp * d_exp`. -/
def closedFormExpPWLError20 (stepPred : Nat) (LExp etaExp epsTail : Int) : Int :=
  let d := Cell18.den stepPred
  maxInt20 (Interval.up (d + 2 * d * etaExp + LExp * (d * d)) (2 * d)) (etaExp + epsTail)

/-- Unified constructive error theorem for `evalExpPWL20` across all `u ≤ 0` (`(-∞, 0]`):
    combines `GroupC19.constructiveSpline19_lipschitz_error_bound` on `[-R_exp, 0]` with
    exact tail clamping `evalExpPWL20 u = expSample (-R_exp)` on `(-∞, -R_exp]`. -/
theorem constructiveExpPWL20_global_nonpos_error_bound
    (stepPred mExp : Nat) (LExp etaExp epsTail : Int)
    (expTrue expSample : Int → Int)
    (hLNonneg : 0 ≤ LExp)
    (hLip : ∀ u v : Int, iabs (expTrue u - expTrue v) ≤ LExp * iabs (u - v))
    (hSampleErr : ∀ z : Int, iabs (expSample z - expTrue z) ≤ etaExp)
    (hTailTrue : ∀ u : Int, u ≤ expLeftEndpoint20 stepPred mExp →
      0 ≤ expTrue u ∧ expTrue u ≤ epsTail) :
    ∀ u : Int, u ≤ 0 →
      iabs (evalExpPWL20 stepPred mExp expSample u - expTrue u) ≤
        closedFormExpPWLError20 stepPred LExp etaExp epsTail := by
  intro u hu
  let d := Cell18.den stepPred
  let a := expLeftEndpoint20 stepPred mExp
  have hdPos : 0 < d := by unfold d Cell18.den; omega
  by_cases hua : u ≤ a
  · have hClamp : evalExpPWL20 stepPred mExp expSample u = expSample a := by
      unfold evalExpPWL20 evalPWL19 compileExpBias20 compileExpKnots20
      rw [effScale19_succ]
      dsimp only
      have hinact := synth18_knots_inactive_left20 d a (expSample a) 0 u
        (GroupC19.sampleTail19 expSample d a mExp) hdPos hua
      dsimp only [d, a] at hinact
      rw [hinact, Int.add_zero]
      exact Interval.exactScale (Cell18.den stepPred) (expSample (expLeftEndpoint20 stepPred mExp)) hdPos
    rw [hClamp]
    have hSa := hSampleErr a
    obtain ⟨hu0, huHi⟩ := hTailTrue u hua
    obtain ⟨ha0, haHi⟩ := hTailTrue a (Int.le_refl a)
    have hTrueDiff : iabs (expTrue a - expTrue u) ≤ epsTail := by
      apply (iabs_le_iff _ _).mpr
      omega
    have hTri := distillation_pointwise_triangle (expSample a) (expTrue a) (expTrue u)
      etaExp epsTail hSa hTrueDiff
    exact Int.le_trans hTri (le_maxInt_right20 _ (etaExp + epsTail))
  · have hgt : a < u := by omega
    obtain ⟨j, t, hjLt, htLo, htHi, huEq⟩ := locate_in_exp_grid20 stepPred mExp u hgt hu
    have hSpline := (GroupC19.constructiveSpline19_lipschitz_error_bound
      stepPred a mExp j t LExp etaExp expTrue expSample
      hjLt htLo htHi hLNonneg hLip hSampleErr).2
    rw [evalExpPWL20_eq_spline_run20]
    dsimp only [a] at hSpline
    rw [huEq]
    have hScaled : 2 * Cell18.den stepPred *
        iabs (Cell18.run (Synth18.node (Cell18.den stepPred) (expLeftEndpoint20 stepPred mExp) j + t) 0
          (GroupC19.compileConstructiveSpline19 stepPred (expLeftEndpoint20 stepPred mExp) mExp expSample) -
          expTrue (Synth18.node (Cell18.den stepPred) (expLeftEndpoint20 stepPred mExp) j + t)) ≤
        Cell18.den stepPred + 2 * Cell18.den stepPred * etaExp +
          LExp * (Cell18.den stepPred * Cell18.den stepPred) := by
      have hdAbs : iabs (Cell18.den stepPred) = Cell18.den stepPred :=
        iabs_eq_of_nonneg20 (by unfold Cell18.den; omega)
      rw [← Int.mul_sub, iabs_mul, hdAbs] at hSpline
      rw [Int.mul_assoc 2 (Cell18.den stepPred)]
      exact hSpline
    let qErr := iabs (Cell18.run (Synth18.node (Cell18.den stepPred) (expLeftEndpoint20 stepPred mExp) j + t) 0
      (GroupC19.compileConstructiveSpline19 stepPred (expLeftEndpoint20 stepPred mExp) mExp expSample) -
      expTrue (Synth18.node (Cell18.den stepPred) (expLeftEndpoint20 stepPred mExp) j + t))
    let numBnd := Cell18.den stepPred + 2 * Cell18.den stepPred * etaExp +
      LExp * (Cell18.den stepPred * Cell18.den stepPred)
    have h2dPos : 0 < 2 * Cell18.den stepPred := by unfold Cell18.den; omega
    have hEnough := Interval.enough numBnd (2 * Cell18.den stepPred) h2dPos
    have hLeUp : qErr ≤ Interval.up numBnd (2 * Cell18.den stepPred) := by
      by_cases hle : qErr ≤ Interval.up numBnd (2 * Cell18.den stepPred)
      · exact hle
      · have hgtQ : Interval.up numBnd (2 * Cell18.den stepPred) + 1 ≤ qErr := by omega
        have hm := Int.mul_le_mul_of_nonneg_left hgtQ (by omega : 0 ≤ 2 * Cell18.den stepPred)
        rw [Int.mul_add, Int.mul_one] at hm
        dsimp only [qErr, numBnd] at hEnough hm
        omega
    exact Int.le_trans hLeUp (le_maxInt_left20 _ _)

/-! ### Full Multi-Head Scaled Dot-Product Masked Attention Reference Semantics -/

/-- Per-head `Q, K, V` linear projection weights and biases (`dHead` rows of length `dModel`). -/
structure HeadWeights20 where
  wQ : List (List Int)
  bQ : List Int
  wK : List (List Int)
  bK : List Int
  wV : List (List Int)
  bV : List Int
  deriving DecidableEq

/-- White-box multi-head scaled dot-product masked attention configuration:
    includes `Q/K/V` projections, 2D RoPE trigonometric table, scaled dot-product divisor,
    shifted-exponential scale `expScale` & PWL discretization `(expStepPred, mExp)`,
    output projection `(wOut, bOut)`, and causal/structural visibility mask `allowMask`. -/
structure MultiHeadAttnConfig20 where
  numTokens     : Nat
  dModel        : Nat
  numHeads      : Nat
  dHead         : Nat
  projScaleDiv  : Nat
  ropeScaleDiv  : Nat
  scoreScaleDiv : Nat
  outScaleDiv   : Nat
  expScale      : Nat
  expStepPred   : Nat
  mExp          : Nat
  heads         : List HeadWeights20
  ropeTable     : Nat → List (Int × Int)
  wOut          : List (List Int)
  bOut          : List Int
  allowMask     : Nat → Nat → Bool

/-- Certified stagewise domain-box envelope for compiled `MultiDAG19` attention nodes. -/
structure AttnBoxes20 where
  inBox      : Cell18.Box
  qkvBox     : Cell18.Box
  ropeBox    : Cell18.Box
  prodQKBox  : Cell18.Box
  scoreBox   : Cell18.Box
  diffMaxBox : Cell18.Box
  shiftBox   : Cell18.Box
  weightBox  : Cell18.Box
  prodWVBox  : Cell18.Box
  numBox     : Cell18.Box
  denBox     : Cell18.Box
  headOutBox : Cell18.Box
  deriving DecidableEq

/-- One-call symmetric domain-box constructor `[-M, M]` across all attention stages. -/
def AttnBoxes20.uniform (M : Int) : AttnBoxes20 :=
  let b : Cell18.Box := ⟨-M, M⟩
  { inBox      := b
    qkvBox     := b
    ropeBox    := b
    prodQKBox  := b
    scoreBox   := b
    diffMaxBox := b
    shiftBox   := b
    weightBox  := b
    prodWVBox  := b
    numBox     := b
    denBox     := b
    headOutBox := b }

/-- Visible key positions `j ∈ {0, ..., numTokens - 1}` permitted for query `queryIdx`. -/
def visibleKeyIndices20 (allowMask : Nat → Nat → Bool) (numTokens queryIdx : Nat) : List Nat :=
  (rangeFrom19 0 numTokens).filter (fun j => allowMask queryIdx j)

/-- Linear projection evaluator across rows `(wRow, bias)`. -/
def evalLinearRows20 (scaleDiv : Nat) (x : List Int) :
    List (List Int) → List Int → List Int
  | [], _ => []
  | _, [] => []
  | wRow :: wRest, b :: bRest =>
    Delta.nearest (effScale19 scaleDiv) (b + dotInt wRow x) ::
      evalLinearRows20 scaleDiv x wRest bRest

@[simp]
theorem evalLinearRows20_length (scaleDiv : Nat) (x : List Int) :
    ∀ (ws : List (List Int)) (bs : List Int),
      ws.length = bs.length →
      (evalLinearRows20 scaleDiv x ws bs).length = ws.length
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | _ :: wRest, _ :: bRest, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [evalLinearRows20, List.length_cons,
      evalLinearRows20_length scaleDiv x wRest bRest h]

/-- Fixed-point 2D RoPE vector rotation over adjacent coordinate pairs `(x, y)`
    (preserving any unrotated trailing coordinates identically). -/
def applyRoPEVec20 (ropeScaleDiv : Nat) : List (Int × Int) → List Int → List Int
  | (c, s) :: csRest, x :: y :: vRest =>
    Delta.nearest (effScale19 ropeScaleDiv) (c * x - s * y) ::
      Delta.nearest (effScale19 ropeScaleDiv) (s * x + c * y) ::
      applyRoPEVec20 ropeScaleDiv csRest vRest
  | _, v => v

@[simp]
theorem applyRoPEVec20_length (ropeScaleDiv : Nat) :
    ∀ (cs : List (Int × Int)) (v : List Int),
      (applyRoPEVec20 ropeScaleDiv cs v).length = v.length
  | [], v => by simp [applyRoPEVec20]
  | (_ :: _), [] => rfl
  | (_ :: _), [_] => rfl
  | (c, s) :: csRest, x :: y :: vRest => by
    simp only [applyRoPEVec20, List.length_cons, applyRoPEVec20_length ropeScaleDiv csRest vRest]

/-- Scaled dot-product score `round(<q, k> / scoreScaleDiv)`. -/
def evalScaledScore20 (scoreScaleDiv : Nat) (q k : List Int) : Int :=
  Delta.nearest (effScale19 scoreScaleDiv) (dotInt q k)

/-- Weighted sum of scalar value coordinates `sum_r w_r * v_{r, d}`. -/
def weightedCoordSum20 (coordIdx : Nat) : List Int → List (List Int) → Int
  | [], _ => 0
  | _, [] => 0
  | w :: ws, vVec :: vs =>
    w * (vVec[coordIdx]?).getD 0 + weightedCoordSum20 coordIdx ws vs

/-- Single-coordinate shifted-softmax row evaluator parameterized by exponential kernel `expFn`. -/
def evalShiftedSoftmaxRowCoord20 (expFn : Int → Int) (visScores : List Int)
    (visVals : List (List Int)) (coordIdx : Nat) : Int :=
  let sMax := listMaxNonEmpty20 visScores
  let weights := visScores.map (fun s => expFn (s - sMax))
  let zDen := listSumInt weights
  let num := weightedCoordSum20 coordIdx weights visVals
  Delta.nearest zDen num

/-- Full `dHead`-vector shifted-softmax row evaluator parameterized by exponential kernel `expFn`. -/
def evalShiftedSoftmaxRowVec20 (dHead : Nat) (expFn : Int → Int)
    (visScores : List Int) (visVals : List (List Int)) : List Int :=
  (rangeFrom19 0 dHead).map (evalShiftedSoftmaxRowCoord20 expFn visScores visVals)

@[simp]
theorem evalShiftedSoftmaxRowVec20_length (dHead : Nat) (expFn : Int → Int)
    (visScores : List Int) (visVals : List (List Int)) :
    (evalShiftedSoftmaxRowVec20 dHead expFn visScores visVals).length = dHead := by
  unfold evalShiftedSoftmaxRowVec20
  rw [List.length_map, rangeFrom19_length]

/-- Functional reference semantics for a single attention head across all `numTokens` queries. -/
def evalSingleHeadRef20 (cfg : MultiHeadAttnConfig20) (hw : HeadWeights20)
    (expFn : Int → Int) (tokens : List (List Int)) : List (List Int) :=
  let idxs := rangeFrom19 0 cfg.numTokens
  let qRot : List (List Int) :=
    idxs.map (fun t =>
      let x := (tokens[t]?).getD []
      applyRoPEVec20 cfg.ropeScaleDiv (cfg.ropeTable t)
        (evalLinearRows20 cfg.projScaleDiv x hw.wQ hw.bQ))
  let kRot : List (List Int) :=
    idxs.map (fun t =>
      let x := (tokens[t]?).getD []
      applyRoPEVec20 cfg.ropeScaleDiv (cfg.ropeTable t)
        (evalLinearRows20 cfg.projScaleDiv x hw.wK hw.bK))
  let vProj : List (List Int) :=
    idxs.map (fun t =>
      let x := (tokens[t]?).getD []
      evalLinearRows20 cfg.projScaleDiv x hw.wV hw.bV)
  idxs.map (fun i =>
    let vis := visibleKeyIndices20 cfg.allowMask cfg.numTokens i
    let qi := (qRot[i]?).getD []
    let visScores := vis.map (fun j => evalScaledScore20 cfg.scoreScaleDiv qi ((kRot[j]?).getD []))
    let visVals := vis.map (fun j => (vProj[j]?).getD [])
    evalShiftedSoftmaxRowVec20 cfg.dHead expFn visScores visVals)

/-- Concatenate per-head vectors for query token `i` across a list of head output tables. -/
def concatHeadsAtToken20 (i : Nat) : List (List (List Int)) → List Int
  | [] => []
  | headOut :: rest => ((headOut[i]?).getD []) ++ concatHeadsAtToken20 i rest

/-- Complete multi-head attention reference evaluator (with `Q/K/V` projections, 2D RoPE,
    masked row-max shifted softmax using `expFn`, head concatenation, and `W_O` projection). -/
def evalMultiHeadAttentionRef20 (cfg : MultiHeadAttnConfig20) (expFn : Int → Int)
    (tokens : List (List Int)) : List (List Int) :=
  let headTables := cfg.heads.map (fun hw => evalSingleHeadRef20 cfg hw expFn tokens)
  (rangeFrom19 0 cfg.numTokens).map (fun i =>
    let cat := concatHeadsAtToken20 i headTables
    evalLinearRows20 cfg.outScaleDiv cat cfg.wOut cfg.bOut)

/-- Compiled-kernel multi-head attention reference specification (using `evalExpPWL20`). -/
def evalMultiHeadAttentionCompiledRef20 (cfg : MultiHeadAttnConfig20)
    (expSample : Int → Int) (tokens : List (List Int)) : List (List Int) :=
  evalMultiHeadAttentionRef20 cfg (evalExpPWL20 cfg.expStepPred cfg.mExp expSample) tokens

/-! ## 2. Executable Finite Compiler from Multi-Head Shifted-Softmax Attention to `MultiDAG19` -/

/-- Slice token `t`'s `dModel` coordinates from a flat `numTokens * dModel` list. -/
def sliceToken20 {α : Type} (dModel : Nat) (flat : List α) (t : Nat) : List α :=
  (flat.drop (t * dModel)).take dModel

/-- Unflatten a flat `numTokens * dModel` list into `numTokens` vectors of length `dModel`. -/
def unflattenTokens20 (numTokens dModel : Nat) (flat : List Int) : List (List Int) :=
  (rangeFrom19 0 numTokens).map (sliceToken20 dModel flat)

/-- Flatten a list of vectors into a single flat tape. -/
def flattenVecs20 : List (List Int) → List Int
  | [] => []
  | v :: vs => v ++ flattenVecs20 vs

/-- Computable matrix shape guard (`rows` rows, each of length `cols`, paired with `biases`). -/
def validMatrixAndBias20 (rows cols : Nat) (ws : List (List Int)) (bs : List Int) : Bool :=
  decide (ws.length = rows ∧ bs.length = rows) &&
  ws.all (fun row => decide (row.length = cols))

/-- Computable head-weight shape guard. -/
def validHeadWeights20 (dModel dHead : Nat) (hw : HeadWeights20) : Bool :=
  validMatrixAndBias20 dHead dModel hw.wQ hw.bQ &&
  validMatrixAndBias20 dHead dModel hw.wK hw.bK &&
  validMatrixAndBias20 dHead dModel hw.wV hw.bV

/-- Computable structural validity contract for `MultiHeadAttnConfig20`:
    enforces positive dimensions/divisors/scale, well-shaped `Q/K/V/O` matrices, and
    non-empty visible key sets `M(i) ≠ ∅` for every query `i < numTokens`. -/
def ValidMultiHeadAttnConfig20 (cfg : MultiHeadAttnConfig20) : Bool :=
  decide (0 < cfg.numTokens ∧ 0 < cfg.dModel ∧ 0 < cfg.numHeads ∧ 0 < cfg.dHead) &&
  decide (0 < cfg.projScaleDiv ∧ 0 < cfg.ropeScaleDiv ∧
          0 < cfg.scoreScaleDiv ∧ 0 < cfg.outScaleDiv ∧ 1 ≤ cfg.expScale) &&
  decide (cfg.heads.length = cfg.numHeads) &&
  cfg.heads.all (validHeadWeights20 cfg.dModel cfg.dHead) &&
  validMatrixAndBias20 cfg.dModel (cfg.numHeads * cfg.dHead) cfg.wOut cfg.bOut &&
  (rangeFrom19 0 cfg.numTokens).all (fun i =>
    decide ((visibleKeyIndices20 cfg.allowMask cfg.numTokens i).length > 0))

/-! ### Composable Micro-Block DAG Compilers -/

/-- Micro-block 1: Linear projection `W x + b` emitting `ws.length` `.affineDot` nodes. -/
def compileLinearRowsNodes20 (inSlotIds : List Nat) (inBox : Cell18.Box) (scaleDiv : Nat) :
    List (List Int) → List Int → MultiDAG19
  | [], _ => []
  | _, [] => []
  | wRow :: wRest, b :: bRest =>
    { parents   := inSlotIds
      op        := .affineDot scaleDiv b wRow
      domainBox := List.replicate inSlotIds.length inBox
      localDef  := 0
      jacobian  := wRow
      hessian2  := 0 } :: compileLinearRowsNodes20 inSlotIds inBox scaleDiv wRest bRest

/-- Micro-block 2: 2D RoPE rotation emitting `vecSlotIds.length` `.affineDot` nodes. -/
def compileRoPEVecNodes20 (vecBox : Cell18.Box) (ropeScaleDiv : Nat) :
    List (Int × Int) → List Nat → MultiDAG19
  | (c, s) :: csRest, idX :: idY :: idRest =>
    { parents   := [idX, idY]
      op        := .affineDot ropeScaleDiv 0 [c, -s]
      domainBox := [vecBox, vecBox]
      localDef  := 0
      jacobian  := [c, -s]
      hessian2  := 0 } ::
    { parents   := [idX, idY]
      op        := .affineDot ropeScaleDiv 0 [s, c]
      domainBox := [vecBox, vecBox]
      localDef  := 0
      jacobian  := [s, c]
      hessian2  := 0 } :: compileRoPEVecNodes20 vecBox ropeScaleDiv csRest idRest
  | _, [] => []
  | _, idX :: idRest =>
    { parents   := [idX]
      op        := .affineDot 1 0 [1]
      domainBox := [vecBox]
      localDef  := 0
      jacobian  := [1]
      hessian2  := 0 } :: compileRoPEVecNodes20 vecBox ropeScaleDiv [] idRest

/-- Pairwise `.elemMul 1` nodes multiplying dynamic `q_d * k_d` coordinate-by-coordinate. -/
def compilePairwiseMulNodes20 (boxL boxR : Cell18.Box) : List Nat → List Nat → MultiDAG19
  | [], _ => []
  | _, [] => []
  | idL :: restL, idR :: restR =>
    { parents   := [idL, idR]
      op        := .elemMul 1
      domainBox := [boxL, boxR]
      localDef  := 0
      jacobian  := [boxR.mag, boxL.mag]
      hessian2  := 2 } :: compilePairwiseMulNodes20 boxL boxR restL restR

/-- Micro-block 3: Dynamic scaled dot-product `round(<q, k> / scoreScaleDiv)` at `curIdx`,
    emitting `dHead` `.elemMul 1` nodes followed by `1` `.affineDot` sum-and-scale node. -/
def compileScaledScoreBlock20 (curIdx : Nat) (qSlots kSlots : List Nat)
    (ropeBox prodQKBox : Cell18.Box) (scoreScaleDiv : Nat) : MultiDAG19 × Nat :=
  let mulNodes := compilePairwiseMulNodes20 ropeBox ropeBox qSlots kSlots
  let dH := mulNodes.length
  let prodIdxs := rangeFrom19 curIdx dH
  let ones := List.replicate dH (1 : Int)
  let sumNode : MultiNode19 :=
    { parents   := prodIdxs
      op        := .affineDot scoreScaleDiv 0 ones
      domainBox := List.replicate dH prodQKBox
      localDef  := 0
      jacobian  := ones
      hessian2  := 0 }
  (mulNodes ++ [sumNode], curIdx + dH)

/-- Emit scaled dot-product score blocks across all visible keys `j ∈ vis`, returning
    `(nodes, visScoreSlotIds)`. -/
def compileVisibleScoresNodes20 (curIdx : Nat) (qSlots : List Nat) (kSlotTable : List (List Nat))
    (ropeBox prodQKBox : Cell18.Box) (scoreScaleDiv : Nat) :
    List Nat → MultiDAG19 × List Nat
  | [] => ([], [])
  | j :: jRest =>
    let kj := (kSlotTable[j]?).getD []
    let (blk, sIdx) := compileScaledScoreBlock20 curIdx qSlots kj ropeBox prodQKBox scoreScaleDiv
    let (restNodes, restIdxs) :=
      compileVisibleScoresNodes20 (curIdx + blk.length) qSlots kSlotTable
        ropeBox prodQKBox scoreScaleDiv jRest
    (blk ++ restNodes, sIdx :: restIdxs)

/-- Micro-block 4: Exact left-fold ReLU row-maximum `cur + ReLU(s - cur)` (`3` nodes per step). -/
def compileRowMaxAuxNodes20 (curIdx curMaxIdx : Nat) (scoreBox diffMaxBox : Cell18.Box) :
    List Nat → MultiDAG19 × Nat
  | [] => ([], curMaxIdx)
  | sIdx :: rest =>
    let diffNode : MultiNode19 :=
      { parents   := [sIdx, curMaxIdx]
        op        := .affineDot 1 0 [1, -1]
        domainBox := [scoreBox, scoreBox]
        localDef  := 0
        jacobian  := [1, -1]
        hessian2  := 0 }
    let reluNode : MultiNode19 :=
      { parents   := [curIdx]
        op        := .pwlUnary 1 0 [(0, 1)]
        domainBox := [diffMaxBox]
        localDef  := 0
        jacobian  := [1]
        hessian2  := 0 }
    let maxNode : MultiNode19 :=
      { parents   := [curMaxIdx, curIdx + 1]
        op        := .residualAdd
        domainBox := [scoreBox, diffMaxBox]
        localDef  := 0
        jacobian  := [1, 1]
        hessian2  := 0 }
    let stepNodes : MultiDAG19 := [diffNode, reluNode, maxNode]
    let (tailNodes, finalMaxIdx) :=
      compileRowMaxAuxNodes20 (curIdx + 3) (curIdx + 2) scoreBox diffMaxBox rest
    (stepNodes ++ tailNodes, finalMaxIdx)

def compileRowMaxNodes20 (curIdx : Nat) (visScoreIdxs : List Nat)
    (scoreBox diffMaxBox : Cell18.Box) : MultiDAG19 × Nat :=
  match visScoreIdxs with
  | [] => ([], 0)
  | s0 :: sRest => compileRowMaxAuxNodes20 curIdx s0 scoreBox diffMaxBox sRest

/-- Weighted-value coordinate aggregation + guarded quotient `.layerNorm 1 expScale 1 0`
    for a single head coordinate `d < dHead`. -/
def compileWeightedCoordQuotient20 (curIdx denIdx : Nat) (weightIdxs : List Nat)
    (visValRows : List (List Nat)) (coordIdx expScale : Nat)
    (weightBox valBox prodWVBox numBox denBox : Cell18.Box) : MultiDAG19 × Nat :=
  let valCoordIdxs := visValRows.map (fun row => (row[coordIdx]?).getD 0)
  let prodNodes := compilePairwiseMulNodes20 weightBox valBox weightIdxs valCoordIdxs
  let m := prodNodes.length
  let prodIdxs := rangeFrom19 curIdx m
  let numNode : MultiNode19 :=
    { parents   := prodIdxs
      op        := .residualAdd
      domainBox := List.replicate m prodWVBox
      localDef  := 0
      jacobian  := List.replicate m (1 : Int)
      hessian2  := 0 }
  let numIdx := curIdx + m
  let quotNode : MultiNode19 :=
    { parents   := [numIdx, denIdx]
      op        := .layerNorm 1 expScale 1 0
      domainBox := [numBox, denBox]
      localDef  := 0
      jacobian  := [1, numBox.mag]
      hessian2  := 2 }
  (prodNodes ++ [numNode, quotNode], curIdx + m + 1)

def compileAllCoordsQuotient20 (curIdx denIdx : Nat) (weightIdxs : List Nat)
    (visValRows : List (List Nat)) (expScale : Nat)
    (weightBox valBox prodWVBox numBox denBox : Cell18.Box) :
    List Nat → MultiDAG19 × List Nat
  | [] => ([], [])
  | d :: dRest =>
    let (blk, qIdx) :=
      compileWeightedCoordQuotient20 curIdx denIdx weightIdxs visValRows d expScale
        weightBox valBox prodWVBox numBox denBox
    let (restNodes, restOut) :=
      compileAllCoordsQuotient20 (curIdx + blk.length) denIdx weightIdxs visValRows expScale
        weightBox valBox prodWVBox numBox denBox dRest
    (blk ++ restNodes, qIdx :: restOut)

/-- Micro-block 5: Shifted PWL-exponential + strictly positive denominator + guarded softmax
    value quotient across all `dHead` coordinates for one query row. -/
def compileShiftedSoftmaxRowNodes20 (curIdx : Nat) (dHead : Nat)
    (visScoreIdxs : List Nat) (maxScoreIdx : Nat) (visValRows : List (List Nat))
    (expScale expStepPred : Nat) (expBias : Int) (expKnots : Cell18.Knots) (expLocalDef : Nat)
    (boxes : AttnBoxes20) : MultiDAG19 × List Nat :=
  let m := visScoreIdxs.length
  let shiftNodes : MultiDAG19 :=
    visScoreIdxs.map (fun sIdx =>
      { parents   := [sIdx, maxScoreIdx]
        op        := .affineDot 1 0 [1, -1]
        domainBox := [boxes.scoreBox, boxes.scoreBox]
        localDef  := 0
        jacobian  := [1, -1]
        hessian2  := 0 })
  let shiftIdxs := rangeFrom19 curIdx m
  let expVar := Cell18.variation expKnots
  let weightNodes : MultiDAG19 :=
    shiftIdxs.map (fun shIdx =>
      { parents   := [shIdx]
        op        := .pwlUnary (expStepPred + 1) expBias expKnots
        domainBox := [boxes.shiftBox]
        localDef  := expLocalDef
        jacobian  := [expVar]
        hessian2  := 0 })
  let weightIdxs := rangeFrom19 (curIdx + m) m
  let denNode : MultiNode19 :=
    { parents   := weightIdxs
      op        := .residualAdd
      domainBox := List.replicate m boxes.weightBox
      localDef  := 0
      jacobian  := List.replicate m (1 : Int)
      hessian2  := 0 }
  let denIdx := curIdx + 2 * m
  let (coordNodes, outIdxs) :=
    compileAllCoordsQuotient20 (denIdx + 1) denIdx weightIdxs visValRows expScale
      boxes.weightBox boxes.qkvBox boxes.prodWVBox boxes.numBox boxes.denBox
      (rangeFrom19 0 dHead)
  (shiftNodes ++ weightNodes ++ [denNode] ++ coordNodes, outIdxs)

/-- Compile `Q + RoPE`, `K + RoPE`, and `V` projections for one token `t` in head `hw`. -/
def compileHeadTokenQKV20 (curIdx t : Nat) (tokParents : List Nat)
    (cfg : MultiHeadAttnConfig20) (hw : HeadWeights20) (boxes : AttnBoxes20) :
    MultiDAG19 × (List Nat × List Nat × List Nat) :=
  let qLin := compileLinearRowsNodes20 tokParents boxes.inBox cfg.projScaleDiv hw.wQ hw.bQ
  let idx1 := curIdx + qLin.length
  let qRawIds := rangeFrom19 curIdx qLin.length
  let qRope := compileRoPEVecNodes20 boxes.qkvBox cfg.ropeScaleDiv (cfg.ropeTable t) qRawIds
  let idx2 := idx1 + qRope.length
  let qRotIds := rangeFrom19 idx1 qRope.length
  let kLin := compileLinearRowsNodes20 tokParents boxes.inBox cfg.projScaleDiv hw.wK hw.bK
  let idx3 := idx2 + kLin.length
  let kRawIds := rangeFrom19 idx2 kLin.length
  let kRope := compileRoPEVecNodes20 boxes.qkvBox cfg.ropeScaleDiv (cfg.ropeTable t) kRawIds
  let idx4 := idx3 + kRope.length
  let kRotIds := rangeFrom19 idx3 kRope.length
  let vLin := compileLinearRowsNodes20 tokParents boxes.inBox cfg.projScaleDiv hw.wV hw.bV
  let vIds := rangeFrom19 idx4 vLin.length
  (qLin ++ qRope ++ kLin ++ kRope ++ vLin, (qRotIds, kRotIds, vIds))

def compileHeadAllTokensQKV20 (curIdx : Nat) (inParents : List Nat)
    (cfg : MultiHeadAttnConfig20) (hw : HeadWeights20) (boxes : AttnBoxes20) :
    List Nat → MultiDAG19 × (List (List Nat) × List (List Nat) × List (List Nat))
  | [] => ([], ([], [], []))
  | t :: tRest =>
    let tokP := sliceToken20 cfg.dModel inParents t
    let (blk, (qIds, kIds, vIds)) := compileHeadTokenQKV20 curIdx t tokP cfg hw boxes
    let (restNodes, (qRest, kRest, vRest)) :=
      compileHeadAllTokensQKV20 (curIdx + blk.length) inParents cfg hw boxes tRest
    (blk ++ restNodes, (qIds :: qRest, kIds :: kRest, vIds :: vRest))

def compileHeadAllQueryRows20 (curIdx : Nat) (cfg : MultiHeadAttnConfig20)
    (qTable kTable vTable : List (List Nat))
    (expBias : Int) (expKnots : Cell18.Knots) (expLocalDef : Nat) (boxes : AttnBoxes20) :
    List Nat → MultiDAG19 × List (List Nat)
  | [] => ([], [])
  | i :: iRest =>
    let vis := visibleKeyIndices20 cfg.allowMask cfg.numTokens i
    let qi := (qTable[i]?).getD []
    let (scoreNodes, visScoreIdxs) :=
      compileVisibleScoresNodes20 curIdx qi kTable boxes.ropeBox boxes.prodQKBox
        cfg.scoreScaleDiv vis
    let idxAfterScore := curIdx + scoreNodes.length
    let (maxNodes, maxScoreIdx) :=
      compileRowMaxNodes20 idxAfterScore visScoreIdxs boxes.scoreBox boxes.diffMaxBox
    let idxAfterMax := idxAfterScore + maxNodes.length
    let visValRows := vis.map (fun j => (vTable[j]?).getD [])
    let (rowNodes, rowOutIdxs) :=
      compileShiftedSoftmaxRowNodes20 idxAfterMax cfg.dHead visScoreIdxs maxScoreIdx visValRows
        cfg.expScale cfg.expStepPred expBias expKnots expLocalDef boxes
    let rowBlk := scoreNodes ++ maxNodes ++ rowNodes
    let (restNodes, restOuts) :=
      compileHeadAllQueryRows20 (curIdx + rowBlk.length) cfg qTable kTable vTable
        expBias expKnots expLocalDef boxes iRest
    (rowBlk ++ restNodes, rowOutIdxs :: restOuts)

/-- Compile one full attention head across all `numTokens` tokens. -/
def compileSingleHeadNodes20 (curIdx : Nat) (inParents : List Nat)
    (cfg : MultiHeadAttnConfig20) (hw : HeadWeights20)
    (expBias : Int) (expKnots : Cell18.Knots) (expLocalDef : Nat) (boxes : AttnBoxes20) :
    MultiDAG19 × List (List Nat) :=
  let idxs := rangeFrom19 0 cfg.numTokens
  let (qkvNodes, (qTable, kTable, vTable)) :=
    compileHeadAllTokensQKV20 curIdx inParents cfg hw boxes idxs
  let (attnNodes, headRowOuts) :=
    compileHeadAllQueryRows20 (curIdx + qkvNodes.length) cfg qTable kTable vTable
      expBias expKnots expLocalDef boxes idxs
  (qkvNodes ++ attnNodes, headRowOuts)

def compileAllHeadsNodes20 (curIdx : Nat) (inParents : List Nat)
    (cfg : MultiHeadAttnConfig20)
    (expBias : Int) (expKnots : Cell18.Knots) (expLocalDef : Nat) (boxes : AttnBoxes20) :
    List HeadWeights20 → MultiDAG19 × List (List (List Nat))
  | [] => ([], [])
  | hw :: hwRest =>
    let (hNodes, hOuts) :=
      compileSingleHeadNodes20 curIdx inParents cfg hw expBias expKnots expLocalDef boxes
    let (restNodes, restOuts) :=
      compileAllHeadsNodes20 (curIdx + hNodes.length) inParents cfg
        expBias expKnots expLocalDef boxes hwRest
    (hNodes ++ restNodes, hOuts :: restOuts)

def concatHeadSlotsAtToken20 (i : Nat) : List (List (List Nat)) → List Nat
  | [] => []
  | hTable :: rest => ((hTable[i]?).getD []) ++ concatHeadSlotsAtToken20 i rest

def compileOutputProjAllTokens20 (curIdx : Nat) (cfg : MultiHeadAttnConfig20)
    (headSlotTables : List (List (List Nat))) (boxes : AttnBoxes20) :
    List Nat → MultiDAG19 × List Nat
  | [] => ([], [])
  | i :: iRest =>
    let catSlots := concatHeadSlotsAtToken20 i headSlotTables
    let outNodes := compileLinearRowsNodes20 catSlots boxes.headOutBox cfg.outScaleDiv
      cfg.wOut cfg.bOut
    let tokOutIds := rangeFrom19 curIdx outNodes.length
    let (restNodes, restIds) :=
      compileOutputProjAllTokens20 (curIdx + outNodes.length) cfg headSlotTables boxes iRest
    (outNodes ++ restNodes, tokOutIds ++ restIds)

/-- Relocatable Multi-Head Shifted-Softmax Attention subgraph compiler at arbitrary DAG offset
    `baseIdx` over upstream parent indices `inParents` (length `numTokens * dModel`), returning
    `(subNodes, outNodeIds)` for direct splicing into multi-layer `TransformerStackDAG20`. -/
def compileMultiHeadAttentionSubgraph20 (baseIdx : Nat) (inParents : List Nat)
    (cfg : MultiHeadAttnConfig20) (expSample : Int → Int) (expLocalDef : Nat)
    (boxes : AttnBoxes20) : MultiDAG19 × List Nat :=
  let expBias := compileExpBias20 cfg.expStepPred cfg.mExp expSample
  let expKnots := compileExpKnots20 cfg.expStepPred cfg.mExp expSample
  let (headsNodes, headSlotTables) :=
    compileAllHeadsNodes20 baseIdx inParents cfg expBias expKnots expLocalDef boxes cfg.heads
  let (outProjNodes, outNodeIds) :=
    compileOutputProjAllTokens20 (baseIdx + headsNodes.length) cfg headSlotTables boxes
      (rangeFrom19 0 cfg.numTokens)
  (headsNodes ++ outProjNodes, outNodeIds)

/-- Per-token `dModel` output node indices for token `t < cfg.numTokens` in the compiled subgraph. -/
def attnTokenOutSlotIds20 (cfg : MultiHeadAttnConfig20) (outNodeIds : List Nat) (t : Nat) :
    List Nat :=
  sliceToken20 cfg.dModel outNodeIds t

/-- Standalone executable finite compiler translating white-box Multi-Head Shifted-Softmax Attention
    (with `Q/K/V` projections, 2D RoPE, dynamic row-max shift, PWL exponential on `[-R_exp, 0]`,
    strictly positive denominator, guarded quotient, and `W_O` projection) into `Spine19.MultiDAG19`. -/
def compileMultiHeadAttentionToDAG20 (cfg : MultiHeadAttnConfig20)
    (expSample : Int → Int) (expLocalDef : Nat) (boxes : AttnBoxes20) : MultiDAG19 :=
  let numIn := cfg.numTokens * cfg.dModel
  let (subNodes, _) :=
    compileMultiHeadAttentionSubgraph20 numIn (rangeFrom19 0 numIn) cfg expSample expLocalDef boxes
  inputNodes19 numIn ++ subNodes

/-- Output slot indices `[|dag| - S * D, ..., |dag| - 1]` of `compileMultiHeadAttentionToDAG20`. -/
def compiledAttentionOutNodeIds20 (cfg : MultiHeadAttnConfig20)
    (expSample : Int → Int) (expLocalDef : Nat) (boxes : AttnBoxes20) : List Nat :=
  let numIn := cfg.numTokens * cfg.dModel
  (compileMultiHeadAttentionSubgraph20 numIn (rangeFrom19 0 numIn) cfg expSample expLocalDef boxes).2


/-! ### Structural Well-Formedness, Composable Subgraph Seam, Semantics & Complexity Proofs -/

private theorem rangeFrom19_mem_bounds20 (start count : Nat) :
    ∀ p ∈ rangeFrom19 start count, start ≤ p ∧ p < start + count := by
  induction count generalizing start with
  | zero =>
    intro _ hm
    cases hm
  | succ k ih =>
    intro p hp
    simp only [rangeFrom19] at hp
    rcases List.mem_cons.mp hp with rfl | htail
    · omega
    · obtain ⟨hlo, hhi⟩ := ih (start + 1) p htail
      omega

private theorem rangeFrom19_getElem?_eq20 (start count : Nat) :
    ∀ {k : Nat}, k < count → (rangeFrom19 start count)[k]? = some (start + k) := by
  induction count generalizing start with
  | zero =>
    intro k hk
    omega
  | succ m ih =>
    intro k hk
    cases k with
    | zero =>
      simp only [rangeFrom19, Nat.add_zero]
      rfl
    | succ kPrev =>
      simp only [rangeFrom19]
      have hrec := ih (start + 1) (by omega : kPrev < m)
      rw [show start + 1 + kPrev = start + (kPrev + 1) by omega] at hrec
      exact hrec

private theorem map_rangeFrom19_append_vals20 (acc : List Int) (vals : List Int) :
    (rangeFrom19 acc.length vals.length).map (fun p => ((acc ++ vals)[p]?).getD 0) = vals := by
  induction vals generalizing acc with
  | nil => rfl
  | cons v rest ih =>
    simp only [List.length_cons, rangeFrom19, List.map_cons]
    have hAt : (acc ++ v :: rest)[acc.length]? = some v :=
      getElem?_append_at20 acc v rest
    rw [hAt]
    have hAssoc : acc ++ v :: rest = (acc ++ [v]) ++ rest := by
      rw [List.append_assoc]
      rfl
    have hLen1 : (acc ++ [v]).length = acc.length + 1 := by
      rw [List.length_append]
      simp
    rw [hAssoc, ← hLen1, ih (acc ++ [v])]
    rfl

private theorem drop_mem20 {α : Type} (n : Nat) (xs : List α) :
    ∀ {x : α}, x ∈ xs.drop n → x ∈ xs := by
  induction n generalizing xs with
  | zero =>
    intro x hx
    simpa only [List.drop] using hx
  | succ k ih =>
    cases xs with
    | nil =>
      intro x hx
      simp [List.drop] at hx
    | cons hd tl =>
      intro x hx
      simp only [List.drop] at hx
      exact List.mem_cons_of_mem hd (ih tl hx)

private theorem take_mem20 {α : Type} (n : Nat) (xs : List α) :
    ∀ {x : α}, x ∈ xs.take n → x ∈ xs := by
  induction n generalizing xs with
  | zero =>
    intro _ hx
    simp [List.take] at hx
  | succ k ih =>
    cases xs with
    | nil =>
      intro _ hx
      simp [List.take] at hx
    | cons hd tl =>
      intro x hx
      simp only [List.take] at hx
      rcases List.mem_cons.mp hx with rfl | htail
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem hd (ih tl htail)

private theorem drop_length_ge20 {α : Type} (n : Nat) (xs : List α) :
    (xs.drop n).length = xs.length - n := by
  induction n generalizing xs with
  | zero =>
    simp
  | succ k ih =>
    cases xs with
    | nil =>
      simp
    | cons _ tl =>
      simp only [List.drop, List.length_cons, ih tl]
      omega

private theorem take_length_of_le20 {α : Type} (n : Nat) (xs : List α)
    (hle : n ≤ xs.length) :
    (xs.take n).length = n := by
  induction n generalizing xs with
  | zero =>
    simp
  | succ k ih =>
    cases xs with
    | nil =>
      simp at hle
    | cons _ tl =>
      simp only [List.length_cons] at hle
      simp only [List.take, List.length_cons, ih tl (by omega)]

private theorem sliceToken20_length_and_mem {α : Type} (numTokens dModel : Nat)
    (flat : List α) (t : Nat)
    (hLen : flat.length = numTokens * dModel) (ht : t < numTokens) :
    (sliceToken20 dModel flat t).length = dModel ∧
    ∀ p ∈ sliceToken20 dModel flat t, p ∈ flat := by
  unfold sliceToken20
  have hMul : (t + 1) * dModel ≤ numTokens * dModel :=
    Nat.mul_le_mul_right dModel (by omega : t + 1 ≤ numTokens)
  rw [Nat.add_mul] at hMul
  have h1d : 1 * dModel = dModel := by omega
  rw [h1d] at hMul
  have hDropLen : dModel ≤ (flat.drop (t * dModel)).length := by
    rw [drop_length_ge20, hLen]
    omega
  refine ⟨take_length_of_le20 dModel (flat.drop (t * dModel)) hDropLen, ?_⟩
  intro p hp
  exact drop_mem20 (t * dModel) flat (take_mem20 dModel (flat.drop (t * dModel)) hp)

private theorem getD_lt_of_all_lt20 {row : List Nat} {idx bound : Nat}
    (hIdx : idx < row.length) (hAll : ∀ p ∈ row, p < bound) :
    (row[idx]?).getD 0 < bound := by
  induction row generalizing idx with
  | nil =>
    simp at hIdx
  | cons hd tl ih =>
    cases idx with
    | zero =>
      exact hAll hd List.mem_cons_self
    | succ k =>
      simp only [List.length_cons] at hIdx
      exact ih (by omega) (fun q hq => hAll q (List.mem_cons_of_mem hd hq))

private theorem getD_row_mem_table20 {table : List (List Nat)} {idx d bound : Nat}
    (hIdx : idx < table.length)
    (hTable : ∀ row ∈ table, row.length = d ∧ ∀ p ∈ row, p < bound) :
    ((table[idx]?).getD []).length = d ∧
    ∀ p ∈ (table[idx]?).getD [], p < bound := by
  induction table generalizing idx with
  | nil =>
    simp at hIdx
  | cons hd tl ih =>
    cases idx with
    | zero =>
      exact hTable hd List.mem_cons_self
    | succ k =>
      simp only [List.length_cons] at hIdx
      exact ih (by omega) (fun row hr => hTable row (List.mem_cons_of_mem hd hr))

private theorem single_node_wf_and_eval20 (numInputs curIdx : Nat) (inputs acc : List Int)
    (node : MultiNode19)
    (hAccLen : acc.length = curIdx)
    (hPar : ∀ p ∈ node.parents, p < curIdx)
    (hBoxLen : node.domainBox.length = node.parents.length)
    (hJacLen : node.jacobian.length = node.parents.length)
    (hArity : WellFormedOpArity19 numInputs node.parents.length node.op = true) :
    wellFormedDAGFrom19 numInputs curIdx [node] = true ∧
    evalMultiLoop19 inputs [node] acc =
      acc ++ [evalMultiOp19 inputs node.op (node.parents.map (fun p => (acc[p]?).getD 0))] ∧
    ((evalMultiLoop19 inputs [node] acc)[curIdx]?).getD 0 =
      evalMultiOp19 inputs node.op (node.parents.map (fun p => (acc[p]?).getD 0)) := by
  have hParBool : node.parents.all (fun p => decide (p < curIdx)) = true := by
    apply List.all_eq_true.mpr
    intro p hp
    simp only [decide_eq_true_eq]
    exact hPar p hp
  have hWfNode : WellFormedNode19 numInputs curIdx node = true := by
    unfold WellFormedNode19
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨⟨⟨hParBool, hBoxLen⟩, hJacLen⟩, hArity⟩
  have hWf : wellFormedDAGFrom19 numInputs curIdx [node] = true := by
    simp only [wellFormedDAGFrom19, hWfNode, Bool.true_and]
  have hEval : evalMultiLoop19 inputs [node] acc =
      acc ++ [evalMultiOp19 inputs node.op (node.parents.map (fun p => (acc[p]?).getD 0))] :=
    rfl
  refine ⟨hWf, hEval, ?_⟩
  rw [hEval, ← hAccLen, getElem?_append_at20]
  rfl

private theorem compileLinearRowsNodes20_spec (numInputs curIdx scaleDiv : Nat)
    (inSlotIds : List Nat) (inBox : Cell18.Box)
    (ws : List (List Int)) (bs : List Int)
    (hScale : 0 < scaleDiv)
    (hPar : ∀ p ∈ inSlotIds, p < curIdx)
    (hLenEq : ws.length = bs.length)
    (hRowCols : ∀ row ∈ ws, row.length = inSlotIds.length) :
    let sub := compileLinearRowsNodes20 inSlotIds inBox scaleDiv ws bs
    sub.length = ws.length ∧
    wellFormedDAGFrom19 numInputs curIdx sub = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      evalMultiLoop19 inputs sub acc =
        acc ++ evalLinearRows20 scaleDiv
          (inSlotIds.map (fun p => (acc[p]?).getD 0)) ws bs := by
  induction ws generalizing curIdx bs with
  | nil =>
    cases bs with
    | nil =>
      refine ⟨rfl, rfl, ?_⟩
      intro inputs acc _
      simp [compileLinearRowsNodes20, evalLinearRows20]
    | cons _ _ =>
      simp at hLenEq
  | cons wRow wRest ih =>
    cases bs with
    | nil =>
      simp at hLenEq
    | cons b bRest =>
      simp only [List.length_cons, Nat.succ.injEq] at hLenEq
      have hwLen : wRow.length = inSlotIds.length := hRowCols wRow List.mem_cons_self
      let hdNode : MultiNode19 :=
        { parents   := inSlotIds
          op        := .affineDot scaleDiv b wRow
          domainBox := List.replicate inSlotIds.length inBox
          localDef  := 0
          jacobian  := wRow
          hessian2  := 0 }
      have hArity : WellFormedOpArity19 numInputs inSlotIds.length
          (.affineDot scaleDiv b wRow) = true := by
        simp only [WellFormedOpArity19, decide_eq_true_eq]
        exact ⟨hScale, hwLen.symm⟩
      have hParNext : ∀ p ∈ inSlotIds, p < curIdx + 1 := by
        intro p hp
        have h1 := hPar p hp
        omega
      obtain ⟨hRestLen, hRestWf, hRestEval⟩ :=
        ih (curIdx + 1) bRest hParNext hLenEq
          (fun r hr => hRowCols r (List.mem_cons_of_mem wRow hr))
      refine ⟨by simp [compileLinearRowsNodes20, hRestLen], ?_, ?_⟩
      · change (WellFormedNode19 numInputs curIdx hdNode &&
          wellFormedDAGFrom19 numInputs (curIdx + 1)
            (compileLinearRowsNodes20 inSlotIds inBox scaleDiv wRest bRest)) = true
        have hParBool : inSlotIds.all (fun p => decide (p < curIdx)) = true := by
          apply List.all_eq_true.mpr
          intro p hp
          simp only [decide_eq_true_eq]
          exact hPar p hp
        have hHdWf : WellFormedNode19 numInputs curIdx hdNode = true := by
          unfold WellFormedNode19
          simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_replicate]
          exact ⟨⟨⟨hParBool, rfl⟩, hwLen⟩, hArity⟩
        rw [hHdWf, hRestWf]
        rfl
      · intro inputs acc hAccLen
        simp only [compileLinearRowsNodes20, evalMultiLoop19_cons]
        let x := inSlotIds.map (fun p => (acc[p]?).getD 0)
        have hStepVal : evalMultiStep19 inputs acc hdNode =
            acc ++ [Delta.nearest (effScale19 scaleDiv) (b + dotInt wRow x)] := by
          rfl
        rw [hStepVal]
        let acc1 := acc ++ [Delta.nearest (effScale19 scaleDiv) (b + dotInt wRow x)]
        have hAcc1Len : acc1.length = curIdx + 1 := by
          dsimp only [acc1]
          rw [List.length_append]
          simp [hAccLen]
        have hMapClean :
            inSlotIds.map (fun p => (acc1[p]?).getD 0) =
              inSlotIds.map (fun p => (acc[p]?).getD 0) :=
          map_getD_prefix_eq20 inputs [hdNode] acc inSlotIds
            (fun p hp => by rw [hAccLen]; exact hPar p hp)
        rw [hRestEval inputs acc1 hAcc1Len, hMapClean]
        dsimp only [acc1, evalLinearRows20, x]
        rw [List.append_assoc]
        rfl

private theorem compileRoPEVecNodes20_spec (numInputs curIdx ropeScaleDiv : Nat)
    (vecBox : Cell18.Box) (cs : List (Int × Int)) (vecSlots : List Nat)
    (hScale : 0 < ropeScaleDiv)
    (hPar : ∀ p ∈ vecSlots, p < curIdx) :
    let sub := compileRoPEVecNodes20 vecBox ropeScaleDiv cs vecSlots
    sub.length = vecSlots.length ∧
    wellFormedDAGFrom19 numInputs curIdx sub = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      evalMultiLoop19 inputs sub acc =
        acc ++ applyRoPEVec20 ropeScaleDiv cs (vecSlots.map (fun p => (acc[p]?).getD 0)) := by
  cases cs with
  | nil =>
    induction vecSlots generalizing curIdx with
    | nil =>
      refine ⟨rfl, rfl, ?_⟩
      intro inputs acc _
      simp [compileRoPEVecNodes20, applyRoPEVec20]
    | cons idX idRest ih =>
      have hIdLt : idX < curIdx := hPar idX List.mem_cons_self
      have hParNext : ∀ p ∈ idRest, p < curIdx + 1 := by
        intro p hp
        have h1 := hPar p (List.mem_cons_of_mem idX hp)
        omega
      obtain ⟨hRLen, hRWf, hREval⟩ := ih (curIdx + 1) hParNext
      let idNode : MultiNode19 :=
        { parents   := [idX]
          op        := .affineDot 1 0 [1]
          domainBox := [vecBox]
          localDef  := 0
          jacobian  := [1]
          hessian2  := 0 }
      have hIdWf : WellFormedNode19 numInputs curIdx idNode = true := by
        unfold WellFormedNode19 WellFormedOpArity19
        simp [idNode, hIdLt]
      refine ⟨by simp [compileRoPEVecNodes20, hRLen], ?_, ?_⟩
      · change (WellFormedNode19 numInputs curIdx idNode &&
          wellFormedDAGFrom19 numInputs (curIdx + 1)
            (compileRoPEVecNodes20 vecBox ropeScaleDiv [] idRest)) = true
        rw [hIdWf, hRWf]
        rfl
      · intro inputs acc hAccLen
        simp only [compileRoPEVecNodes20, evalMultiLoop19_cons]
        have hVal : evalMultiStep19 inputs acc idNode = acc ++ [(acc[idX]?).getD 0] := by
          unfold evalMultiStep19 evalMultiOp19
          dsimp only [idNode, List.map, dotInt]
          rw [effScale19_one, nearest_one]
          have h1 : 0 + (1 * (acc[idX]?).getD 0 + 0) = (acc[idX]?).getD 0 := by omega
          rw [h1]
        have hMapClean :
            idRest.map (fun p => ((evalMultiStep19 inputs acc idNode)[p]?).getD 0) =
              idRest.map (fun p => (acc[p]?).getD 0) :=
          map_getD_prefix_eq20 inputs [idNode] acc idRest
            (fun p hp => by rw [hAccLen]; exact hPar p (List.mem_cons_of_mem idX hp))
        have hStepLen : (evalMultiStep19 inputs acc idNode).length = curIdx + 1 := by
          rw [hVal, List.length_append]
          simp [hAccLen]
        rw [hREval inputs (evalMultiStep19 inputs acc idNode) hStepLen, hMapClean, hVal]
        simp only [applyRoPEVec20, List.map_cons, List.append_assoc]
        rfl
  | cons pair csRest =>
    obtain ⟨c, s⟩ := pair
    cases vecSlots with
    | nil =>
      refine ⟨rfl, rfl, ?_⟩
      intro inputs acc _
      simp [compileRoPEVecNodes20, applyRoPEVec20]
    | cons idX tailSlots =>
      cases tailSlots with
      | nil =>
        have hIdLt : idX < curIdx := hPar idX List.mem_cons_self
        let idNode : MultiNode19 :=
          { parents   := [idX]
            op        := .affineDot 1 0 [1]
            domainBox := [vecBox]
            localDef  := 0
            jacobian  := [1]
            hessian2  := 0 }
        have hIdWf : WellFormedNode19 numInputs curIdx idNode = true := by
          unfold WellFormedNode19 WellFormedOpArity19
          simp [idNode, hIdLt]
        refine ⟨rfl, ?_, ?_⟩
        · change (WellFormedNode19 numInputs curIdx idNode && true) = true
          rw [hIdWf]
          rfl
        · intro inputs acc _
          simp only [compileRoPEVecNodes20, evalMultiLoop19_cons, evalMultiLoop19_nil,
            applyRoPEVec20, List.map_cons, List.map_nil]
          unfold evalMultiStep19 evalMultiOp19
          dsimp only [List.map, dotInt]
          rw [effScale19_one, nearest_one]
          have h1 : 0 + (1 * (acc[idX]?).getD 0 + 0) = (acc[idX]?).getD 0 := by omega
          rw [h1]
      | cons idY idRest =>
        have hXLt : idX < curIdx := hPar idX List.mem_cons_self
        have hYLt : idY < curIdx := hPar idY (List.mem_cons_of_mem idX List.mem_cons_self)
        have hParRest : ∀ p ∈ idRest, p < curIdx + 2 := by
          intro p hp
          have h1 := hPar p (List.mem_cons_of_mem idX (List.mem_cons_of_mem idY hp))
          omega
        obtain ⟨hRLen, hRWf, hREval⟩ :=
          compileRoPEVecNodes20_spec numInputs (curIdx + 2) ropeScaleDiv vecBox csRest idRest
            hScale hParRest
        let n1 : MultiNode19 :=
          { parents   := [idX, idY]
            op        := .affineDot ropeScaleDiv 0 [c, -s]
            domainBox := [vecBox, vecBox]
            localDef  := 0
            jacobian  := [c, -s]
            hessian2  := 0 }
        let n2 : MultiNode19 :=
          { parents   := [idX, idY]
            op        := .affineDot ropeScaleDiv 0 [s, c]
            domainBox := [vecBox, vecBox]
            localDef  := 0
            jacobian  := [s, c]
            hessian2  := 0 }
        have hn1Wf : WellFormedNode19 numInputs curIdx n1 = true := by
          unfold WellFormedNode19 WellFormedOpArity19
          simp [n1, hXLt, hYLt, hScale]
        have hn2Wf : WellFormedNode19 numInputs (curIdx + 1) n2 = true := by
          have hXLt1 : idX < curIdx + 1 := by omega
          have hYLt1 : idY < curIdx + 1 := by omega
          unfold WellFormedNode19 WellFormedOpArity19
          simp [n2, hXLt1, hYLt1, hScale]
        refine ⟨by simp [compileRoPEVecNodes20, hRLen], ?_, ?_⟩
        · change (WellFormedNode19 numInputs curIdx n1 &&
            (WellFormedNode19 numInputs (curIdx + 1) n2 &&
             wellFormedDAGFrom19 numInputs (curIdx + 1 + 1)
               (compileRoPEVecNodes20 vecBox ropeScaleDiv csRest idRest))) = true
          rw [hn1Wf, hn2Wf, show curIdx + 1 + 1 = curIdx + 2 by omega, hRWf]
          rfl
        · intro inputs acc hAccLen
          simp only [compileRoPEVecNodes20, evalMultiLoop19_cons]
          let vx := (acc[idX]?).getD 0
          let vy := (acc[idY]?).getD 0
          let rx := Delta.nearest (effScale19 ropeScaleDiv) (c * vx - s * vy)
          let ry := Delta.nearest (effScale19 ropeScaleDiv) (s * vx + c * vy)
          have hStep1 : evalMultiStep19 inputs acc n1 = acc ++ [rx] := by
            unfold evalMultiStep19 evalMultiOp19
            dsimp only [n1, List.map, dotInt, vx, vy, rx]
            have hAlg1 : 0 + (c * (acc[idX]?).getD 0 + (-s * (acc[idY]?).getD 0 + 0)) =
                c * (acc[idX]?).getD 0 - s * (acc[idY]?).getD 0 := by
              rw [Int.neg_mul]
              omega
            rw [hAlg1]
          let acc1 := evalMultiStep19 inputs acc n1
          have hX1 : (acc1[idX]?).getD 0 = vx := by
            dsimp only [acc1, vx]
            rw [hStep1, getElem?_append_left20 acc [rx] (by rw [hAccLen]; exact hXLt)]
          have hY1 : (acc1[idY]?).getD 0 = vy := by
            dsimp only [acc1, vy]
            rw [hStep1, getElem?_append_left20 acc [rx] (by rw [hAccLen]; exact hYLt)]
          have hStep2 : evalMultiStep19 inputs acc1 n2 = acc ++ [rx, ry] := by
            unfold evalMultiStep19 evalMultiOp19
            dsimp only [n2, List.map, dotInt]
            rw [hX1, hY1, hStep1]
            have hAlg2 : 0 + (s * vx + (c * vy + 0)) = s * vx + c * vy := by omega
            rw [hAlg2, List.append_assoc]
            rfl
          let acc2 := evalMultiStep19 inputs acc1 n2
          have hAcc2Len : acc2.length = curIdx + 2 := by
            dsimp only [acc2]
            rw [hStep2, List.length_append]
            simp [hAccLen]
          have hMapRest : idRest.map (fun p => (acc2[p]?).getD 0) =
              idRest.map (fun p => (acc[p]?).getD 0) :=
            map_getD_prefix_eq20 inputs [n1, n2] acc idRest
              (fun p hp => by
                rw [hAccLen]
                exact hPar p (List.mem_cons_of_mem idX (List.mem_cons_of_mem idY hp)))
          rw [hREval inputs acc2 hAcc2Len, hMapRest]
          dsimp only [acc2]
          rw [hStep2]
          simp only [List.map_cons, applyRoPEVec20, List.append_assoc]
          rfl

private def pairwiseMulVals20 : List Int → List Int → List Int
  | [], _ => []
  | _, [] => []
  | x :: xs, y :: ys => (x * y) :: pairwiseMulVals20 xs ys

private theorem dotInt_ones_pairwiseMul20 :
    ∀ (xs ys : List Int), xs.length = ys.length →
      dotInt (List.replicate xs.length (1 : Int)) (pairwiseMulVals20 xs ys) = dotInt xs ys
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | x :: xs, y :: ys, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.length_cons, List.replicate, pairwiseMulVals20, dotInt_cons, Int.one_mul,
      dotInt_ones_pairwiseMul20 xs ys h]

private theorem compilePairwiseMulNodes20_spec (numInputs curIdx : Nat)
    (boxL boxR : Cell18.Box) (slotsL slotsR : List Nat)
    (hLen : slotsL.length = slotsR.length)
    (hParL : ∀ p ∈ slotsL, p < curIdx)
    (hParR : ∀ p ∈ slotsR, p < curIdx) :
    let sub := compilePairwiseMulNodes20 boxL boxR slotsL slotsR
    sub.length = slotsL.length ∧
    wellFormedDAGFrom19 numInputs curIdx sub = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      evalMultiLoop19 inputs sub acc =
        acc ++ pairwiseMulVals20
          (slotsL.map (fun p => (acc[p]?).getD 0))
          (slotsR.map (fun p => (acc[p]?).getD 0)) := by
  induction slotsL generalizing curIdx slotsR with
  | nil =>
    cases slotsR with
    | nil =>
      refine ⟨rfl, rfl, ?_⟩
      intro inputs acc _
      simp [compilePairwiseMulNodes20, pairwiseMulVals20]
    | cons _ _ =>
      simp at hLen
  | cons idL restL ih =>
    cases slotsR with
    | nil =>
      simp at hLen
    | cons idR restR =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      have hLLt : idL < curIdx := hParL idL List.mem_cons_self
      have hRLt : idR < curIdx := hParR idR List.mem_cons_self
      have hParLNext : ∀ p ∈ restL, p < curIdx + 1 := by
        intro p hp
        have h1 := hParL p (List.mem_cons_of_mem idL hp)
        omega
      have hParRNext : ∀ p ∈ restR, p < curIdx + 1 := by
        intro p hp
        have h1 := hParR p (List.mem_cons_of_mem idR hp)
        omega
      obtain ⟨hTLen, hTWf, hTEval⟩ := ih (curIdx + 1) restR hLen hParLNext hParRNext
      let mulNode : MultiNode19 :=
        { parents   := [idL, idR]
          op        := .elemMul 1
          domainBox := [boxL, boxR]
          localDef  := 0
          jacobian  := [boxR.mag, boxL.mag]
          hessian2  := 2 }
      have hMulWf : WellFormedNode19 numInputs curIdx mulNode = true := by
        unfold WellFormedNode19 WellFormedOpArity19
        simp [mulNode, hLLt, hRLt]
      refine ⟨by simp [compilePairwiseMulNodes20, hTLen], ?_, ?_⟩
      · change (WellFormedNode19 numInputs curIdx mulNode &&
          wellFormedDAGFrom19 numInputs (curIdx + 1)
            (compilePairwiseMulNodes20 boxL boxR restL restR)) = true
        rw [hMulWf, hTWf]
        rfl
      · intro inputs acc hAccLen
        simp only [compilePairwiseMulNodes20, evalMultiLoop19_cons]
        have hStep : evalMultiStep19 inputs acc mulNode =
            acc ++ [((acc[idL]?).getD 0) * ((acc[idR]?).getD 0)] := by
          unfold evalMultiStep19 evalMultiOp19
          dsimp only [mulNode, List.map]
          rw [effScale19_one, nearest_one]
        let acc1 := evalMultiStep19 inputs acc mulNode
        have hAcc1Len : acc1.length = curIdx + 1 := by
          dsimp only [acc1]
          rw [hStep, List.length_append]
          simp [hAccLen]
        have hMapL : restL.map (fun p => (acc1[p]?).getD 0) =
            restL.map (fun p => (acc[p]?).getD 0) :=
          map_getD_prefix_eq20 inputs [mulNode] acc restL
            (fun p hp => by rw [hAccLen]; exact hParL p (List.mem_cons_of_mem idL hp))
        have hMapR : restR.map (fun p => (acc1[p]?).getD 0) =
            restR.map (fun p => (acc[p]?).getD 0) :=
          map_getD_prefix_eq20 inputs [mulNode] acc restR
            (fun p hp => by rw [hAccLen]; exact hParR p (List.mem_cons_of_mem idR hp))
        rw [hTEval inputs acc1 hAcc1Len, hMapL, hMapR]
        dsimp only [acc1]
        rw [hStep]
        simp only [List.map_cons, pairwiseMulVals20, List.append_assoc]
        rfl

private theorem compileScaledScoreBlock20_spec (numInputs curIdx scoreScaleDiv : Nat)
    (qSlots kSlots : List Nat) (ropeBox prodQKBox : Cell18.Box)
    (hScale : 0 < scoreScaleDiv)
    (hLen : qSlots.length = kSlots.length)
    (hParQ : ∀ p ∈ qSlots, p < curIdx)
    (hParK : ∀ p ∈ kSlots, p < curIdx) :
    let (blk, sIdx) := compileScaledScoreBlock20 curIdx qSlots kSlots ropeBox prodQKBox scoreScaleDiv
    blk.length = qSlots.length + 1 ∧
    sIdx = curIdx + qSlots.length ∧
    sIdx < curIdx + blk.length ∧
    wellFormedDAGFrom19 numInputs curIdx blk = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      ((evalMultiLoop19 inputs blk acc)[sIdx]?).getD 0 =
        evalScaledScore20 scoreScaleDiv
          (qSlots.map (fun p => (acc[p]?).getD 0))
          (kSlots.map (fun p => (acc[p]?).getD 0)) := by
  obtain ⟨hMulLen, hMulWf, hMulEval⟩ :=
    compilePairwiseMulNodes20_spec numInputs curIdx ropeBox ropeBox qSlots kSlots hLen hParQ hParK
  let mulNodes := compilePairwiseMulNodes20 ropeBox ropeBox qSlots kSlots
  let dH := mulNodes.length
  let prodIdxs := rangeFrom19 curIdx dH
  let ones := List.replicate dH (1 : Int)
  let sumNode : MultiNode19 :=
    { parents   := prodIdxs
      op        := .affineDot scoreScaleDiv 0 ones
      domainBox := List.replicate dH prodQKBox
      localDef  := 0
      jacobian  := ones
      hessian2  := 0 }
  have hBlkLen : (mulNodes ++ [sumNode]).length = qSlots.length + 1 := by
    rw [List.length_append, hMulLen]
    simp
  have hSumWf : wellFormedDAGFrom19 numInputs (curIdx + mulNodes.length) [sumNode] = true := by
    have hParSum : ∀ p ∈ prodIdxs, p < curIdx + mulNodes.length := by
      intro p hp
      obtain ⟨_, hhi⟩ := rangeFrom19_mem_bounds20 curIdx dH p hp
      exact hhi
    have hParBool : prodIdxs.all (fun p => decide (p < curIdx + mulNodes.length)) = true := by
      apply List.all_eq_true.mpr
      intro p hp
      simp only [decide_eq_true_eq]
      exact hParSum p hp
    have hNodeWf : WellFormedNode19 numInputs (curIdx + mulNodes.length) sumNode = true := by
      unfold WellFormedNode19 WellFormedOpArity19
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_replicate, rangeFrom19_length]
      exact ⟨⟨⟨hParBool, rfl⟩, rfl⟩, ⟨hScale, rfl⟩⟩
    simp [wellFormedDAGFrom19, hNodeWf]
  have hAllWf : wellFormedDAGFrom19 numInputs curIdx (mulNodes ++ [sumNode]) = true := by
    rw [wellFormedDAGFrom19_append20, hMulWf, hSumWf]
    rfl
  refine ⟨hBlkLen, by dsimp only [compileScaledScoreBlock20, dH]; rw [hMulLen],
    by rw [hBlkLen]; dsimp only [compileScaledScoreBlock20, dH]; omega, hAllWf, ?_⟩
  intro inputs acc hAccLen
  dsimp only [compileScaledScoreBlock20]
  rw [evalMultiLoop19_append]
  let q := qSlots.map (fun p => (acc[p]?).getD 0)
  let k := kSlots.map (fun p => (acc[p]?).getD 0)
  have hAcc1 : evalMultiLoop19 inputs mulNodes acc = acc ++ pairwiseMulVals20 q k :=
    hMulEval inputs acc hAccLen
  let prods := pairwiseMulVals20 q k
  have hProdsLen : prods.length = dH := by
    dsimp only [dH]
    rw [hMulLen]
    have hqLen : q.length = qSlots.length := by dsimp only [q]; rw [List.length_map]
    have hkLen : k.length = kSlots.length := by dsimp only [k]; rw [List.length_map]
    have hpwLen : ∀ (as bs : List Int), as.length = bs.length →
        (pairwiseMulVals20 as bs).length = as.length := by
      intro as
      induction as with
      | nil =>
        intro bs hbs
        cases bs <;> simp [pairwiseMulVals20] at hbs ⊢
      | cons a asRest ihAs =>
        intro bs hbs
        cases bs with
        | nil => simp at hbs
        | cons b bsRest =>
          simp only [List.length_cons, Nat.succ.injEq] at hbs
          simp only [pairwiseMulVals20, List.length_cons, ihAs bsRest hbs]
    rw [hpwLen q k (by rw [hqLen, hkLen]; exact hLen), hqLen]
  have hGather : prodIdxs.map (fun p => ((acc ++ prods)[p]?).getD 0) = prods := by
    dsimp only [prodIdxs]
    rw [← hAccLen, ← hProdsLen]
    exact map_rangeFrom19_append_vals20 acc prods
  rw [hAcc1]
  simp only [evalMultiLoop19_cons, evalMultiLoop19_nil, evalMultiStep19]
  rw [hGather]
  have hAccProdsLen : (acc ++ prods).length = curIdx + dH := by
    rw [List.length_append, hAccLen, hProdsLen]
  rw [← hAccProdsLen, getElem?_append_at20]
  dsimp only [Option.getD, evalMultiOp19, ones]
  have hqLen : q.length = dH := by
    dsimp only [q, dH]
    rw [List.length_map, hMulLen]
  rw [← hqLen, dotInt_ones_pairwiseMul20 q k
    (by dsimp only [q, k]; rw [List.length_map, List.length_map]; exact hLen), Int.zero_add]
  rfl

private theorem compileVisibleScoresNodes20_spec (numInputs curIdx scoreScaleDiv dHead : Nat)
    (qSlots : List Nat) (kSlotTable : List (List Nat))
    (ropeBox prodQKBox : Cell18.Box) (vis : List Nat)
    (hScale : 0 < scoreScaleDiv)
    (hQLen : qSlots.length = dHead)
    (hParQ : ∀ p ∈ qSlots, p < curIdx)
    (hKTable : ∀ row ∈ kSlotTable, row.length = dHead ∧ ∀ p ∈ row, p < curIdx)
    (hVisBounds : ∀ j ∈ vis, j < kSlotTable.length) :
    let (sub, sIdxs) :=
      compileVisibleScoresNodes20 curIdx qSlots kSlotTable ropeBox prodQKBox scoreScaleDiv vis
    sub.length = vis.length * (dHead + 1) ∧
    sIdxs.length = vis.length ∧
    (∀ p ∈ sIdxs, curIdx ≤ p ∧ p < curIdx + sub.length) ∧
    wellFormedDAGFrom19 numInputs curIdx sub = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      sIdxs.map (fun p => ((evalMultiLoop19 inputs sub acc)[p]?).getD 0) =
        vis.map (fun j =>
          evalScaledScore20 scoreScaleDiv
            (qSlots.map (fun p => (acc[p]?).getD 0))
            (((kSlotTable[j]?).getD []).map (fun p => (acc[p]?).getD 0))) := by
  induction vis generalizing curIdx with
  | nil =>
    refine ⟨by simp [compileVisibleScoresNodes20], rfl, ?_, rfl, ?_⟩
    · intro _ hm
      cases hm
    · intro _ _ _
      rfl
  | cons j jRest ih =>
    have hjLt : j < kSlotTable.length := hVisBounds j List.mem_cons_self
    obtain ⟨hKjLen, hKjPar⟩ := getD_row_mem_table20 hjLt hKTable
    let kj := (kSlotTable[j]?).getD []
    obtain ⟨hBlkLen, hsIdxEq, hsIdxLt, hBlkWf, hBlkEval⟩ :=
      compileScaledScoreBlock20_spec numInputs curIdx scoreScaleDiv qSlots kj
        ropeBox prodQKBox hScale (by rw [hQLen, hKjLen]) hParQ hKjPar
    let blk := (compileScaledScoreBlock20 curIdx qSlots kj ropeBox prodQKBox scoreScaleDiv).1
    let sIdx := (compileScaledScoreBlock20 curIdx qSlots kj ropeBox prodQKBox scoreScaleDiv).2
    have hParQNext : ∀ p ∈ qSlots, p < curIdx + blk.length := by
      intro p hp
      have h1 := hParQ p hp
      omega
    have hKTableNext : ∀ row ∈ kSlotTable, row.length = dHead ∧ ∀ p ∈ row, p < curIdx + blk.length := by
      intro row hr
      obtain ⟨hrL, hrP⟩ := hKTable row hr
      exact ⟨hrL, fun p hp => by have h1 := hrP p hp; omega⟩
    obtain ⟨hRLen, hRIdxsLen, hRBounds, hRWf, hREval⟩ :=
      ih (curIdx + blk.length) hParQNext hKTableNext
        (fun j' hj' => hVisBounds j' (List.mem_cons_of_mem j hj'))
    let restPair := compileVisibleScoresNodes20 (curIdx + blk.length) qSlots kSlotTable
      ropeBox prodQKBox scoreScaleDiv jRest
    have hTotLen : (blk ++ restPair.1).length = (j :: jRest).length * (dHead + 1) := by
      rw [List.length_append, hBlkLen, hQLen, hRLen, List.length_cons, Nat.add_mul]
      omega
    refine ⟨hTotLen, by simp [compileVisibleScoresNodes20, hRIdxsLen], ?_, ?_, ?_⟩
    · intro p hp
      simp only [compileVisibleScoresNodes20] at hp
      rcases List.mem_cons.mp hp with rfl | htail
      · rw [List.length_append]
        exact ⟨by omega, by omega⟩
      · obtain ⟨hlo, hhi⟩ := hRBounds p htail
        rw [List.length_append]
        exact ⟨by omega, by omega⟩
    · simp only [compileVisibleScoresNodes20]
      rw [wellFormedDAGFrom19_append20, hBlkWf, hRWf]
      rfl
    · intro inputs acc hAccLen
      simp only [compileVisibleScoresNodes20, evalMultiLoop19_append, List.map_cons]
      let acc1 := evalMultiLoop19 inputs blk acc
      have hAcc1Len : acc1.length = curIdx + blk.length := by
        dsimp only [acc1]
        rw [evalMultiLoop19_length, hAccLen]
      have hsPres : ((evalMultiLoop19 inputs restPair.1 acc1)[sIdx]?).getD 0 =
          (acc1[sIdx]?).getD 0 := by
        rw [evalMultiLoop19_prefix inputs restPair.1 acc1 (by rw [hAcc1Len]; exact hsIdxLt)]
      rw [hsPres, hBlkEval inputs acc hAccLen, hREval inputs acc1 hAcc1Len]
      have hQPres : qSlots.map (fun p => (acc1[p]?).getD 0) =
          qSlots.map (fun p => (acc[p]?).getD 0) :=
        map_getD_prefix_eq20 inputs blk acc qSlots (fun p hp => by rw [hAccLen]; exact hParQ p hp)
      rw [hQPres]
      apply congrArg (fun tail => evalScaledScore20 scoreScaleDiv
        (qSlots.map (fun p => (acc[p]?).getD 0))
        (kj.map (fun p => (acc[p]?).getD 0)) :: tail)
      have hMapEq : ∀ js : List Nat, (∀ j' ∈ js, j' < kSlotTable.length) →
          js.map (fun j' =>
            evalScaledScore20 scoreScaleDiv
              (qSlots.map (fun p => (acc[p]?).getD 0))
              (((kSlotTable[j']?).getD []).map (fun p => (acc1[p]?).getD 0))) =
          js.map (fun j' =>
            evalScaledScore20 scoreScaleDiv
              (qSlots.map (fun p => (acc[p]?).getD 0))
              (((kSlotTable[j']?).getD []).map (fun p => (acc[p]?).getD 0))) := by
        intro js
        induction js with
        | nil =>
          intro _
          rfl
        | cons j0 jsTail ihJs =>
          intro hjb
          have hj0 := hjb j0 List.mem_cons_self
          obtain ⟨_, hKj0Par⟩ := getD_row_mem_table20 hj0 hKTable
          have hKPres := map_getD_prefix_eq20 inputs blk acc ((kSlotTable[j0]?).getD [])
            (fun p hp => by rw [hAccLen]; exact hKj0Par p hp)
          simp only [List.map_cons, hKPres,
            ihJs (fun j' hj' => hjb j' (List.mem_cons_of_mem j0 hj'))]
      exact hMapEq jRest (fun j' hj' => hVisBounds j' (List.mem_cons_of_mem j hj'))

private theorem compileRowMaxAuxNodes20_spec (numInputs curIdx curMaxIdx : Nat)
    (scoreBox diffMaxBox : Cell18.Box) (sRest : List Nat)
    (hCurLt : curMaxIdx < curIdx)
    (hParRest : ∀ p ∈ sRest, p < curIdx) :
    let (sub, maxIdx) := compileRowMaxAuxNodes20 curIdx curMaxIdx scoreBox diffMaxBox sRest
    sub.length = 3 * sRest.length ∧
    maxIdx < curIdx + sub.length ∧
    wellFormedDAGFrom19 numInputs curIdx sub = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      ((evalMultiLoop19 inputs sub acc)[maxIdx]?).getD 0 =
        listMaxAux20 ((acc[curMaxIdx]?).getD 0)
          (sRest.map (fun p => (acc[p]?).getD 0)) := by
  induction sRest generalizing curIdx curMaxIdx with
  | nil =>
    refine ⟨rfl, by simp [compileRowMaxAuxNodes20]; exact hCurLt, rfl, ?_⟩
    intro _ _ _
    rfl
  | cons sIdx rest ih =>
    have hsLt : sIdx < curIdx := hParRest sIdx List.mem_cons_self
    have hMaxNextLt : curIdx + 2 < curIdx + 3 := by omega
    have hParRestNext : ∀ p ∈ rest, p < curIdx + 3 := by
      intro p hp
      have h1 := hParRest p (List.mem_cons_of_mem sIdx hp)
      omega
    obtain ⟨hTLen, hTMaxLt, hTWf, hTEval⟩ :=
      ih (curIdx + 3) (curIdx + 2) hMaxNextLt hParRestNext
    let diffNode : MultiNode19 :=
      { parents   := [sIdx, curMaxIdx]
        op        := .affineDot 1 0 [1, -1]
        domainBox := [scoreBox, scoreBox]
        localDef  := 0
        jacobian  := [1, -1]
        hessian2  := 0 }
    let reluNode : MultiNode19 :=
      { parents   := [curIdx]
        op        := .pwlUnary 1 0 [(0, 1)]
        domainBox := [diffMaxBox]
        localDef  := 0
        jacobian  := [1]
        hessian2  := 0 }
    let maxNode : MultiNode19 :=
      { parents   := [curMaxIdx, curIdx + 1]
        op        := .residualAdd
        domainBox := [scoreBox, diffMaxBox]
        localDef  := 0
        jacobian  := [1, 1]
        hessian2  := 0 }
    let stepNodes : MultiDAG19 := [diffNode, reluNode, maxNode]
    have hStepWf : wellFormedDAGFrom19 numInputs curIdx stepNodes = true := by
      have h1 : WellFormedNode19 numInputs curIdx diffNode = true := by
        unfold WellFormedNode19 WellFormedOpArity19
        simp [diffNode, hsLt, hCurLt]
      have h2 : WellFormedNode19 numInputs (curIdx + 1) reluNode = true := by
        unfold WellFormedNode19 WellFormedOpArity19
        simp [reluNode]
      have h3 : WellFormedNode19 numInputs (curIdx + 1 + 1) maxNode = true := by
        have hc2 : curMaxIdx < curIdx + 1 + 1 := by omega
        unfold WellFormedNode19 WellFormedOpArity19
        simp [maxNode, hc2]
      simp [stepNodes, wellFormedDAGFrom19, h1, h2, h3]
    let tailPair := compileRowMaxAuxNodes20 (curIdx + 3) (curIdx + 2) scoreBox diffMaxBox rest
    have hSubLen : (stepNodes ++ tailPair.1).length = 3 * (sIdx :: rest).length := by
      rw [List.length_append, hTLen]
      dsimp only [stepNodes, List.length]
      omega
    refine ⟨hSubLen, ?_, ?_, ?_⟩
    · dsimp only [compileRowMaxAuxNodes20]
      rw [List.length_append]
      dsimp only [stepNodes, List.length]
      omega
    · dsimp only [compileRowMaxAuxNodes20]
      rw [wellFormedDAGFrom19_append20, hStepWf]
      dsimp only [stepNodes, List.length]
      rw [show curIdx + 3 = curIdx + 3 by rfl, hTWf]
      rfl
    · intro inputs acc hAccLen
      dsimp only [compileRowMaxAuxNodes20]
      rw [evalMultiLoop19_append]
      let curVal := (acc[curMaxIdx]?).getD 0
      let sVal := (acc[sIdx]?).getD 0
      let dVal := sVal - curVal
      let rVal := Program.act true dVal
      let mVal := curVal + rVal
      have hStep1 : evalMultiStep19 inputs acc diffNode = acc ++ [dVal] := by
        unfold evalMultiStep19 evalMultiOp19
        dsimp only [diffNode, List.map, dotInt, curVal, sVal, dVal]
        rw [effScale19_one, nearest_one]
        have hAlg : 0 + (1 * (acc[sIdx]?).getD 0 + (-1 * (acc[curMaxIdx]?).getD 0 + 0)) =
            (acc[sIdx]?).getD 0 - (acc[curMaxIdx]?).getD 0 := by omega
        rw [hAlg]
      let acc1 := evalMultiStep19 inputs acc diffNode
      have hStep2 : evalMultiStep19 inputs acc1 reluNode = acc ++ [dVal, rVal] := by
        unfold evalMultiStep19 evalMultiOp19
        dsimp only [reluNode, List.map, acc1]
        rw [hStep1, ← hAccLen, getElem?_append_at20]
        dsimp only [Option.getD, evalPWL19, Cell18.pieces]
        rw [effScale19_one, nearest_one, Int.sub_zero, Int.one_mul, Int.add_zero,
          Int.zero_add, List.append_assoc]
        rfl
      let acc2 := evalMultiStep19 inputs acc1 reluNode
      have hStep3 : evalMultiStep19 inputs acc2 maxNode = acc ++ [dVal, rVal, mVal] := by
        unfold evalMultiStep19 evalMultiOp19
        dsimp only [maxNode, List.map, acc2]
        rw [hStep2]
        have hCurPres : (acc ++ [dVal, rVal])[curMaxIdx]? = acc[curMaxIdx]? :=
          getElem?_append_left20 acc [dVal, rVal] (by rw [hAccLen]; exact hCurLt)
        have hReluAt : (acc ++ [dVal, rVal])[curIdx + 1]? = some rVal := by
          rw [← hAccLen]
          exact getElem?_append_right20 acc [dVal, rVal] 1
        rw [hCurPres, hReluAt]
        dsimp only [Option.getD, listSumInt, curVal, mVal]
        rw [Int.add_zero, List.append_assoc]
        rfl
      have hStepAll : evalMultiLoop19 inputs stepNodes acc = acc ++ [dVal, rVal, mVal] := by
        dsimp only [stepNodes]
        simp only [evalMultiLoop19_cons, evalMultiLoop19_nil]
        exact hStep3
      let acc3 := acc ++ [dVal, rVal, mVal]
      have hAcc3Len : acc3.length = curIdx + 3 := by
        dsimp only [acc3]
        rw [List.length_append, hAccLen]
        rfl
      have hMaxAt : (acc3[curIdx + 2]?).getD 0 = (if curVal ≤ sVal then sVal else curVal) := by
        dsimp only [acc3]
        rw [← hAccLen, getElem?_append_right20 acc [dVal, rVal, mVal] 2]
        dsimp only [Option.getD, mVal, rVal, dVal]
        exact reluMaxStep20_eq curVal sVal
      have hRestPres : rest.map (fun p => (acc3[p]?).getD 0) =
          rest.map (fun p => (acc[p]?).getD 0) := by
        dsimp only [acc3]
        rw [← hStepAll]
        exact map_getD_prefix_eq20 inputs stepNodes acc rest
          (fun p hp => by rw [hAccLen]; exact hParRest p (List.mem_cons_of_mem sIdx hp))
      rw [hStepAll, hTEval inputs acc3 hAcc3Len, hMaxAt, hRestPres]
      rfl

private theorem compileRowMaxNodes20_spec (numInputs curIdx : Nat)
    (visScoreIdxs : List Nat) (scoreBox diffMaxBox : Cell18.Box)
    (hNe : visScoreIdxs ≠ [])
    (hPar : ∀ p ∈ visScoreIdxs, p < curIdx) :
    let (sub, maxIdx) := compileRowMaxNodes20 curIdx visScoreIdxs scoreBox diffMaxBox
    sub.length = 3 * (visScoreIdxs.length - 1) ∧
    maxIdx < curIdx + sub.length ∧
    wellFormedDAGFrom19 numInputs curIdx sub = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      ((evalMultiLoop19 inputs sub acc)[maxIdx]?).getD 0 =
        listMaxNonEmpty20 (visScoreIdxs.map (fun p => (acc[p]?).getD 0)) := by
  cases visScoreIdxs with
  | nil =>
    exact False.elim (hNe rfl)
  | cons s0 sRest =>
    have hs0 : s0 < curIdx := hPar s0 List.mem_cons_self
    have hRest : ∀ p ∈ sRest, p < curIdx :=
      fun p hp => hPar p (List.mem_cons_of_mem s0 hp)
    obtain ⟨hL, hM, hW, hE⟩ :=
      compileRowMaxAuxNodes20_spec numInputs curIdx s0 scoreBox diffMaxBox sRest hs0 hRest
    have hSub1 : (s0 :: sRest).length - 1 = sRest.length := by simp
    refine ⟨by simp [compileRowMaxNodes20, hSub1, hL], hM, hW, ?_⟩
    intro inputs acc hAccLen
    simpa only [compileRowMaxNodes20, List.map_cons, listMaxNonEmpty20] using
      hE inputs acc hAccLen

private theorem listSumInt_pairwiseMul_eq_weightedCoordSum20 (coordIdx : Nat) :
    ∀ (ws : List Int) (vRows : List (List Int)),
      ws.length = vRows.length →
      listSumInt (pairwiseMulVals20 ws (vRows.map (fun row => (row[coordIdx]?).getD 0))) =
        weightedCoordSum20 coordIdx ws vRows
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | w :: ws, row :: rows, h => by
    simp only [List.length_cons, Nat.succ.injEq] at h
    simp only [List.map_cons, pairwiseMulVals20, listSumInt_cons, weightedCoordSum20,
      listSumInt_pairwiseMul_eq_weightedCoordSum20 coordIdx ws rows h]

private theorem compileWeightedCoordQuotient20_spec
    (numInputs curIdx denIdx coordIdx expScale dHead : Nat)
    (weightIdxs : List Nat) (visValRows : List (List Nat))
    (weightBox valBox prodWVBox numBox denBox : Cell18.Box)
    (hScale : 1 ≤ expScale)
    (hWNe : weightIdxs ≠ [])
    (hDenLt : denIdx < curIdx)
    (hParW : ∀ p ∈ weightIdxs, p < curIdx)
    (hLenEq : weightIdxs.length = visValRows.length)
    (hCoordLt : coordIdx < dHead)
    (hValRows : ∀ row ∈ visValRows, row.length = dHead ∧ ∀ p ∈ row, p < curIdx) :
    let (blk, qIdx) := compileWeightedCoordQuotient20 curIdx denIdx weightIdxs visValRows
      coordIdx expScale weightBox valBox prodWVBox numBox denBox
    blk.length = weightIdxs.length + 2 ∧
    qIdx = curIdx + weightIdxs.length + 1 ∧
    qIdx < curIdx + blk.length ∧
    wellFormedDAGFrom19 numInputs curIdx blk = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      (expScale : Int) ≤ (acc[denIdx]?).getD 0 →
      ((evalMultiLoop19 inputs blk acc)[qIdx]?).getD 0 =
        Delta.nearest ((acc[denIdx]?).getD 0)
          (weightedCoordSum20 coordIdx
            (weightIdxs.map (fun p => (acc[p]?).getD 0))
            (visValRows.map (fun row => row.map (fun p => (acc[p]?).getD 0)))) := by
  let valCoordIdxs := visValRows.map (fun row => (row[coordIdx]?).getD 0)
  have hValCoordLen : weightIdxs.length = valCoordIdxs.length := by
    dsimp only [valCoordIdxs]
    rw [List.length_map]
    exact hLenEq
  have hParVal : ∀ p ∈ valCoordIdxs, p < curIdx := by
    intro p hp
    obtain ⟨row, hRowMem, hRowEq⟩ := of_mem_map20 (fun row : List Nat => (row[coordIdx]?).getD 0) hp
    rw [← hRowEq]
    obtain ⟨hrLen, hrPar⟩ := hValRows row hRowMem
    exact getD_lt_of_all_lt20 (by rw [hrLen]; exact hCoordLt) hrPar
  obtain ⟨hMulLen, hMulWf, hMulEval⟩ :=
    compilePairwiseMulNodes20_spec numInputs curIdx weightBox valBox weightIdxs valCoordIdxs
      hValCoordLen hParW hParVal
  let prodNodes := compilePairwiseMulNodes20 weightBox valBox weightIdxs valCoordIdxs
  let m := prodNodes.length
  have hmPos : 0 < m := by
    dsimp only [m]
    rw [hMulLen]
    cases weightIdxs with
    | nil => exact False.elim (hWNe rfl)
    | cons _ _ => simp
  let prodIdxs := rangeFrom19 curIdx m
  let numNode : MultiNode19 :=
    { parents   := prodIdxs
      op        := .residualAdd
      domainBox := List.replicate m prodWVBox
      localDef  := 0
      jacobian  := List.replicate m (1 : Int)
      hessian2  := 0 }
  let numIdx := curIdx + m
  let quotNode : MultiNode19 :=
    { parents   := [numIdx, denIdx]
      op        := .layerNorm 1 expScale 1 0
      domainBox := [numBox, denBox]
      localDef  := 0
      jacobian  := [1, numBox.mag]
      hessian2  := 2 }
  have hTailWf : wellFormedDAGFrom19 numInputs (curIdx + m) [numNode, quotNode] = true := by
    have hParNum : prodIdxs.all (fun p => decide (p < curIdx + m)) = true := by
      apply List.all_eq_true.mpr
      intro p hp
      simp only [decide_eq_true_eq]
      exact (rangeFrom19_mem_bounds20 curIdx m p hp).2
    have hNumWf : WellFormedNode19 numInputs (curIdx + m) numNode = true := by
      unfold WellFormedNode19 WellFormedOpArity19
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_replicate, rangeFrom19_length]
      exact ⟨⟨⟨hParNum, rfl⟩, rfl⟩, hmPos⟩
    have hDenLtNext : denIdx < curIdx + m + 1 := by omega
    have hNumLtNext : numIdx < curIdx + m + 1 := by dsimp only [numIdx]; omega
    have hQuotWf : WellFormedNode19 numInputs (curIdx + m + 1) quotNode = true := by
      unfold WellFormedNode19 WellFormedOpArity19
      simp [quotNode, hNumLtNext, hDenLtNext, hScale]
    simp [wellFormedDAGFrom19, hNumWf, hQuotWf]
  have hBlkLen : (prodNodes ++ [numNode, quotNode]).length = weightIdxs.length + 2 := by
    rw [List.length_append, hMulLen]
    rfl
  have hBlkWf : wellFormedDAGFrom19 numInputs curIdx (prodNodes ++ [numNode, quotNode]) = true := by
    rw [wellFormedDAGFrom19_append20, hMulWf, hTailWf]
    rfl
  refine ⟨hBlkLen, by dsimp only [compileWeightedCoordQuotient20, m]; rw [hMulLen],
    by rw [hBlkLen]; dsimp only [compileWeightedCoordQuotient20, m]; omega, hBlkWf, ?_⟩
  intro inputs acc hAccLen hDenGe
  dsimp only [compileWeightedCoordQuotient20]
  rw [evalMultiLoop19_append]
  let ws := weightIdxs.map (fun p => (acc[p]?).getD 0)
  let vs := valCoordIdxs.map (fun p => (acc[p]?).getD 0)
  have hAcc1 : evalMultiLoop19 inputs prodNodes acc = acc ++ pairwiseMulVals20 ws vs :=
    hMulEval inputs acc hAccLen
  let prods := pairwiseMulVals20 ws vs
  have hProdsLen : prods.length = m := by
    dsimp only [prods, m]
    rw [hMulLen]
    have hpw : ∀ (as bs : List Int), as.length = bs.length →
        (pairwiseMulVals20 as bs).length = as.length := by
      intro as
      induction as with
      | nil =>
        intro bs hbs
        cases bs <;> simp [pairwiseMulVals20] at hbs ⊢
      | cons _ asRest ihAs =>
        intro bs hbs
        cases bs with
        | nil => simp at hbs
        | cons _ bsRest =>
          simp only [List.length_cons, Nat.succ.injEq] at hbs
          simp only [pairwiseMulVals20, List.length_cons, ihAs bsRest hbs]
    have hwsL : ws.length = weightIdxs.length := by dsimp only [ws]; rw [List.length_map]
    have hvsL : vs.length = valCoordIdxs.length := by dsimp only [vs]; rw [List.length_map]
    rw [hpw ws vs (by rw [hwsL, hvsL]; exact hValCoordLen), hwsL]
  rw [hAcc1]
  simp only [evalMultiLoop19_cons, evalMultiLoop19_nil]
  have hGatherNum : prodIdxs.map (fun p => ((acc ++ prods)[p]?).getD 0) = prods := by
    dsimp only [prodIdxs]
    rw [← hAccLen, ← hProdsLen]
    exact map_rangeFrom19_append_vals20 acc prods
  let numVal := listSumInt prods
  have hNumStep : evalMultiStep19 inputs (acc ++ prods) numNode =
      (acc ++ prods) ++ [numVal] := by
    unfold evalMultiStep19
    rw [hGatherNum]
    rfl
  rw [hNumStep]
  let acc2 := (acc ++ prods) ++ [numVal]
  have hNumAt : (acc2[numIdx]?).getD 0 = numVal := by
    dsimp only [acc2, numIdx]
    have hLen1 : (acc ++ prods).length = curIdx + m := by
      rw [List.length_append, hAccLen, hProdsLen]
    rw [← hLen1, getElem?_append_at20]
    rfl
  have hDenAt : (acc2[denIdx]?).getD 0 = (acc[denIdx]?).getD 0 := by
    dsimp only [acc2]
    rw [List.append_assoc, getElem?_append_left20 acc (prods ++ [numVal])
      (by rw [hAccLen]; exact hDenLt)]
  let zDen := (acc[denIdx]?).getD 0
  have hScaleNe : expScale ≠ 0 := by omega
  have hEff : effScale19 expScale = (expScale : Int) := by
    unfold effScale19
    rw [if_neg hScaleNe]
  have hZAbs : iabs zDen = zDen := iabs_eq_of_nonneg20 (by dsimp only [zDen]; omega)
  have hNotLt : ¬ (zDen < (expScale : Int)) := by dsimp only [zDen]; omega
  have hDenOp : layerNormDenom19 1 expScale [numVal, zDen] = zDen := by
    unfold layerNormDenom19 layerNormRawMag19
    dsimp only
    rw [if_neg (by rw [hZAbs, hEff]; exact hNotLt), hZAbs, effScale19_one, Int.mul_one]
  have hQuotStep : evalMultiStep19 inputs acc2 quotNode =
      acc2 ++ [Delta.nearest zDen numVal] := by
    unfold evalMultiStep19
    dsimp only [quotNode, List.map]
    rw [hNumAt, hDenAt]
    unfold evalMultiOp19
    dsimp only [zDen] at hDenOp ⊢
    rw [hDenOp, Int.one_mul, Int.zero_add]
  rw [hQuotStep]
  have hAcc2Len : acc2.length = curIdx + m + 1 := by
    dsimp only [acc2]
    rw [List.length_append, List.length_append, hAccLen, hProdsLen]
    rfl
  rw [← hAcc2Len, getElem?_append_at20]
  dsimp only [Option.getD, numVal, prods]
  have hVsMap : vs =
      (visValRows.map (fun row => row.map (fun p => (acc[p]?).getD 0))).map
        (fun vRow => (vRow[coordIdx]?).getD 0) := by
    dsimp only [vs, valCoordIdxs]
    clear hValCoordLen hParVal hMulLen hMulWf hMulEval prodNodes m hmPos prodIdxs
      numNode numIdx quotNode hTailWf hBlkLen hBlkWf hAcc1 prods hProdsLen hGatherNum
      numVal hNumStep acc2 hNumAt hDenAt hQuotStep hAcc2Len
    induction visValRows with
    | nil => rfl
    | cons row rRest ih =>
      obtain ⟨hrLen, _⟩ := hValRows row List.mem_cons_self
      have hRowLookup : ∀ (r : List Nat) (k : Nat), k < r.length →
          (acc[(r[k]?).getD 0]?).getD 0 = ((r.map (fun p => (acc[p]?).getD 0))[k]?).getD 0 := by
        intro r
        induction r with
        | nil =>
          intro k hk
          simp at hk
        | cons p0 pRest ihR =>
          intro k hk
          cases k with
          | zero => rfl
          | succ kNext =>
            simp only [List.length_cons] at hk
            exact ihR kNext (by omega)
      have hHead := hRowLookup row coordIdx (by rw [hrLen]; exact hCoordLt)
      simp only [List.map_cons, hHead,
        ih (fun r hr => hValRows r (List.mem_cons_of_mem row hr))]
  rw [hVsMap, listSumInt_pairwiseMul_eq_weightedCoordSum20 coordIdx ws
    (visValRows.map (fun row => row.map (fun p => (acc[p]?).getD 0)))
    (by dsimp only [ws]; rw [List.length_map, List.length_map]; exact hLenEq)]

private theorem compileAllCoordsQuotient20_spec
    (numInputs curIdx denIdx expScale dHead : Nat)
    (weightIdxs : List Nat) (visValRows : List (List Nat))
    (weightBox valBox prodWVBox numBox denBox : Cell18.Box) (coords : List Nat)
    (hScale : 1 ≤ expScale)
    (hWNe : weightIdxs ≠ [])
    (hDenLt : denIdx < curIdx)
    (hParW : ∀ p ∈ weightIdxs, p < curIdx)
    (hLenEq : weightIdxs.length = visValRows.length)
    (hCoordsLt : ∀ d ∈ coords, d < dHead)
    (hValRows : ∀ row ∈ visValRows, row.length = dHead ∧ ∀ p ∈ row, p < curIdx) :
    let (sub, outIdxs) := compileAllCoordsQuotient20 curIdx denIdx weightIdxs visValRows expScale
      weightBox valBox prodWVBox numBox denBox coords
    sub.length = coords.length * (weightIdxs.length + 2) ∧
    outIdxs.length = coords.length ∧
    (∀ p ∈ outIdxs, curIdx ≤ p ∧ p < curIdx + sub.length) ∧
    wellFormedDAGFrom19 numInputs curIdx sub = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      (expScale : Int) ≤ (acc[denIdx]?).getD 0 →
      outIdxs.map (fun p => ((evalMultiLoop19 inputs sub acc)[p]?).getD 0) =
        coords.map (fun d =>
          Delta.nearest ((acc[denIdx]?).getD 0)
            (weightedCoordSum20 d
              (weightIdxs.map (fun p => (acc[p]?).getD 0))
              (visValRows.map (fun row => row.map (fun p => (acc[p]?).getD 0))))) := by
  induction coords generalizing curIdx with
  | nil =>
    refine ⟨by simp [compileAllCoordsQuotient20], rfl, ?_, rfl, ?_⟩
    · intro _ hm
      cases hm
    · intro _ _ _ _
      rfl
  | cons d dRest ih =>
    have hdLt : d < dHead := hCoordsLt d List.mem_cons_self
    obtain ⟨hBLen, hQEq, hQLt, hBWf, hBEval⟩ :=
      compileWeightedCoordQuotient20_spec numInputs curIdx denIdx d expScale dHead
        weightIdxs visValRows weightBox valBox prodWVBox numBox denBox
        hScale hWNe hDenLt hParW hLenEq hdLt hValRows
    let blk := (compileWeightedCoordQuotient20 curIdx denIdx weightIdxs visValRows d expScale
      weightBox valBox prodWVBox numBox denBox).1
    let qIdx := (compileWeightedCoordQuotient20 curIdx denIdx weightIdxs visValRows d expScale
      weightBox valBox prodWVBox numBox denBox).2
    have hDenNext : denIdx < curIdx + blk.length := by omega
    have hParWNext : ∀ p ∈ weightIdxs, p < curIdx + blk.length := by
      intro p hp
      have h1 := hParW p hp
      omega
    have hValNext : ∀ row ∈ visValRows, row.length = dHead ∧ ∀ p ∈ row, p < curIdx + blk.length := by
      intro row hr
      obtain ⟨hL, hP⟩ := hValRows row hr
      exact ⟨hL, fun p hp => by have h1 := hP p hp; omega⟩
    obtain ⟨hRLen, hROutLen, hRBounds, hRWf, hREval⟩ :=
      ih (curIdx + blk.length) hDenNext hParWNext
        (fun d' hd' => hCoordsLt d' (List.mem_cons_of_mem d hd')) hValNext
    let restPair := compileAllCoordsQuotient20 (curIdx + blk.length) denIdx weightIdxs visValRows
      expScale weightBox valBox prodWVBox numBox denBox dRest
    have hTotLen : (blk ++ restPair.1).length =
        (d :: dRest).length * (weightIdxs.length + 2) := by
      rw [List.length_append, hBLen, hRLen, List.length_cons, Nat.add_mul]
      omega
    refine ⟨hTotLen, by simp [compileAllCoordsQuotient20, hROutLen], ?_, ?_, ?_⟩
    · intro p hp
      simp only [compileAllCoordsQuotient20] at hp
      rcases List.mem_cons.mp hp with rfl | htail
      · rw [List.length_append]
        exact ⟨by omega, by omega⟩
      · obtain ⟨hlo, hhi⟩ := hRBounds p htail
        rw [List.length_append]
        exact ⟨by omega, by omega⟩
    · simp only [compileAllCoordsQuotient20]
      rw [wellFormedDAGFrom19_append20, hBWf, hRWf]
      rfl
    · intro inputs acc hAccLen hDenGe
      simp only [compileAllCoordsQuotient20, evalMultiLoop19_append, List.map_cons]
      let acc1 := evalMultiLoop19 inputs blk acc
      have hAcc1Len : acc1.length = curIdx + blk.length := by
        dsimp only [acc1]
        rw [evalMultiLoop19_length, hAccLen]
      have hqPres : ((evalMultiLoop19 inputs restPair.1 acc1)[qIdx]?).getD 0 =
          (acc1[qIdx]?).getD 0 := by
        rw [evalMultiLoop19_prefix inputs restPair.1 acc1 (by rw [hAcc1Len]; exact hQLt)]
      have hDenPres : (acc1[denIdx]?).getD 0 = (acc[denIdx]?).getD 0 := by
        dsimp only [acc1]
        rw [evalMultiLoop19_prefix inputs blk acc (by rw [hAccLen]; exact hDenLt)]
      have hWPres : weightIdxs.map (fun p => (acc1[p]?).getD 0) =
          weightIdxs.map (fun p => (acc[p]?).getD 0) :=
        map_getD_prefix_eq20 inputs blk acc weightIdxs
          (fun p hp => by rw [hAccLen]; exact hParW p hp)
      have hVPres : visValRows.map (fun row => row.map (fun p => (acc1[p]?).getD 0)) =
          visValRows.map (fun row => row.map (fun p => (acc[p]?).getD 0)) := by
        have hRows : ∀ rows : List (List Nat),
            (∀ r ∈ rows, ∀ p ∈ r, p < curIdx) →
            rows.map (fun row => row.map (fun p => (acc1[p]?).getD 0)) =
            rows.map (fun row => row.map (fun p => (acc[p]?).getD 0)) := by
          intro rows
          induction rows with
          | nil =>
            intro _
            rfl
          | cons r rTail ihR =>
            intro hrAll
            have hr0 := map_getD_prefix_eq20 inputs blk acc r
              (fun p hp => by rw [hAccLen]; exact hrAll r List.mem_cons_self p hp)
            simp only [List.map_cons, hr0,
              ihR (fun r' hr' => hrAll r' (List.mem_cons_of_mem r hr'))]
        exact hRows visValRows (fun r hr => (hValRows r hr).2)
      rw [hqPres, hBEval inputs acc hAccLen hDenGe,
        hREval inputs acc1 hAcc1Len (by rw [hDenPres]; exact hDenGe),
        hDenPres, hWPres, hVPres]

private theorem map_shiftNodes_spec20 (numInputs curIdx maxScoreIdx : Nat)
    (scoreBox : Cell18.Box) (visScoreIdxs : List Nat)
    (hMaxLt : maxScoreIdx < curIdx)
    (hPar : ∀ p ∈ visScoreIdxs, p < curIdx) :
    let shiftNodes : MultiDAG19 :=
      visScoreIdxs.map (fun sIdx =>
        { parents   := [sIdx, maxScoreIdx]
          op        := .affineDot 1 0 [1, -1]
          domainBox := [scoreBox, scoreBox]
          localDef  := 0
          jacobian  := [1, -1]
          hessian2  := 0 })
    shiftNodes.length = visScoreIdxs.length ∧
    wellFormedDAGFrom19 numInputs curIdx shiftNodes = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      evalMultiLoop19 inputs shiftNodes acc =
        acc ++ visScoreIdxs.map (fun sIdx =>
          (acc[sIdx]?).getD 0 - (acc[maxScoreIdx]?).getD 0) := by
  induction visScoreIdxs generalizing curIdx with
  | nil =>
    refine ⟨rfl, rfl, ?_⟩
    intro inputs acc _
    simp
  | cons sIdx sRest ih =>
    have hsLt : sIdx < curIdx := hPar sIdx List.mem_cons_self
    have hMaxNext : maxScoreIdx < curIdx + 1 := by omega
    have hParNext : ∀ p ∈ sRest, p < curIdx + 1 := by
      intro p hp
      have h1 := hPar p (List.mem_cons_of_mem sIdx hp)
      omega
    obtain ⟨hRLen, hRWf, hREval⟩ := ih (curIdx + 1) hMaxNext hParNext
    let hdNode : MultiNode19 :=
      { parents   := [sIdx, maxScoreIdx]
        op        := .affineDot 1 0 [1, -1]
        domainBox := [scoreBox, scoreBox]
        localDef  := 0
        jacobian  := [1, -1]
        hessian2  := 0 }
    have hHdWf : WellFormedNode19 numInputs curIdx hdNode = true := by
      unfold WellFormedNode19 WellFormedOpArity19
      simp [hdNode, hsLt, hMaxLt]
    refine ⟨by simp [hRLen], ?_, ?_⟩
    · simp only [List.map_cons, wellFormedDAGFrom19]
      rw [hHdWf, hRWf]
      rfl
    · intro inputs acc hAccLen
      simp only [List.map_cons, evalMultiLoop19_cons]
      have hStep : evalMultiStep19 inputs acc hdNode =
          acc ++ [(acc[sIdx]?).getD 0 - (acc[maxScoreIdx]?).getD 0] := by
        unfold evalMultiStep19 evalMultiOp19
        dsimp only [hdNode, List.map, dotInt]
        rw [effScale19_one, nearest_one]
        have hAlg : 0 + (1 * (acc[sIdx]?).getD 0 + (-1 * (acc[maxScoreIdx]?).getD 0 + 0)) =
            (acc[sIdx]?).getD 0 - (acc[maxScoreIdx]?).getD 0 := by omega
        rw [hAlg]
      let acc1 := evalMultiStep19 inputs acc hdNode
      have hAcc1Len : acc1.length = curIdx + 1 := by
        dsimp only [acc1]
        rw [hStep, List.length_append, hAccLen]
        rfl
      rw [hREval inputs acc1 hAcc1Len]
      have hMaxPres : (acc1[maxScoreIdx]?).getD 0 = (acc[maxScoreIdx]?).getD 0 := by
        dsimp only [acc1]
        rw [hStep, getElem?_append_left20 acc _ (by rw [hAccLen]; exact hMaxLt)]
      have hTailEq : sRest.map (fun q => (acc1[q]?).getD 0 - (acc1[maxScoreIdx]?).getD 0) =
          sRest.map (fun q => (acc[q]?).getD 0 - (acc[maxScoreIdx]?).getD 0) := by
        rw [hMaxPres]
        have hSub : ∀ qs : List Nat, (∀ q ∈ qs, q < curIdx) →
            qs.map (fun q => (acc1[q]?).getD 0 - (acc[maxScoreIdx]?).getD 0) =
            qs.map (fun q => (acc[q]?).getD 0 - (acc[maxScoreIdx]?).getD 0) := by
          intro qs
          induction qs with
          | nil =>
            intro _
            rfl
          | cons q0 qsTail ihQ =>
            intro hqAll
            have hq0 : (acc1[q0]?).getD 0 = (acc[q0]?).getD 0 := by
              dsimp only [acc1]
              rw [hStep, getElem?_append_left20 acc _ (by rw [hAccLen]; exact hqAll q0 List.mem_cons_self)]
            simp only [List.map_cons, hq0,
              ihQ (fun q' hq' => hqAll q' (List.mem_cons_of_mem q0 hq'))]
        exact hSub sRest (fun q hq => hPar q (List.mem_cons_of_mem sIdx hq))
      rw [hTailEq]
      dsimp only [acc1]
      rw [hStep, List.append_assoc]
      rfl

private theorem map_weightNodes_spec20 (numInputs curIdx expStepPred expLocalDef : Nat)
    (expBias : Int) (expKnots : Cell18.Knots) (shiftBox : Cell18.Box) (shiftIdxs : List Nat)
    (hPar : ∀ p ∈ shiftIdxs, p < curIdx) :
    let expVar := Cell18.variation expKnots
    let weightNodes : MultiDAG19 :=
      shiftIdxs.map (fun shIdx =>
        { parents   := [shIdx]
          op        := .pwlUnary (expStepPred + 1) expBias expKnots
          domainBox := [shiftBox]
          localDef  := expLocalDef
          jacobian  := [expVar]
          hessian2  := 0 })
    weightNodes.length = shiftIdxs.length ∧
    wellFormedDAGFrom19 numInputs curIdx weightNodes = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      evalMultiLoop19 inputs weightNodes acc =
        acc ++ shiftIdxs.map (fun shIdx =>
          evalPWL19 (expStepPred + 1) expBias expKnots ((acc[shIdx]?).getD 0)) := by
  induction shiftIdxs generalizing curIdx with
  | nil =>
    refine ⟨rfl, rfl, ?_⟩
    intro _ _ _
    simp
  | cons shIdx shRest ih =>
    have hshLt : shIdx < curIdx := hPar shIdx List.mem_cons_self
    have hParNext : ∀ p ∈ shRest, p < curIdx + 1 := by
      intro p hp
      have h1 := hPar p (List.mem_cons_of_mem shIdx hp)
      omega
    obtain ⟨hRLen, hRWf, hREval⟩ := ih (curIdx + 1) hParNext
    let hdNode : MultiNode19 :=
      { parents   := [shIdx]
        op        := .pwlUnary (expStepPred + 1) expBias expKnots
        domainBox := [shiftBox]
        localDef  := expLocalDef
        jacobian  := [Cell18.variation expKnots]
        hessian2  := 0 }
    have hHdWf : WellFormedNode19 numInputs curIdx hdNode = true := by
      unfold WellFormedNode19 WellFormedOpArity19
      simp [hdNode, hshLt]
    refine ⟨by simp [hRLen], ?_, ?_⟩
    · simp only [List.map_cons, wellFormedDAGFrom19]
      rw [hHdWf, hRWf]
      rfl
    · intro inputs acc hAccLen
      simp only [List.map_cons, evalMultiLoop19_cons]
      have hStep : evalMultiStep19 inputs acc hdNode =
          acc ++ [evalPWL19 (expStepPred + 1) expBias expKnots ((acc[shIdx]?).getD 0)] :=
        rfl
      let acc1 := evalMultiStep19 inputs acc hdNode
      have hAcc1Len : acc1.length = curIdx + 1 := by
        dsimp only [acc1]
        rw [hStep, List.length_append, hAccLen]
        rfl
      rw [hREval inputs acc1 hAcc1Len]
      have hTailEq :
          shRest.map (fun q => evalPWL19 (expStepPred + 1) expBias expKnots ((acc1[q]?).getD 0)) =
          shRest.map (fun q => evalPWL19 (expStepPred + 1) expBias expKnots ((acc[q]?).getD 0)) := by
        have hSub : ∀ qs : List Nat, (∀ q ∈ qs, q < curIdx) →
            qs.map (fun q => evalPWL19 (expStepPred + 1) expBias expKnots ((acc1[q]?).getD 0)) =
            qs.map (fun q => evalPWL19 (expStepPred + 1) expBias expKnots ((acc[q]?).getD 0)) := by
          intro qs
          induction qs with
          | nil =>
            intro _
            rfl
          | cons q0 qsTail ihQ =>
            intro hqAll
            have hq0 : (acc1[q0]?).getD 0 = (acc[q0]?).getD 0 := by
              dsimp only [acc1]
              rw [hStep, getElem?_append_left20 acc _ (by rw [hAccLen]; exact hqAll q0 List.mem_cons_self)]
            simp only [List.map_cons, hq0,
              ihQ (fun q' hq' => hqAll q' (List.mem_cons_of_mem q0 hq'))]
        exact hSub shRest (fun q hq => hPar q (List.mem_cons_of_mem shIdx hq))
      rw [hTailEq]
      dsimp only [acc1]
      rw [hStep, List.append_assoc]
      rfl

/-- Exact per-row attention node count (`m` visible keys, head dimension `dHead`):
    `m * (dHead + 1)` score nodes + `3 * (m - 1)` row-max nodes + `2 * m + 1 + dHead * (m + 2)`
    shifted-softmax & guarded-quotient nodes. -/
def rowAttnNodeCount20 (dHead m : Nat) : Nat :=
  m * (dHead + 1) + 3 * (m - 1) + (2 * m + 1 + dHead * (m + 2))

private theorem compileShiftedSoftmaxRowNodes20_spec
    (numInputs curIdx dHead maxScoreIdx expScale expStepPred mExp expLocalDef : Nat)
    (visScoreIdxs : List Nat) (visValRows : List (List Nat))
    (expSample : Int → Int) (boxes : AttnBoxes20)
    (hScale : 1 ≤ expScale)
    (hVisNe : visScoreIdxs ≠ [])
    (hMaxLt : maxScoreIdx < curIdx)
    (hParS : ∀ p ∈ visScoreIdxs, p < curIdx)
    (hValLen : visScoreIdxs.length = visValRows.length)
    (hValRows : ∀ row ∈ visValRows, row.length = dHead ∧ ∀ p ∈ row, p < curIdx) :
    let expBias := compileExpBias20 expStepPred mExp expSample
    let expKnots := compileExpKnots20 expStepPred mExp expSample
    let (sub, outIdxs) := compileShiftedSoftmaxRowNodes20 curIdx dHead visScoreIdxs maxScoreIdx
      visValRows expScale expStepPred expBias expKnots expLocalDef boxes
    sub.length = 2 * visScoreIdxs.length + 1 + dHead * (visScoreIdxs.length + 2) ∧
    outIdxs.length = dHead ∧
    (∀ p ∈ outIdxs, curIdx ≤ p ∧ p < curIdx + sub.length) ∧
    wellFormedDAGFrom19 numInputs curIdx sub = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      (acc[maxScoreIdx]?).getD 0 =
        listMaxNonEmpty20 (visScoreIdxs.map (fun p => (acc[p]?).getD 0)) →
      expSample 0 = (expScale : Int) →
      (∀ z : Int, z ≤ 0 → 0 ≤ expSample z ∧ expSample z ≤ (expScale : Int)) →
      outIdxs.map (fun p => ((evalMultiLoop19 inputs sub acc)[p]?).getD 0) =
        evalShiftedSoftmaxRowVec20 dHead (evalExpPWL20 expStepPred mExp expSample)
          (visScoreIdxs.map (fun p => (acc[p]?).getD 0))
          (visValRows.map (fun row => row.map (fun p => (acc[p]?).getD 0))) := by
  let m := visScoreIdxs.length
  have hmPos : 0 < m := by
    dsimp only [m]
    cases visScoreIdxs with
    | nil => exact False.elim (hVisNe rfl)
    | cons _ _ => simp
  let expBias := compileExpBias20 expStepPred mExp expSample
  let expKnots := compileExpKnots20 expStepPred mExp expSample
  obtain ⟨hShLen, hShWf, hShEval⟩ :=
    map_shiftNodes_spec20 numInputs curIdx maxScoreIdx boxes.scoreBox visScoreIdxs hMaxLt hParS
  let shiftIdxs := rangeFrom19 curIdx m
  have hParShift : ∀ p ∈ shiftIdxs, p < curIdx + m := by
    intro p hp
    exact (rangeFrom19_mem_bounds20 curIdx m p hp).2
  obtain ⟨hWtLen, hWtWf, hWtEval⟩ :=
    map_weightNodes_spec20 numInputs (curIdx + m) expStepPred expLocalDef expBias expKnots
      boxes.shiftBox shiftIdxs hParShift
  let weightIdxs := rangeFrom19 (curIdx + m) m
  have hWNe : weightIdxs ≠ [] := by
    dsimp only [weightIdxs]
    cases hmEq : m with
    | zero => omega
    | succ _ => simp [rangeFrom19]
  let denIdx := curIdx + 2 * m
  let denNode : MultiNode19 :=
    { parents   := weightIdxs
      op        := .residualAdd
      domainBox := List.replicate m boxes.weightBox
      localDef  := 0
      jacobian  := List.replicate m (1 : Int)
      hessian2  := 0 }
  have hDenWf : wellFormedDAGFrom19 numInputs denIdx [denNode] = true := by
    have hParDen : weightIdxs.all (fun p => decide (p < denIdx)) = true := by
      apply List.all_eq_true.mpr
      intro p hp
      simp only [decide_eq_true_eq]
      have hb := (rangeFrom19_mem_bounds20 (curIdx + m) m p hp).2
      dsimp only [denIdx]
      omega
    have hNodeWf : WellFormedNode19 numInputs denIdx denNode = true := by
      unfold WellFormedNode19 WellFormedOpArity19
      simp only [Bool.and_eq_true, decide_eq_true_eq, List.length_replicate, rangeFrom19_length]
      exact ⟨⟨⟨hParDen, rfl⟩, rfl⟩, hmPos⟩
    simp [wellFormedDAGFrom19, hNodeWf]
  have hDenLtNext : denIdx < denIdx + 1 := by omega
  have hParWCoord : ∀ p ∈ weightIdxs, p < denIdx + 1 := by
    intro p hp
    have hb := (rangeFrom19_mem_bounds20 (curIdx + m) m p hp).2
    dsimp only [denIdx]
    omega
  have hWValLen : weightIdxs.length = visValRows.length := by
    dsimp only [weightIdxs]
    rw [rangeFrom19_length]
    exact hValLen
  have hCoordsLt : ∀ d ∈ rangeFrom19 0 dHead, d < dHead := by
    intro d hd
    have hb := (rangeFrom19_mem_bounds20 0 dHead d hd).2
    omega
  have hValRowsCoord : ∀ row ∈ visValRows, row.length = dHead ∧ ∀ p ∈ row, p < denIdx + 1 := by
    intro row hr
    obtain ⟨hL, hP⟩ := hValRows row hr
    exact ⟨hL, fun p hp => by have h1 := hP p hp; dsimp only [denIdx]; omega⟩
  obtain ⟨hCLen, hCOutLen, hCBounds, hCWf, hCEval⟩ :=
    compileAllCoordsQuotient20_spec numInputs (denIdx + 1) denIdx expScale dHead
      weightIdxs visValRows boxes.weightBox boxes.qkvBox boxes.prodWVBox
      boxes.numBox boxes.denBox (rangeFrom19 0 dHead)
      hScale hWNe hDenLtNext hParWCoord hWValLen hCoordsLt hValRowsCoord
  let shiftNodes : MultiDAG19 :=
    visScoreIdxs.map (fun sIdx =>
      { parents   := [sIdx, maxScoreIdx]
        op        := .affineDot 1 0 [1, -1]
        domainBox := [boxes.scoreBox, boxes.scoreBox]
        localDef  := 0
        jacobian  := [1, -1]
        hessian2  := 0 })
  let weightNodes : MultiDAG19 :=
    shiftIdxs.map (fun shIdx =>
      { parents   := [shIdx]
        op        := .pwlUnary (expStepPred + 1) expBias expKnots
        domainBox := [boxes.shiftBox]
        localDef  := expLocalDef
        jacobian  := [Cell18.variation expKnots]
        hessian2  := 0 })
  let coordPair := compileAllCoordsQuotient20 (denIdx + 1) denIdx weightIdxs visValRows expScale
    boxes.weightBox boxes.qkvBox boxes.prodWVBox boxes.numBox boxes.denBox (rangeFrom19 0 dHead)
  have hWtLenM : weightNodes.length = m := by
    dsimp only [weightNodes, shiftIdxs] at hWtLen ⊢
    rw [hWtLen, rangeFrom19_length]
  have hTotLen : (shiftNodes ++ weightNodes ++ [denNode] ++ coordPair.1).length =
      2 * m + 1 + dHead * (m + 2) := by
    rw [List.length_append, List.length_append, List.length_append,
      hShLen, hWtLenM, hCLen]
    dsimp only [weightIdxs]
    rw [rangeFrom19_length, rangeFrom19_length]
    dsimp only [List.length, m]
    omega
  have hTotWf : wellFormedDAGFrom19 numInputs curIdx
      (shiftNodes ++ weightNodes ++ [denNode] ++ coordPair.1) = true := by
    rw [wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20,
      hShWf, hShLen]
    dsimp only [m] at hWtWf hWtLenM
    rw [hWtWf, hWtLenM, show curIdx + visScoreIdxs.length + visScoreIdxs.length = denIdx by
      dsimp only [denIdx, m]; omega, hDenWf]
    dsimp only [List.length]
    rw [hCWf]
    rfl
  refine ⟨hTotLen, by dsimp only [compileShiftedSoftmaxRowNodes20]; rw [hCOutLen, rangeFrom19_length],
    ?_, hTotWf, ?_⟩
  · intro p hp
    dsimp only [compileShiftedSoftmaxRowNodes20] at hp
    obtain ⟨hlo, hhi⟩ := hCBounds p hp
    rw [hTotLen]
    have hCLenEq : coordPair.1.length = dHead * (m + 2) := by
      rw [hCLen, rangeFrom19_length]
      dsimp only [weightIdxs]
      rw [rangeFrom19_length]
    dsimp only [denIdx] at hlo hhi
    omega
  · intro inputs acc hAccLen hMaxVal hExp0 hExpRange
    dsimp only [compileShiftedSoftmaxRowNodes20]
    rw [evalMultiLoop19_append, evalMultiLoop19_append, evalMultiLoop19_append]
    let visScores := visScoreIdxs.map (fun p => (acc[p]?).getD 0)
    have hVisScoresNe : visScores ≠ [] := by
      dsimp only [visScores]
      cases visScoreIdxs with
      | nil => exact False.elim (hVisNe rfl)
      | cons _ _ => simp
    let sMax := listMaxNonEmpty20 visScores
    let shifted := visScores.map (fun s => s - sMax)
    have hShiftedEq : visScoreIdxs.map (fun sIdx => (acc[sIdx]?).getD 0 - (acc[maxScoreIdx]?).getD 0) =
        shifted := by
      rw [hMaxVal]
      dsimp only [shifted, sMax, visScores]
      induction visScoreIdxs with
      | nil => rfl
      | cons _ _ ihS => simp only [List.map_cons, ihS]
    let acc1 := evalMultiLoop19 inputs shiftNodes acc
    have hAcc1Eq : acc1 = acc ++ shifted := by
      dsimp only [acc1]
      rw [hShEval inputs acc hAccLen, hShiftedEq]
    have hShiftedLen : shifted.length = m := by
      dsimp only [shifted, visScores, m]
      rw [List.length_map, List.length_map]
    have hAcc1Len : acc1.length = curIdx + m := by
      rw [hAcc1Eq, List.length_append, hAccLen, hShiftedLen]
    let expHat := evalExpPWL20 expStepPred mExp expSample
    let weights := shifted.map expHat
    have hGatherShift : shiftIdxs.map (fun p => (acc1[p]?).getD 0) = shifted := by
      rw [hAcc1Eq]
      dsimp only [shiftIdxs]
      rw [← hAccLen, ← hShiftedLen]
      exact map_rangeFrom19_append_vals20 acc shifted
    let acc2 := evalMultiLoop19 inputs weightNodes acc1
    have hAcc2Eq : acc2 = acc1 ++ weights := by
      dsimp only [acc2]
      rw [hWtEval inputs acc1 hAcc1Len]
      have hMapW : shiftIdxs.map (fun shIdx =>
          evalPWL19 (expStepPred + 1) expBias expKnots ((acc1[shIdx]?).getD 0)) =
          (shiftIdxs.map (fun shIdx => (acc1[shIdx]?).getD 0)).map expHat := by
        induction shiftIdxs with
        | nil => rfl
        | cons _ _ ihW =>
          simp only [List.map_cons, ihW]
          rfl
      rw [hMapW, hGatherShift]
    have hWeightsLen : weights.length = m := by
      dsimp only [weights]
      rw [List.length_map, hShiftedLen]
    have hGatherW : weightIdxs.map (fun p => (acc2[p]?).getD 0) = weights := by
      rw [hAcc2Eq]
      dsimp only [weightIdxs]
      rw [← hAcc1Len, ← hWeightsLen]
      exact map_rangeFrom19_append_vals20 acc1 weights
    let zHat := listSumInt weights
    let acc3 := evalMultiLoop19 inputs [denNode] acc2
    have hAcc3Eq : acc3 = acc2 ++ [zHat] := by
      dsimp only [acc3]
      simp only [evalMultiLoop19_cons, evalMultiLoop19_nil, evalMultiStep19]
      rw [hGatherW]
      rfl
    have hAcc2Len : acc2.length = denIdx := by
      rw [hAcc2Eq, List.length_append, hAcc1Len, hWeightsLen]
      dsimp only [denIdx]
      omega
    have hAcc3Len : acc3.length = denIdx + 1 := by
      rw [hAcc3Eq, List.length_append, hAcc2Len]
      rfl
    have hDenAt3 : (acc3[denIdx]?).getD 0 = zHat := by
      rw [hAcc3Eq, ← hAcc2Len, getElem?_append_at20]
      rfl
    have hWeightsRewrite : weights = visScores.map (fun s => expHat (s - sMax)) := by
      dsimp only [weights, shifted]
      clear hAcc1Eq hAcc2Eq hAcc3Eq hGatherShift hGatherW hDenAt3
      induction visScores with
      | nil => rfl
      | cons _ _ ihV => simp only [List.map_cons, ihV]
    have hDenPosSpec := (constructiveExpPWL20_range_and_zero_exact
      expStepPred mExp expScale expSample visScores hScale hExp0 hExpRange hVisScoresNe).2.2.2.2.1
    have hZGe : (expScale : Int) ≤ (acc3[denIdx]?).getD 0 := by
      rw [hDenAt3]
      dsimp only [zHat]
      rw [hWeightsRewrite]
      exact hDenPosSpec
    have hWAt3 : weightIdxs.map (fun p => (acc3[p]?).getD 0) = weights := by
      have hPres := map_getD_prefix_eq20 inputs [denNode] acc2 weightIdxs
        (fun p hp => by
          rw [hAcc2Len]
          have hb := (rangeFrom19_mem_bounds20 (curIdx + m) m p hp).2
          dsimp only [denIdx]
          omega)
      dsimp only [acc3]
      rw [hPres, hGatherW]
    have hVAt3 : visValRows.map (fun row => row.map (fun p => (acc3[p]?).getD 0)) =
        visValRows.map (fun row => row.map (fun p => (acc[p]?).getD 0)) := by
      have hPrefNodes : acc3 = evalMultiLoop19 inputs (shiftNodes ++ weightNodes ++ [denNode]) acc := by
        rw [evalMultiLoop19_append, evalMultiLoop19_append]
      rw [hPrefNodes]
      have hRows : ∀ rows : List (List Nat),
          (∀ r ∈ rows, ∀ p ∈ r, p < curIdx) →
          rows.map (fun row => row.map (fun p =>
            ((evalMultiLoop19 inputs (shiftNodes ++ weightNodes ++ [denNode]) acc)[p]?).getD 0)) =
          rows.map (fun row => row.map (fun p => (acc[p]?).getD 0)) := by
        intro rows
        induction rows with
        | nil =>
          intro _
          rfl
        | cons r rTail ihR =>
          intro hrAll
          have hr0 := map_getD_prefix_eq20 inputs (shiftNodes ++ weightNodes ++ [denNode]) acc r
            (fun p hp => by rw [hAccLen]; exact hrAll r List.mem_cons_self p hp)
          simp only [List.map_cons, hr0,
            ihR (fun r' hr' => hrAll r' (List.mem_cons_of_mem r hr'))]
      exact hRows visValRows (fun r hr => (hValRows r hr).2)
    have hCoordRes := hCEval inputs acc3 hAcc3Len hZGe
    dsimp only [acc3, acc2, acc1] at hCoordRes hDenAt3 hWAt3 hVAt3
    rw [hCoordRes, hDenAt3, hWAt3, hVAt3, hWeightsRewrite]
    rfl


private theorem validMatrixAndBias20_unpack {rows cols : Nat}
    {ws : List (List Int)} {bs : List Int}
    (h : validMatrixAndBias20 rows cols ws bs = true) :
    ws.length = rows ∧ bs.length = rows ∧ ∀ row ∈ ws, row.length = cols := by
  unfold validMatrixAndBias20 at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  exact ⟨h.1.1, h.1.2, h.2⟩

private theorem compileHeadTokenQKV20_spec (numInputs curIdx t : Nat)
    (tokParents : List Nat) (cfg : MultiHeadAttnConfig20) (hw : HeadWeights20)
    (boxes : AttnBoxes20)
    (hProjPos : 0 < cfg.projScaleDiv)
    (hRopePos : 0 < cfg.ropeScaleDiv)
    (hTokLen : tokParents.length = cfg.dModel)
    (hParTok : ∀ p ∈ tokParents, p < curIdx)
    (hHwValid : validHeadWeights20 cfg.dModel cfg.dHead hw = true) :
    let (blk, (qIds, kIds, vIds)) := compileHeadTokenQKV20 curIdx t tokParents cfg hw boxes
    blk.length = 5 * cfg.dHead ∧
    qIds.length = cfg.dHead ∧
    kIds.length = cfg.dHead ∧
    vIds.length = cfg.dHead ∧
    (∀ p ∈ qIds, p < curIdx + blk.length) ∧
    (∀ p ∈ kIds, p < curIdx + blk.length) ∧
    (∀ p ∈ vIds, p < curIdx + blk.length) ∧
    wellFormedDAGFrom19 numInputs curIdx blk = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      let x := tokParents.map (fun p => (acc[p]?).getD 0)
      let acc' := evalMultiLoop19 inputs blk acc
      qIds.map (fun p => (acc'[p]?).getD 0) =
        applyRoPEVec20 cfg.ropeScaleDiv (cfg.ropeTable t)
          (evalLinearRows20 cfg.projScaleDiv x hw.wQ hw.bQ) ∧
      kIds.map (fun p => (acc'[p]?).getD 0) =
        applyRoPEVec20 cfg.ropeScaleDiv (cfg.ropeTable t)
          (evalLinearRows20 cfg.projScaleDiv x hw.wK hw.bK) ∧
      vIds.map (fun p => (acc'[p]?).getD 0) =
        evalLinearRows20 cfg.projScaleDiv x hw.wV hw.bV := by
  unfold validHeadWeights20 at hHwValid
  simp only [Bool.and_eq_true] at hHwValid
  obtain ⟨⟨hwQ, hbQ, hColsQ⟩, hQRest⟩ :=
    ⟨validMatrixAndBias20_unpack hHwValid.1.1, hHwValid.1.2⟩
  obtain ⟨hwK, hbK, hColsK⟩ := validMatrixAndBias20_unpack hQRest
  obtain ⟨hwV, hbV, hColsV⟩ := validMatrixAndBias20_unpack hHwValid.2
  obtain ⟨hQLinLen, hQLinWf, hQLinEval⟩ :=
    compileLinearRowsNodes20_spec numInputs curIdx cfg.projScaleDiv tokParents boxes.inBox
      hw.wQ hw.bQ hProjPos hParTok (by rw [hwQ, hbQ])
      (fun r hr => by rw [hColsQ r hr, hTokLen])
  let qLin := compileLinearRowsNodes20 tokParents boxes.inBox cfg.projScaleDiv hw.wQ hw.bQ
  let idx1 := curIdx + qLin.length
  let qRawIds := rangeFrom19 curIdx qLin.length
  have hParQRaw : ∀ p ∈ qRawIds, p < idx1 :=
    fun p hp => (rangeFrom19_mem_bounds20 curIdx qLin.length p hp).2
  obtain ⟨hQRopeLen, hQRopeWf, hQRopeEval⟩ :=
    compileRoPEVecNodes20_spec numInputs idx1 cfg.ropeScaleDiv boxes.qkvBox (cfg.ropeTable t)
      qRawIds hRopePos hParQRaw
  let qRope := compileRoPEVecNodes20 boxes.qkvBox cfg.ropeScaleDiv (cfg.ropeTable t) qRawIds
  let idx2 := idx1 + qRope.length
  let qRotIds := rangeFrom19 idx1 qRope.length
  have hParTok2 : ∀ p ∈ tokParents, p < idx2 := by
    intro p hp
    have h1 := hParTok p hp
    dsimp only [idx2, idx1]
    omega
  obtain ⟨hKLinLen, hKLinWf, hKLinEval⟩ :=
    compileLinearRowsNodes20_spec numInputs idx2 cfg.projScaleDiv tokParents boxes.inBox
      hw.wK hw.bK hProjPos hParTok2 (by rw [hwK, hbK])
      (fun r hr => by rw [hColsK r hr, hTokLen])
  let kLin := compileLinearRowsNodes20 tokParents boxes.inBox cfg.projScaleDiv hw.wK hw.bK
  let idx3 := idx2 + kLin.length
  let kRawIds := rangeFrom19 idx2 kLin.length
  have hParKRaw : ∀ p ∈ kRawIds, p < idx3 :=
    fun p hp => (rangeFrom19_mem_bounds20 idx2 kLin.length p hp).2
  obtain ⟨hKRopeLen, hKRopeWf, hKRopeEval⟩ :=
    compileRoPEVecNodes20_spec numInputs idx3 cfg.ropeScaleDiv boxes.qkvBox (cfg.ropeTable t)
      kRawIds hRopePos hParKRaw
  let kRope := compileRoPEVecNodes20 boxes.qkvBox cfg.ropeScaleDiv (cfg.ropeTable t) kRawIds
  let idx4 := idx3 + kRope.length
  let kRotIds := rangeFrom19 idx3 kRope.length
  have hParTok4 : ∀ p ∈ tokParents, p < idx4 := by
    intro p hp
    have h1 := hParTok p hp
    dsimp only [idx4, idx3, idx2, idx1]
    omega
  obtain ⟨hVLinLen, hVLinWf, hVLinEval⟩ :=
    compileLinearRowsNodes20_spec numInputs idx4 cfg.projScaleDiv tokParents boxes.inBox
      hw.wV hw.bV hProjPos hParTok4 (by rw [hwV, hbV])
      (fun r hr => by rw [hColsV r hr, hTokLen])
  let vLin := compileLinearRowsNodes20 tokParents boxes.inBox cfg.projScaleDiv hw.wV hw.bV
  let vIds := rangeFrom19 idx4 vLin.length
  have hQLD : qLin.length = cfg.dHead := by dsimp only [qLin]; rw [hQLinLen, hwQ]
  have hQRD : qRope.length = cfg.dHead := by
    dsimp only [qRope, qRawIds]; rw [hQRopeLen, rangeFrom19_length, hQLD]
  have hKLD : kLin.length = cfg.dHead := by dsimp only [kLin]; rw [hKLinLen, hwK]
  have hKRD : kRope.length = cfg.dHead := by
    dsimp only [kRope, kRawIds]; rw [hKRopeLen, rangeFrom19_length, hKLD]
  have hVLD : vLin.length = cfg.dHead := by dsimp only [vLin]; rw [hVLinLen, hwV]
  let blk := qLin ++ qRope ++ kLin ++ kRope ++ vLin
  have hBlkLen : blk.length = 5 * cfg.dHead := by
    dsimp only [blk]
    rw [List.length_append, List.length_append, List.length_append, List.length_append,
      hQLD, hQRD, hKLD, hKRD, hVLD]
    omega
  have hQRotBnd : ∀ p ∈ qRotIds, p < curIdx + blk.length := by
    intro p hp
    have hb := (rangeFrom19_mem_bounds20 idx1 qRope.length p hp).2
    rw [hBlkLen]
    dsimp only [idx1] at hb
    omega
  have hKRotBnd : ∀ p ∈ kRotIds, p < curIdx + blk.length := by
    intro p hp
    have hb := (rangeFrom19_mem_bounds20 idx3 kRope.length p hp).2
    rw [hBlkLen]
    dsimp only [idx3, idx2, idx1] at hb
    omega
  have hVBnd : ∀ p ∈ vIds, p < curIdx + blk.length := by
    intro p hp
    have hb := (rangeFrom19_mem_bounds20 idx4 vLin.length p hp).2
    rw [hBlkLen]
    dsimp only [idx4, idx3, idx2, idx1] at hb
    omega
  have hBlkWf : wellFormedDAGFrom19 numInputs curIdx blk = true := by
    dsimp only [blk]
    rw [wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20,
      wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20]
    have h12 : curIdx + qLin.length = idx1 := rfl
    have h23 : curIdx + (qLin ++ qRope).length = idx2 := by
      rw [List.length_append]; dsimp only [idx2, idx1]; omega
    have h34 : curIdx + (qLin ++ qRope ++ kLin).length = idx3 := by
      rw [List.length_append, List.length_append]; dsimp only [idx3, idx2, idx1]; omega
    have h45 : curIdx + (qLin ++ qRope ++ kLin ++ kRope).length = idx4 := by
      rw [List.length_append, List.length_append, List.length_append]
      dsimp only [idx4, idx3, idx2, idx1]; omega
    rw [h12, h23, h34, h45, hQLinWf, hQRopeWf, hKLinWf, hKRopeWf, hVLinWf]
    rfl
  refine ⟨hBlkLen,
    by dsimp only [compileHeadTokenQKV20, qRotIds]; rw [rangeFrom19_length, hQRD],
    by dsimp only [compileHeadTokenQKV20, kRotIds]; rw [rangeFrom19_length, hKRD],
    by dsimp only [compileHeadTokenQKV20, vIds]; rw [rangeFrom19_length, hVLD],
    hQRotBnd, hKRotBnd, hVBnd, hBlkWf, ?_⟩
  intro inputs acc hAccLen
  dsimp only [compileHeadTokenQKV20]
  let x := tokParents.map (fun p => (acc[p]?).getD 0)
  let qVec := evalLinearRows20 cfg.projScaleDiv x hw.wQ hw.bQ
  let qRotVec := applyRoPEVec20 cfg.ropeScaleDiv (cfg.ropeTable t) qVec
  let kVec := evalLinearRows20 cfg.projScaleDiv x hw.wK hw.bK
  let kRotVec := applyRoPEVec20 cfg.ropeScaleDiv (cfg.ropeTable t) kVec
  let vVec := evalLinearRows20 cfg.projScaleDiv x hw.wV hw.bV
  have hQVecLen : qVec.length = qLin.length := by
    dsimp only [qVec]
    rw [evalLinearRows20_length _ _ _ _ (by rw [hwQ, hbQ]), hwQ, hQLD]
  have hQRotVecLen : qRotVec.length = qRope.length := by
    dsimp only [qRotVec]
    rw [applyRoPEVec20_length, hQVecLen, hQLD, hQRD]
  have hKVecLen : kVec.length = kLin.length := by
    dsimp only [kVec]
    rw [evalLinearRows20_length _ _ _ _ (by rw [hwK, hbK]), hwK, hKLD]
  have hKRotVecLen : kRotVec.length = kRope.length := by
    dsimp only [kRotVec]
    rw [applyRoPEVec20_length, hKVecLen, hKLD, hKRD]
  have hVVecLen : vVec.length = vLin.length := by
    dsimp only [vVec]
    rw [evalLinearRows20_length _ _ _ _ (by rw [hwV, hbV]), hwV, hVLD]
  let acc1 := evalMultiLoop19 inputs qLin acc
  have hAcc1 : acc1 = acc ++ qVec := hQLinEval inputs acc hAccLen
  have hAcc1Len : acc1.length = idx1 := by
    rw [hAcc1, List.length_append, hAccLen, hQVecLen]
  have hGatherQRaw : qRawIds.map (fun p => (acc1[p]?).getD 0) = qVec := by
    rw [hAcc1]
    dsimp only [qRawIds]
    rw [← hAccLen, ← hQVecLen]
    exact map_rangeFrom19_append_vals20 acc qVec
  let acc2 := evalMultiLoop19 inputs qRope acc1
  have hAcc2 : acc2 = acc1 ++ qRotVec := by
    dsimp only [acc2]
    rw [hQRopeEval inputs acc1 hAcc1Len, hGatherQRaw]
  have hAcc2Len : acc2.length = idx2 := by
    rw [hAcc2, List.length_append, hAcc1Len, hQRotVecLen]
  have hGatherQRot2 : qRotIds.map (fun p => (acc2[p]?).getD 0) = qRotVec := by
    rw [hAcc2]
    dsimp only [qRotIds]
    rw [← hAcc1Len, ← hQRotVecLen]
    exact map_rangeFrom19_append_vals20 acc1 qRotVec
  have hTokAt2 : tokParents.map (fun p => (acc2[p]?).getD 0) = x := by
    have hEq2 : acc2 = evalMultiLoop19 inputs (qLin ++ qRope) acc := by
      rw [evalMultiLoop19_append]
    rw [hEq2]
    exact map_getD_prefix_eq20 inputs (qLin ++ qRope) acc tokParents
      (fun p hp => by rw [hAccLen]; exact hParTok p hp)
  let acc3 := evalMultiLoop19 inputs kLin acc2
  have hAcc3 : acc3 = acc2 ++ kVec := by
    dsimp only [acc3]
    rw [hKLinEval inputs acc2 hAcc2Len, hTokAt2]
  have hAcc3Len : acc3.length = idx3 := by
    rw [hAcc3, List.length_append, hAcc2Len, hKVecLen]
  have hGatherKRaw : kRawIds.map (fun p => (acc3[p]?).getD 0) = kVec := by
    rw [hAcc3]
    dsimp only [kRawIds]
    rw [← hAcc2Len, ← hKVecLen]
    exact map_rangeFrom19_append_vals20 acc2 kVec
  let acc4 := evalMultiLoop19 inputs kRope acc3
  have hAcc4 : acc4 = acc3 ++ kRotVec := by
    dsimp only [acc4]
    rw [hKRopeEval inputs acc3 hAcc3Len, hGatherKRaw]
  have hAcc4Len : acc4.length = idx4 := by
    rw [hAcc4, List.length_append, hAcc3Len, hKRotVecLen]
  have hGatherKRot4 : kRotIds.map (fun p => (acc4[p]?).getD 0) = kRotVec := by
    rw [hAcc4]
    dsimp only [kRotIds]
    rw [← hAcc3Len, ← hKRotVecLen]
    exact map_rangeFrom19_append_vals20 acc3 kRotVec
  have hTokAt4 : tokParents.map (fun p => (acc4[p]?).getD 0) = x := by
    have hEq4 : acc4 = evalMultiLoop19 inputs (qLin ++ qRope ++ kLin ++ kRope) acc := by
      rw [evalMultiLoop19_append, evalMultiLoop19_append, evalMultiLoop19_append]
    rw [hEq4]
    exact map_getD_prefix_eq20 inputs (qLin ++ qRope ++ kLin ++ kRope) acc tokParents
      (fun p hp => by rw [hAccLen]; exact hParTok p hp)
  let acc5 := evalMultiLoop19 inputs vLin acc4
  have hAcc5 : acc5 = acc4 ++ vVec := by
    dsimp only [acc5]
    rw [hVLinEval inputs acc4 hAcc4Len, hTokAt4]
  have hGatherV5 : vIds.map (fun p => (acc5[p]?).getD 0) = vVec := by
    rw [hAcc5]
    dsimp only [vIds]
    rw [← hAcc4Len, ← hVVecLen]
    exact map_rangeFrom19_append_vals20 acc4 vVec
  have hLoopAll : evalMultiLoop19 inputs (qLin ++ qRope ++ kLin ++ kRope ++ vLin) acc = acc5 := by
    rw [evalMultiLoop19_append, evalMultiLoop19_append,
      evalMultiLoop19_append, evalMultiLoop19_append]
  rw [hLoopAll]
  have hQPres5 : qRotIds.map (fun p => (acc5[p]?).getD 0) = qRotVec := by
    have h5from2 : acc5 = evalMultiLoop19 inputs (kLin ++ kRope ++ vLin) acc2 := by
      rw [evalMultiLoop19_append, evalMultiLoop19_append]
    rw [h5from2, map_getD_prefix_eq20 inputs (kLin ++ kRope ++ vLin) acc2 qRotIds
      (fun p hp => by rw [hAcc2Len]; exact (rangeFrom19_mem_bounds20 idx1 qRope.length p hp).2),
      hGatherQRot2]
  have hKPres5 : kRotIds.map (fun p => (acc5[p]?).getD 0) = kRotVec := by
    dsimp only [acc5]
    rw [map_getD_prefix_eq20 inputs vLin acc4 kRotIds
      (fun p hp => by rw [hAcc4Len]; exact (rangeFrom19_mem_bounds20 idx3 kRope.length p hp).2),
      hGatherKRot4]
  exact ⟨hQPres5, hKPres5, hGatherV5⟩

private theorem compileHeadAllTokensQKV20_spec (numInputs curIdx : Nat)
    (inParents : List Nat) (cfg : MultiHeadAttnConfig20) (hw : HeadWeights20)
    (boxes : AttnBoxes20) (tokIdxs : List Nat)
    (hProjPos : 0 < cfg.projScaleDiv)
    (hRopePos : 0 < cfg.ropeScaleDiv)
    (hInLen : inParents.length = cfg.numTokens * cfg.dModel)
    (hParIn : ∀ p ∈ inParents, p < curIdx)
    (hHwValid : validHeadWeights20 cfg.dModel cfg.dHead hw = true)
    (hTokLt : ∀ t ∈ tokIdxs, t < cfg.numTokens) :
    let (sub, (qTable, kTable, vTable)) :=
      compileHeadAllTokensQKV20 curIdx inParents cfg hw boxes tokIdxs
    sub.length = tokIdxs.length * (5 * cfg.dHead) ∧
    qTable.length = tokIdxs.length ∧
    kTable.length = tokIdxs.length ∧
    vTable.length = tokIdxs.length ∧
    (∀ row ∈ qTable, row.length = cfg.dHead ∧ ∀ p ∈ row, p < curIdx + sub.length) ∧
    (∀ row ∈ kTable, row.length = cfg.dHead ∧ ∀ p ∈ row, p < curIdx + sub.length) ∧
    (∀ row ∈ vTable, row.length = cfg.dHead ∧ ∀ p ∈ row, p < curIdx + sub.length) ∧
    wellFormedDAGFrom19 numInputs curIdx sub = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      let acc' := evalMultiLoop19 inputs sub acc
      qTable.map (fun row => row.map (fun p => (acc'[p]?).getD 0)) =
        tokIdxs.map (fun t =>
          let x := (sliceToken20 cfg.dModel inParents t).map (fun p => (acc[p]?).getD 0)
          applyRoPEVec20 cfg.ropeScaleDiv (cfg.ropeTable t)
            (evalLinearRows20 cfg.projScaleDiv x hw.wQ hw.bQ)) ∧
      kTable.map (fun row => row.map (fun p => (acc'[p]?).getD 0)) =
        tokIdxs.map (fun t =>
          let x := (sliceToken20 cfg.dModel inParents t).map (fun p => (acc[p]?).getD 0)
          applyRoPEVec20 cfg.ropeScaleDiv (cfg.ropeTable t)
            (evalLinearRows20 cfg.projScaleDiv x hw.wK hw.bK)) ∧
      vTable.map (fun row => row.map (fun p => (acc'[p]?).getD 0)) =
        tokIdxs.map (fun t =>
          let x := (sliceToken20 cfg.dModel inParents t).map (fun p => (acc[p]?).getD 0)
          evalLinearRows20 cfg.projScaleDiv x hw.wV hw.bV) := by
  induction tokIdxs generalizing curIdx with
  | nil =>
    refine ⟨by simp [compileHeadAllTokensQKV20], rfl, rfl, rfl, ?_, ?_, ?_, rfl, ?_⟩
    · intro _ hm; cases hm
    · intro _ hm; cases hm
    · intro _ hm; cases hm
    · intro _ _ _; exact ⟨rfl, rfl, rfl⟩
  | cons t tRest ih =>
    have htLt : t < cfg.numTokens := hTokLt t List.mem_cons_self
    obtain ⟨hSlLen, hSlMem⟩ := sliceToken20_length_and_mem cfg.numTokens cfg.dModel inParents t hInLen htLt
    have hParSl : ∀ p ∈ sliceToken20 cfg.dModel inParents t, p < curIdx :=
      fun p hp => hParIn p (hSlMem p hp)
    obtain ⟨hBLen, hQL, hKL, hVL, hQB, hKB, hVB, hBWf, hBEval⟩ :=
      compileHeadTokenQKV20_spec numInputs curIdx t (sliceToken20 cfg.dModel inParents t)
        cfg hw boxes hProjPos hRopePos hSlLen hParSl hHwValid
    let headRes := compileHeadTokenQKV20 curIdx t (sliceToken20 cfg.dModel inParents t) cfg hw boxes
    let blk := headRes.1
    let qIds := headRes.2.1
    let kIds := headRes.2.2.1
    let vIds := headRes.2.2.2
    have hParInNext : ∀ p ∈ inParents, p < curIdx + blk.length :=
      fun p hp => by have h1 := hParIn p hp; omega
    obtain ⟨hRLen, hRQL, hRKL, hRVL, hRQB, hRKB, hRVB, hRWf, hREval⟩ :=
      ih (curIdx + blk.length) hParInNext (fun t' ht' => hTokLt t' (List.mem_cons_of_mem t ht'))
    let tailRes := compileHeadAllTokensQKV20 (curIdx + blk.length) inParents cfg hw boxes tRest
    have hTotLen : (blk ++ tailRes.1).length = (t :: tRest).length * (5 * cfg.dHead) := by
      rw [List.length_append, hBLen, hRLen, List.length_cons, Nat.add_mul]
      omega
    refine ⟨hTotLen,
      by simp [compileHeadAllTokensQKV20, hRQL],
      by simp [compileHeadAllTokensQKV20, hRKL],
      by simp [compileHeadAllTokensQKV20, hRVL],
      ?_, ?_, ?_, ?_, ?_⟩
    · intro row hr
      simp only [compileHeadAllTokensQKV20] at hr
      rcases List.mem_cons.mp hr with rfl | htail
      · exact ⟨hQL, fun p hp => by rw [List.length_append]; have h1 := hQB p hp; omega⟩
      · obtain ⟨hL, hP⟩ := hRQB row htail
        exact ⟨hL, fun p hp => by rw [List.length_append]; have h1 := hP p hp; omega⟩
    · intro row hr
      simp only [compileHeadAllTokensQKV20] at hr
      rcases List.mem_cons.mp hr with rfl | htail
      · exact ⟨hKL, fun p hp => by rw [List.length_append]; have h1 := hKB p hp; omega⟩
      · obtain ⟨hL, hP⟩ := hRKB row htail
        exact ⟨hL, fun p hp => by rw [List.length_append]; have h1 := hP p hp; omega⟩
    · intro row hr
      simp only [compileHeadAllTokensQKV20] at hr
      rcases List.mem_cons.mp hr with rfl | htail
      · exact ⟨hVL, fun p hp => by rw [List.length_append]; have h1 := hVB p hp; omega⟩
      · obtain ⟨hL, hP⟩ := hRVB row htail
        exact ⟨hL, fun p hp => by rw [List.length_append]; have h1 := hP p hp; omega⟩
    · simp only [compileHeadAllTokensQKV20]
      rw [wellFormedDAGFrom19_append20, hBWf, hRWf]
      rfl
    · intro inputs acc hAccLen
      simp only [compileHeadAllTokensQKV20, evalMultiLoop19_append, List.map_cons]
      let acc1 := evalMultiLoop19 inputs blk acc
      have hAcc1Len : acc1.length = curIdx + blk.length := by
        dsimp only [acc1]
        rw [evalMultiLoop19_length, hAccLen]
      obtain ⟨hQ0, hK0, hV0⟩ := hBEval inputs acc hAccLen
      obtain ⟨hQR, hKR, hVR⟩ := hREval inputs acc1 hAcc1Len
      have hQ0Pres : qIds.map (fun p => ((evalMultiLoop19 inputs tailRes.1 acc1)[p]?).getD 0) =
          qIds.map (fun p => (acc1[p]?).getD 0) :=
        map_getD_prefix_eq20 inputs tailRes.1 acc1 qIds
          (fun p hp => by rw [hAcc1Len]; exact hQB p hp)
      have hK0Pres : kIds.map (fun p => ((evalMultiLoop19 inputs tailRes.1 acc1)[p]?).getD 0) =
          kIds.map (fun p => (acc1[p]?).getD 0) :=
        map_getD_prefix_eq20 inputs tailRes.1 acc1 kIds
          (fun p hp => by rw [hAcc1Len]; exact hKB p hp)
      have hV0Pres : vIds.map (fun p => ((evalMultiLoop19 inputs tailRes.1 acc1)[p]?).getD 0) =
          vIds.map (fun p => (acc1[p]?).getD 0) :=
        map_getD_prefix_eq20 inputs tailRes.1 acc1 vIds
          (fun p hp => by rw [hAcc1Len]; exact hVB p hp)
      have hSlicePres : ∀ ts : List Nat, (∀ t' ∈ ts, t' < cfg.numTokens) →
          ∀ (f : List Int → Nat → List Int),
          ts.map (fun t' => f ((sliceToken20 cfg.dModel inParents t').map (fun p => (acc1[p]?).getD 0)) t') =
          ts.map (fun t' => f ((sliceToken20 cfg.dModel inParents t').map (fun p => (acc[p]?).getD 0)) t') := by
        intro ts
        induction ts with
        | nil =>
          intro _ _
          rfl
        | cons t0 tsTail ihTs =>
          intro htb f
          have ht0 := htb t0 List.mem_cons_self
          obtain ⟨_, hMem0⟩ := sliceToken20_length_and_mem cfg.numTokens cfg.dModel inParents t0 hInLen ht0
          have hPres0 := map_getD_prefix_eq20 inputs blk acc (sliceToken20 cfg.dModel inParents t0)
            (fun p hp => by rw [hAccLen]; exact hParIn p (hMem0 p hp))
          simp only [List.map_cons, hPres0,
            ihTs (fun t' ht' => htb t' (List.mem_cons_of_mem t0 ht')) f]
      have hTailBounds := fun t' ht' => hTokLt t' (List.mem_cons_of_mem t ht')
      refine ⟨?_, ?_, ?_⟩
      · rw [hQ0Pres, hQ0, hQR, hSlicePres tRest hTailBounds (fun x t' =>
          applyRoPEVec20 cfg.ropeScaleDiv (cfg.ropeTable t')
            (evalLinearRows20 cfg.projScaleDiv x hw.wQ hw.bQ))]
      · rw [hK0Pres, hK0, hKR, hSlicePres tRest hTailBounds (fun x t' =>
          applyRoPEVec20 cfg.ropeScaleDiv (cfg.ropeTable t')
            (evalLinearRows20 cfg.projScaleDiv x hw.wK hw.bK))]
      · rw [hV0Pres, hV0, hVR, hSlicePres tRest hTailBounds (fun x _ =>
          evalLinearRows20 cfg.projScaleDiv x hw.wV hw.bV)]

/-- Total attention interaction node count across query indices `qIdxs` for `cfg`. -/
def sumQueryRowAttnNodes20 (cfg : MultiHeadAttnConfig20) : List Nat → Nat
  | [] => 0
  | i :: rest =>
    rowAttnNodeCount20 cfg.dHead (visibleKeyIndices20 cfg.allowMask cfg.numTokens i).length +
      sumQueryRowAttnNodes20 cfg rest

private theorem visibleKeyIndices20_lt (allowMask : Nat → Nat → Bool) (numTokens i : Nat) :
    ∀ j ∈ visibleKeyIndices20 allowMask numTokens i, j < numTokens := by
  unfold visibleKeyIndices20
  have hSub : ∀ xs : List Nat, (∀ u ∈ xs, u < numTokens) →
      ∀ j ∈ xs.filter (fun j => allowMask i j), j < numTokens := by
    intro xs
    induction xs with
    | nil =>
      intro _ _ hm
      cases hm
    | cons x rest ih =>
      intro hAll j hj
      simp only [List.filter_cons] at hj
      cases allowMask i x with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hj
        exact ih (fun u hu => hAll u (List.mem_cons_of_mem x hu)) j hj
      | true =>
        simp only [↓reduceIte] at hj
        rcases List.mem_cons.mp hj with rfl | htail
        · exact hAll j List.mem_cons_self
        · exact ih (fun u hu => hAll u (List.mem_cons_of_mem x hu)) j htail
  apply hSub (rangeFrom19 0 numTokens)
  intro u hu
  have hb := (rangeFrom19_mem_bounds20 0 numTokens u hu).2
  omega

private theorem map_getD_table_lookup20 (table : List (List Nat)) (acc : List Int) (idx : Nat) :
    ((table[idx]?).getD []).map (fun p => (acc[p]?).getD 0) =
      ((table.map (fun row => row.map (fun p => (acc[p]?).getD 0)))[idx]?).getD [] := by
  induction table generalizing idx with
  | nil =>
    cases idx <;> rfl
  | cons hd tl ih =>
    cases idx with
    | zero => rfl
    | succ k =>
      simp only [List.map_cons]
      exact ih k

private theorem compileHeadAllQueryRows20_spec (numInputs curIdx expLocalDef : Nat)
    (cfg : MultiHeadAttnConfig20) (qTable kTable vTable : List (List Nat))
    (expSample : Int → Int) (boxes : AttnBoxes20) (qIdxs : List Nat)
    (hScorePos : 0 < cfg.scoreScaleDiv)
    (hExpScale : 1 ≤ cfg.expScale)
    (hQTableLen : qTable.length = cfg.numTokens)
    (hKTableLen : kTable.length = cfg.numTokens)
    (hVTableLen : vTable.length = cfg.numTokens)
    (hQTable : ∀ row ∈ qTable, row.length = cfg.dHead ∧ ∀ p ∈ row, p < curIdx)
    (hKTable : ∀ row ∈ kTable, row.length = cfg.dHead ∧ ∀ p ∈ row, p < curIdx)
    (hVTable : ∀ row ∈ vTable, row.length = cfg.dHead ∧ ∀ p ∈ row, p < curIdx)
    (hQueryValid : ∀ i ∈ qIdxs,
      i < cfg.numTokens ∧ (visibleKeyIndices20 cfg.allowMask cfg.numTokens i).length > 0) :
    let expBias := compileExpBias20 cfg.expStepPred cfg.mExp expSample
    let expKnots := compileExpKnots20 cfg.expStepPred cfg.mExp expSample
    let (sub, rowOuts) := compileHeadAllQueryRows20 curIdx cfg qTable kTable vTable
      expBias expKnots expLocalDef boxes qIdxs
    sub.length = sumQueryRowAttnNodes20 cfg qIdxs ∧
    rowOuts.length = qIdxs.length ∧
    (∀ row ∈ rowOuts, row.length = cfg.dHead ∧ ∀ p ∈ row, curIdx ≤ p ∧ p < curIdx + sub.length) ∧
    wellFormedDAGFrom19 numInputs curIdx sub = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      expSample 0 = (cfg.expScale : Int) →
      (∀ z : Int, z ≤ 0 → 0 ≤ expSample z ∧ expSample z ≤ (cfg.expScale : Int)) →
      let qVals := qTable.map (fun row => row.map (fun p => (acc[p]?).getD 0))
      let kVals := kTable.map (fun row => row.map (fun p => (acc[p]?).getD 0))
      let vVals := vTable.map (fun row => row.map (fun p => (acc[p]?).getD 0))
      let acc' := evalMultiLoop19 inputs sub acc
      rowOuts.map (fun row => row.map (fun p => (acc'[p]?).getD 0)) =
        qIdxs.map (fun i =>
          let vis := visibleKeyIndices20 cfg.allowMask cfg.numTokens i
          let qi := (qVals[i]?).getD []
          let visScores := vis.map (fun j => evalScaledScore20 cfg.scoreScaleDiv qi ((kVals[j]?).getD []))
          let visVals := vis.map (fun j => (vVals[j]?).getD [])
          evalShiftedSoftmaxRowVec20 cfg.dHead (evalExpPWL20 cfg.expStepPred cfg.mExp expSample)
            visScores visVals) := by
  induction qIdxs generalizing curIdx with
  | nil =>
    refine ⟨rfl, rfl, ?_, rfl, ?_⟩
    · intro _ hm; cases hm
    · intro _ _ _ _ _; rfl
  | cons i iRest ih =>
    obtain ⟨hiLt, hVisPos⟩ := hQueryValid i List.mem_cons_self
    let vis := visibleKeyIndices20 cfg.allowMask cfg.numTokens i
    have hVisNe : vis ≠ [] := by
      dsimp only [vis]
      cases hEq : visibleKeyIndices20 cfg.allowMask cfg.numTokens i with
      | nil => simp [hEq] at hVisPos
      | cons _ _ => simp
    obtain ⟨hQiLen, hQiPar⟩ := getD_row_mem_table20 (by rw [hQTableLen]; exact hiLt) hQTable
    let qi := (qTable[i]?).getD []
    have hVisLtK : ∀ j ∈ vis, j < kTable.length := by
      intro j hj
      rw [hKTableLen]
      exact visibleKeyIndices20_lt cfg.allowMask cfg.numTokens i j hj
    obtain ⟨hScLen, hSIdxsLen, hSIdxsBnd, hScWf, hScEval⟩ :=
      compileVisibleScoresNodes20_spec numInputs curIdx cfg.scoreScaleDiv cfg.dHead
        qi kTable boxes.ropeBox boxes.prodQKBox vis hScorePos hQiLen hQiPar hKTable hVisLtK
    let scPair := compileVisibleScoresNodes20 curIdx qi kTable boxes.ropeBox boxes.prodQKBox
      cfg.scoreScaleDiv vis
    let idx1 := curIdx + scPair.1.length
    have hSIdxsNe : scPair.2 ≠ [] := by
      cases hsEq : scPair.2 with
      | nil =>
        rw [hsEq] at hSIdxsLen
        dsimp only [List.length] at hSIdxsLen
        have hvp : 0 < vis.length := hVisPos
        omega
      | cons _ _ => simp
    have hSIdxsLt1 : ∀ p ∈ scPair.2, p < idx1 :=
      fun p hp => (hSIdxsBnd p hp).2
    obtain ⟨hMxLen, hMxLt, hMxWf, hMxEval⟩ :=
      compileRowMaxNodes20_spec numInputs idx1 scPair.2 boxes.scoreBox boxes.diffMaxBox
        hSIdxsNe hSIdxsLt1
    let mxPair := compileRowMaxNodes20 idx1 scPair.2 boxes.scoreBox boxes.diffMaxBox
    let idx2 := idx1 + mxPair.1.length
    have hSIdxsLt2 : ∀ p ∈ scPair.2, p < idx2 := by
      intro p hp
      have h1 := hSIdxsLt1 p hp
      dsimp only [idx2]
      omega
    let visValRows := vis.map (fun j => (vTable[j]?).getD [])
    have hVisValLen : scPair.2.length = visValRows.length := by
      dsimp only [visValRows]
      rw [List.length_map, hSIdxsLen]
    have hVisValRows2 : ∀ row ∈ visValRows, row.length = cfg.dHead ∧ ∀ p ∈ row, p < idx2 := by
      intro row hr
      obtain ⟨j, hjMem, hjEq⟩ := of_mem_map20 (fun j => (vTable[j]?).getD []) hr
      rw [← hjEq]
      have hjLtV : j < vTable.length := by
        rw [hVTableLen]
        exact visibleKeyIndices20_lt cfg.allowMask cfg.numTokens i j hjMem
      obtain ⟨hRL, hRP⟩ := getD_row_mem_table20 hjLtV hVTable
      exact ⟨hRL, fun p hp => by have h1 := hRP p hp; dsimp only [idx2, idx1]; omega⟩
    obtain ⟨hSmLen, hSmOutLen, hSmBnd, hSmWf, hSmEval⟩ :=
      compileShiftedSoftmaxRowNodes20_spec numInputs idx2 cfg.dHead mxPair.2
        cfg.expScale cfg.expStepPred cfg.mExp expLocalDef scPair.2 visValRows
        expSample boxes hExpScale hSIdxsNe hMxLt hSIdxsLt2 hVisValLen hVisValRows2
    let expBias := compileExpBias20 cfg.expStepPred cfg.mExp expSample
    let expKnots := compileExpKnots20 cfg.expStepPred cfg.mExp expSample
    let smPair := compileShiftedSoftmaxRowNodes20 idx2 cfg.dHead scPair.2 mxPair.2 visValRows
      cfg.expScale cfg.expStepPred expBias expKnots expLocalDef boxes
    let rowBlk := scPair.1 ++ mxPair.1 ++ smPair.1
    have hRowBlkLen : rowBlk.length = rowAttnNodeCount20 cfg.dHead vis.length := by
      dsimp only [rowBlk, rowAttnNodeCount20]
      rw [List.length_append, List.length_append, hScLen, hMxLen, hSmLen, hSIdxsLen]
    have hRowBlkWf : wellFormedDAGFrom19 numInputs curIdx rowBlk = true := by
      dsimp only [rowBlk]
      rw [wellFormedDAGFrom19_append20, wellFormedDAGFrom19_append20]
      have hA1 : curIdx + scPair.1.length = idx1 := rfl
      have hA2 : curIdx + (scPair.1 ++ mxPair.1).length = idx2 := by
        rw [List.length_append]; dsimp only [idx2, idx1]; omega
      rw [hA1, hA2, hScWf, hMxWf, hSmWf]
      rfl
    have hQNext : ∀ row ∈ qTable, row.length = cfg.dHead ∧ ∀ p ∈ row, p < curIdx + rowBlk.length :=
      fun row hr => ⟨(hQTable row hr).1, fun p hp => by have h1 := (hQTable row hr).2 p hp; omega⟩
    have hKNext : ∀ row ∈ kTable, row.length = cfg.dHead ∧ ∀ p ∈ row, p < curIdx + rowBlk.length :=
      fun row hr => ⟨(hKTable row hr).1, fun p hp => by have h1 := (hKTable row hr).2 p hp; omega⟩
    have hVNext : ∀ row ∈ vTable, row.length = cfg.dHead ∧ ∀ p ∈ row, p < curIdx + rowBlk.length :=
      fun row hr => ⟨(hVTable row hr).1, fun p hp => by have h1 := (hVTable row hr).2 p hp; omega⟩
    obtain ⟨hRLen, hROutLen, hRBnd, hRWf, hREval⟩ :=
      ih (curIdx + rowBlk.length) hQNext hKNext hVNext
        (fun i' hi' => hQueryValid i' (List.mem_cons_of_mem i hi'))
    let tailPair := compileHeadAllQueryRows20 (curIdx + rowBlk.length) cfg qTable kTable vTable
      expBias expKnots expLocalDef boxes iRest
    have hTotLen : (rowBlk ++ tailPair.1).length = sumQueryRowAttnNodes20 cfg (i :: iRest) := by
      rw [List.length_append, hRowBlkLen, hRLen]
      rfl
    refine ⟨hTotLen, by simp [compileHeadAllQueryRows20, hROutLen], ?_, ?_, ?_⟩
    · intro row hr
      simp only [compileHeadAllQueryRows20] at hr
      rcases List.mem_cons.mp hr with rfl | htail
      · refine ⟨hSmOutLen, ?_⟩
        intro p hp
        obtain ⟨hlo, hhi⟩ := hSmBnd p hp
        rw [List.length_append]
        dsimp only [rowBlk, idx2, idx1] at hlo hhi ⊢
        rw [List.length_append, List.length_append]
        omega
      · obtain ⟨hL, hP⟩ := hRBnd row htail
        refine ⟨hL, ?_⟩
        intro p hp
        obtain ⟨hlo, hhi⟩ := hP p hp
        rw [List.length_append]
        omega
    · simp only [compileHeadAllQueryRows20]
      rw [wellFormedDAGFrom19_append20, hRowBlkWf, hRWf]
      rfl
    · intro inputs acc hAccLen hExp0 hExpRange
      simp only [compileHeadAllQueryRows20, evalMultiLoop19_append, List.map_cons]
      let acc1 := evalMultiLoop19 inputs scPair.1 acc
      have hAcc1Len : acc1.length = idx1 := by
        dsimp only [acc1, idx1]
        rw [evalMultiLoop19_length, hAccLen]
      let acc2 := evalMultiLoop19 inputs mxPair.1 acc1
      have hAcc2Len : acc2.length = idx2 := by
        dsimp only [acc2, idx2]
        rw [evalMultiLoop19_length, hAcc1Len]
      have hScoresAt1 := hScEval inputs acc hAccLen
      have hScoresAt2 : scPair.2.map (fun p => (acc2[p]?).getD 0) =
          scPair.2.map (fun p => (acc1[p]?).getD 0) :=
        map_getD_prefix_eq20 inputs mxPair.1 acc1 scPair.2
          (fun p hp => by rw [hAcc1Len]; exact hSIdxsLt1 p hp)
      have hMaxAt2 : (acc2[mxPair.2]?).getD 0 =
          listMaxNonEmpty20 (scPair.2.map (fun p => (acc2[p]?).getD 0)) := by
        rw [hScoresAt2]
        exact hMxEval inputs acc1 hAcc1Len
      have hValsAt2 : visValRows.map (fun row => row.map (fun p => (acc2[p]?).getD 0)) =
          visValRows.map (fun row => row.map (fun p => (acc[p]?).getD 0)) := by
        have hEq2 : acc2 = evalMultiLoop19 inputs (scPair.1 ++ mxPair.1) acc := by
          rw [evalMultiLoop19_append]
        rw [hEq2]
        have hRows : ∀ rows : List (List Nat),
            (∀ r ∈ rows, ∀ p ∈ r, p < curIdx) →
            rows.map (fun row => row.map (fun p =>
              ((evalMultiLoop19 inputs (scPair.1 ++ mxPair.1) acc)[p]?).getD 0)) =
            rows.map (fun row => row.map (fun p => (acc[p]?).getD 0)) := by
          intro rows
          induction rows with
          | nil => intro _; rfl
          | cons r rTail ihR =>
            intro hrAll
            have hr0 := map_getD_prefix_eq20 inputs (scPair.1 ++ mxPair.1) acc r
              (fun p hp => by rw [hAccLen]; exact hrAll r List.mem_cons_self p hp)
            simp only [List.map_cons, hr0,
              ihR (fun r' hr' => hrAll r' (List.mem_cons_of_mem r hr'))]
        apply hRows visValRows
        intro row hr
        obtain ⟨j, hjMem, hjEq⟩ := of_mem_map20 (fun j => (vTable[j]?).getD []) hr
        rw [← hjEq]
        have hjLtV : j < vTable.length := by
          rw [hVTableLen]
          exact visibleKeyIndices20_lt cfg.allowMask cfg.numTokens i j hjMem
        exact (getD_row_mem_table20 hjLtV hVTable).2
      let accRow := evalMultiLoop19 inputs rowBlk acc
      have hAccRowEq : accRow = evalMultiLoop19 inputs smPair.1 acc2 := by
        dsimp only [accRow, rowBlk]
        rw [evalMultiLoop19_append, evalMultiLoop19_append]
      have hAccRowLen : accRow.length = curIdx + rowBlk.length := by
        dsimp only [accRow]
        rw [evalMultiLoop19_length, hAccLen]
      have hHeadOut : smPair.2.map (fun p =>
          ((evalMultiLoop19 inputs tailPair.1 accRow)[p]?).getD 0) =
          smPair.2.map (fun p => (accRow[p]?).getD 0) := by
        apply map_getD_prefix_eq20 inputs tailPair.1 accRow smPair.2
        intro p hp
        rw [hAccRowLen]
        obtain ⟨_, hhi⟩ := hSmBnd p hp
        dsimp only [rowBlk, idx2, idx1] at hhi ⊢
        rw [List.length_append, List.length_append]
        omega
      change (smPair.2.map (fun p => ((evalMultiLoop19 inputs tailPair.1 accRow)[p]?).getD 0)) ::
          tailPair.2.map (fun row => row.map (fun p => ((evalMultiLoop19 inputs tailPair.1 accRow)[p]?).getD 0)) = _
      rw [hHeadOut, hAccRowEq, hSmEval inputs acc2 hAcc2Len hMaxAt2 hExp0 hExpRange,
        hScoresAt2, hScoresAt1, hValsAt2, ← hAccRowEq,
        hREval inputs accRow hAccRowLen hExp0 hExpRange]
      have hTablePres : ∀ (tbl : List (List Nat)),
          (∀ r ∈ tbl, ∀ p ∈ r, p < curIdx) →
          tbl.map (fun row => row.map (fun p => (accRow[p]?).getD 0)) =
          tbl.map (fun row => row.map (fun p => (acc[p]?).getD 0)) := by
        intro tbl
        induction tbl with
        | nil => intro _; rfl
        | cons r rTail ihT =>
          intro hrAll
          have hr0 := map_getD_prefix_eq20 inputs rowBlk acc r
            (fun p hp => by rw [hAccLen]; exact hrAll r List.mem_cons_self p hp)
          simp only [List.map_cons, hr0,
            ihT (fun r' hr' => hrAll r' (List.mem_cons_of_mem r hr'))]
      rw [hTablePres qTable (fun r hr => (hQTable r hr).2),
        hTablePres kTable (fun r hr => (hKTable r hr).2),
        hTablePres vTable (fun r hr => (hVTable r hr).2)]
      apply congrArg (fun hd => hd :: _)
      have hQiLookup : qi.map (fun p => (acc[p]?).getD 0) =
          ((qTable.map (fun row => row.map (fun p => (acc[p]?).getD 0)))[i]?).getD [] :=
        map_getD_table_lookup20 qTable acc i
      have hScoresMap : vis.map (fun j => evalScaledScore20 cfg.scoreScaleDiv
          (qi.map (fun p => (acc[p]?).getD 0))
          (((kTable[j]?).getD []).map (fun p => (acc[p]?).getD 0))) =
          vis.map (fun j => evalScaledScore20 cfg.scoreScaleDiv
            (((qTable.map (fun row => row.map (fun p => (acc[p]?).getD 0)))[i]?).getD [])
            (((kTable.map (fun row => row.map (fun p => (acc[p]?).getD 0)))[j]?).getD [])) := by
        rw [hQiLookup]
        induction vis with
        | nil => rfl
        | cons j0 js ihJ =>
          simp only [List.map_cons, map_getD_table_lookup20 kTable acc j0, ihJ]
      have hValsMap : visValRows.map (fun row => row.map (fun p => (acc[p]?).getD 0)) =
          vis.map (fun j =>
            (((vTable.map (fun row => row.map (fun p => (acc[p]?).getD 0)))[j]?).getD [])) := by
        dsimp only [visValRows]
        induction vis with
        | nil => rfl
        | cons j0 js ihJ =>
          simp only [List.map_cons, map_getD_table_lookup20 vTable acc j0, ihJ]
      rw [hScoresMap, hValsMap]

private theorem compileSingleHeadNodes20_spec (numInputs curIdx expLocalDef : Nat)
    (inParents : List Nat) (cfg : MultiHeadAttnConfig20) (hw : HeadWeights20)
    (expSample : Int → Int) (boxes : AttnBoxes20)
    (hProjPos : 0 < cfg.projScaleDiv)
    (hRopePos : 0 < cfg.ropeScaleDiv)
    (hScorePos : 0 < cfg.scoreScaleDiv)
    (hExpScale : 1 ≤ cfg.expScale)
    (hInLen : inParents.length = cfg.numTokens * cfg.dModel)
    (hParIn : ∀ p ∈ inParents, p < curIdx)
    (hHwValid : validHeadWeights20 cfg.dModel cfg.dHead hw = true)
    (hMaskNe : ∀ i < cfg.numTokens,
      (visibleKeyIndices20 cfg.allowMask cfg.numTokens i).length > 0) :
    let expBias := compileExpBias20 cfg.expStepPred cfg.mExp expSample
    let expKnots := compileExpKnots20 cfg.expStepPred cfg.mExp expSample
    let (sub, headRowOuts) := compileSingleHeadNodes20 curIdx inParents cfg hw
      expBias expKnots expLocalDef boxes
    sub.length = cfg.numTokens * (5 * cfg.dHead) +
      sumQueryRowAttnNodes20 cfg (rangeFrom19 0 cfg.numTokens) ∧
    headRowOuts.length = cfg.numTokens ∧
    (∀ row ∈ headRowOuts, row.length = cfg.dHead ∧ ∀ p ∈ row, curIdx ≤ p ∧ p < curIdx + sub.length) ∧
    wellFormedDAGFrom19 numInputs curIdx sub = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      expSample 0 = (cfg.expScale : Int) →
      (∀ z : Int, z ≤ 0 → 0 ≤ expSample z ∧ expSample z ≤ (cfg.expScale : Int)) →
      let tokens := (rangeFrom19 0 cfg.numTokens).map (fun t =>
        (sliceToken20 cfg.dModel inParents t).map (fun p => (acc[p]?).getD 0))
      let acc' := evalMultiLoop19 inputs sub acc
      headRowOuts.map (fun row => row.map (fun p => (acc'[p]?).getD 0)) =
        evalSingleHeadRef20 cfg hw (evalExpPWL20 cfg.expStepPred cfg.mExp expSample) tokens := by
  let idxs := rangeFrom19 0 cfg.numTokens
  have hIdxsLt : ∀ t ∈ idxs, t < cfg.numTokens := by
    intro t ht
    have hb := (rangeFrom19_mem_bounds20 0 cfg.numTokens t ht).2
    omega
  obtain ⟨hQKVLen, hQTLen, hKTLen, hVTLen, hQT, hKT, hVT, hQKVWf, hQKVEval⟩ :=
    compileHeadAllTokensQKV20_spec numInputs curIdx inParents cfg hw boxes idxs
      hProjPos hRopePos hInLen hParIn hHwValid hIdxsLt
  let qkvRes := compileHeadAllTokensQKV20 curIdx inParents cfg hw boxes idxs
  let qTable := qkvRes.2.1
  let kTable := qkvRes.2.2.1
  let vTable := qkvRes.2.2.2
  have hIdxsLen : idxs.length = cfg.numTokens := rangeFrom19_length 0 cfg.numTokens
  have hQTLenN : qTable.length = cfg.numTokens := by rw [hQTLen, hIdxsLen]
  have hKTLenN : kTable.length = cfg.numTokens := by rw [hKTLen, hIdxsLen]
  have hVTLenN : vTable.length = cfg.numTokens := by rw [hVTLen, hIdxsLen]
  have hQueryValid : ∀ i ∈ idxs,
      i < cfg.numTokens ∧ (visibleKeyIndices20 cfg.allowMask cfg.numTokens i).length > 0 :=
    fun i hi => ⟨hIdxsLt i hi, hMaskNe i (hIdxsLt i hi)⟩
  obtain ⟨hAtLen, hAtOutLen, hAtBnd, hAtWf, hAtEval⟩ :=
    compileHeadAllQueryRows20_spec numInputs (curIdx + qkvRes.1.length) expLocalDef
      cfg qTable kTable vTable expSample boxes idxs
      hScorePos hExpScale hQTLenN hKTLenN hVTLenN hQT hKT hVT hQueryValid
  let expBias := compileExpBias20 cfg.expStepPred cfg.mExp expSample
  let expKnots := compileExpKnots20 cfg.expStepPred cfg.mExp expSample
  let atRes := compileHeadAllQueryRows20 (curIdx + qkvRes.1.length) cfg qTable kTable vTable
    expBias expKnots expLocalDef boxes idxs
  have hTotLen : (qkvRes.1 ++ atRes.1).length =
      cfg.numTokens * (5 * cfg.dHead) + sumQueryRowAttnNodes20 cfg idxs := by
    rw [List.length_append, hQKVLen, hIdxsLen, hAtLen]
  refine ⟨hTotLen, by dsimp only [compileSingleHeadNodes20]; rw [hAtOutLen, hIdxsLen], ?_, ?_, ?_⟩
  · intro row hr
    dsimp only [compileSingleHeadNodes20] at hr
    obtain ⟨hL, hP⟩ := hAtBnd row hr
    refine ⟨hL, ?_⟩
    intro p hp
    obtain ⟨hlo, hhi⟩ := hP p hp
    rw [List.length_append]
    omega
  · dsimp only [compileSingleHeadNodes20]
    rw [wellFormedDAGFrom19_append20, hQKVWf, hAtWf]
    rfl
  · intro inputs acc hAccLen hExp0 hExpRange
    dsimp only [compileSingleHeadNodes20]
    rw [evalMultiLoop19_append]
    let acc1 := evalMultiLoop19 inputs qkvRes.1 acc
    have hAcc1Len : acc1.length = curIdx + qkvRes.1.length := by
      dsimp only [acc1]
      rw [evalMultiLoop19_length, hAccLen]
    obtain ⟨hQEv, hKEv, hVEv⟩ := hQKVEval inputs acc hAccLen
    have hRes := hAtEval inputs acc1 hAcc1Len hExp0 hExpRange
    dsimp only at hRes
    rw [hRes, hQEv, hKEv, hVEv]
    unfold evalSingleHeadRef20
    let tokens := idxs.map (fun t =>
      (sliceToken20 cfg.dModel inParents t).map (fun p => (acc[p]?).getD 0))
    have hTokLookup : ∀ t < cfg.numTokens,
        (tokens[t]?).getD [] =
          (sliceToken20 cfg.dModel inParents t).map (fun p => (acc[p]?).getD 0) := by
      intro t ht
      dsimp only [tokens, idxs]
      have hMapIdx : ∀ (start count k : Nat) (g : Nat → List Int), k < count →
          (((rangeFrom19 start count).map g)[k]?).getD [] = g (start + k) := by
        intro start count
        induction count generalizing start with
        | zero =>
          intro k _ hk
          omega
        | succ m ihM =>
          intro k g hk
          cases k with
          | zero =>
            simp [rangeFrom19]
          | succ kPrev =>
            simp only [rangeFrom19, List.map_cons]
            have hrec := ihM (start + 1) kPrev g (by omega)
            rw [show start + 1 + kPrev = start + (kPrev + 1) by omega] at hrec
            exact hrec
      have h0 := hMapIdx 0 cfg.numTokens t
        (fun u => (sliceToken20 cfg.dModel inParents u).map (fun p => (acc[p]?).getD 0)) ht
      rw [Nat.zero_add] at h0
      exact h0
    have hMapEq : ∀ (f : List Int → Nat → List Int),
        idxs.map (fun t => f ((sliceToken20 cfg.dModel inParents t).map (fun p => (acc[p]?).getD 0)) t) =
        idxs.map (fun t => f ((tokens[t]?).getD []) t) := by
      intro f
      have hLoop : ∀ ts : List Nat, (∀ t ∈ ts, t < cfg.numTokens) →
          ts.map (fun t => f ((sliceToken20 cfg.dModel inParents t).map (fun p => (acc[p]?).getD 0)) t) =
          ts.map (fun t => f ((tokens[t]?).getD []) t) := by
        intro ts
        induction ts with
        | nil => intro _; rfl
        | cons t0 tsRest ihT =>
          intro htb
          rw [List.map_cons, List.map_cons, hTokLookup t0 (htb t0 List.mem_cons_self),
            ihT (fun t' ht' => htb t' (List.mem_cons_of_mem t0 ht'))]
      exact hLoop idxs hIdxsLt
    have hQMap := hMapEq (fun x t => applyRoPEVec20 cfg.ropeScaleDiv (cfg.ropeTable t)
      (evalLinearRows20 cfg.projScaleDiv x hw.wQ hw.bQ))
    have hKMap := hMapEq (fun x t => applyRoPEVec20 cfg.ropeScaleDiv (cfg.ropeTable t)
      (evalLinearRows20 cfg.projScaleDiv x hw.wK hw.bK))
    have hVMap := hMapEq (fun x _ => evalLinearRows20 cfg.projScaleDiv x hw.wV hw.bV)
    dsimp only [idxs, tokens] at hQMap hKMap hVMap ⊢
    rw [hQMap, hKMap, hVMap]

private theorem compileAllHeadsNodes20_spec (numInputs curIdx expLocalDef : Nat)
    (inParents : List Nat) (cfg : MultiHeadAttnConfig20)
    (expSample : Int → Int) (boxes : AttnBoxes20) (hws : List HeadWeights20)
    (hProjPos : 0 < cfg.projScaleDiv)
    (hRopePos : 0 < cfg.ropeScaleDiv)
    (hScorePos : 0 < cfg.scoreScaleDiv)
    (hExpScale : 1 ≤ cfg.expScale)
    (hInLen : inParents.length = cfg.numTokens * cfg.dModel)
    (hParIn : ∀ p ∈ inParents, p < curIdx)
    (hHwsValid : ∀ hw ∈ hws, validHeadWeights20 cfg.dModel cfg.dHead hw = true)
    (hMaskNe : ∀ i < cfg.numTokens,
      (visibleKeyIndices20 cfg.allowMask cfg.numTokens i).length > 0) :
    let expBias := compileExpBias20 cfg.expStepPred cfg.mExp expSample
    let expKnots := compileExpKnots20 cfg.expStepPred cfg.mExp expSample
    let (sub, headTables) := compileAllHeadsNodes20 curIdx inParents cfg
      expBias expKnots expLocalDef boxes hws
    sub.length = hws.length * (cfg.numTokens * (5 * cfg.dHead) +
      sumQueryRowAttnNodes20 cfg (rangeFrom19 0 cfg.numTokens)) ∧
    headTables.length = hws.length ∧
    (∀ hTbl ∈ headTables, hTbl.length = cfg.numTokens ∧
      ∀ row ∈ hTbl, row.length = cfg.dHead ∧ ∀ p ∈ row, curIdx ≤ p ∧ p < curIdx + sub.length) ∧
    wellFormedDAGFrom19 numInputs curIdx sub = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      expSample 0 = (cfg.expScale : Int) →
      (∀ z : Int, z ≤ 0 → 0 ≤ expSample z ∧ expSample z ≤ (cfg.expScale : Int)) →
      let tokens := (rangeFrom19 0 cfg.numTokens).map (fun t =>
        (sliceToken20 cfg.dModel inParents t).map (fun p => (acc[p]?).getD 0))
      let acc' := evalMultiLoop19 inputs sub acc
      headTables.map (fun hTbl => hTbl.map (fun row => row.map (fun p => (acc'[p]?).getD 0))) =
        hws.map (fun hw =>
          evalSingleHeadRef20 cfg hw (evalExpPWL20 cfg.expStepPred cfg.mExp expSample) tokens) := by
  induction hws generalizing curIdx with
  | nil =>
    refine ⟨by simp [compileAllHeadsNodes20], rfl, ?_, rfl, ?_⟩
    · intro _ hm; cases hm
    · intro _ _ _ _ _; rfl
  | cons hw hwRest ih =>
    have hHw0 := hHwsValid hw List.mem_cons_self
    obtain ⟨hHLen, hHOutLen, hHBnd, hHWf, hHEval⟩ :=
      compileSingleHeadNodes20_spec numInputs curIdx expLocalDef inParents cfg hw
        expSample boxes hProjPos hRopePos hScorePos hExpScale hInLen hParIn hHw0 hMaskNe
    let expBias := compileExpBias20 cfg.expStepPred cfg.mExp expSample
    let expKnots := compileExpKnots20 cfg.expStepPred cfg.mExp expSample
    let hPair := compileSingleHeadNodes20 curIdx inParents cfg hw expBias expKnots expLocalDef boxes
    have hParInNext : ∀ p ∈ inParents, p < curIdx + hPair.1.length :=
      fun p hp => by have h1 := hParIn p hp; omega
    obtain ⟨hRLen, hROutLen, hRBnd, hRWf, hREval⟩ :=
      ih (curIdx + hPair.1.length) hParInNext
        (fun hw' hmw' => hHwsValid hw' (List.mem_cons_of_mem hw hmw'))
    let restPair := compileAllHeadsNodes20 (curIdx + hPair.1.length) inParents cfg
      expBias expKnots expLocalDef boxes hwRest
    have hTotLen : (hPair.1 ++ restPair.1).length =
        (hw :: hwRest).length * (cfg.numTokens * (5 * cfg.dHead) +
          sumQueryRowAttnNodes20 cfg (rangeFrom19 0 cfg.numTokens)) := by
      rw [List.length_append, hHLen, hRLen, List.length_cons, Nat.add_mul]
      omega
    refine ⟨hTotLen, by simp [compileAllHeadsNodes20, hROutLen], ?_, ?_, ?_⟩
    · intro hTbl hh
      simp only [compileAllHeadsNodes20] at hh
      rcases List.mem_cons.mp hh with rfl | htail
      · refine ⟨hHOutLen, ?_⟩
        intro row hr
        obtain ⟨hL, hP⟩ := hHBnd row hr
        exact ⟨hL, fun p hp => by
          obtain ⟨hlo, hhi⟩ := hP p hp
          rw [List.length_append]
          exact ⟨hlo, by omega⟩⟩
      · obtain ⟨hTL, hTB⟩ := hRBnd hTbl htail
        refine ⟨hTL, ?_⟩
        intro row hr
        obtain ⟨hL, hP⟩ := hTB row hr
        exact ⟨hL, fun p hp => by
          obtain ⟨hlo, hhi⟩ := hP p hp
          rw [List.length_append]
          exact ⟨by omega, by omega⟩⟩
    · simp only [compileAllHeadsNodes20]
      rw [wellFormedDAGFrom19_append20, hHWf, hRWf]
      rfl
    · intro inputs acc hAccLen hExp0 hExpRange
      simp only [compileAllHeadsNodes20, evalMultiLoop19_append, List.map_cons]
      let acc1 := evalMultiLoop19 inputs hPair.1 acc
      have hAcc1Len : acc1.length = curIdx + hPair.1.length := by
        dsimp only [acc1]
        rw [evalMultiLoop19_length, hAccLen]
      have hHeadPres : hPair.2.map (fun row => row.map (fun p =>
          ((evalMultiLoop19 inputs restPair.1 acc1)[p]?).getD 0)) =
          hPair.2.map (fun row => row.map (fun p => (acc1[p]?).getD 0)) := by
        have hRows : ∀ rows : List (List Nat),
            (∀ r ∈ rows, ∀ p ∈ r, p < curIdx + hPair.1.length) →
            rows.map (fun row => row.map (fun p =>
              ((evalMultiLoop19 inputs restPair.1 acc1)[p]?).getD 0)) =
            rows.map (fun row => row.map (fun p => (acc1[p]?).getD 0)) := by
          intro rows
          induction rows with
          | nil => intro _; rfl
          | cons r rTail ihR =>
            intro hrAll
            have hr0 := map_getD_prefix_eq20 inputs restPair.1 acc1 r
              (fun p hp => by rw [hAcc1Len]; exact hrAll r List.mem_cons_self p hp)
            simp only [List.map_cons, hr0,
              ihR (fun r' hr' => hrAll r' (List.mem_cons_of_mem r hr'))]
        exact hRows hPair.2 (fun r hr p hp => (hHBnd r hr).2 p hp |>.2)
      have hTokPres : (rangeFrom19 0 cfg.numTokens).map (fun t =>
          (sliceToken20 cfg.dModel inParents t).map (fun p => (acc1[p]?).getD 0)) =
          (rangeFrom19 0 cfg.numTokens).map (fun t =>
            (sliceToken20 cfg.dModel inParents t).map (fun p => (acc[p]?).getD 0)) := by
        have hTs : ∀ ts : List Nat, (∀ t ∈ ts, t < cfg.numTokens) →
            ts.map (fun t => (sliceToken20 cfg.dModel inParents t).map (fun p => (acc1[p]?).getD 0)) =
            ts.map (fun t => (sliceToken20 cfg.dModel inParents t).map (fun p => (acc[p]?).getD 0)) := by
          intro ts
          induction ts with
          | nil => intro _; rfl
          | cons t0 tsTail ihT =>
            intro htb
            obtain ⟨_, hMem0⟩ := sliceToken20_length_and_mem cfg.numTokens cfg.dModel inParents t0
              hInLen (htb t0 List.mem_cons_self)
            have hP0 := map_getD_prefix_eq20 inputs hPair.1 acc (sliceToken20 cfg.dModel inParents t0)
              (fun p hp => by rw [hAccLen]; exact hParIn p (hMem0 p hp))
            simp only [List.map_cons, hP0,
              ihT (fun t' ht' => htb t' (List.mem_cons_of_mem t0 ht'))]
        exact hTs (rangeFrom19 0 cfg.numTokens) (fun t ht => by
          have hb := (rangeFrom19_mem_bounds20 0 cfg.numTokens t ht).2; omega)
      change (hPair.2.map (fun row => row.map (fun p => ((evalMultiLoop19 inputs restPair.1 acc1)[p]?).getD 0))) ::
          restPair.2.map (fun hTbl => hTbl.map (fun row => row.map (fun p => ((evalMultiLoop19 inputs restPair.1 acc1)[p]?).getD 0))) = _
      rw [hHeadPres, hHEval inputs acc hAccLen hExp0 hExpRange,
        hREval inputs acc1 hAcc1Len hExp0 hExpRange, hTokPres]

private theorem concatHeadSlotsAtToken20_spec (numTokens dHead curIdx i : Nat)
    (headSlotTables : List (List (List Nat)))
    (hiLt : i < numTokens)
    (hTables : ∀ hTbl ∈ headSlotTables, hTbl.length = numTokens ∧
      ∀ row ∈ hTbl, row.length = dHead ∧ ∀ p ∈ row, p < curIdx) :
    (concatHeadSlotsAtToken20 i headSlotTables).length = headSlotTables.length * dHead ∧
    (∀ p ∈ concatHeadSlotsAtToken20 i headSlotTables, p < curIdx) ∧
    ∀ acc : List Int,
      (concatHeadSlotsAtToken20 i headSlotTables).map (fun p => (acc[p]?).getD 0) =
        concatHeadsAtToken20 i
          (headSlotTables.map (fun hTbl => hTbl.map (fun row => row.map (fun p => (acc[p]?).getD 0)))) := by
  induction headSlotTables with
  | nil =>
    refine ⟨by simp [concatHeadSlotsAtToken20], ?_, ?_⟩
    · intro _ hm; cases hm
    · intro _; rfl
  | cons hTbl rest ih =>
    obtain ⟨hTLen, hTRows⟩ := hTables hTbl List.mem_cons_self
    obtain ⟨hRowLen, hRowPar⟩ := getD_row_mem_table20 (by rw [hTLen]; exact hiLt) hTRows
    obtain ⟨hRLen, hRPar, hREval⟩ :=
      ih (fun t ht => hTables t (List.mem_cons_of_mem hTbl ht))
    refine ⟨?_, ?_, ?_⟩
    · simp only [concatHeadSlotsAtToken20, List.length_cons]
      rw [List.length_append, hRowLen, hRLen, Nat.add_mul]
      omega
    · intro p hp
      simp only [concatHeadSlotsAtToken20] at hp
      rcases List.mem_append.mp hp with h1 | h2
      · exact hRowPar p h1
      · exact hRPar p h2
    · intro acc
      simp only [concatHeadSlotsAtToken20, list_map_append20, List.map_cons,
        concatHeadsAtToken20, map_getD_table_lookup20 hTbl acc i, hREval acc]

private theorem compileOutputProjAllTokens20_spec (numInputs curIdx : Nat)
    (cfg : MultiHeadAttnConfig20) (headSlotTables : List (List (List Nat)))
    (boxes : AttnBoxes20) (tokIdxs : List Nat)
    (hOutPos : 0 < cfg.outScaleDiv)
    (hHCount : headSlotTables.length = cfg.numHeads)
    (hTables : ∀ hTbl ∈ headSlotTables, hTbl.length = cfg.numTokens ∧
      ∀ row ∈ hTbl, row.length = cfg.dHead ∧ ∀ p ∈ row, p < curIdx)
    (hWOutValid : validMatrixAndBias20 cfg.dModel (cfg.numHeads * cfg.dHead) cfg.wOut cfg.bOut = true)
    (hTokLt : ∀ i ∈ tokIdxs, i < cfg.numTokens) :
    let (sub, outIds) := compileOutputProjAllTokens20 curIdx cfg headSlotTables boxes tokIdxs
    sub.length = tokIdxs.length * cfg.dModel ∧
    outIds = rangeFrom19 curIdx (tokIdxs.length * cfg.dModel) ∧
    wellFormedDAGFrom19 numInputs curIdx sub = true ∧
    ∀ (inputs acc : List Int), acc.length = curIdx →
      evalMultiLoop19 inputs sub acc =
        acc ++ flattenVecs20 (tokIdxs.map (fun i =>
          let cat := concatHeadsAtToken20 i
            (headSlotTables.map (fun hTbl => hTbl.map (fun row => row.map (fun p => (acc[p]?).getD 0))))
          evalLinearRows20 cfg.outScaleDiv cat cfg.wOut cfg.bOut)) := by
  obtain ⟨hwOutL, hbOutL, hColsOut⟩ := validMatrixAndBias20_unpack hWOutValid
  induction tokIdxs generalizing curIdx with
  | nil =>
    refine ⟨by simp [compileOutputProjAllTokens20], rfl, rfl, ?_⟩
    intro _ acc _
    simp [compileOutputProjAllTokens20, flattenVecs20]
  | cons i iRest ih =>
    have hiLt : i < cfg.numTokens := hTokLt i List.mem_cons_self
    obtain ⟨hCatLen, hCatPar, hCatEval⟩ :=
      concatHeadSlotsAtToken20_spec cfg.numTokens cfg.dHead curIdx i headSlotTables hiLt hTables
    rw [hHCount] at hCatLen
    let catSlots := concatHeadSlotsAtToken20 i headSlotTables
    obtain ⟨hLinLen, hLinWf, hLinEval⟩ :=
      compileLinearRowsNodes20_spec numInputs curIdx cfg.outScaleDiv catSlots boxes.headOutBox
        cfg.wOut cfg.bOut hOutPos hCatPar (by rw [hwOutL, hbOutL])
        (fun r hr => by rw [hColsOut r hr, hCatLen])
    let outNodes := compileLinearRowsNodes20 catSlots boxes.headOutBox cfg.outScaleDiv cfg.wOut cfg.bOut
    have hOutNodesD : outNodes.length = cfg.dModel := by
      dsimp only [outNodes]
      rw [hLinLen, hwOutL]
    have hTablesNext : ∀ hTbl ∈ headSlotTables, hTbl.length = cfg.numTokens ∧
        ∀ row ∈ hTbl, row.length = cfg.dHead ∧ ∀ p ∈ row, p < curIdx + outNodes.length := by
      intro hTbl hh
      obtain ⟨hTL, hTR⟩ := hTables hTbl hh
      exact ⟨hTL, fun row hr => ⟨(hTR row hr).1, fun p hp => by
        have h1 := (hTR row hr).2 p hp; omega⟩⟩
    obtain ⟨hRLen, hRIds, hRWf, hREval⟩ :=
      ih (curIdx + outNodes.length) hTablesNext
        (fun i' hi' => hTokLt i' (List.mem_cons_of_mem i hi'))
    let restPair := compileOutputProjAllTokens20 (curIdx + outNodes.length) cfg headSlotTables boxes iRest
    have hRangeAppend : ∀ (s a b : Nat),
        rangeFrom19 s a ++ rangeFrom19 (s + a) b = rangeFrom19 s (a + b) := by
      intro s a
      induction a generalizing s with
      | zero =>
        intro b
        simp [rangeFrom19]
      | succ aPrev ihA =>
        intro b
        simp only [rangeFrom19, List.cons_append]
        rw [show s + (aPrev + 1) = (s + 1) + aPrev by omega, ihA b]
    refine ⟨?_, ?_, ?_, ?_⟩
    · dsimp only [compileOutputProjAllTokens20]
      rw [List.length_append, hOutNodesD, hRLen, List.length_cons, Nat.add_mul]
      omega
    · dsimp only [compileOutputProjAllTokens20]
      rw [hRIds, hOutNodesD, hRangeAppend curIdx cfg.dModel (iRest.length * cfg.dModel),
        List.length_cons, Nat.add_mul]
      have h1 : 1 * cfg.dModel = cfg.dModel := by omega
      rw [h1, Nat.add_comm (iRest.length * cfg.dModel) cfg.dModel]
    · dsimp only [compileOutputProjAllTokens20]
      rw [wellFormedDAGFrom19_append20, hLinWf, hRWf]
      rfl
    · intro inputs acc hAccLen
      dsimp only [compileOutputProjAllTokens20]
      rw [evalMultiLoop19_append]
      let acc1 := evalMultiLoop19 inputs outNodes acc
      have hAcc1Len : acc1.length = curIdx + outNodes.length := by
        dsimp only [acc1]
        rw [evalMultiLoop19_length, hAccLen]
      have hAcc1Val : acc1 = acc ++ evalLinearRows20 cfg.outScaleDiv
          (concatHeadsAtToken20 i
            (headSlotTables.map (fun hTbl => hTbl.map (fun row => row.map (fun p => (acc[p]?).getD 0)))))
          cfg.wOut cfg.bOut := by
        dsimp only [acc1]
        rw [hLinEval inputs acc hAccLen, hCatEval acc]
      have hTblPres : headSlotTables.map (fun hTbl => hTbl.map (fun row => row.map (fun p => (acc1[p]?).getD 0))) =
          headSlotTables.map (fun hTbl => hTbl.map (fun row => row.map (fun p => (acc[p]?).getD 0))) := by
        have hLoop : ∀ tbls : List (List (List Nat)),
            (∀ hTbl ∈ tbls, ∀ row ∈ hTbl, ∀ p ∈ row, p < curIdx) →
            tbls.map (fun hTbl => hTbl.map (fun row => row.map (fun p => (acc1[p]?).getD 0))) =
            tbls.map (fun hTbl => hTbl.map (fun row => row.map (fun p => (acc[p]?).getD 0))) := by
          intro tbls
          induction tbls with
          | nil => intro _; rfl
          | cons ht htRest ihT =>
            intro htAll
            have hRows : ∀ rows : List (List Nat),
                (∀ r ∈ rows, ∀ p ∈ r, p < curIdx) →
                rows.map (fun row => row.map (fun p => (acc1[p]?).getD 0)) =
                rows.map (fun row => row.map (fun p => (acc[p]?).getD 0)) := by
              intro rows
              induction rows with
              | nil => intro _; rfl
              | cons r rRest ihR =>
                intro hrAll
                have hr0 := map_getD_prefix_eq20 inputs outNodes acc r
                  (fun p hp => by rw [hAccLen]; exact hrAll r List.mem_cons_self p hp)
                simp only [List.map_cons, hr0,
                  ihR (fun r' hr' => hrAll r' (List.mem_cons_of_mem r hr'))]
            simp only [List.map_cons, hRows ht (fun r hr => htAll ht List.mem_cons_self r hr),
              ihT (fun ht' hmt' => htAll ht' (List.mem_cons_of_mem ht hmt'))]
        exact hLoop headSlotTables (fun ht hmt r hr => (hTables ht hmt).2 r hr |>.2)
      rw [hREval inputs acc1 hAcc1Len, hTblPres, hAcc1Val]
      simp only [List.map_cons, flattenVecs20, List.append_assoc]

private theorem validMultiHeadAttnConfig20_unpack {cfg : MultiHeadAttnConfig20}
    (h : ValidMultiHeadAttnConfig20 cfg = true) :
    0 < cfg.numTokens ∧ 0 < cfg.dModel ∧ 0 < cfg.numHeads ∧ 0 < cfg.dHead ∧
    0 < cfg.projScaleDiv ∧ 0 < cfg.ropeScaleDiv ∧
    0 < cfg.scoreScaleDiv ∧ 0 < cfg.outScaleDiv ∧ 1 ≤ cfg.expScale ∧
    cfg.heads.length = cfg.numHeads ∧
    (∀ hw ∈ cfg.heads, validHeadWeights20 cfg.dModel cfg.dHead hw = true) ∧
    validMatrixAndBias20 cfg.dModel (cfg.numHeads * cfg.dHead) cfg.wOut cfg.bOut = true ∧
    (∀ i < cfg.numTokens, (visibleKeyIndices20 cfg.allowMask cfg.numTokens i).length > 0) := by
  unfold ValidMultiHeadAttnConfig20 at h
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at h
  refine ⟨h.1.1.1.1.1.1, h.1.1.1.1.1.2.1, h.1.1.1.1.1.2.2.1, h.1.1.1.1.1.2.2.2,
    h.1.1.1.1.2.1, h.1.1.1.1.2.2.1, h.1.1.1.1.2.2.2.1, h.1.1.1.1.2.2.2.2.1,
    h.1.1.1.1.2.2.2.2.2, h.1.1.1.2, h.1.1.2, h.1.2, ?_⟩
  intro i hi
  apply h.2 i
  have hMem : ∀ (start count k : Nat), k < count → start + k ∈ rangeFrom19 start count := by
    intro start count
    induction count generalizing start with
    | zero =>
      intro _ hk
      omega
    | succ m ih =>
      intro k hk
      cases k with
      | zero =>
        simp only [rangeFrom19, Nat.add_zero]
        exact List.mem_cons_self
      | succ kPrev =>
        simp only [rangeFrom19]
        have hrec := ih (start + 1) kPrev (by omega)
        rw [show start + 1 + kPrev = start + (kPrev + 1) by omega] at hrec
        exact List.mem_cons_of_mem start hrec
  have hm0 := hMem 0 cfg.numTokens i hi
  rw [Nat.zero_add] at hm0
  exact hm0

private theorem flattenVecs20_length :
    ∀ (vecs : List (List Int)) (d : Nat),
      (∀ v ∈ vecs, v.length = d) →
      (flattenVecs20 vecs).length = vecs.length * d
  | [], _, _ => by simp [flattenVecs20]
  | v :: vs, d, hAll => by
    have hv := hAll v List.mem_cons_self
    have hvs := flattenVecs20_length vs d (fun u hu => hAll u (List.mem_cons_of_mem v hu))
    simp only [flattenVecs20, List.length_append, List.length_cons, hv, hvs, Nat.add_mul]
    omega

/-- Composable Relocatable Subgraph Seam Theorem for `compileMultiHeadAttentionSubgraph20`:
    at any DAG offset `baseIdx` and over any upstream parent slots `inParents` (`< baseIdx`) of
    length `numTokens * dModel`, the compiled subgraph satisfies `wellFormedDAGFrom19 = true`,
    places all `numTokens * dModel` output slots (and every per-token `dModel` slice) strictly inside
    `[baseIdx, baseIdx + subNodes.length)`, and evaluates under `evalMultiLoop19` to the exact
    flattened multi-head shifted-softmax attention output. -/
theorem compileMultiHeadAttentionSubgraph20_wellFormed_and_seam
    (numInputs baseIdx expLocalDef : Nat) (inParents : List Nat)
    (cfg : MultiHeadAttnConfig20) (expSample : Int → Int) (boxes : AttnBoxes20)
    (hValid : ValidMultiHeadAttnConfig20 cfg = true)
    (hInLen : inParents.length = cfg.numTokens * cfg.dModel)
    (hParLt : ∀ p ∈ inParents, p < baseIdx) :
    let (subNodes, outNodeIds) :=
      compileMultiHeadAttentionSubgraph20 baseIdx inParents cfg expSample expLocalDef boxes
    wellFormedDAGFrom19 numInputs baseIdx subNodes = true ∧
    subNodes.length = cfg.numHeads * (cfg.numTokens * (5 * cfg.dHead) +
      sumQueryRowAttnNodes20 cfg (rangeFrom19 0 cfg.numTokens)) +
      cfg.numTokens * cfg.dModel ∧
    outNodeIds.length = cfg.numTokens * cfg.dModel ∧
    (∀ outIdx ∈ outNodeIds, baseIdx ≤ outIdx ∧ outIdx < baseIdx + subNodes.length) ∧
    (∀ t < cfg.numTokens,
      (attnTokenOutSlotIds20 cfg outNodeIds t).length = cfg.dModel ∧
      ∀ outIdx ∈ attnTokenOutSlotIds20 cfg outNodeIds t,
        baseIdx ≤ outIdx ∧ outIdx < baseIdx + subNodes.length) ∧
    (∀ (inputs acc : List Int),
      acc.length = baseIdx →
      expSample 0 = (cfg.expScale : Int) →
      (∀ z : Int, z ≤ 0 → 0 ≤ expSample z ∧ expSample z ≤ (cfg.expScale : Int)) →
      let tokens := (rangeFrom19 0 cfg.numTokens).map (fun t =>
        (sliceToken20 cfg.dModel inParents t).map (fun p => (acc[p]?).getD 0))
      let acc' := evalMultiLoop19 inputs subNodes acc
      outNodeIds.map (fun idx => (acc'[idx]?).getD 0) =
        flattenVecs20 (evalMultiHeadAttentionCompiledRef20 cfg expSample tokens)) := by
  obtain ⟨_, _, _, _, hProjPos, hRopePos, hScorePos, hOutPos, hExpScale,
    hHCount, hHwsValid, hWOutValid, hMaskNe⟩ := validMultiHeadAttnConfig20_unpack hValid
  obtain ⟨hHLen, hHTLen, hHTBnd, hHWf, hHEval⟩ :=
    compileAllHeadsNodes20_spec numInputs baseIdx expLocalDef inParents cfg
      expSample boxes cfg.heads hProjPos hRopePos hScorePos hExpScale hInLen hParLt
      hHwsValid hMaskNe
  let expBias := compileExpBias20 cfg.expStepPred cfg.mExp expSample
  let expKnots := compileExpKnots20 cfg.expStepPred cfg.mExp expSample
  let hRes := compileAllHeadsNodes20 baseIdx inParents cfg expBias expKnots expLocalDef boxes cfg.heads
  have hHTForOut : ∀ hTbl ∈ hRes.2, hTbl.length = cfg.numTokens ∧
      ∀ row ∈ hTbl, row.length = cfg.dHead ∧ ∀ p ∈ row, p < baseIdx + hRes.1.length := by
    intro hTbl hh
    obtain ⟨hTL, hTB⟩ := hHTBnd hTbl hh
    exact ⟨hTL, fun row hr => ⟨(hTB row hr).1, fun p hp => (hTB row hr).2 p hp |>.2⟩⟩
  let idxs := rangeFrom19 0 cfg.numTokens
  have hIdxsLt : ∀ i ∈ idxs, i < cfg.numTokens := by
    intro i hi
    have hb := (rangeFrom19_mem_bounds20 0 cfg.numTokens i hi).2
    omega
  obtain ⟨hOLen, hOIds, hOWf, hOEval⟩ :=
    compileOutputProjAllTokens20_spec numInputs (baseIdx + hRes.1.length) cfg hRes.2 boxes idxs
      hOutPos (by rw [hHTLen, hHCount]) hHTForOut hWOutValid hIdxsLt
  let oRes := compileOutputProjAllTokens20 (baseIdx + hRes.1.length) cfg hRes.2 boxes idxs
  have hIdxsLen : idxs.length = cfg.numTokens := rangeFrom19_length 0 cfg.numTokens
  have hSubLen : (hRes.1 ++ oRes.1).length =
      cfg.numHeads * (cfg.numTokens * (5 * cfg.dHead) + sumQueryRowAttnNodes20 cfg idxs) +
      cfg.numTokens * cfg.dModel := by
    rw [List.length_append, hHLen, hHCount, hOLen, hIdxsLen]
  have hOutLen : oRes.2.length = cfg.numTokens * cfg.dModel := by
    rw [hOIds, rangeFrom19_length, hIdxsLen]
  have hOutBnd : ∀ outIdx ∈ oRes.2,
      baseIdx ≤ outIdx ∧ outIdx < baseIdx + (hRes.1 ++ oRes.1).length := by
    intro outIdx ho
    rw [hOIds] at ho
    obtain ⟨hlo, hhi⟩ := rangeFrom19_mem_bounds20 (baseIdx + hRes.1.length)
      (idxs.length * cfg.dModel) outIdx ho
    rw [List.length_append, hOLen]
    omega
  have hWf : wellFormedDAGFrom19 numInputs baseIdx (hRes.1 ++ oRes.1) = true := by
    rw [wellFormedDAGFrom19_append20, hHWf, hOWf]
    rfl
  refine ⟨hWf, hSubLen, hOutLen, hOutBnd, ?_, ?_⟩
  · intro t ht
    unfold attnTokenOutSlotIds20
    obtain ⟨hSlLen, hSlMem⟩ :=
      sliceToken20_length_and_mem cfg.numTokens cfg.dModel oRes.2 t hOutLen ht
    exact ⟨hSlLen, fun outIdx ho => hOutBnd outIdx (hSlMem outIdx ho)⟩
  · intro inputs acc hAccLen hExp0 hExpRange
    dsimp only [compileMultiHeadAttentionSubgraph20]
    rw [evalMultiLoop19_append]
    let acc1 := evalMultiLoop19 inputs hRes.1 acc
    have hAcc1Len : acc1.length = baseIdx + hRes.1.length := by
      dsimp only [acc1]
      rw [evalMultiLoop19_length, hAccLen]
    have hOutLoop := hOEval inputs acc1 hAcc1Len
    rw [hHEval inputs acc hAccLen hExp0 hExpRange] at hOutLoop
    let tokens := idxs.map (fun t =>
      (sliceToken20 cfg.dModel inParents t).map (fun p => (acc[p]?).getD 0))
    let refOut := evalMultiHeadAttentionCompiledRef20 cfg expSample tokens
    have hRefFlatLen : (flattenVecs20 refOut).length = idxs.length * cfg.dModel := by
      obtain ⟨hwOutL, hbOutL, _⟩ := validMatrixAndBias20_unpack hWOutValid
      apply flattenVecs20_length refOut cfg.dModel
      intro v hv
      unfold refOut evalMultiHeadAttentionCompiledRef20 evalMultiHeadAttentionRef20 at hv
      obtain ⟨i, _, hvEq⟩ := of_mem_map20 (fun i =>
        evalLinearRows20 cfg.outScaleDiv
          (concatHeadsAtToken20 i (cfg.heads.map (fun hw =>
            evalSingleHeadRef20 cfg hw (evalExpPWL20 cfg.expStepPred cfg.mExp expSample) tokens)))
          cfg.wOut cfg.bOut) hv
      rw [← hvEq, evalLinearRows20_length _ _ _ _ (by rw [hwOutL, hbOutL]), hwOutL]
    change oRes.2.map (fun idx => ((evalMultiLoop19 inputs oRes.1 acc1)[idx]?).getD 0) =
      flattenVecs20 refOut
    rw [hOutLoop, hOIds, ← hAcc1Len, ← hRefFlatLen]
    exact map_rangeFrom19_append_vals20 acc1 (flattenVecs20 refOut)

private theorem wellFormedDAGFrom19_mkInputNodes20 (numInputs : Nat) :
    ∀ (k idx : Nat), idx + k ≤ numInputs →
      wellFormedDAGFrom19 numInputs idx (mkInputNodes19 k idx) = true
  | 0, _, _ => rfl
  | k + 1, idx, hle => by
    have hIdxLt : idx < numInputs := by omega
    have hNode : WellFormedNode19 numInputs idx
        { parents := [], op := .inputSlot idx, domainBox := [],
          localDef := 0, jacobian := [], hessian2 := 0 } = true := by
      unfold WellFormedNode19 WellFormedOpArity19
      simp [hIdxLt]
    simp only [mkInputNodes19, wellFormedDAGFrom19, hNode, Bool.true_and]
    exact wellFormedDAGFrom19_mkInputNodes20 numInputs k (idx + 1) (by omega)

private theorem map_sliceToken_rangeFrom_eq20 (numTokens dModel : Nat) (flat : List Int)
    (hLen : flat.length = numTokens * dModel) :
    (rangeFrom19 0 numTokens).map (fun t =>
      (sliceToken20 dModel (rangeFrom19 0 (numTokens * dModel)) t).map
        (fun p => (flat[p]?).getD 0)) =
      unflattenTokens20 numTokens dModel flat := by
  unfold unflattenTokens20
  have hDropRange : ∀ (n start count : Nat), n ≤ count →
      (rangeFrom19 start count).drop n = rangeFrom19 (start + n) (count - n) := by
    intro n
    induction n with
    | zero =>
      intro start count _
      simp
    | succ k ih =>
      intro start count hle
      cases count with
      | zero => omega
      | succ cPrev =>
        simp only [rangeFrom19, List.drop]
        rw [ih (start + 1) cPrev (by omega)]
        rw [show start + 1 + k = start + (k + 1) by omega,
            show cPrev + 1 - (k + 1) = cPrev - k by omega]
  have hTakeRange : ∀ (n start count : Nat), n ≤ count →
      (rangeFrom19 start count).take n = rangeFrom19 start n := by
    intro n
    induction n with
    | zero =>
      intro _ _ _
      simp [rangeFrom19]
    | succ k ih =>
      intro start count hle
      cases count with
      | zero => omega
      | succ cPrev =>
        simp only [rangeFrom19, List.take, ih (start + 1) cPrev (by omega)]
  have hMapRangeSlice : ∀ (start len : Nat) (xs : List Int),
      start + len ≤ xs.length →
      (rangeFrom19 start len).map (fun p => (xs[p]?).getD 0) = (xs.drop start).take len := by
    intro start len
    induction len generalizing start with
    | zero =>
      intro _ _
      simp [rangeFrom19]
    | succ k ih =>
      intro xs hle
      have hHead : ∀ (s : Nat) (ys : List Int), s < ys.length →
          ys.drop s = (ys[s]?).getD 0 :: ys.drop (s + 1) := by
        intro s
        induction s with
        | zero =>
          intro ys hys
          cases ys with
          | nil => simp at hys
          | cons y yRest => rfl
        | succ sPrev ihS =>
          intro ys hys
          cases ys with
          | nil => simp at hys
          | cons _ yRest =>
            simp only [List.length_cons] at hys
            simp only [List.drop]
            exact ihS yRest (by omega)
      rw [hHead start xs (by omega)]
      simp only [rangeFrom19, List.map_cons, List.take, ih (start + 1) xs (by omega)]
  have hPerTok : ∀ ts : List Nat, (∀ t ∈ ts, t < numTokens) →
      ts.map (fun t =>
        (sliceToken20 dModel (rangeFrom19 0 (numTokens * dModel)) t).map
          (fun p => (flat[p]?).getD 0)) =
      ts.map (sliceToken20 dModel flat) := by
    intro ts
    induction ts with
    | nil => intro _; rfl
    | cons t0 tsRest ihT =>
      intro htb
      have ht0 := htb t0 List.mem_cons_self
      have hMul : (t0 + 1) * dModel ≤ numTokens * dModel :=
        Nat.mul_le_mul_right dModel (by omega : t0 + 1 ≤ numTokens)
      rw [Nat.add_mul] at hMul
      have h1d : 1 * dModel = dModel := by omega
      rw [h1d] at hMul
      have hSliceEq : sliceToken20 dModel (rangeFrom19 0 (numTokens * dModel)) t0 =
          rangeFrom19 (t0 * dModel) dModel := by
        unfold sliceToken20
        rw [hDropRange (t0 * dModel) 0 (numTokens * dModel) (by omega),
          Nat.zero_add,
          hTakeRange dModel (t0 * dModel) (numTokens * dModel - t0 * dModel) (by omega)]
      simp only [List.map_cons, hSliceEq,
        hMapRangeSlice (t0 * dModel) dModel flat (by rw [hLen]; omega),
        ihT (fun t' ht' => htb t' (List.mem_cons_of_mem t0 ht'))]
      rfl
  exact hPerTok (rangeFrom19 0 numTokens) (fun t ht => by
    have hb := (rangeFrom19_mem_bounds20 0 numTokens t ht).2; omega)

/-- Standalone Multi-Head Shifted-Softmax Attention DAG Soundness Theorem:
    `compileMultiHeadAttentionToDAG20` produces a concrete `Spine19.MultiDAG19` satisfying
    `WellFormedDAG19 = true`, `IsTopologicalDAG19 = true`, and exact bit-for-bit output equivalence
    under `evalMulti19`, `evalMultiArray19`, and checked `evalMultiArrayChecked19` (when inputs
    and intermediates reside in `boxes`). -/
theorem compileMultiHeadAttentionToDAG20_wellFormed_and_semantics
    (cfg : MultiHeadAttnConfig20) (expSample : Int → Int) (expLocalDef : Nat)
    (boxes : AttnBoxes20) (flatInputs : List Int)
    (hValid : ValidMultiHeadAttnConfig20 cfg = true)
    (hFlatLen : flatInputs.length = cfg.numTokens * cfg.dModel)
    (hExp0 : expSample 0 = (cfg.expScale : Int))
    (hExpRange : ∀ z : Int, z ≤ 0 → 0 ≤ expSample z ∧ expSample z ≤ (cfg.expScale : Int)) :
    let numIn := cfg.numTokens * cfg.dModel
    let dag := compileMultiHeadAttentionToDAG20 cfg expSample expLocalDef boxes
    let outIds := compiledAttentionOutNodeIds20 cfg expSample expLocalDef boxes
    let expected := flattenVecs20
      (evalMultiHeadAttentionCompiledRef20 cfg expSample
        (unflattenTokens20 cfg.numTokens cfg.dModel flatInputs))
    WellFormedDAG19 numIn dag = true ∧
    IsTopologicalDAG19 dag = true ∧
    outIds.length = numIn ∧
    (∀ idx ∈ outIds, idx < dag.length) ∧
    outIds.map (fun idx => ((evalMulti19 dag flatInputs)[idx]?).getD 0) = expected ∧
    outIds.map (fun idx => ((evalMultiArray19 dag flatInputs.toArray)[idx]?).getD 0) = expected ∧
    (AllNodesInDomainBox19 dag flatInputs = true →
      ∃ outArr : Array Int,
        evalMultiArrayChecked19 dag flatInputs.toArray = some outArr ∧
        outIds.map (fun idx => (outArr[idx]?).getD 0) = expected) := by
  let numIn := cfg.numTokens * cfg.dModel
  have hInParLen : (rangeFrom19 0 numIn).length = cfg.numTokens * cfg.dModel :=
    rangeFrom19_length 0 numIn
  have hInParLt : ∀ p ∈ rangeFrom19 0 numIn, p < numIn := by
    intro p hp
    have hb := (rangeFrom19_mem_bounds20 0 numIn p hp).2
    omega
  obtain ⟨hSubWf, _, hSubOutLen, hSubOutBnd, _, hSubEval⟩ :=
    compileMultiHeadAttentionSubgraph20_wellFormed_and_seam
      numIn numIn expLocalDef (rangeFrom19 0 numIn) cfg expSample boxes
      hValid hInParLen hInParLt
  let subPair := compileMultiHeadAttentionSubgraph20 numIn (rangeFrom19 0 numIn)
    cfg expSample expLocalDef boxes
  let dag := inputNodes19 numIn ++ subPair.1
  have hInputLen : (inputNodes19 numIn).length = numIn := by
    have hMk : ∀ k idx, (mkInputNodes19 k idx).length = k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ m ih => intro idx; simp [mkInputNodes19, ih (idx + 1)]
    exact hMk numIn 0
  have hInputWf : wellFormedDAGFrom19 numIn 0 (inputNodes19 numIn) = true :=
    wellFormedDAGFrom19_mkInputNodes20 numIn numIn 0 (by omega)
  have hDagWf : WellFormedDAG19 numIn dag = true := by
    unfold WellFormedDAG19
    dsimp only [dag]
    rw [wellFormedDAGFrom19_append20, hInputWf, Nat.zero_add, hInputLen, hSubWf]
    rfl
  have hTopo : IsTopologicalDAG19 dag = true :=
    wellFormedDAG19_implies_topological numIn dag hDagWf
  have hOutLtDag : ∀ idx ∈ subPair.2, idx < dag.length := by
    intro idx hIdx
    have hb := (hSubOutBnd idx hIdx).2
    dsimp only [dag]
    rw [List.length_append, hInputLen]
    exact hb
  have hEvalList : subPair.2.map (fun idx => ((evalMulti19 dag flatInputs)[idx]?).getD 0) =
      flattenVecs20 (evalMultiHeadAttentionCompiledRef20 cfg expSample
        (unflattenTokens20 cfg.numTokens cfg.dModel flatInputs)) := by
    unfold evalMulti19
    dsimp only [dag]
    rw [evalMultiLoop19_append]
    have hInit : evalMultiLoop19 flatInputs (inputNodes19 numIn) [] = flatInputs := by
      have h0 := evalMulti19_inputNodes19 flatInputs
      unfold evalMulti19 at h0
      dsimp only [numIn]
      rw [← hFlatLen]
      exact h0
    rw [hInit, hSubEval flatInputs flatInputs hFlatLen hExp0 hExpRange,
      map_sliceToken_rangeFrom_eq20 cfg.numTokens cfg.dModel flatInputs hFlatLen]
  have hArrLookup : ∀ (arr : Array Int) (ps : List Nat),
      ps.map (fun idx => (arr[idx]?).getD 0) =
        ps.map (fun idx => (arr.toList[idx]?).getD 0) := by
    intro arr ps
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      have hAt : arr[p]? = arr.toList[p]? := by simp
      simp only [List.map_cons, hAt, ih]
  have hToArrToList : flatInputs.toArray.toList = flatInputs := by simp
  have hEvalArr : subPair.2.map (fun idx =>
      ((evalMultiArray19 dag flatInputs.toArray)[idx]?).getD 0) =
      flattenVecs20 (evalMultiHeadAttentionCompiledRef20 cfg expSample
        (unflattenTokens20 cfg.numTokens cfg.dModel flatInputs)) := by
    rw [hArrLookup (evalMultiArray19 dag flatInputs.toArray) subPair.2,
      evalMultiArray19_toList_eq, hToArrToList]
    exact hEvalList
  refine ⟨hDagWf, hTopo, hSubOutLen, hOutLtDag, hEvalList, hEvalArr, ?_⟩
  intro hBox
  have hDagWfIn : WellFormedDAG19 flatInputs.length dag = true := by
    rw [hFlatLen]
    exact hDagWf
  have hChkList := wellFormedDAG_evalChecked_eq_some dag flatInputs hDagWfIn hBox
  have hChkArr := evalMultiArrayChecked19_toList_eq dag flatInputs.toArray
  rw [hToArrToList, hChkList] at hChkArr
  cases hOpt : evalMultiArrayChecked19 dag flatInputs.toArray with
  | none =>
    rw [hOpt] at hChkArr
    contradiction
  | some outArr =>
    rw [hOpt] at hChkArr
    simp only [Option.map_some] at hChkArr
    have hToList : outArr.toList = evalMulti19 dag flatInputs := Option.some.inj hChkArr
    refine ⟨outArr, rfl, ?_⟩
    rw [hArrLookup outArr subPair.2, hToList]
    exact hEvalList

/-- Total directed parent-to-node edge count of a `MultiDAG19`. -/
def dagEdgeCount20 : MultiDAG19 → Nat
  | [] => 0
  | nd :: rest => nd.parents.length + dagEdgeCount20 rest

@[simp]
theorem dagEdgeCount20_append (g1 g2 : MultiDAG19) :
    dagEdgeCount20 (g1 ++ g2) = dagEdgeCount20 g1 + dagEdgeCount20 g2 := by
  induction g1 with
  | nil =>
    simp [dagEdgeCount20]
  | cons nd rest ih =>
    simp only [List.cons_append, dagEdgeCount20, ih]
    omega

/-- Total PWL hinge-knot entries embedded across all `.pwlUnary` nodes of a `MultiDAG19`. -/
def dagLutKnotCount20 : MultiDAG19 → Nat
  | [] => 0
  | nd :: rest =>
    let k := match nd.op with | .pwlUnary _ _ knots => knots.length | _ => 0
    k + dagLutKnotCount20 rest

@[simp]
theorem dagLutKnotCount20_append (g1 g2 : MultiDAG19) :
    dagLutKnotCount20 (g1 ++ g2) = dagLutKnotCount20 g1 + dagLutKnotCount20 g2 := by
  induction g1 with
  | nil =>
    simp [dagLutKnotCount20]
  | cons nd rest ih =>
    simp only [List.cons_append, dagLutKnotCount20, ih]
    omega

theorem dagArrayExecCost19_lutBytes_eq20 (accBits : Nat) (g : MultiDAG19) :
    let bw := if accBits = 0 then 1 else accBits
    let wordBytes := bw / 8 + 1
    (dagArrayExecCost19 accBits g).lutBytes = 2 * dagLutKnotCount20 g * wordBytes := by
  induction g with
  | nil =>
    simp [dagArrayExecCost19, CostVec19.zero, dagLutKnotCount20]
  | cons nd rest ih =>
    dsimp only at ih ⊢
    simp only [dagArrayExecCost19_cons, CostVec19.add, dagLutKnotCount20]
    rw [ih]
    unfold multiNodeArrayExecCost19
    cases nd.op with
    | inputSlot _ =>
      dsimp only
      omega
    | constVal _ =>
      dsimp only
      omega
    | affineDot _ _ _ =>
      dsimp only
      omega
    | elemMul _ =>
      dsimp only
      omega
    | layerNorm _ _ _ _ =>
      dsimp only
      omega
    | pwlUnary _ _ knots =>
      dsimp only
      rw [Nat.mul_add, Nat.add_mul]
    | residualAdd =>
      dsimp only
      omega

/-- Total active visible query-key pairs `sum_{i = 0}^{numTokens - 1} |M(i)|`. -/
def totalVisiblePairs20 (allowMask : Nat → Nat → Bool) (numTokens : Nat) : Nat :=
  listSumNat ((rangeFrom19 0 numTokens).map
    (fun i => (visibleKeyIndices20 allowMask numTokens i).length))

/-- Widened multi-precision accumulator bit-width `2 * bw + dimBits + seqBits + 2` enclosing
    all projection/RoPE dot products, dynamic `Q·K` scores, weighted-value numerators `sum w_r v_r`,
    and shifted-softmax denominators `sum w_r` without fixed-width overflow. -/
def attnAccBits20 (bw dimBits seqBits : Nat) : Nat :=
  2 * bw + dimBits + seqBits + 2

private theorem pow2_add20 (a b : Nat) : 2 ^ (a + b) = 2 ^ a * 2 ^ b := by
  induction b with
  | zero =>
    rw [Nat.add_zero, Nat.pow_zero, Nat.mul_one]
  | succ k ih =>
    rw [show a + (k + 1) = (a + k) + 1 by omega, Nat.pow_succ, Nat.pow_succ, ih, Nat.mul_assoc]

private theorem sumQueryRowAttnNodes20_closed_form (cfg : MultiHeadAttnConfig20)
    (qIdxs : List Nat)
    (hNonEmpty : ∀ i ∈ qIdxs, (visibleKeyIndices20 cfg.allowMask cfg.numTokens i).length > 0) :
    let pSum := listSumNat (qIdxs.map (fun i =>
      (visibleKeyIndices20 cfg.allowMask cfg.numTokens i).length))
    qIdxs.length ≤ pSum ∧
    sumQueryRowAttnNodes20 cfg qIdxs =
      2 * pSum * cfg.dHead + 4 * pSum + 2 * (pSum - qIdxs.length) + 2 * qIdxs.length * cfg.dHead := by
  induction qIdxs with
  | nil =>
    simp [sumQueryRowAttnNodes20]
  | cons i rest ih =>
    have hiPos : 1 ≤ (visibleKeyIndices20 cfg.allowMask cfg.numTokens i).length :=
      hNonEmpty i List.mem_cons_self
    obtain ⟨hRLe, hREq⟩ := ih (fun i' hi' => hNonEmpty i' (List.mem_cons_of_mem i hi'))
    dsimp only
    let m := (visibleKeyIndices20 cfg.allowMask cfg.numTokens i).length
    let pR := listSumNat (rest.map (fun j =>
      (visibleKeyIndices20 cfg.allowMask cfg.numTokens j).length))
    have hm1 : 1 ≤ m := hiPos
    have hpR : rest.length ≤ pR := hRLe
    refine ⟨by simp only [List.length_cons, List.map_cons, listSumNat_cons]; omega, ?_⟩
    simp only [sumQueryRowAttnNodes20, rowAttnNodeCount20, hREq,
      List.length_cons, List.map_cons, listSumNat_cons]
    change (m * (cfg.dHead + 1) + 3 * (m - 1) + (2 * m + 1 + cfg.dHead * (m + 2))) +
        (2 * pR * cfg.dHead + 4 * pR + 2 * (pR - rest.length) + 2 * rest.length * cfg.dHead) =
      2 * (m + pR) * cfg.dHead + 4 * (m + pR) +
        2 * (m + pR - (rest.length + 1)) + 2 * (rest.length + 1) * cfg.dHead
    rw [Nat.mul_add m cfg.dHead 1, Nat.mul_add cfg.dHead m 2,
        Nat.mul_comm cfg.dHead m]
    have hDist1 : 2 * (m + pR) * cfg.dHead = 2 * m * cfg.dHead + 2 * pR * cfg.dHead := by
      rw [Nat.mul_add 2 m pR, Nat.add_mul]
    have hDist2 : 2 * (rest.length + 1) * cfg.dHead =
        2 * rest.length * cfg.dHead + 2 * cfg.dHead := by
      rw [Nat.mul_add 2 rest.length 1, Nat.add_mul]
      omega
    have h2m : 2 * m * cfg.dHead = m * cfg.dHead + m * cfg.dHead := by
      rw [Nat.add_mul 1 1 m, Nat.add_mul]
      omega
    rw [hDist1, hDist2, h2m]
    omega

/-- Exact Closed-Form Node Count, LUT Byte Complexity, and Widened Accumulator Enclosure Theorem
    for `compileMultiHeadAttentionToDAG20`:
    expresses exact node count and `dagArrayExecCost19` LUT byte consumption in terms of active
    visible pairs `P_vis = totalVisiblePairs20 cfg.allowMask cfg.numTokens`, and proves that
    widened accumulator width `attnAccBits20 bw dimBits seqBits` strictly encloses all `affineDot`,
    `elemMul`, weighted-value numerator, and shifted-softmax denominator intermediates. -/
theorem compileMultiHeadAttentionToDAG20_exact_complexity_and_accBits
    (cfg : MultiHeadAttnConfig20) (expSample : Int → Int) (expLocalDef : Nat)
    (boxes : AttnBoxes20) (accBits bw dimBits seqBits : Nat)
    (bias : Int) (ws pVals visWeights visValCoords : List Int)
    (hValid : ValidMultiHeadAttnConfig20 cfg = true)
    (hFan : ws.length ≤ 2 ^ dimBits)
    (hSeq : visWeights.length ≤ 2 ^ seqBits)
    (hWVLen : visWeights.length = visValCoords.length)
    (hBias : iabs bias ≤ ((2 ^ bw : Nat) : Int))
    (hWs : ∀ w ∈ ws, iabs w ≤ ((2 ^ bw : Nat) : Int))
    (hPVals : ∀ v ∈ pVals, iabs v ≤ ((2 ^ bw : Nat) : Int))
    (hVisW : ∀ w ∈ visWeights, 0 ≤ w ∧ w ≤ ((2 ^ bw : Nat) : Int))
    (hVisV : ∀ v ∈ visValCoords, iabs v ≤ ((2 ^ bw : Nat) : Int)) :
    let dag := compileMultiHeadAttentionToDAG20 cfg expSample expLocalDef boxes
    let pVis := totalVisiblePairs20 cfg.allowMask cfg.numTokens
    let wAcc := attnAccBits20 bw dimBits seqBits
    cfg.numTokens ≤ pVis ∧
    dag.length =
      2 * (cfg.numTokens * cfg.dModel) +
      cfg.numHeads * (7 * cfg.numTokens * cfg.dHead +
        2 * pVis * cfg.dHead + 4 * pVis + 2 * (pVis - cfg.numTokens)) ∧
    iabs (bias + dotInt ws pVals) ≤ ((2 ^ wAcc : Nat) : Int) ∧
    listSumInt visWeights ≤ ((2 ^ wAcc : Nat) : Int) ∧
    iabs (listSumInt (pairwiseMulVals20 visWeights visValCoords)) ≤ ((2 ^ wAcc : Nat) : Int) ∧
    (dagArrayExecCost19 accBits dag).lutBytes =
      2 * dagLutKnotCount20 dag * ((if accBits = 0 then 1 else accBits) / 8 + 1) := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hMaskNe⟩ :=
    validMultiHeadAttnConfig20_unpack hValid
  let numIn := cfg.numTokens * cfg.dModel
  have hInParLen : (rangeFrom19 0 numIn).length = cfg.numTokens * cfg.dModel :=
    rangeFrom19_length 0 numIn
  have hInParLt : ∀ p ∈ rangeFrom19 0 numIn, p < numIn := by
    intro p hp
    have hb := (rangeFrom19_mem_bounds20 0 numIn p hp).2
    omega
  obtain ⟨_, hSubLen, _, _, _, _⟩ :=
    compileMultiHeadAttentionSubgraph20_wellFormed_and_seam
      numIn numIn expLocalDef (rangeFrom19 0 numIn) cfg expSample boxes
      hValid hInParLen hInParLt
  have hInputLen : (inputNodes19 numIn).length = numIn := by
    have hMk : ∀ k idx, (mkInputNodes19 k idx).length = k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ m ih => intro idx; simp [mkInputNodes19, ih (idx + 1)]
    exact hMk numIn 0
  have hIdxsNe : ∀ i ∈ rangeFrom19 0 cfg.numTokens,
      (visibleKeyIndices20 cfg.allowMask cfg.numTokens i).length > 0 := by
    intro i hi
    have hb := (rangeFrom19_mem_bounds20 0 cfg.numTokens i hi).2
    exact hMaskNe i (by omega)
  obtain ⟨hPVisGe, hSumClosed⟩ :=
    sumQueryRowAttnNodes20_closed_form cfg (rangeFrom19 0 cfg.numTokens) hIdxsNe
  rw [rangeFrom19_length] at hPVisGe hSumClosed
  have hDagLen : (compileMultiHeadAttentionToDAG20 cfg expSample expLocalDef boxes).length =
      2 * (cfg.numTokens * cfg.dModel) +
      cfg.numHeads * (7 * cfg.numTokens * cfg.dHead +
        2 * totalVisiblePairs20 cfg.allowMask cfg.numTokens * cfg.dHead +
        4 * totalVisiblePairs20 cfg.allowMask cfg.numTokens +
        2 * (totalVisiblePairs20 cfg.allowMask cfg.numTokens - cfg.numTokens)) := by
    unfold compileMultiHeadAttentionToDAG20
    rw [List.length_append, hInputLen, hSubLen, hSumClosed]
    unfold totalVisiblePairs20
    have h7 : cfg.numTokens * (5 * cfg.dHead) + 2 * cfg.numTokens * cfg.dHead =
        7 * cfg.numTokens * cfg.dHead := by
      have h5 : cfg.numTokens * (5 * cfg.dHead) = 5 * cfg.numTokens * cfg.dHead := by
        rw [← Nat.mul_assoc, Nat.mul_comm cfg.numTokens 5, Nat.mul_assoc]
      rw [h5, ← Nat.add_mul 5 2, ← Nat.add_mul (5 * cfg.numTokens) (2 * cfg.numTokens)]
      have h52 : 5 * cfg.numTokens + 2 * cfg.numTokens = 7 * cfg.numTokens := by
        rw [← Nat.add_mul]
      rw [h52]
    let pV := listSumNat ((rangeFrom19 0 cfg.numTokens).map
      (fun i => (visibleKeyIndices20 cfg.allowMask cfg.numTokens i).length))
    have hInner : cfg.numTokens * (5 * cfg.dHead) +
        (2 * pV * cfg.dHead + 4 * pV + 2 * (pV - cfg.numTokens) +
          2 * cfg.numTokens * cfg.dHead) =
        7 * cfg.numTokens * cfg.dHead + 2 * pV * cfg.dHead + 4 * pV +
          2 * (pV - cfg.numTokens) := by
      dsimp only [pV]
      omega
    dsimp only [pV] at hInner
    rw [hInner]
    dsimp only [numIn]
    omega
  have hDotFit := affineDot_accum_fits_dotAccBits19 bias ws pVals bw dimBits hFan hBias hWs hPVals
  have hAccGrow1 : 2 ^ dotAccBits19 bw dimBits ≤ 2 ^ attnAccBits20 bw dimBits seqBits :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by unfold dotAccBits19 attnAccBits20; omega)
  have hDotWAcc : iabs (bias + dotInt ws pVals) ≤
      ((2 ^ attnAccBits20 bw dimBits seqBits : Nat) : Int) :=
    Int.le_trans hDotFit (by omega)
  have hDenSum : listSumInt visWeights ≤
      ((visWeights.length * (2 ^ bw) : Nat) : Int) := by
    have hBound := listSumInt_le_len_mul20 visWeights ((2 ^ bw : Nat) : Int)
      (fun w hw => (hVisW w hw).2)
    have hCast : (visWeights.length : Int) * ((2 ^ bw : Nat) : Int) =
        ((visWeights.length * (2 ^ bw) : Nat) : Int) := by
      induction visWeights.length with
      | zero => simp
      | succ k ihK =>
        rw [Nat.add_mul]
        have h1 : 1 * (2 ^ bw) = 2 ^ bw := by omega
        rw [h1]
        have hc1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
        have hc2 : ((k * (2 ^ bw) + (2 ^ bw) : Nat) : Int) =
            ((k * (2 ^ bw) : Nat) : Int) + ((2 ^ bw : Nat) : Int) := by omega
        rw [hc1, hc2, Int.add_mul, Int.one_mul, ihK]
    rw [← hCast]
    exact hBound
  have hDenNat : visWeights.length * (2 ^ bw) ≤ 2 ^ attnAccBits20 bw dimBits seqBits := by
    have hm := Nat.mul_le_mul_right (2 ^ bw) hSeq
    rw [← pow2_add20 seqBits bw] at hm
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold attnAccBits20; omega : seqBits + bw ≤ attnAccBits20 bw dimBits seqBits)
    exact Nat.le_trans hm hp
  have hNumSum : iabs (listSumInt (pairwiseMulVals20 visWeights visValCoords)) ≤
      ((visWeights.length * (2 ^ bw) * (2 ^ bw) : Nat) : Int) := by
    have hPairBound : ∀ (ws1 vs1 : List Int),
        ws1.length = vs1.length →
        (∀ w ∈ ws1, 0 ≤ w ∧ w ≤ ((2 ^ bw : Nat) : Int)) →
        (∀ v ∈ vs1, iabs v ≤ ((2 ^ bw : Nat) : Int)) →
        iabs (listSumInt (pairwiseMulVals20 ws1 vs1)) ≤
          ((ws1.length * (2 ^ bw) * (2 ^ bw) : Nat) : Int) := by
      intro ws1
      induction ws1 with
      | nil =>
        intro vs1 _ _ _
        simp [pairwiseMulVals20, listSumInt]
      | cons w1 wRest ihW =>
        intro vs1 hL hw1 hv1
        cases vs1 with
        | nil => simp at hL
        | cons v1 vRest =>
          simp only [List.length_cons, Nat.succ.injEq] at hL
          have hw0 := hw1 w1 List.mem_cons_self
          have hv0 := hv1 v1 List.mem_cons_self
          have hwAbs : iabs w1 ≤ ((2 ^ bw : Nat) : Int) := by
            rw [iabs_eq_of_nonneg20 hw0.1]
            exact hw0.2
          have hProd := elemMul_prod_iabs_le19 w1 v1 (2 ^ bw) hwAbs hv0
          have hTail := ihW vRest hL
            (fun w' hw' => hw1 w' (List.mem_cons_of_mem w1 hw'))
            (fun v' hv' => hv1 v' (List.mem_cons_of_mem v1 hv'))
          simp only [pairwiseMulVals20, listSumInt_cons, List.length_cons]
          have hAdd := iabs_add_le (w1 * v1) (listSumInt (pairwiseMulVals20 wRest vRest))
          have hSplit : (wRest.length + 1) * (2 ^ bw) * (2 ^ bw) =
              (2 ^ bw) * (2 ^ bw) + wRest.length * (2 ^ bw) * (2 ^ bw) := by
            rw [Nat.add_mul, Nat.add_mul]
            have h1 : 1 * (2 ^ bw) = 2 ^ bw := by omega
            rw [h1]
            omega
          rw [hSplit]
          omega
    exact hPairBound visWeights visValCoords hWVLen hVisW hVisV
  have hNumNat : visWeights.length * (2 ^ bw) * (2 ^ bw) ≤
      2 ^ attnAccBits20 bw dimBits seqBits := by
    have hm1 := Nat.mul_le_mul_right ((2 ^ bw) * (2 ^ bw)) hSeq
    rw [← Nat.mul_assoc] at hm1
    have hPowEq : (2 ^ seqBits) * (2 ^ bw) * (2 ^ bw) = 2 ^ (seqBits + bw + bw) := by
      rw [pow2_add20 (seqBits + bw) bw, pow2_add20 seqBits bw]
    have hp := Nat.pow_le_pow_right (by decide : 0 < 2)
      (by unfold attnAccBits20; omega : seqBits + bw + bw ≤ attnAccBits20 bw dimBits seqBits)
    rw [hPowEq] at hm1
    exact Nat.le_trans hm1 hp
  exact ⟨hPVisGe, hDagLen, hDotWAcc,
    Int.le_trans hDenSum (by omega),
    Int.le_trans hNumSum (by omega),
    dagArrayExecCost19_lutBytes_eq20 accBits _⟩

/-! ## 3. Closed-Form Local & Multi-Head Attention Pointwise Error Closure -/

/-- Closed-form scaled dot-product score perturbation radius from `Q` and `K` coordinate
    quantization / upstream errors `(deltaQ, deltaK)` and box magnitudes `(bQ, bK)`. -/
def closedFormScoreError20 (dHead scoreScaleDiv : Nat) (bQ bK deltaQ deltaK : Int) : Int :=
  Interval.up ((dHead : Int) * (bQ * deltaK + deltaQ * bK)) (effScale19 scoreScaleDiv)

/-- Closed-form shifted-exponential weight perturbation radius combining PWL step size
    `d_exp = stepPred + 1`, knot quantization `etaExp`, tail cutoff `epsTail` at `-R_exp`,
    and `2 * LExp * deltaScore` row-max shift Lipschitz propagation. -/
def closedFormWeightError20 (stepPred dHead scoreScaleDiv : Nat)
    (LExp etaExp epsTail bQ bK deltaQ deltaK : Int) : Int :=
  closedFormExpPWLError20 stepPred LExp etaExp epsTail +
    2 * LExp * closedFormScoreError20 dHead scoreScaleDiv bQ bK deltaQ deltaK

/-- Closed-form per-head attention coordinate error bound over `mVis` visible keys
    (derived directly from `Q/K/V` quantization, PWL `exp` discretization, tail cutoff,
    and integer quotient rounding via `Interval.ratio`, with zero pre-assumed small error). -/
def closedFormHeadRowError20 (mVis expScale stepPred dHead scoreScaleDiv : Nat)
    (LExp etaExp epsTail bQ bK bV deltaQ deltaK deltaV : Int) : Int :=
  let deltaW := closedFormWeightError20 stepPred dHead scoreScaleDiv
    LExp etaExp epsTail bQ bK deltaQ deltaK
  Interval.up ((mVis : Int) * ((expScale : Int) * (1 + deltaV) + 2 * bV * deltaW))
    (expScale : Int)

/-- Closed-form multi-head output projection coordinate error bound combining per-head error
    `deltaHead`, `W_O` row `l1` norm `l1WOut`, and `W_O` weight quantization `deltaWOut`. -/
def closedFormMultiHeadOutError20 (outScaleDiv numHeads dHead : Nat)
    (l1WOut bV deltaWOut deltaHead : Int) : Int :=
  Interval.up (l1WOut * deltaHead + ((numHeads * dHead : Nat) : Int) * bV * deltaWOut)
    (effScale19 outScaleDiv)

private theorem dotInt_bilinear_error20 :
    ∀ (qHat q kHat k : List Int) (bQ bK deltaQ deltaK : Int),
      0 ≤ bQ → 0 ≤ bK → 0 ≤ deltaQ → 0 ≤ deltaK →
      VecClose19 deltaQ qHat q →
      VecClose19 deltaK kHat k →
      (∀ x ∈ qHat, iabs x ≤ bQ) →
      (∀ y ∈ k, iabs y ≤ bK) →
      iabs (dotInt qHat kHat - dotInt q k) ≤
        (qHat.length : Int) * (bQ * deltaK + deltaQ * bK)
  | [], [], _, _, bQ, bK, deltaQ, deltaK, _, _, _, _, VecClose19.nil, _, _, _ => by
    simp [dotInt]
  | _ :: _, [], _, _, _, _, _, _, _, _, _, _, hQ, _, _, _ => by
    cases hQ
  | [], _ :: _, _, _, _, _, _, _, _, _, _, _, hQ, _, _, _ => by
    cases hQ
  | qh :: qhRest, q0 :: qRest, [], _, bQ, bK, deltaQ, deltaK,
    hbQ, hbK, hdQ, hdK, _, hK, _, _ => by
    cases hK with
    | nil =>
      simp only [dotInt_nil_right, Int.sub_self, iabs_zero]
      have hTerm : 0 ≤ bQ * deltaK + deltaQ * bK :=
        Int.add_nonneg (Int.mul_nonneg hbQ hdK) (Int.mul_nonneg hdQ hbK)
      exact Int.mul_nonneg (by omega) hTerm
  | _, _, _ :: _, [], _, _, _, _, _, _, _, _, _, hK, _, _ => by
    cases hK
  | qh :: qhRest, q0 :: qRest, kh :: khRest, k0 :: kRest, bQ, bK, deltaQ, deltaK,
    hbQ, hbK, hdQ, hdK,
    VecClose19.cons hqHead hqTail, VecClose19.cons hkHead hkTail, hBndQ, hBndK => by
    have hTail := dotInt_bilinear_error20 qhRest qRest khRest kRest bQ bK deltaQ deltaK
      hbQ hbK hdQ hdK hqTail hkTail
      (fun x hx => hBndQ x (List.mem_cons_of_mem qh hx))
      (fun y hy => hBndK y (List.mem_cons_of_mem k0 hy))
    have hSplit : (qh * kh + dotInt qhRest khRest) - (q0 * k0 + dotInt qRest kRest) =
        (qh * (kh - k0) + (qh - q0) * k0) + (dotInt qhRest khRest - dotInt qRest kRest) := by
      rw [Int.mul_sub, Int.sub_mul]
      omega
    simp only [dotInt_cons, List.length_cons]
    rw [hSplit]
    have h1 := iabs_add_le (qh * (kh - k0) + (qh - q0) * k0)
      (dotInt qhRest khRest - dotInt qRest kRest)
    have h2 := iabs_add_le (qh * (kh - k0)) ((qh - q0) * k0)
    rw [iabs_mul, iabs_mul] at h2
    have hTerm1 : iabs qh * iabs (kh - k0) ≤ bQ * deltaK := by
      have hm1 := Int.mul_le_mul_of_nonneg_left hkHead (iabs_nonneg qh)
      have hm2 := Int.mul_le_mul_of_nonneg_right (hBndQ qh List.mem_cons_self) hdK
      exact Int.le_trans hm1 hm2
    have hTerm2 : iabs (qh - q0) * iabs k0 ≤ deltaQ * bK := by
      have hm1 := Int.mul_le_mul_of_nonneg_right hqHead (iabs_nonneg k0)
      have hm2 := Int.mul_le_mul_of_nonneg_left (hBndK k0 List.mem_cons_self) hdQ
      exact Int.le_trans hm1 hm2
    have hCast : ((qhRest.length + 1 : Nat) : Int) = (qhRest.length : Int) + 1 := by omega
    rw [hCast, Int.add_mul, Int.one_mul]
    omega

/-- Pairwise `VecClose19` relation across matrices / lists of vectors. -/
inductive MatrixClose20 (E : Int) : List (List Int) → List (List Int) → Prop where
  | nil : MatrixClose20 E [] []
  | cons {r1 r2 : List Int} {rs1 rs2 : List (List Int)} :
      VecClose19 E r1 r2 → MatrixClose20 E rs1 rs2 → MatrixClose20 E (r1 :: rs1) (r2 :: rs2)

private theorem weightedCoordSum20_abs_bound (coordIdx : Nat) :
    ∀ (ws : List Int) (vRows : List (List Int)) (bV : Int),
      0 ≤ bV →
      (∀ w ∈ ws, 0 ≤ w) →
      (∀ row ∈ vRows, iabs ((row[coordIdx]?).getD 0) ≤ bV) →
      iabs (weightedCoordSum20 coordIdx ws vRows) ≤ listSumInt ws * bV
  | [], _, bV, _, _, _ => by
    simp [weightedCoordSum20, listSumInt]
  | w :: wsRest, [], bV, hbV, hwAll, _ => by
    simp only [weightedCoordSum20, iabs_zero, listSumInt_cons]
    have hwSum : 0 ≤ w + listSumInt wsRest := by
      have h0 := hwAll w List.mem_cons_self
      have hr := listSumInt_nonneg20 wsRest (fun u hu => hwAll u (List.mem_cons_of_mem w hu))
      omega
    exact Int.mul_nonneg hwSum hbV
  | w :: wsRest, row :: rowsRest, bV, hbV, hwAll, hvAll => by
    simp only [weightedCoordSum20, listSumInt_cons, Int.add_mul]
    have hAdd := iabs_add_le (w * (row[coordIdx]?).getD 0)
      (weightedCoordSum20 coordIdx wsRest rowsRest)
    have hw0 := hwAll w List.mem_cons_self
    have hv0 := hvAll row List.mem_cons_self
    have hHead : iabs (w * (row[coordIdx]?).getD 0) ≤ w * bV := by
      rw [iabs_mul, iabs_eq_of_nonneg20 hw0]
      exact Int.mul_le_mul_of_nonneg_left hv0 hw0
    have hTail := weightedCoordSum20_abs_bound coordIdx wsRest rowsRest bV hbV
      (fun u hu => hwAll u (List.mem_cons_of_mem w hu))
      (fun r hr => hvAll r (List.mem_cons_of_mem row hr))
    omega

private theorem vecClose_getD_bound20 (coordIdx : Nat) {E : Int} (hE : 0 ≤ E) :
    ∀ {r1 r2 : List Int}, VecClose19 E r1 r2 →
      iabs ((r1[coordIdx]?).getD 0 - (r2[coordIdx]?).getD 0) ≤ E := by
  intro r1 r2 hClose
  induction hClose generalizing coordIdx with
  | nil =>
    cases coordIdx <;> simp [hE]
  | @cons x y _ _ hxy _ ih =>
    cases coordIdx with
    | zero =>
      exact hxy
    | succ k =>
      exact ih k

private theorem weightedCoordSum20_perturbation (coordIdx : Nat) :
    ∀ (wHat wRef : List Int) (vHat vRef : List (List Int))
      (sScale bV deltaW deltaV : Int),
      0 ≤ sScale → 0 ≤ bV → 0 ≤ deltaW → 0 ≤ deltaV →
      VecClose19 deltaW wHat wRef →
      MatrixClose20 deltaV vHat vRef →
      (∀ w ∈ wHat, 0 ≤ w ∧ w ≤ sScale) →
      (∀ row ∈ vRef, iabs ((row[coordIdx]?).getD 0) ≤ bV) →
      iabs (weightedCoordSum20 coordIdx wHat vHat - weightedCoordSum20 coordIdx wRef vRef) ≤
        (wHat.length : Int) * (sScale * deltaV + deltaW * bV) ∧
      iabs (listSumInt wHat - listSumInt wRef) ≤ (wHat.length : Int) * deltaW
  | [], [], [], [], _, _, _, _, _, _, _, _, VecClose19.nil, MatrixClose20.nil, _, _ => by
    simp [weightedCoordSum20, listSumInt]
  | [], [], _ :: _, _ :: _, sScale, bV, deltaW, deltaV,
    hs, hbV, hdW, hdV, VecClose19.nil, _, _, _ => by
    simp [weightedCoordSum20, listSumInt]
  | _ :: _, _ :: _, [], [], sScale, bV, deltaW, deltaV,
    hs, hbV, hdW, hdV, hWClose, MatrixClose20.nil, _, _ => by
    have hDenOnly : ∀ (as bs : List Int), VecClose19 deltaW as bs →
        iabs (listSumInt as - listSumInt bs) ≤ (as.length : Int) * deltaW := by
      intro as bs hc
      induction hc with
      | nil => simp [listSumInt]
      | @cons a b asT bsT hab _ ihA =>
        simp only [listSumInt_cons, List.length_cons]
        have hSp : (a + listSumInt asT) - (b + listSumInt bsT) =
            (a - b) + (listSumInt asT - listSumInt bsT) := by omega
        rw [hSp]
        have h1 := iabs_add_le (a - b) (listSumInt asT - listSumInt bsT)
        have hCast : ((asT.length + 1 : Nat) : Int) = (asT.length : Int) + 1 := by omega
        rw [hCast, Int.add_mul, Int.one_mul]
        omega
    refine ⟨?_, hDenOnly _ _ hWClose⟩
    simp only [weightedCoordSum20, Int.sub_self, iabs_zero]
    have hTerm : 0 ≤ sScale * deltaV + deltaW * bV :=
      Int.add_nonneg (Int.mul_nonneg hs hdV) (Int.mul_nonneg hdW hbV)
    exact Int.mul_nonneg (by omega) hTerm
  | wh :: whRest, wr :: wrRest, vh :: vhRest, vr :: vrRest,
    sScale, bV, deltaW, deltaV, hs, hbV, hdW, hdV,
    VecClose19.cons hwHead hwTail, MatrixClose20.cons hvHead hvTail, hWHatBnd, hVRefBnd => by
    obtain ⟨hNumTail, hDenTail⟩ :=
      weightedCoordSum20_perturbation coordIdx whRest wrRest vhRest vrRest
        sScale bV deltaW deltaV hs hbV hdW hdV hwTail hvTail
        (fun w hw => hWHatBnd w (List.mem_cons_of_mem wh hw))
        (fun r hr => hVRefBnd r (List.mem_cons_of_mem vr hr))
    have hCast : ((whRest.length + 1 : Nat) : Int) = (whRest.length : Int) + 1 := by omega
    refine ⟨?_, ?_⟩
    · simp only [weightedCoordSum20, List.length_cons]
      let vhc := (vh[coordIdx]?).getD 0
      let vrc := (vr[coordIdx]?).getD 0
      have hSp : (wh * vhc + weightedCoordSum20 coordIdx whRest vhRest) -
          (wr * vrc + weightedCoordSum20 coordIdx wrRest vrRest) =
          (wh * (vhc - vrc) + (wh - wr) * vrc) +
          (weightedCoordSum20 coordIdx whRest vhRest -
           weightedCoordSum20 coordIdx wrRest vrRest) := by
        rw [Int.mul_sub, Int.sub_mul]
        omega
      change iabs ((wh * vhc + weightedCoordSum20 coordIdx whRest vhRest) -
        (wr * vrc + weightedCoordSum20 coordIdx wrRest vrRest)) ≤ _
      rw [hSp]
      have h1 := iabs_add_le (wh * (vhc - vrc) + (wh - wr) * vrc)
        (weightedCoordSum20 coordIdx whRest vhRest - weightedCoordSum20 coordIdx wrRest vrRest)
      have h2 := iabs_add_le (wh * (vhc - vrc)) ((wh - wr) * vrc)
      rw [iabs_mul, iabs_mul] at h2
      have hwh0 := hWHatBnd wh List.mem_cons_self
      have hvcDiff : iabs (vhc - vrc) ≤ deltaV := vecClose_getD_bound20 coordIdx hdV hvHead
      have hT1 : iabs wh * iabs (vhc - vrc) ≤ sScale * deltaV := by
        rw [iabs_eq_of_nonneg20 hwh0.1]
        have hm1 := Int.mul_le_mul_of_nonneg_left hvcDiff hwh0.1
        have hm2 := Int.mul_le_mul_of_nonneg_right hwh0.2 hdV
        exact Int.le_trans hm1 hm2
      have hvr0 : iabs vrc ≤ bV := hVRefBnd vr List.mem_cons_self
      have hT2 : iabs (wh - wr) * iabs vrc ≤ deltaW * bV := by
        have hm1 := Int.mul_le_mul_of_nonneg_right hwHead (iabs_nonneg vrc)
        have hm2 := Int.mul_le_mul_of_nonneg_left hvr0 hdW
        exact Int.le_trans hm1 hm2
      rw [hCast, Int.add_mul, Int.one_mul]
      omega
    · simp only [listSumInt_cons, List.length_cons]
      have hSp : (wh + listSumInt whRest) - (wr + listSumInt wrRest) =
          (wh - wr) + (listSumInt whRest - listSumInt wrRest) := by omega
      rw [hSp]
      have h1 := iabs_add_le (wh - wr) (listSumInt whRest - listSumInt wrRest)
      rw [hCast, Int.add_mul, Int.one_mul]
      omega

/-- Closed-Form Pointwise Error Closure Theorem for Compiled Multi-Head Shifted-Softmax Attention
    (zero pre-assumed small residual!):
    1. From `Q/K/V` quantization errors `(deltaQ, deltaK, deltaV)` and box bounds `(bQ, bK, bV)`,
       PWL exponential step `d_exp = stepPred + 1`, knot quantization `etaExp`, and tail cutoff
       `epsTail` beyond `-R_exp`, proves both convex-hull boundedness `[-bV, bV]` and exact
       closed-form head coordinate error `≤ closedFormHeadRowError20 ...`;
    2. Propagates concatenated head perturbations `(VecClose19 deltaHead catHat catRef)` and
       output-projection weight quantization `(VecClose19 deltaWOut wOutHatRow wOutRefRow)`
       through `W_O` rounding to `≤ closedFormMultiHeadOutError20 ...`. -/
theorem compiledAttentionPointwiseErrorBound20
    (expScale stepPred mExp dHead scoreScaleDiv outScaleDiv numHeads : Nat)
    (LExp etaExp epsTail bQ bK bV deltaQ deltaK deltaV l1WOut deltaWOut : Int)
    (expTrue expSample : Int → Int)
    (qHat qRef : List Int) (kHatRows kRefRows vHatRows vRefRows : List (List Int))
    (coordIdx : Nat)
    (catHat catRef wOutHatRow wOutRefRow : List Int) (bOutRow : Int)
    (hScale : 1 ≤ expScale)
    (hLNonneg : 0 ≤ LExp)
    (hBQ : 0 ≤ bQ) (hBK : 0 ≤ bK) (hBV : 0 ≤ bV)
    (hdQ : 0 ≤ deltaQ) (hdK : 0 ≤ deltaK) (hdV : 0 ≤ deltaV) (hdWO : 0 ≤ deltaWOut)
    (hLip : ∀ u v : Int, iabs (expTrue u - expTrue v) ≤ LExp * iabs (u - v))
    (hTrueRange : ∀ u : Int, u ≤ 0 → 0 ≤ expTrue u ∧ expTrue u ≤ (expScale : Int))
    (hTrueZero : expTrue 0 = (expScale : Int))
    (hSampleRange : ∀ z : Int, z ≤ 0 → 0 ≤ expSample z ∧ expSample z ≤ (expScale : Int))
    (hSampleZero : expSample 0 = (expScale : Int))
    (hSampleErr : ∀ z : Int, iabs (expSample z - expTrue z) ≤ etaExp)
    (hTailTrue : ∀ u : Int, u ≤ expLeftEndpoint20 stepPred mExp →
      0 ≤ expTrue u ∧ expTrue u ≤ epsTail)
    (hQLen : qHat.length = dHead)
    (hKNe : kHatRows ≠ [])
    (hQClose : VecClose19 deltaQ qHat qRef)
    (hKClose : MatrixClose20 deltaK kHatRows kRefRows)
    (hVClose : MatrixClose20 deltaV vHatRows vRefRows)
    (hKRowsLen : ∀ r ∈ kHatRows, r.length = dHead)
    (hQBnd : ∀ x ∈ qHat, iabs x ≤ bQ)
    (hKBnd : ∀ r ∈ kRefRows, ∀ y ∈ r, iabs y ≤ bK)
    (hVHatBnd : ∀ r ∈ vHatRows, iabs ((r[coordIdx]?).getD 0) ≤ bV)
    (hVRefBnd : ∀ r ∈ vRefRows, iabs ((r[coordIdx]?).getD 0) ≤ bV)
    (hCatClose : VecClose19
      (closedFormHeadRowError20 kHatRows.length expScale stepPred dHead scoreScaleDiv
        LExp etaExp epsTail bQ bK bV deltaQ deltaK deltaV) catHat catRef)
    (hCatRefBnd : ∀ y ∈ catRef, iabs y ≤ bV)
    (hCatLen : wOutHatRow.length = numHeads * dHead)
    (hWOutClose : VecClose19 deltaWOut wOutHatRow wOutRefRow)
    (hWOutL1 : l1AbsList wOutHatRow ≤ l1WOut) :
    let expHat := evalExpPWL20 stepPred mExp expSample
    let sHat := kHatRows.map (evalScaledScore20 scoreScaleDiv qHat)
    let sRef := kRefRows.map (evalScaledScore20 scoreScaleDiv qRef)
    let yHeadHat := evalShiftedSoftmaxRowCoord20 expHat sHat vHatRows coordIdx
    let yHeadRef := evalShiftedSoftmaxRowCoord20 expTrue sRef vRefRows coordIdx
    let deltaHead := closedFormHeadRowError20 kHatRows.length expScale stepPred dHead
      scoreScaleDiv LExp etaExp epsTail bQ bK bV deltaQ deltaK deltaV
    let yOutHat := Delta.nearest (effScale19 outScaleDiv) (bOutRow + dotInt wOutHatRow catHat)
    let yOutRef := Delta.nearest (effScale19 outScaleDiv) (bOutRow + dotInt wOutRefRow catRef)
    iabs yHeadHat ≤ bV ∧
    iabs yHeadRef ≤ bV ∧
    iabs (yHeadHat - yHeadRef) ≤ deltaHead ∧
    iabs (yOutHat - yOutRef) ≤
      closedFormMultiHeadOutError20 outScaleDiv numHeads dHead l1WOut bV deltaWOut deltaHead := by
  let dScore := closedFormScoreError20 dHead scoreScaleDiv bQ bK deltaQ deltaK
  have hSscPos : 0 < effScale19 scoreScaleDiv := effScale19_pos scoreScaleDiv
  have hdScoreNonneg : 0 ≤ dScore :=
    interval_up_nonneg20 hSscPos
      (Int.mul_nonneg (by omega)
        (Int.add_nonneg (Int.mul_nonneg hBQ hdK) (Int.mul_nonneg hdQ hBK)))
  have hScoresClose : VecClose19 dScore
      (kHatRows.map (evalScaledScore20 scoreScaleDiv qHat))
      (kRefRows.map (evalScaledScore20 scoreScaleDiv qRef)) := by
    have hLoop : ∀ (khs krs : List (List Int)),
        MatrixClose20 deltaK khs krs →
        (∀ r ∈ khs, r.length = dHead) →
        (∀ r ∈ krs, ∀ y ∈ r, iabs y ≤ bK) →
        VecClose19 dScore
          (khs.map (evalScaledScore20 scoreScaleDiv qHat))
          (krs.map (evalScaledScore20 scoreScaleDiv qRef)) := by
      intro khs krs hmc
      induction hmc with
      | nil =>
        intro _ _
        exact VecClose19.nil
      | @cons kh kr khT krT hkr _ ihM =>
        intro hLenAll hBndAll
        apply VecClose19.cons
        · unfold evalScaledScore20
          have hDot := dotInt_bilinear_error20 qHat qRef kh kr bQ bK deltaQ deltaK
            hBQ hBK hdQ hdK hQClose hkr hQBnd (hBndAll kr List.mem_cons_self)
          rw [hQLen] at hDot
          exact Lattice.cast (effScale19 scoreScaleDiv)
            (dotInt qHat kh) (dotInt qRef kr)
            ((dHead : Int) * (bQ * deltaK + deltaQ * bK)) dScore
            hSscPos hDot
            (Interval.enough _ (effScale19 scoreScaleDiv) hSscPos)
        · exact ihM
            (fun r hr => hLenAll r (List.mem_cons_of_mem kh hr))
            (fun r hr => hBndAll r (List.mem_cons_of_mem kr hr))
    exact hLoop kHatRows kRefRows hKClose hKRowsLen hKBnd
  let sHat := kHatRows.map (evalScaledScore20 scoreScaleDiv qHat)
  let sRef := kRefRows.map (evalScaledScore20 scoreScaleDiv qRef)
  have hsHatNe : sHat ≠ [] := by
    dsimp only [sHat]
    cases kHatRows with
    | nil => exact False.elim (hKNe rfl)
    | cons _ _ => simp
  have hsRefNe : sRef ≠ [] := by
    cases hScoresClose with
    | nil => exact False.elim (hsHatNe rfl)
    | cons _ _ => simp
  have hMaxDiff : iabs (listMaxNonEmpty20 sHat - listMaxNonEmpty20 sRef) ≤ dScore :=
    listMaxNonEmpty20_lipschitz hsHatNe hScoresClose
  let expHat := evalExpPWL20 stepPred mExp expSample
  have hExpPWLSpec := constructiveExpPWL20_range_and_zero_exact
    stepPred mExp expScale expSample sHat hScale hSampleZero hSampleRange hsHatNe
  have hExpKernelErr := constructiveExpPWL20_global_nonpos_error_bound
    stepPred mExp LExp etaExp epsTail expTrue expSample
    hLNonneg hLip hSampleErr hTailTrue
  let epsPWL := closedFormExpPWLError20 stepPred LExp etaExp epsTail
  have hepsPWLNonneg : 0 ≤ epsPWL := by
    have h0 := hExpKernelErr 0 (Int.le_refl 0)
    exact Int.le_trans (iabs_nonneg _) h0
  let deltaW := closedFormWeightError20 stepPred dHead scoreScaleDiv
    LExp etaExp epsTail bQ bK deltaQ deltaK
  have hDeltaWNonneg : 0 ≤ deltaW := by
    change 0 ≤ epsPWL + 2 * LExp * dScore
    have hm : 0 ≤ 2 * LExp * dScore :=
      Int.mul_nonneg (Int.mul_nonneg (by omega) hLNonneg) hdScoreNonneg
    omega
  let sMaxHat := listMaxNonEmpty20 sHat
  let sMaxRef := listMaxNonEmpty20 sRef
  let wHat := sHat.map (fun s => expHat (s - sMaxHat))
  let wRef := sRef.map (fun s => expTrue (s - sMaxRef))
  have hWClose : VecClose19 deltaW wHat wRef := by
    have hShiftLoop : ∀ (xs ys : List Int),
        VecClose19 dScore xs ys →
        (∀ x ∈ xs, x - sMaxHat ≤ 0) →
        VecClose19 deltaW
          (xs.map (fun s => expHat (s - sMaxHat)))
          (ys.map (fun s => expTrue (s - sMaxRef))) := by
      intro xs ys hsc
      induction hsc with
      | nil =>
        intro _
        exact VecClose19.nil
      | @cons x y xsT ysT hxy _ ihS =>
        intro hxLe
        apply VecClose19.cons
        · have hx0 : x - sMaxHat ≤ 0 := hxLe x List.mem_cons_self
          have hPwl := hExpKernelErr (x - sMaxHat) hx0
          have hShDiff : iabs ((x - sMaxHat) - (y - sMaxRef)) ≤ 2 * dScore := by
            have hRew : (x - sMaxHat) - (y - sMaxRef) = (x - y) - (sMaxHat - sMaxRef) := by omega
            rw [hRew]
            have hSub := iabs_sub_le20 (x - y) (sMaxHat - sMaxRef)
            omega
          have hLipStep : iabs (expTrue (x - sMaxHat) - expTrue (y - sMaxRef)) ≤ 2 * LExp * dScore := by
            have hl := hLip (x - sMaxHat) (y - sMaxRef)
            have hm := Int.mul_le_mul_of_nonneg_left hShDiff hLNonneg
            have hAssoc : LExp * (2 * dScore) = 2 * LExp * dScore := by
              rw [← Int.mul_assoc, Int.mul_comm LExp 2]
            rw [hAssoc] at hm
            exact Int.le_trans hl hm
          exact distillation_pointwise_triangle _ (expTrue (x - sMaxHat)) _
            epsPWL (2 * LExp * dScore) hPwl hLipStep
        · exact ihS (fun u hu => hxLe u (List.mem_cons_of_mem x hu))
    apply hShiftLoop sHat sRef hScoresClose
    intro s hs
    have hle := listMaxNonEmpty20_ge_all s hs
    dsimp only [sMaxHat]
    omega
  have hWHatRange : ∀ w ∈ wHat, 0 ≤ w ∧ w ≤ (expScale : Int) := by
    intro w hw
    obtain ⟨s, hs, hfs⟩ := of_mem_map20 (fun s => expHat (s - sMaxHat)) hw
    rw [← hfs]
    have hsLe : s - sMaxHat ≤ 0 := by
      have hle := listMaxNonEmpty20_ge_all s hs
      dsimp only [sMaxHat]
      omega
    exact hExpPWLSpec.2.2.2.1 (s - sMaxHat) hsLe
  have hWRefRange : ∀ w ∈ wRef, 0 ≤ w ∧ w ≤ (expScale : Int) := by
    intro w hw
    obtain ⟨s, hs, hfs⟩ := of_mem_map20 (fun s => expTrue (s - sMaxRef)) hw
    rw [← hfs]
    have hsLe : s - sMaxRef ≤ 0 := by
      have hle := listMaxNonEmpty20_ge_all s hs
      dsimp only [sMaxRef]
      omega
    exact hTrueRange (s - sMaxRef) hsLe
  let zHat := listSumInt wHat
  let zRef := listSumInt wRef
  have hzHatBounds : (expScale : Int) ≤ zHat ∧ zHat ≤ (kHatRows.length : Int) * (expScale : Int) := by
    have hsLen : sHat.length = kHatRows.length := by dsimp only [sHat]; rw [List.length_map]
    have hb := hExpPWLSpec.2.2.2.2
    rw [hsLen] at hb
    exact ⟨hb.1, hb.2.1⟩
  have hRefDenPos := shiftedSoftmaxDenominatorStrictlyPositive20 sRef expScale expTrue
    hsRefNe hScale (fun z hz => (hTrueRange z hz).1) (by rw [hTrueZero]; exact Int.le_refl _)
  have hsRefLen : sRef.length = kHatRows.length := by
    have hVecCloseLen : ∀ {E : Int} {as bs : List Int}, VecClose19 E as bs → as.length = bs.length := by
      intro _ as bs hc
      induction hc with
      | nil => rfl
      | cons _ _ ihC => simp [ihC]
    rw [← hVecCloseLen hScoresClose]
    dsimp only [sHat]
    rw [List.length_map]
  have hzRefBounds : (expScale : Int) ≤ zRef ∧ zRef ≤ (kHatRows.length : Int) * (expScale : Int) := by
    refine ⟨hRefDenPos.2.2.2.1.2.1, ?_⟩
    have hwRefLen : wRef.length = kHatRows.length := by
      dsimp only [wRef]
      rw [List.length_map, hsRefLen]
    rw [← hwRefLen]
    exact listSumInt_le_len_mul20 wRef (expScale : Int) (fun w hw => (hWRefRange w hw).2)
  let numHat := weightedCoordSum20 coordIdx wHat vHatRows
  let numRef := weightedCoordSum20 coordIdx wRef vRefRows
  have hNumHatAbs : iabs numHat ≤ zHat * bV :=
    weightedCoordSum20_abs_bound coordIdx wHat vHatRows bV hBV
      (fun w hw => (hWHatRange w hw).1) hVHatBnd
  have hNumRefAbs : iabs numRef ≤ zRef * bV :=
    weightedCoordSum20_abs_bound coordIdx wRef vRefRows bV hBV
      (fun w hw => (hWRefRange w hw).1) hVRefBnd
  have hYHatBnd : iabs (Delta.nearest zHat numHat) ≤ bV :=
    nearest_iabs_le20 (by omega : 0 < zHat) hNumHatAbs
  have hYRefBnd : iabs (Delta.nearest zRef numRef) ≤ bV :=
    nearest_iabs_le20 (by omega : 0 < zRef) hNumRefAbs
  obtain ⟨hNumDiff, hDenDiff⟩ :=
    weightedCoordSum20_perturbation coordIdx wHat wRef vHatRows vRefRows
      (expScale : Int) bV deltaW deltaV (by omega) hBV hDeltaWNonneg hdV
      hWClose hVClose hWHatRange hVRefBnd
  have hwHatLen : wHat.length = kHatRows.length := by
    dsimp only [wHat, sHat]
    rw [List.length_map, List.length_map]
  rw [hwHatLen] at hNumDiff hDenDiff
  let m := (kHatRows.length : Int)
  have hmNonneg : 0 ≤ m := by dsimp only [m]; omega
  have hRatio := Interval.ratio numHat numRef zHat zRef (expScale : Int)
    (m * ((expScale : Int) * deltaV + deltaW * bV)) (m * deltaW)
    (by omega : 0 < (expScale : Int)) hzHatBounds.1 hzRefBounds.1 hNumDiff hDenDiff
  have hZHalfSum : zHat / 2 + zRef / 2 ≤ m * (expScale : Int) := by
    have h1 := ediv_mono_pos20 (by omega : (0 : Int) < 2) hzHatBounds.2
    have h2 := ediv_mono_pos20 (by omega : (0 : Int) < 2) hzRefBounds.2
    have hDiv2 := Int.emod_add_mul_ediv (m * (expScale : Int)) 2
    have hRem := Int.emod_nonneg (m * (expScale : Int)) (by omega : (2 : Int) ≠ 0)
    omega
  have hQMulDen : iabs (Delta.nearest zRef numRef) * (m * deltaW) ≤ bV * (m * deltaW) :=
    Int.mul_le_mul_of_nonneg_right hYRefBnd (Int.mul_nonneg hmNonneg hDeltaWNonneg)
  have hNumMono : zHat / 2 + m * ((expScale : Int) * deltaV + deltaW * bV) + zRef / 2 +
      iabs (Delta.nearest zRef numRef) * (m * deltaW) ≤
      m * ((expScale : Int) * (1 + deltaV) + 2 * bV * deltaW) := by
    have hRearr : m * ((expScale : Int) * (1 + deltaV) + 2 * bV * deltaW) =
        m * (expScale : Int) + m * ((expScale : Int) * deltaV + deltaW * bV) + bV * (m * deltaW) := by
      have h2bd : 2 * bV * deltaW = bV * deltaW + deltaW * bV := by
        rw [Int.mul_assoc 2 bV deltaW, Int.mul_comm deltaW bV]
        omega
      have hAssocM : m * (bV * deltaW) = bV * (m * deltaW) := by
        rw [← Int.mul_assoc, Int.mul_comm m bV, Int.mul_assoc]
      rw [Int.mul_add m ((expScale : Int) * (1 + deltaV)) (2 * bV * deltaW),
          Int.mul_add m ((expScale : Int) * deltaV) (deltaW * bV),
          Int.mul_add (expScale : Int) 1 deltaV, Int.mul_one,
          Int.mul_add m (expScale : Int) ((expScale : Int) * deltaV),
          h2bd, Int.mul_add m (bV * deltaW) (deltaW * bV), hAssocM]
      omega
    rw [hRearr]
    omega
  have hHeadBound : iabs (Delta.nearest zHat numHat - Delta.nearest zRef numRef) ≤
      closedFormHeadRowError20 kHatRows.length expScale stepPred dHead scoreScaleDiv
        LExp etaExp epsTail bQ bK bV deltaQ deltaK deltaV :=
    Int.le_trans hRatio (interval_up_mono20 (by omega : 0 < (expScale : Int)) hNumMono)
  let deltaHead := closedFormHeadRowError20 kHatRows.length expScale stepPred dHead scoreScaleDiv
    LExp etaExp epsTail bQ bK bV deltaQ deltaK deltaV
  have hDeltaHeadNonneg : 0 ≤ deltaHead :=
    Int.le_trans (iabs_nonneg _) hHeadBound
  have hDotPart1 := dotInt_perturbation_bound wOutHatRow hDeltaHeadNonneg hCatClose
  have hDotPart1L1 : iabs (dotInt wOutHatRow catHat - dotInt wOutHatRow catRef) ≤
      l1WOut * deltaHead :=
    Int.le_trans hDotPart1 (Int.mul_le_mul_of_nonneg_right hWOutL1 hDeltaHeadNonneg)
  have hDotPart2 : iabs (dotInt wOutHatRow catRef - dotInt wOutRefRow catRef) ≤
      ((numHeads * dHead : Nat) : Int) * bV * deltaWOut := by
    have hWeightDiff : ∀ (whs wrs ys : List Int),
        VecClose19 deltaWOut whs wrs →
        (∀ y ∈ ys, iabs y ≤ bV) →
        iabs (dotInt whs ys - dotInt wrs ys) ≤ (whs.length : Int) * (bV * deltaWOut) := by
      intro whs wrs ys hwc
      induction hwc generalizing ys with
      | nil =>
        intro _
        simp [dotInt]
      | @cons wh wr whT wrT hwr _ ihW =>
        intro hyAll
        cases ys with
        | nil =>
          simp only [dotInt_nil_right, Int.sub_self, iabs_zero, List.length_cons]
          exact Int.mul_nonneg (by omega) (Int.mul_nonneg hBV hdWO)
        | cons y0 ysT =>
          simp only [dotInt_cons, List.length_cons]
          have hSp : (wh * y0 + dotInt whT ysT) - (wr * y0 + dotInt wrT ysT) =
              (wh - wr) * y0 + (dotInt whT ysT - dotInt wrT ysT) := by
            rw [Int.sub_mul]
            omega
          rw [hSp]
          have h1 := iabs_add_le ((wh - wr) * y0) (dotInt whT ysT - dotInt wrT ysT)
          rw [iabs_mul] at h1
          have hy0 := hyAll y0 List.mem_cons_self
          have hHead : iabs (wh - wr) * iabs y0 ≤ bV * deltaWOut := by
            have hm1 := Int.mul_le_mul_of_nonneg_right hwr (iabs_nonneg y0)
            have hm2 := Int.mul_le_mul_of_nonneg_left hy0 hdWO
            rw [Int.mul_comm deltaWOut bV] at hm2
            exact Int.le_trans hm1 hm2
          have hTail := ihW ysT (fun u hu => hyAll u (List.mem_cons_of_mem y0 hu))
          have hCast : ((whT.length + 1 : Nat) : Int) = (whT.length : Int) + 1 := by omega
          rw [hCast, Int.add_mul, Int.one_mul]
          omega
    have hRes := hWeightDiff wOutHatRow wOutRefRow catRef hWOutClose hCatRefBnd
    rw [hCatLen, ← Int.mul_assoc] at hRes
    exact hRes
  have hDotTot : iabs ((bOutRow + dotInt wOutHatRow catHat) -
      (bOutRow + dotInt wOutRefRow catRef)) ≤
      l1WOut * deltaHead + ((numHeads * dHead : Nat) : Int) * bV * deltaWOut := by
    have hCancel : (bOutRow + dotInt wOutHatRow catHat) - (bOutRow + dotInt wOutRefRow catRef) =
        dotInt wOutHatRow catHat - dotInt wOutRefRow catRef := by omega
    rw [hCancel]
    exact distillation_pointwise_triangle
      (dotInt wOutHatRow catHat) (dotInt wOutHatRow catRef) (dotInt wOutRefRow catRef)
      (l1WOut * deltaHead) (((numHeads * dHead : Nat) : Int) * bV * deltaWOut)
      hDotPart1L1 hDotPart2
  have hOutScalePos : 0 < effScale19 outScaleDiv := effScale19_pos outScaleDiv
  have hOutBound : iabs (Delta.nearest (effScale19 outScaleDiv) (bOutRow + dotInt wOutHatRow catHat) -
      Delta.nearest (effScale19 outScaleDiv) (bOutRow + dotInt wOutRefRow catRef)) ≤
      closedFormMultiHeadOutError20 outScaleDiv numHeads dHead l1WOut bV deltaWOut deltaHead :=
    Lattice.cast (effScale19 outScaleDiv)
      (bOutRow + dotInt wOutHatRow catHat) (bOutRow + dotInt wOutRefRow catRef)
      (l1WOut * deltaHead + ((numHeads * dHead : Nat) : Int) * bV * deltaWOut)
      (closedFormMultiHeadOutError20 outScaleDiv numHeads dHead l1WOut bV deltaWOut deltaHead)
      hOutScalePos hDotTot
      (Interval.enough _ (effScale19 outScaleDiv) hOutScalePos)
  exact ⟨hYHatBnd, hYRefBnd, hHeadBound, hOutBound⟩


/-! ## 4. Window + Statutory Landmark Linear Attention vs Arbitrary Needle Lower Bound -/

/-- Standard causal visibility mask `j ≤ i`. -/
def causalMask20 (i j : Nat) : Bool :=
  decide (j ≤ i)

/-- Structured causal local-window (`i ≤ j + wWin`) + global statutory landmark (`j ∈ landmarks`)
    visibility mask reducing active pairs from `Θ(S^2)` to `O(S * (wWin + 1 + |landmarks|))`. -/
def windowLandmarkMask20 (wWin : Nat) (landmarks : List Nat) (i j : Nat) : Bool :=
  decide (j ≤ i) && (decide (i ≤ j + wWin) || decide (j ∈ landmarks))

/-- Configuration adapter installing `windowLandmarkMask20 wWin landmarks` onto `cfgBase`. -/
def withWindowLandmarkMask20 (wWin : Nat) (landmarks : List Nat)
    (cfgBase : MultiHeadAttnConfig20) : MultiHeadAttnConfig20 :=
  { cfgBase with allowMask := windowLandmarkMask20 wWin landmarks }

/-- Configuration adapter installing full `causalMask20` onto `cfgBase`. -/
def withCausalMask20 (cfgBase : MultiHeadAttnConfig20) : MultiHeadAttnConfig20 :=
  { cfgBase with allowMask := causalMask20 }

/-- Relocatable subgraph compiler for Window + Statutory Landmark Multi-Head Attention. -/
def compileWindowLandmarkAttentionSubgraph20 (wWin : Nat) (landmarks : List Nat)
    (baseIdx : Nat) (inParents : List Nat) (cfgBase : MultiHeadAttnConfig20)
    (expSample : Int → Int) (expLocalDef : Nat) (boxes : AttnBoxes20) :
    MultiDAG19 × List Nat :=
  compileMultiHeadAttentionSubgraph20 baseIdx inParents
    (withWindowLandmarkMask20 wWin landmarks cfgBase) expSample expLocalDef boxes

/-- Standalone `MultiDAG19` compiler for Window + Statutory Landmark Multi-Head Attention. -/
def compileWindowLandmarkAttentionToDAG20 (wWin : Nat) (landmarks : List Nat)
    (cfgBase : MultiHeadAttnConfig20) (expSample : Int → Int) (expLocalDef : Nat)
    (boxes : AttnBoxes20) : MultiDAG19 :=
  compileMultiHeadAttentionToDAG20
    (withWindowLandmarkMask20 wWin landmarks cfgBase) expSample expLocalDef boxes

private theorem filter_rangeFrom_le_exact20 (i : Nat) :
    ∀ (start len : Nat), i < start + len →
      ((rangeFrom19 start len).filter (fun j => decide (j ≤ i))).length =
        if start ≤ i then i - start + 1 else 0
  | _, 0, h => by omega
  | start, len + 1, h => by
    simp only [rangeFrom19, List.filter_cons]
    by_cases hs : start ≤ i
    · rw [if_pos hs]
      simp only [decide_true20 hs, ↓reduceIte, List.length_cons]
      by_cases hEq : start = i
      · subst hEq
        have hEmpty : ∀ (s l : Nat), i < s →
            ((rangeFrom19 s l).filter (fun j => decide (j ≤ i))).length = 0 := by
          intro s l
          induction l generalizing s with
          | zero => intro _; rfl
          | succ m ih =>
            intro hgt
            have hNot : decide (s ≤ i) = false := by
              cases hD : decide (s ≤ i) with
              | false => rfl
              | true =>
                have hle := of_decide_eq_true hD
                omega
            simp only [rangeFrom19, List.filter_cons, hNot, Bool.false_eq_true, ↓reduceIte]
            exact ih (s + 1) (by omega)
        rw [hEmpty (start + 1) len (by omega)]
        omega
      · have hNext : start + 1 ≤ i := by omega
        rw [filter_rangeFrom_le_exact20 i (start + 1) len (by omega), if_pos hNext]
        omega
    · have hFalse : decide (start ≤ i) = false := by
        cases hD : decide (start ≤ i) with
        | false => rfl
        | true =>
          have hle := of_decide_eq_true hD
          omega
      rw [if_neg hs, hFalse]
      simp only [Bool.false_eq_true, ↓reduceIte]
      rw [filter_rangeFrom_le_exact20 i (start + 1) len (by omega),
        if_neg (by omega : ¬ (start + 1 ≤ i))]

private theorem causal_visible_length_eq20 (S i : Nat) (hi : i < S) :
    (visibleKeyIndices20 causalMask20 S i).length = i + 1 := by
  unfold visibleKeyIndices20 causalMask20
  rw [filter_rangeFrom_le_exact20 i 0 S (by omega), if_pos (Nat.zero_le i)]
  omega

private theorem rangeFrom19_append_one20 (start k : Nat) :
    rangeFrom19 start (k + 1) = rangeFrom19 start k ++ [start + k] := by
  induction k generalizing start with
  | zero =>
    simp [rangeFrom19]
  | succ m ih =>
    simp only [rangeFrom19, List.cons_append]
    rw [ih (start + 1), show start + 1 + m = start + (m + 1) by omega]

private theorem totalVisiblePairs20_causal_double (S : Nat) :
    2 * totalVisiblePairs20 causalMask20 S = S * (S + 1) := by
  unfold totalVisiblePairs20
  have hGen : ∀ k : Nat, k ≤ S →
      2 * listSumNat ((rangeFrom19 0 k).map
        (fun i => (visibleKeyIndices20 causalMask20 S i).length)) = k * (k + 1) := by
    intro k
    induction k with
    | zero =>
      intro _
      rfl
    | succ m ih =>
      intro hmLe
      rw [rangeFrom19_append_one20 0 m, Nat.zero_add, list_map_append20, listSumNat_append,
        Nat.mul_add]
      have hPrev := ih (by omega)
      rw [hPrev]
      simp only [List.map_cons, List.map_nil, listSumNat_cons, listSumNat_nil, Nat.add_zero]
      rw [causal_visible_length_eq20 S m (by omega)]
      rw [Nat.add_mul m 1 (m + 1 + 1), Nat.mul_add m (m + 1) 1, Nat.mul_one, Nat.one_mul]
      omega
  exact hGen S (Nat.le_refl S)

private theorem filter_or_length_le20 {α : Type} (xs : List α) (p q : α → Bool) :
    (xs.filter (fun x => p x || q x)).length ≤
      (xs.filter p).length + (xs.filter q).length := by
  induction xs with
  | nil =>
    simp
  | cons x rest ih =>
    simp only [List.filter_cons]
    cases p x <;> cases q x <;> simp <;> omega

private theorem filter_interval_rangeFrom_le20 :
    ∀ (len start lo hi : Nat), lo ≤ hi →
      ((rangeFrom19 start len).filter (fun j => decide (lo ≤ j ∧ j ≤ hi))).length ≤
        hi - lo + 1
  | 0, _, _, _, _ => by simp
  | len + 1, start, lo, hi, hlo => by
    simp only [rangeFrom19, List.filter_cons]
    by_cases hHit : lo ≤ start ∧ start ≤ hi
    · simp only [decide_true20 hHit, ↓reduceIte, List.length_cons]
      by_cases hEnd : start = hi
      · subst hEnd
        have hTailZero : ∀ (s l : Nat), start < s →
            ((rangeFrom19 s l).filter (fun j => decide (lo ≤ j ∧ j ≤ start))).length = 0 := by
          intro s l
          induction l generalizing s with
          | zero => intro _; rfl
          | succ m ih =>
            intro hgt
            have hF : decide (lo ≤ s ∧ s ≤ start) = false := by
              cases hD : decide (lo ≤ s ∧ s ≤ start) with
              | false => rfl
              | true =>
                have hok := of_decide_eq_true hD
                omega
            simp only [rangeFrom19, List.filter_cons, hF, Bool.false_eq_true, ↓reduceIte]
            exact ih (s + 1) (by omega)
        rw [hTailZero (start + 1) len (by omega)]
        omega
      · have hEqPred : ∀ (s l : Nat), start + 1 ≤ s →
            (rangeFrom19 s l).filter (fun j => decide (lo ≤ j ∧ j ≤ hi)) =
            (rangeFrom19 s l).filter (fun j => decide (start + 1 ≤ j ∧ j ≤ hi)) := by
          intro s l
          induction l generalizing s with
          | zero => intro _; rfl
          | succ m ih =>
            intro hs
            have hD : decide (lo ≤ s ∧ s ≤ hi) = decide (start + 1 ≤ s ∧ s ≤ hi) := by
              by_cases hsh : s ≤ hi
              · rw [decide_true20 ⟨by omega, hsh⟩, decide_true20 ⟨hs, hsh⟩]
              · have hf1 : decide (lo ≤ s ∧ s ≤ hi) = false := by
                  cases hd1 : decide (lo ≤ s ∧ s ≤ hi) with
                  | false => rfl
                  | true => have h1 := of_decide_eq_true hd1; omega
                have hf2 : decide (start + 1 ≤ s ∧ s ≤ hi) = false := by
                  cases hd2 : decide (start + 1 ≤ s ∧ s ≤ hi) with
                  | false => rfl
                  | true => have h2 := of_decide_eq_true hd2; omega
                rw [hf1, hf2]
            simp only [rangeFrom19, List.filter_cons, hD, ih (s + 1) (by omega)]
        rw [hEqPred (start + 1) len (Nat.le_refl _)]
        have hTail := filter_interval_rangeFrom_le20 len (start + 1) (start + 1) hi (by omega)
        omega
    · have hF : decide (lo ≤ start ∧ start ≤ hi) = false := by
        cases hD : decide (lo ≤ start ∧ start ≤ hi) with
        | false => rfl
        | true => exact False.elim (hHit (of_decide_eq_true hD))
      rw [hF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact filter_interval_rangeFrom_le20 len (start + 1) lo hi hlo

private theorem filter_remove_mem_lt20 {x : Nat} :
    ∀ (ys : List Nat), x ∈ ys →
      (ys.filter (fun u => decide (u ≠ x))).length + 1 ≤ ys.length
  | [], h => by cases h
  | y :: rest, h => by
    simp only [List.filter_cons, List.length_cons]
    by_cases hyx : y = x
    · subst hyx
      have hF : decide (y ≠ y) = false := decide_false20 (fun hc => hc rfl)
      rw [hF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      have hSubLe : ∀ zs : List Nat, (zs.filter (fun u => decide (u ≠ y))).length ≤ zs.length := by
        intro zs
        induction zs with
        | nil => simp
        | cons z zt ihZ =>
          simp only [List.filter_cons, List.length_cons]
          cases decide (z ≠ y) <;> simp <;> omega
      have hle := hSubLe rest
      omega
    · have hT : decide (y ≠ x) = true := decide_true20 hyx
      rw [hT]
      simp only [↓reduceIte, List.length_cons]
      rcases List.mem_cons.mp h with rfl | htail
      · exact False.elim (hyx rfl)
      · have ih := filter_remove_mem_lt20 rest htail
        omega

private theorem mem_filter_ne_iff20 {u x : Nat} (hne : u ≠ x) :
    ∀ (ys : List Nat), (u ∈ ys.filter (fun v => decide (v ≠ x))) ↔ u ∈ ys
  | [] => by simp
  | y :: rest => by
    simp only [List.filter_cons]
    by_cases hyx : y = x
    · subst hyx
      have hF : decide (y ≠ y) = false := decide_false20 (fun hc => hc rfl)
      rw [hF]
      simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons,
        mem_filter_ne_iff20 hne rest]
      constructor
      · intro hr
        exact Or.inr hr
      · rintro (rfl | hr)
        · exact False.elim (hne rfl)
        · exact hr
    · have hT : decide (y ≠ x) = true := decide_true20 hyx
      rw [hT]
      simp only [↓reduceIte, List.mem_cons, mem_filter_ne_iff20 hne rest]

private theorem filter_mem_list_rangeFrom_le20 :
    ∀ (len start : Nat) (landmarks : List Nat),
      ((rangeFrom19 start len).filter (fun j => decide (j ∈ landmarks))).length ≤
        landmarks.length
  | 0, _, _ => by simp
  | len + 1, start, landmarks => by
    simp only [rangeFrom19, List.filter_cons]
    by_cases hIn : start ∈ landmarks
    · simp only [decide_true20 hIn, ↓reduceIte, List.length_cons]
      let landmarks' := landmarks.filter (fun u => decide (u ≠ start))
      have hDrop := filter_remove_mem_lt20 landmarks hIn
      have hEqTail : ∀ (s l : Nat), start + 1 ≤ s →
          (rangeFrom19 s l).filter (fun j => decide (j ∈ landmarks)) =
          (rangeFrom19 s l).filter (fun j => decide (j ∈ landmarks')) := by
        intro s l
        induction l generalizing s with
        | zero => intro _; rfl
        | succ m ih =>
          intro hs
          have hne : s ≠ start := by omega
          have hIff := mem_filter_ne_iff20 hne landmarks
          have hDec : decide (s ∈ landmarks) = decide (s ∈ landmarks') := by
            by_cases hmS : s ∈ landmarks
            · rw [decide_true20 hmS, decide_true20 (hIff.mpr hmS)]
            · have hf1 : decide (s ∈ landmarks) = false := by
                cases hd1 : decide (s ∈ landmarks) with
                | false => rfl
                | true => exact False.elim (hmS (of_decide_eq_true hd1))
              have hf2 : decide (s ∈ landmarks') = false := by
                cases hd2 : decide (s ∈ landmarks') with
                | false => rfl
                | true => exact False.elim (hmS (hIff.mp (of_decide_eq_true hd2)))
              rw [hf1, hf2]
          simp only [rangeFrom19, List.filter_cons, hDec, ih (s + 1) (by omega)]
      rw [hEqTail (start + 1) len (Nat.le_refl _)]
      have hTail := filter_mem_list_rangeFrom_le20 len (start + 1) landmarks'
      dsimp only [landmarks'] at hTail
      omega
    · have hF : decide (start ∈ landmarks) = false := by
        cases hD : decide (start ∈ landmarks) with
        | false => rfl
        | true => exact False.elim (hIn (of_decide_eq_true hD))
      rw [hF]
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact filter_mem_list_rangeFrom_le20 len (start + 1) landmarks

private theorem windowLandmark_row_bounds20 (wWin S i : Nat) (landmarks : List Nat)
    (hi : i < S) :
    let vis := visibleKeyIndices20 (windowLandmarkMask20 wWin landmarks) S i
    i ∈ vis ∧
    1 ≤ vis.length ∧
    vis.length ≤ (wWin + 1) + landmarks.length := by
  have hSelfMem : i ∈ visibleKeyIndices20 (windowLandmarkMask20 wWin landmarks) S i := by
    unfold visibleKeyIndices20
    have hInRange : ∀ (start count k : Nat), k < count →
        (start + k) ∈ (rangeFrom19 start count).filter
          (fun j => windowLandmarkMask20 wWin landmarks (start + k) j) := by
      intro start count
      induction count generalizing start with
      | zero => intro _ hk; omega
      | succ m ih =>
        intro k hk
        cases k with
        | zero =>
          simp only [rangeFrom19, Nat.add_zero, List.filter_cons]
          have hTrue : windowLandmarkMask20 wWin landmarks start start = true := by
            unfold windowLandmarkMask20
            rw [decide_true20 (Nat.le_refl start),
                decide_true20 (by omega : start ≤ start + wWin)]
            rfl
          rw [hTrue]
          simp
        | succ kPrev =>
          simp only [rangeFrom19, List.filter_cons]
          have hrec := ih (start + 1) kPrev (by omega)
          rw [show start + 1 + kPrev = start + (kPrev + 1) by omega] at hrec
          cases windowLandmarkMask20 wWin landmarks (start + (kPrev + 1)) start <;>
            simp [hrec]
    have h0 := hInRange 0 S i hi
    rw [Nat.zero_add] at h0
    exact h0
  have hPos : 1 ≤ (visibleKeyIndices20 (windowLandmarkMask20 wWin landmarks) S i).length := by
    cases hEq : visibleKeyIndices20 (windowLandmarkMask20 wWin landmarks) S i with
    | nil =>
      rw [hEq] at hSelfMem
      cases hSelfMem
    | cons _ _ =>
      simp
  have hUpper : (visibleKeyIndices20 (windowLandmarkMask20 wWin landmarks) S i).length ≤
      (wWin + 1) + landmarks.length := by
    unfold visibleKeyIndices20
    let pWin : Nat → Bool := fun j => decide (i - wWin ≤ j ∧ j ≤ i)
    let pLand : Nat → Bool := fun j => decide (j ∈ landmarks)
    have hSub : ∀ xs : List Nat,
        (xs.filter (fun j => windowLandmarkMask20 wWin landmarks i j)).length ≤
        (xs.filter (fun j => pWin j || pLand j)).length := by
      intro xs
      induction xs with
      | nil => simp
      | cons x rest ih =>
        simp only [List.filter_cons]
        have hImp : windowLandmarkMask20 wWin landmarks i x = true →
            (pWin x || pLand x) = true := by
          intro hwl
          unfold windowLandmarkMask20 at hwl
          simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hwl
          rcases hwl.2 with hW | hL
          · have hpw : pWin x = true := by
              dsimp only [pWin]
              exact decide_true20 ⟨by omega, hwl.1⟩
            rw [hpw]
            rfl
          · have hpl : pLand x = true := by
              dsimp only [pLand]
              exact decide_true20 hL
            rw [hpl]
            cases pWin x <;> rfl
        cases h1 : windowLandmarkMask20 wWin landmarks i x with
        | false =>
          cases pWin x || pLand x <;> simp <;> omega
        | true =>
          rw [hImp h1]
          simp only [↓reduceIte, List.length_cons]
          omega
    have h1 := hSub (rangeFrom19 0 S)
    have h2 := filter_or_length_le20 (rangeFrom19 0 S) pWin pLand
    have h3 := filter_interval_rangeFrom_le20 S 0 (i - wWin) i (by omega)
    have h4 := filter_mem_list_rangeFrom_le20 S 0 landmarks
    have hSpan : i - (i - wWin) + 1 ≤ wWin + 1 := by omega
    dsimp only [pWin, pLand] at h1 h2
    omega
  exact ⟨hSelfMem, hPos, hUpper⟩

/-- Quadratic `Θ(S^2)` vs Structured Window+Landmark Linear `O(S * (wWin + 1 + |landmarks|))`
    Active-Pair Theorem:
    full causal attention has `2 * P_causal = S * (S + 1)`, whereas `windowLandmarkMask20`
    is unconditionally non-empty (`i ∈ M_wl(i)`), satisfies `|M_wl(i)| ≤ (wWin + 1) + |landmarks|`
    on every row, bounds total active pairs by `S * ((wWin + 1) + |landmarks|)`, and strictly
    shrinks active pairs whenever `0 < S` and `2 * ((wWin + 1) + |landmarks|) < S + 1`. -/
theorem causalVsWindowLandmarkActivePairs20 (S wWin : Nat) (landmarks : List Nat) :
    let pCausal := totalVisiblePairs20 causalMask20 S
    let pWL := totalVisiblePairs20 (windowLandmarkMask20 wWin landmarks) S
    let kBound := (wWin + 1) + landmarks.length
    2 * pCausal = S * (S + 1) ∧
    (∀ i < S,
      1 ≤ (visibleKeyIndices20 (windowLandmarkMask20 wWin landmarks) S i).length ∧
      (visibleKeyIndices20 (windowLandmarkMask20 wWin landmarks) S i).length ≤ kBound) ∧
    pWL ≤ S * kBound ∧
    (0 < S → 2 * kBound < S + 1 → pWL < pCausal) := by
  have hDouble := totalVisiblePairs20_causal_double S
  have hRow : ∀ i < S,
      1 ≤ (visibleKeyIndices20 (windowLandmarkMask20 wWin landmarks) S i).length ∧
      (visibleKeyIndices20 (windowLandmarkMask20 wWin landmarks) S i).length ≤
        (wWin + 1) + landmarks.length := by
    intro i hi
    obtain ⟨_, h1, h2⟩ := windowLandmark_row_bounds20 wWin S i landmarks hi
    exact ⟨h1, h2⟩
  have hSumLe : totalVisiblePairs20 (windowLandmarkMask20 wWin landmarks) S ≤
      S * ((wWin + 1) + landmarks.length) := by
    unfold totalVisiblePairs20
    have hLoop : ∀ (xs : List Nat), (∀ i ∈ xs, i < S) →
        listSumNat (xs.map (fun i =>
          (visibleKeyIndices20 (windowLandmarkMask20 wWin landmarks) S i).length)) ≤
        xs.length * ((wWin + 1) + landmarks.length) := by
      intro xs
      induction xs with
      | nil => intro _; simp
      | cons x rest ih =>
        intro hLt
        simp only [List.map_cons, listSumNat_cons, List.length_cons, Nat.add_mul]
        have hx := (hRow x (hLt x List.mem_cons_self)).2
        have hr := ih (fun u hu => hLt u (List.mem_cons_of_mem x hu))
        have h1 : 1 * ((wWin + 1) + landmarks.length) = (wWin + 1) + landmarks.length := by omega
        rw [h1]
        omega
    have hRes := hLoop (rangeFrom19 0 S) (fun i hi => by
      have hb := (rangeFrom19_mem_bounds20 0 S i hi).2; omega)
    rw [rangeFrom19_length] at hRes
    exact hRes
  refine ⟨hDouble, hRow, hSumLe, ?_⟩
  intro hSPos hStrict
  have hMul1 := Nat.mul_le_mul_left 2 hSumLe
  have hAssoc : 2 * (S * ((wWin + 1) + landmarks.length)) =
      S * (2 * ((wWin + 1) + landmarks.length)) := by
    rw [← Nat.mul_assoc, Nat.mul_comm 2 S, Nat.mul_assoc]
  rw [hAssoc] at hMul1
  have hMul2 : S * (2 * ((wWin + 1) + landmarks.length)) < S * (S + 1) := by
    have hLe : S * (2 * ((wWin + 1) + landmarks.length) + 1) ≤ S * (S + 1) :=
      Nat.mul_le_mul_left S (by omega)
    rw [Nat.mul_add, Nat.mul_one] at hLe
    omega
  omega

/-- Mask-independent shape & positive-divisor contract for `cfgBase` (requiring zero external
    mask-nonemptiness assumption, since both `causalMask20` and `windowLandmarkMask20`
    automatically include self-attention `i ∈ M(i)`). -/
def ValidAttnWeightsAndScales20 (cfg : MultiHeadAttnConfig20) : Bool :=
  decide (0 < cfg.numTokens ∧ 0 < cfg.dModel ∧ 0 < cfg.numHeads ∧ 0 < cfg.dHead) &&
  decide (0 < cfg.projScaleDiv ∧ 0 < cfg.ropeScaleDiv ∧
          0 < cfg.scoreScaleDiv ∧ 0 < cfg.outScaleDiv ∧ 1 ≤ cfg.expScale) &&
  decide (cfg.heads.length = cfg.numHeads) &&
  cfg.heads.all (validHeadWeights20 cfg.dModel cfg.dHead) &&
  validMatrixAndBias20 cfg.dModel (cfg.numHeads * cfg.dHead) cfg.wOut cfg.bOut

/-- Structured Window + Statutory Landmark Linear-Scale DAG Compilation & Far-Tail Truncation
    Bound Theorem:
    1. `compileWindowLandmarkAttentionToDAG20` compiles unconditionally into a well-formed,
       topological `MultiDAG19` of linear node size `O(S * (wWin + 1 + |landmarks|))` and
       strictly fewer nodes than full causal attention whenever `2 * ((wWin + 1) + |landmarks|) < S + 1`;
    2. Whenever pruned distant non-landmark keys `M_far(i)` carry unnormalized mass `≤ etaFar`
       per key (`zFar ≤ mFar * etaFar`, `|numFar| ≤ zFar * bV`), pruning `M_far(i)` obeys an
       explicit closed-form truncation bound (and achieves exact `0` error when `etaFar = 0`,
       i.e., when distant non-landmark scores fall in the PWL zero-tail `≤ -R_exp`). -/
theorem compileWindowLandmarkAttentionToDAG20_linear_scale_and_truncation_bound
    (wWin : Nat) (landmarks : List Nat) (cfgBase : MultiHeadAttnConfig20)
    (expSample : Int → Int) (expLocalDef : Nat) (boxes : AttnBoxes20)
    (numWL zWL numFar zFar bV mFar etaFar : Int)
    (hBase : ValidAttnWeightsAndScales20 cfgBase = true)
    (hZWLGe : (cfgBase.expScale : Int) ≤ zWL)
    (hZFarLo : 0 ≤ zFar)
    (hZFarCap : zFar ≤ mFar * etaFar)
    (hBVNonneg : 0 ≤ bV)
    (hNumWLBnd : iabs numWL ≤ zWL * bV)
    (hNumFarBnd : iabs numFar ≤ zFar * bV) :
    let S := cfgBase.numTokens
    let D := cfgBase.dModel
    let H := cfgBase.numHeads
    let Dh := cfgBase.dHead
    let kBound := (wWin + 1) + landmarks.length
    let dagWL := compileWindowLandmarkAttentionToDAG20 wWin landmarks cfgBase expSample expLocalDef boxes
    let dagCausal := compileMultiHeadAttentionToDAG20 (withCausalMask20 cfgBase) expSample expLocalDef boxes
    WellFormedDAG19 (S * D) dagWL = true ∧
    IsTopologicalDAG19 dagWL = true ∧
    dagWL.length ≤
      2 * (S * D) + H * (7 * S * Dh + 2 * (S * kBound) * Dh + 6 * (S * kBound)) ∧
    (2 * kBound < S + 1 → dagWL.length < dagCausal.length) ∧
    iabs ((numWL + numFar) * zWL - numWL * (zWL + zFar)) ≤
      2 * zWL * (mFar * etaFar) * bV ∧
    iabs (Delta.nearest (zWL + zFar) (numWL + numFar) - Delta.nearest zWL numWL) ≤
      Interval.up ((zWL + zFar) / 2 + zFar * bV + zWL / 2 +
        iabs (Delta.nearest zWL numWL) * zFar) (cfgBase.expScale : Int) ∧
    (etaFar = 0 →
      Delta.nearest (zWL + zFar) (numWL + numFar) = Delta.nearest zWL numWL) := by
  unfold ValidAttnWeightsAndScales20 at hBase
  simp only [Bool.and_eq_true, decide_eq_true_eq] at hBase
  have hSPos : 0 < cfgBase.numTokens := hBase.1.1.1.1.1
  have hHPos : 0 < cfgBase.numHeads := hBase.1.1.1.1.2.2.1
  have hExpPos : 1 ≤ cfgBase.expScale := hBase.1.1.1.2.2.2.2.2
  have hValidWL : ValidMultiHeadAttnConfig20 (withWindowLandmarkMask20 wWin landmarks cfgBase) = true := by
    unfold ValidMultiHeadAttnConfig20 withWindowLandmarkMask20
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hBase.1.1.1.1, hBase.1.1.1.2⟩, hBase.1.1.2⟩,
      List.all_eq_true.mp hBase.1.2⟩, hBase.2⟩, ?_⟩
    intro i hi
    have hiLt : i < cfgBase.numTokens := (rangeFrom19_mem_bounds20 0 cfgBase.numTokens i hi).2
    have h1 := (windowLandmark_row_bounds20 wWin cfgBase.numTokens i landmarks hiLt).2.1
    omega
  have hValidCausal : ValidMultiHeadAttnConfig20 (withCausalMask20 cfgBase) = true := by
    unfold ValidMultiHeadAttnConfig20 withCausalMask20
    simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨⟨⟨⟨⟨hBase.1.1.1.1, hBase.1.1.1.2⟩, hBase.1.1.2⟩,
      List.all_eq_true.mp hBase.1.2⟩, hBase.2⟩, ?_⟩
    intro i hi
    have hiLt : i < cfgBase.numTokens := (rangeFrom19_mem_bounds20 0 cfgBase.numTokens i hi).2
    rw [causal_visible_length_eq20 cfgBase.numTokens i hiLt]
    omega
  let numIn := cfgBase.numTokens * cfgBase.dModel
  obtain ⟨hSubWfWL, hSubLenWL, _, _, _, _⟩ :=
    compileMultiHeadAttentionSubgraph20_wellFormed_and_seam
      numIn numIn expLocalDef (rangeFrom19 0 numIn)
      (withWindowLandmarkMask20 wWin landmarks cfgBase) expSample boxes
      hValidWL (rangeFrom19_length 0 numIn)
      (fun p hp => (rangeFrom19_mem_bounds20 0 numIn p hp).2)
  obtain ⟨_, hSubLenCausal, _, _, _, _⟩ :=
    compileMultiHeadAttentionSubgraph20_wellFormed_and_seam
      numIn numIn expLocalDef (rangeFrom19 0 numIn)
      (withCausalMask20 cfgBase) expSample boxes
      hValidCausal (rangeFrom19_length 0 numIn)
      (fun p hp => (rangeFrom19_mem_bounds20 0 numIn p hp).2)
  have hInputLen : (inputNodes19 numIn).length = numIn := by
    have hMk : ∀ k idx, (mkInputNodes19 k idx).length = k := by
      intro k
      induction k with
      | zero => intro _; rfl
      | succ m ih => intro idx; simp [mkInputNodes19, ih (idx + 1)]
    exact hMk numIn 0
  have hInputWf : wellFormedDAGFrom19 numIn 0 (inputNodes19 numIn) = true :=
    wellFormedDAGFrom19_mkInputNodes20 numIn numIn 0 (by omega)
  let dagWL := compileWindowLandmarkAttentionToDAG20 wWin landmarks cfgBase expSample expLocalDef boxes
  have hDagWLWf : WellFormedDAG19 numIn dagWL = true := by
    unfold WellFormedDAG19
    dsimp only [dagWL, compileWindowLandmarkAttentionToDAG20, compileMultiHeadAttentionToDAG20,
      withWindowLandmarkMask20] at hSubWfWL ⊢
    rw [wellFormedDAGFrom19_append20, hInputWf, Nat.zero_add, hInputLen, hSubWfWL]
    rfl
  have hDagWLTopo : IsTopologicalDAG19 dagWL = true :=
    wellFormedDAG19_implies_topological numIn dagWL hDagWLWf
  have hPairs := causalVsWindowLandmarkActivePairs20 cfgBase.numTokens wWin landmarks
  obtain ⟨hPWLGe, hSumWLClosed⟩ :=
    sumQueryRowAttnNodes20_closed_form (withWindowLandmarkMask20 wWin landmarks cfgBase)
      (rangeFrom19 0 cfgBase.numTokens)
      (fun i hi => by
        have hiLt := (rangeFrom19_mem_bounds20 0 cfgBase.numTokens i hi).2
        exact (hPairs.2.1 i hiLt).1)
  obtain ⟨hPCausalGe, hSumCausalClosed⟩ :=
    sumQueryRowAttnNodes20_closed_form (withCausalMask20 cfgBase)
      (rangeFrom19 0 cfgBase.numTokens)
      (fun i hi => by
        have hiLt := (rangeFrom19_mem_bounds20 0 cfgBase.numTokens i hi).2
        dsimp only [withCausalMask20]
        rw [causal_visible_length_eq20 cfgBase.numTokens i hiLt]
        omega)
  dsimp only [withWindowLandmarkMask20] at hPWLGe hSumWLClosed hSubLenWL
  dsimp only [withCausalMask20] at hPCausalGe hSumCausalClosed hSubLenCausal
  rw [rangeFrom19_length] at hPWLGe hSumWLClosed hPCausalGe hSumCausalClosed
  let pWL := totalVisiblePairs20 (windowLandmarkMask20 wWin landmarks) cfgBase.numTokens
  let pCausal := totalVisiblePairs20 causalMask20 cfgBase.numTokens
  let S := cfgBase.numTokens
  let D := cfgBase.dModel
  let H := cfgBase.numHeads
  let Dh := cfgBase.dHead
  let kBound := (wWin + 1) + landmarks.length
  have hDagWLLenEq : dagWL.length =
      2 * (S * D) + H * (7 * S * Dh + 2 * pWL * Dh + 4 * pWL + 2 * (pWL - S)) := by
    dsimp only [dagWL, compileWindowLandmarkAttentionToDAG20, compileMultiHeadAttentionToDAG20,
      withWindowLandmarkMask20]
    rw [List.length_append, hInputLen, hSubLenWL, hSumWLClosed]
    unfold pWL totalVisiblePairs20
    have h5 : S * (5 * Dh) + 2 * S * Dh = 7 * S * Dh := by
      have hA : S * (5 * Dh) = 5 * S * Dh := by
        rw [← Nat.mul_assoc, Nat.mul_comm S 5, Nat.mul_assoc]
      rw [hA, ← Nat.add_mul (5 * S) (2 * S) Dh, ← Nat.add_mul 5 2 S]
    dsimp only [S, D, H, Dh, numIn] at h5 ⊢
    let pV := listSumNat ((rangeFrom19 0 cfgBase.numTokens).map
      (fun i => (visibleKeyIndices20 (windowLandmarkMask20 wWin landmarks) cfgBase.numTokens i).length))
    have hInner : cfgBase.numTokens * (5 * cfgBase.dHead) +
        (2 * pV * cfgBase.dHead + 4 * pV + 2 * (pV - cfgBase.numTokens) +
          2 * cfgBase.numTokens * cfgBase.dHead) =
        7 * cfgBase.numTokens * cfgBase.dHead + 2 * pV * cfgBase.dHead + 4 * pV +
          2 * (pV - cfgBase.numTokens) := by
      dsimp only [pV]
      omega
    dsimp only [pV] at hInner
    rw [hInner]
    omega
  have hDagCausalLenEq : (compileMultiHeadAttentionToDAG20 (withCausalMask20 cfgBase)
      expSample expLocalDef boxes).length =
      2 * (S * D) + H * (7 * S * Dh + 2 * pCausal * Dh + 4 * pCausal + 2 * (pCausal - S)) := by
    unfold compileMultiHeadAttentionToDAG20
    dsimp only [withCausalMask20]
    rw [List.length_append, hInputLen, hSubLenCausal, hSumCausalClosed]
    unfold pCausal totalVisiblePairs20
    have h5 : S * (5 * Dh) + 2 * S * Dh = 7 * S * Dh := by
      have hA : S * (5 * Dh) = 5 * S * Dh := by
        rw [← Nat.mul_assoc, Nat.mul_comm S 5, Nat.mul_assoc]
      rw [hA, ← Nat.add_mul (5 * S) (2 * S) Dh, ← Nat.add_mul 5 2 S]
    dsimp only [S, D, H, Dh, numIn] at h5 ⊢
    let pV := listSumNat ((rangeFrom19 0 cfgBase.numTokens).map
      (fun i => (visibleKeyIndices20 causalMask20 cfgBase.numTokens i).length))
    have hInner : cfgBase.numTokens * (5 * cfgBase.dHead) +
        (2 * pV * cfgBase.dHead + 4 * pV + 2 * (pV - cfgBase.numTokens) +
          2 * cfgBase.numTokens * cfgBase.dHead) =
        7 * cfgBase.numTokens * cfgBase.dHead + 2 * pV * cfgBase.dHead + 4 * pV +
          2 * (pV - cfgBase.numTokens) := by
      dsimp only [pV]
      omega
    dsimp only [pV] at hInner
    rw [hInner]
    omega
  have hLinearUpper : dagWL.length ≤
      2 * (S * D) + H * (7 * S * Dh + 2 * (S * kBound) * Dh + 6 * (S * kBound)) := by
    rw [hDagWLLenEq]
    have hpLe : pWL ≤ S * kBound := hPairs.2.2.1
    have hm1 : 2 * pWL * Dh ≤ 2 * (S * kBound) * Dh :=
      Nat.mul_le_mul_right Dh (Nat.mul_le_mul_left 2 hpLe)
    have hm2 : 4 * pWL + 2 * (pWL - S) ≤ 6 * (S * kBound) := by omega
    have hIn : 7 * S * Dh + 2 * pWL * Dh + 4 * pWL + 2 * (pWL - S) ≤
        7 * S * Dh + 2 * (S * kBound) * Dh + 6 * (S * kBound) := by omega
    have hHMul := Nat.mul_le_mul_left H hIn
    omega
  have hStrictNodes : 2 * kBound < S + 1 →
      dagWL.length < (compileMultiHeadAttentionToDAG20 (withCausalMask20 cfgBase)
        expSample expLocalDef boxes).length := by
    intro hSmall
    have hpLt : pWL < pCausal := hPairs.2.2.2 hSPos hSmall
    rw [hDagWLLenEq, hDagCausalLenEq]
    have hmDh : 2 * pWL * Dh ≤ 2 * pCausal * Dh :=
      Nat.mul_le_mul_right Dh (Nat.mul_le_mul_left 2 (by omega))
    have hSLeWL : S ≤ pWL := hPWLGe
    have hInnerLt : (7 * S * Dh + 2 * pWL * Dh + 4 * pWL + 2 * (pWL - S)) + 1 ≤
        7 * S * Dh + 2 * pCausal * Dh + 4 * pCausal + 2 * (pCausal - S) := by
      dsimp only [pWL, pCausal, S] at hSLeWL hpLt hmDh ⊢
      omega
    have hMulH := Nat.mul_le_mul_left H hInnerLt
    rw [Nat.mul_add, Nat.mul_one] at hMulH
    have hH1 : 1 ≤ H := hHPos
    omega
  have hSoftLeak := (GroupC19.softMask19_residual_leakage_bound
    numWL zWL numFar zFar bV mFar etaFar
    (by omega : 0 < zWL) hZFarLo hZFarCap hBVNonneg hNumWLBnd hNumFarBnd).1
  have hNumDiff : iabs ((numWL + numFar) - numWL) ≤ zFar * bV := by
    rw [show (numWL + numFar) - numWL = numFar by omega]
    exact hNumFarBnd
  have hDenDiff : iabs ((zWL + zFar) - zWL) ≤ zFar := by
    rw [show (zWL + zFar) - zWL = zFar by omega, iabs_eq_of_nonneg20 hZFarLo]
    exact Int.le_refl zFar
  have hRatioFloor := Interval.ratio (numWL + numFar) numWL (zWL + zFar) zWL
    (cfgBase.expScale : Int) (zFar * bV) zFar
    (by omega : 0 < (cfgBase.expScale : Int))
    (by omega : (cfgBase.expScale : Int) ≤ zWL + zFar)
    hZWLGe hNumDiff hDenDiff
  have hZeroTail : etaFar = 0 →
      Delta.nearest (zWL + zFar) (numWL + numFar) = Delta.nearest zWL numWL := by
    intro hEta0
    have hzFar0 : zFar = 0 := by
      rw [hEta0, Int.mul_zero] at hZFarCap
      omega
    have hnumFar0 : numFar = 0 := by
      rw [hzFar0, Int.zero_mul] at hNumFarBnd
      have hb0 := (iabs_le_iff _ _).mp hNumFarBnd
      omega
    rw [hzFar0, hnumFar0, Int.add_zero, Int.add_zero]
  exact ⟨hDagWLWf, hDagWLTopo, hLinearUpper, hStrictNodes, hSoftLeak, hRatioFloor, hZeroTail⟩

/-! ### General Long-Sequence Arbitrary-Position Needle Lower Bound & Decision-Flip Counterexample -/

/-- Recursive binary bit extraction on `Nat` for `2^S` payload indexing. -/
def testBitNat20 : Nat → Nat → Bool
  | n, 0 => decide (n % 2 = 1)
  | n, t + 1 => testBitNat20 (n / 2) t

/-- High-contrast Needle-in-a-Haystack pre-softmax score row of length `S`:
    needle position `needlePos` receives `spikeGap` (`> 0`), all other positions receive `0`. -/
def needleSpikeScores20 (S needlePos : Nat) (spikeGap : Int) : List Int :=
  (rangeFrom19 0 S).map (fun j => if j = needlePos then spikeGap else 0)

/-- Signed single-needle value sequence (`±bV` at `needlePos`, `0` elsewhere). -/
def needleSignedSingleValues20 (S needlePos : Nat) (signPos : Bool) (bV : Int) : List (List Int) :=
  (rangeFrom19 0 S).map (fun j =>
    [if j = needlePos then (if signPos then bV else -bV) else 0])

/-- Uniform-background position-needle value sequence (`+bV` at `needlePos`, `-bV` elsewhere). -/
def needlePosVsBackgroundValues20 (S needlePos : Nat) (bV : Int) : List (List Int) :=
  (rangeFrom19 0 S).map (fun j => [if j = needlePos then bV else -bV])

/-- Full `2^S` binary-payload database value sequence (`+bV` if bit `j` of `cfgIdx` is `1`, else `-bV`). -/
def needleBinaryPayloadValues20 (S cfgIdx : Nat) (bV : Int) : List (List Int) :=
  (rangeFrom19 0 S).map (fun j => [if testBitNat20 cfgIdx j then bV else -bV])

/-- Observed `(score_j, value_{j,0})` pair at token slot `j`. -/
def needleSlotObs20 (scores : List Int) (vals : List (List Int)) (j : Nat) : Int × Int :=
  ((scores[j]?).getD 0, (((vals[j]?).getD [])[0]?).getD 0)

private theorem exists_omitted_slot_below20 :
    ∀ (S : Nat) (keptSlots : List Nat),
      keptSlots.length < S →
      ∃ pStar : Nat, pStar < S ∧ pStar ∉ keptSlots
  | 0, _, h => by omega
  | k + 1, keptSlots, h => by
    by_cases hkIn : k ∈ keptSlots
    · let kept' := keptSlots.filter (fun u => decide (u ≠ k))
      have hDrop := filter_remove_mem_lt20 keptSlots hkIn
      have hLt' : kept'.length < k := by dsimp only [kept']; omega
      obtain ⟨p, hpLt, hpNotIn'⟩ := exists_omitted_slot_below20 k kept' hLt'
      refine ⟨p, by omega, ?_⟩
      intro hpIn
      have hne : p ≠ k := by omega
      exact hpNotIn' ((mem_filter_ne_iff20 hne keptSlots).mpr hpIn)
    · exact ⟨k, by omega, hkIn⟩

private theorem exists_diff_bit_lt_pow2_20 :
    ∀ (S a b : Nat), a < 2 ^ S → b < 2 ^ S → a ≠ b →
      ∃ t : Nat, t < S ∧ testBitNat20 a t ≠ testBitNat20 b t
  | 0, a, b, ha, hb, hne => by
    rw [Nat.pow_zero] at ha hb
    omega
  | k + 1, a, b, ha, hb, hne => by
    by_cases hMod : a % 2 = b % 2
    · have hQuoNe : a / 2 ≠ b / 2 := by omega
      rw [Nat.pow_succ] at ha hb
      have ha2 : a / 2 < 2 ^ k := by omega
      have hb2 : b / 2 < 2 ^ k := by omega
      obtain ⟨t, htLt, htDiff⟩ := exists_diff_bit_lt_pow2_20 k (a / 2) (b / 2) ha2 hb2 hQuoNe
      exact ⟨t + 1, by omega, htDiff⟩
    · refine ⟨0, by omega, ?_⟩
      simp only [testBitNat20]
      by_cases ha1 : a % 2 = 1
      · have hb0 : b % 2 = 0 := by omega
        rw [ha1, hb0]
        decide
      · have ha0 : a % 2 = 0 := by omega
        have hb1 : b % 2 = 1 := by omega
        rw [ha0, hb1]
        decide

private theorem needleSpikeScores20_max_eq (S needlePos : Nat) (spikeGap : Int)
    (hp : needlePos < S) (hGap : 0 < spikeGap) :
    listMaxNonEmpty20 (needleSpikeScores20 S needlePos spikeGap) = spikeGap := by
  have hNe : needleSpikeScores20 S needlePos spikeGap ≠ [] := by
    unfold needleSpikeScores20
    cases S with
    | zero => omega
    | succ _ => simp [rangeFrom19]
  have hInRange : ∀ (start count k : Nat), k < count → start + k ∈ rangeFrom19 start count := by
    intro start count
    induction count generalizing start with
    | zero => intro _ hk; omega
    | succ m ih =>
      intro k hk
      cases k with
      | zero => simp [rangeFrom19]
      | succ kPrev =>
        simp only [rangeFrom19]
        have hr := ih (start + 1) kPrev (by omega)
        rw [show start + 1 + kPrev = start + (kPrev + 1) by omega] at hr
        exact List.mem_cons_of_mem start hr
  have hpMem : needlePos ∈ rangeFrom19 0 S := by
    have h0 := hInRange 0 S needlePos hp
    rw [Nat.zero_add] at h0
    exact h0
  have hGapMem : spikeGap ∈ needleSpikeScores20 S needlePos spikeGap := by
    unfold needleSpikeScores20
    have hm := mem_map_of_mem20 (fun j => if j = needlePos then spikeGap else 0) hpMem
    rw [if_pos rfl] at hm
    exact hm
  have hGe := listMaxNonEmpty20_ge_all spikeGap hGapMem
  have hMaxIn := listMaxNonEmpty20_mem hNe
  unfold needleSpikeScores20 at hMaxIn
  obtain ⟨j, _, hjEq⟩ := of_mem_map20 (fun j => if j = needlePos then spikeGap else 0) hMaxIn
  have hLe : listMaxNonEmpty20 (needleSpikeScores20 S needlePos spikeGap) ≤ spikeGap := by
    rw [← hjEq]
    split <;> omega
  omega

private theorem needleRowEval_exact20 (S needlePos : Nat) (expScale : Nat) (spikeGap : Int)
    (expHat : Int → Int) (valAtPos : Nat → Int)
    (hp : needlePos < S)
    (hScale : 1 ≤ expScale)
    (hGap : 0 < spikeGap)
    (hExp0 : expHat 0 = (expScale : Int))
    (hExpNeg : expHat (-spikeGap) = 0) :
    evalShiftedSoftmaxRowCoord20 expHat
      (needleSpikeScores20 S needlePos spikeGap)
      ((rangeFrom19 0 S).map (fun j => [valAtPos j])) 0 = valAtPos needlePos := by
  unfold evalShiftedSoftmaxRowCoord20
  rw [needleSpikeScores20_max_eq S needlePos spikeGap hp hGap]
  have hDenAndNum : ∀ (start len : Nat),
      listSumInt (((rangeFrom19 start len).map (fun j => if j = needlePos then spikeGap else 0)).map
        (fun s => expHat (s - spikeGap))) =
        (if start ≤ needlePos ∧ needlePos < start + len then (expScale : Int) else 0) ∧
      weightedCoordSum20 0
        (((rangeFrom19 start len).map (fun j => if j = needlePos then spikeGap else 0)).map
          (fun s => expHat (s - spikeGap)))
        ((rangeFrom19 start len).map (fun j => [valAtPos j])) =
        (if start ≤ needlePos ∧ needlePos < start + len
          then (expScale : Int) * valAtPos needlePos else 0) := by
    intro start len
    induction len generalizing start with
    | zero =>
      refine ⟨?_, ?_⟩
      · rw [if_neg (by omega)]
        rfl
      · rw [if_neg (by omega)]
        rfl
    | succ m ih =>
      obtain ⟨hDenT, hNumT⟩ := ih (start + 1)
      simp only [rangeFrom19, List.map_cons, listSumInt_cons, weightedCoordSum20]
      by_cases hHit : start = needlePos
      · subst hHit
        have hNotTail : ¬ (start + 1 ≤ start ∧ start < start + 1 + m) := by omega
        have hHeadVal : ([valAtPos start][0]?).getD 0 = valAtPos start := rfl
        rw [if_pos rfl, Int.sub_self, hExp0, hDenT, hNumT, if_neg hNotTail,
          if_pos ⟨Nat.le_refl start, by omega⟩, hHeadVal]
        omega
      · have hEquiv : (start + 1 ≤ needlePos ∧ needlePos < start + 1 + m) ↔
            (start ≤ needlePos ∧ needlePos < start + (m + 1)) := by omega
        rw [if_neg hHit, show (0 : Int) - spikeGap = -spikeGap by omega, hExpNeg,
          Int.zero_mul, Int.zero_add, Int.zero_add, hDenT, hNumT]
        by_cases hInT : start + 1 ≤ needlePos ∧ needlePos < start + 1 + m
        · rw [if_pos hInT, if_pos (hEquiv.mp hInT)]
        · rw [if_neg hInT, if_neg (fun hc => hInT (hEquiv.mpr hc))]
  obtain ⟨hDen, hNum⟩ := hDenAndNum 0 S
  rw [if_pos ⟨Nat.zero_le needlePos, by omega⟩] at hDen hNum
  dsimp only [needleSpikeScores20]
  rw [hDen, hNum]
  exact Interval.exactScale (expScale : Int) (valAtPos needlePos) (by omega)

private theorem error_and_decision_flip_dichotomy20 (y0 bV : Int) (hBV : 1 ≤ bV) :
    (bV ≤ iabs (y0 - bV) ∧ bV / 2 ≤ iabs (y0 - bV) ∧ decide (0 < y0) ≠ decide (0 < bV)) ∨
    (bV ≤ iabs (y0 - (-bV)) ∧ bV / 2 ≤ iabs (y0 - (-bV)) ∧ decide (0 < y0) ≠ decide (0 < -bV)) := by
  have hHalf : bV / 2 ≤ bV := by
    have hDiv := Int.emod_add_mul_ediv bV 2
    have hRem := Int.emod_nonneg bV (by omega : (2 : Int) ≠ 0)
    omega
  have hPosTrue : decide (0 < bV) = true := decide_true20 (by omega)
  have hNegFalse : decide (0 < -bV) = false := decide_false20 (by omega)
  by_cases hy : 0 < y0
  · refine Or.inr ⟨?_, ?_, ?_⟩
    · rw [iabs_eq_of_nonneg20 (by omega : 0 ≤ y0 - (-bV))]
      omega
    · rw [iabs_eq_of_nonneg20 (by omega : 0 ≤ y0 - (-bV))]
      omega
    · rw [decide_true20 hy, hNegFalse]
      decide
  · refine Or.inl ⟨?_, ?_, ?_⟩
    · have habs : iabs (y0 - bV) = bV - y0 := by
        unfold iabs
        split <;> omega
      rw [habs]
      omega
    · have habs : iabs (y0 - bV) = bV - y0 := by
        unfold iabs
        split <;> omega
      rw [habs]
      omega
    · have hyF : decide (0 < y0) = false := by
        cases hd : decide (0 < y0) with
        | false => rfl
        | true => exact False.elim (hy (of_decide_eq_true hd))
      rw [hyF, hPosTrue]
      decide

/-- Long-Sequence Arbitrary-Position High-Contrast Needle Lower Bound & Decision-Flip Theorem:
    For unconstrained `S`-token Needle-in-a-Haystack retrieval (with payload amplitude `bV ≥ 1`
    and full shifted-softmax attention `evalShiftedSoftmaxRowCoord20` recovering `±bV` exactly):
    1. **Sublinear Fixed Slot Budget (`keptSlots.length < S`)**: any fixed estimator reading only
       `keptSlots` incurs output error `≥ bV ≥ bV / 2` and flips binary decision `decide (0 < y)`
       on an admissible needle input;
    2. **Sub-Logarithmic Position State Capacity (`2 ^ (k * b) < S`)**: any `k * b`-bit
       `CutRepresentation19` prefix encoder + query decoder incurs output error `≥ bV ≥ bV / 2`
       and flips binary decision on an admissible `(needlePos, queryPos)` pair;
    3. **Sub-Linear Binary-Payload State Capacity (`k * b < S`, `2^S` Fooling Set)**: any
       `k * b`-bit `CutRepresentation19` prefix encoder + query decoder incurs output error
       `≥ bV ≥ bV / 2` and flips binary decision on an admissible `S`-token binary payload sequence. -/
theorem longSequenceArbitraryNeedleLowerBound20
    (S expScale kPos bPos kPay bPay : Nat) (bV spikeGap : Int)
    (expHat : Int → Int)
    (keptSlots : List Nat)
    (fixedSlotEval : List (Int × Int) → Int)
    (encPos : Fin S → CutRepresentation19)
    (decPos : Fin S → CutRepresentation19 → Int)
    (encPay : Fin (2 ^ S) → CutRepresentation19)
    (decPay : Fin S → CutRepresentation19 → Int)
    (hScale : 1 ≤ expScale)
    (hBV : 1 ≤ bV)
    (hGap : 0 < spikeGap)
    (hExp0 : expHat 0 = (expScale : Int))
    (hExpNeg : expHat (-spikeGap) = 0)
    (hKeptLt : keptSlots.length < S)
    (hCapPos : 2 ^ (kPos * bPos) < S)
    (hEncPosValid : ∀ p : Fin S,
      (encPos p).dim = kPos ∧ (encPos p).bitWidth = bPos ∧ inBitRange19 (encPos p) = true)
    (hCapPay : kPay * bPay < S)
    (hEncPayValid : ∀ cfgIdx : Fin (2 ^ S),
      (encPay cfgIdx).dim = kPay ∧ (encPay cfgIdx).bitWidth = bPay ∧
        inBitRange19 (encPay cfgIdx) = true) :
    (∃ (pStar : Nat) (signPos : Bool),
      pStar < S ∧
      let scores := needleSpikeScores20 S pStar spikeGap
      let vals := needleSignedSingleValues20 S pStar signPos bV
      let yTrue := evalShiftedSoftmaxRowCoord20 expHat scores vals 0
      let keptObs := keptSlots.map (needleSlotObs20 scores vals)
      let yCand := fixedSlotEval keptObs
      bV / 2 ≤ iabs (yCand - yTrue) ∧
      bV ≤ iabs (yCand - yTrue) ∧
      decide (0 < yCand) ≠ decide (0 < yTrue)) ∧
    (∃ (p q : Fin S),
      let yTrue := evalShiftedSoftmaxRowCoord20 expHat
        (needleSpikeScores20 S q.val spikeGap)
        (needlePosVsBackgroundValues20 S p.val bV) 0
      let yCand := decPos q (encPos p)
      bV / 2 ≤ iabs (yCand - yTrue) ∧
      bV ≤ iabs (yCand - yTrue) ∧
      decide (0 < yCand) ≠ decide (0 < yTrue)) ∧
    (∃ (cfgIdx : Fin (2 ^ S)) (q : Fin S),
      let yTrue := evalShiftedSoftmaxRowCoord20 expHat
        (needleSpikeScores20 S q.val spikeGap)
        (needleBinaryPayloadValues20 S cfgIdx.val bV) 0
      let yCand := decPay q (encPay cfgIdx)
      bV / 2 ≤ iabs (yCand - yTrue) ∧
      bV ≤ iabs (yCand - yTrue) ∧
      decide (0 < yCand) ≠ decide (0 < yTrue)) := by
  refine ⟨?_, ?_, ?_⟩
  · -- Regime 1: Fixed slot subset `keptSlots.length < S` misses an explicit `pStar < S`
    obtain ⟨pStar, hpLt, hpNotMem⟩ := exists_omitted_slot_below20 S keptSlots hKeptLt
    let scores := needleSpikeScores20 S pStar spikeGap
    let valsPos := needleSignedSingleValues20 S pStar true bV
    let valsNeg := needleSignedSingleValues20 S pStar false bV
    have hLookupRange : ∀ (k : Nat) (f : Nat → List Int),
        (((rangeFrom19 0 S).map f)[k]?).getD [] = if k < S then f k else [] := by
      intro k f
      have hGen : ∀ (start count idx : Nat),
          (((rangeFrom19 start count).map f)[idx]?).getD [] =
            if idx < count then f (start + idx) else [] := by
        intro start count
        induction count generalizing start with
        | zero =>
          intro idx
          cases idx <;> rfl
        | succ m ih =>
          intro idx
          cases idx with
          | zero =>
            simp [rangeFrom19]
          | succ idxPrev =>
            simp only [rangeFrom19, List.map_cons]
            rw [ih (start + 1) idxPrev]
            by_cases hlt : idxPrev < m
            · rw [if_pos hlt, if_pos (by omega : idxPrev + 1 < m + 1),
                show start + 1 + idxPrev = start + (idxPrev + 1) by omega]
            · rw [if_neg hlt, if_neg (by omega : ¬ (idxPrev + 1 < m + 1))]
      rw [hGen 0 S k, Nat.zero_add]
    have hObsEq : keptSlots.map (needleSlotObs20 scores valsPos) =
        keptSlots.map (needleSlotObs20 scores valsNeg) := by
      have hSub : ∀ ks : List Nat, (∀ j ∈ ks, j ≠ pStar) →
          ks.map (needleSlotObs20 scores valsPos) =
          ks.map (needleSlotObs20 scores valsNeg) := by
        intro ks
        induction ks with
        | nil => intro _; rfl
        | cons j0 ksRest ihK =>
          intro hjNe
          have hj0Ne : j0 ≠ pStar := hjNe j0 List.mem_cons_self
          have hValEq : (valsPos[j0]?).getD [] = (valsNeg[j0]?).getD [] := by
            dsimp only [valsPos, valsNeg, needleSignedSingleValues20]
            rw [hLookupRange j0, hLookupRange j0]
            by_cases hjLt : j0 < S
            · rw [if_pos hjLt, if_pos hjLt, if_neg hj0Ne, if_neg hj0Ne]
            · rw [if_neg hjLt, if_neg hjLt]
          have hSlot0 : needleSlotObs20 scores valsPos j0 = needleSlotObs20 scores valsNeg j0 := by
            unfold needleSlotObs20
            rw [hValEq]
          simp only [List.map_cons, hSlot0,
            ihK (fun j' hj' => hjNe j' (List.mem_cons_of_mem j0 hj'))]
      apply hSub keptSlots
      intro j hj hEq
      subst hEq
      exact hpNotMem hj
    let y0 := fixedSlotEval (keptSlots.map (needleSlotObs20 scores valsPos))
    have hTruePos : evalShiftedSoftmaxRowCoord20 expHat scores valsPos 0 = bV := by
      have h := needleRowEval_exact20 S pStar expScale spikeGap expHat
        (fun j => if j = pStar then bV else 0) hpLt hScale hGap hExp0 hExpNeg
      rw [if_pos rfl] at h
      exact h
    have hTrueNeg : evalShiftedSoftmaxRowCoord20 expHat scores valsNeg 0 = -bV := by
      have h := needleRowEval_exact20 S pStar expScale spikeGap expHat
        (fun j => if j = pStar then -bV else 0) hpLt hScale hGap hExp0 hExpNeg
      rw [if_pos rfl] at h
      exact h
    rcases error_and_decision_flip_dichotomy20 y0 bV hBV with
      ⟨hErr1, hHalf1, hFlip1⟩ | ⟨hErr2, hHalf2, hFlip2⟩
    · refine ⟨pStar, true, hpLt, ?_⟩
      dsimp only
      change bV / 2 ≤ iabs (y0 - evalShiftedSoftmaxRowCoord20 expHat scores valsPos 0) ∧
        bV ≤ iabs (y0 - evalShiftedSoftmaxRowCoord20 expHat scores valsPos 0) ∧
        decide (0 < y0) ≠ decide (0 < evalShiftedSoftmaxRowCoord20 expHat scores valsPos 0)
      rw [hTruePos]
      exact ⟨hHalf1, hErr1, hFlip1⟩
    · refine ⟨pStar, false, hpLt, ?_⟩
      dsimp only
      change bV / 2 ≤ iabs (fixedSlotEval (keptSlots.map (needleSlotObs20 scores valsNeg)) -
          evalShiftedSoftmaxRowCoord20 expHat scores valsNeg 0) ∧
        bV ≤ iabs (fixedSlotEval (keptSlots.map (needleSlotObs20 scores valsNeg)) -
          evalShiftedSoftmaxRowCoord20 expHat scores valsNeg 0) ∧
        decide (0 < fixedSlotEval (keptSlots.map (needleSlotObs20 scores valsNeg))) ≠
          decide (0 < evalShiftedSoftmaxRowCoord20 expHat scores valsNeg 0)
      rw [← hObsEq, hTrueNeg]
      exact ⟨hHalf2, hErr2, hFlip2⟩
  · -- Regime 2: Position state capacity `2 ^ (kPos * bPos) < S` collides by pigeonhole
    have hCollPos : ∃ p1 p2 : Fin S, p1 ≠ p2 ∧ encPos p1 = encPos p2 := by
      classical
      by_cases hEx : ∃ p1 p2 : Fin S, p1 ≠ p2 ∧ encPos p1 = encPos p2
      · exact hEx
      · have hDistinct : ∀ p1 p2 : Fin S, p1 ≠ p2 → encPos p1 ≠ encPos p2 := by
          intro p1 p2 hne heq
          exact hEx ⟨p1, p2, hne, heq⟩
        have hCard := GroupB19.cutRepSignedCardinalityBound19 kPos bPos S encPos hEncPosValid hDistinct
        omega
    obtain ⟨p1, p2, hpNe, hCodeEq⟩ := hCollPos
    have hpValNe : p1.val ≠ p2.val := fun hv => hpNe (Fin.ext hv)
    let y0 := decPos p1 (encPos p1)
    have hTrue1 : evalShiftedSoftmaxRowCoord20 expHat
        (needleSpikeScores20 S p1.val spikeGap)
        (needlePosVsBackgroundValues20 S p1.val bV) 0 = bV := by
      have h := needleRowEval_exact20 S p1.val expScale spikeGap expHat
        (fun j => if j = p1.val then bV else -bV) p1.isLt hScale hGap hExp0 hExpNeg
      rw [if_pos rfl] at h
      exact h
    have hTrue2 : evalShiftedSoftmaxRowCoord20 expHat
        (needleSpikeScores20 S p1.val spikeGap)
        (needlePosVsBackgroundValues20 S p2.val bV) 0 = -bV := by
      have h := needleRowEval_exact20 S p1.val expScale spikeGap expHat
        (fun j => if j = p2.val then bV else -bV) p1.isLt hScale hGap hExp0 hExpNeg
      rw [if_neg hpValNe] at h
      exact h
    rcases error_and_decision_flip_dichotomy20 y0 bV hBV with
      ⟨hErr1, hHalf1, hFlip1⟩ | ⟨hErr2, hHalf2, hFlip2⟩
    · refine ⟨p1, p1, ?_⟩
      dsimp only
      rw [hTrue1]
      exact ⟨hHalf1, hErr1, hFlip1⟩
    · refine ⟨p2, p1, ?_⟩
      dsimp only
      rw [← hCodeEq, hTrue2]
      exact ⟨hHalf2, hErr2, hFlip2⟩
  · -- Regime 3: Binary-payload fooling set `kPay * bPay < S` (`2 ^ (kPay * bPay) < 2 ^ S`)
    have hPowStrict : 2 ^ (kPay * bPay) < 2 ^ S := by
      have hLe : 2 ^ (kPay * bPay + 1) ≤ 2 ^ S :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hPos : 0 < 2 ^ (kPay * bPay) := Nat.pow_pos (by decide : 0 < 2)
      rw [Nat.pow_succ] at hLe
      omega
    have hCollPay : ∃ c1 c2 : Fin (2 ^ S), c1 ≠ c2 ∧ encPay c1 = encPay c2 := by
      classical
      by_cases hEx : ∃ c1 c2 : Fin (2 ^ S), c1 ≠ c2 ∧ encPay c1 = encPay c2
      · exact hEx
      · have hDistinct : ∀ c1 c2 : Fin (2 ^ S), c1 ≠ c2 → encPay c1 ≠ encPay c2 := by
          intro c1 c2 hne heq
          exact hEx ⟨c1, c2, hne, heq⟩
        have hCard := GroupB19.cutRepSignedCardinalityBound19 kPay bPay (2 ^ S)
          encPay hEncPayValid hDistinct
        omega
    obtain ⟨c1, c2, hcNe, hPayCodeEq⟩ := hCollPay
    have hcValNe : c1.val ≠ c2.val := fun hv => hcNe (Fin.ext hv)
    obtain ⟨tDiff, htLt, htBitNe⟩ :=
      exists_diff_bit_lt_pow2_20 S c1.val c2.val c1.isLt c2.isLt hcValNe
    let qFin : Fin S := ⟨tDiff, htLt⟩
    let y0 := decPay qFin (encPay c1)
    have hEvalC1 := needleRowEval_exact20 S tDiff expScale spikeGap expHat
      (fun j => if testBitNat20 c1.val j then bV else -bV) htLt hScale hGap hExp0 hExpNeg
    have hEvalC2 := needleRowEval_exact20 S tDiff expScale spikeGap expHat
      (fun j => if testBitNat20 c2.val j then bV else -bV) htLt hScale hGap hExp0 hExpNeg
    cases hb1 : testBitNat20 c1.val tDiff with
    | true =>
      have hb2 : testBitNat20 c2.val tDiff = false := by
        cases h2 : testBitNat20 c2.val tDiff with
        | false => rfl
        | true => rw [hb1, h2] at htBitNe; exact False.elim (htBitNe rfl)
      simp only [hb1, ↓reduceIte] at hEvalC1
      simp only [hb2, Bool.false_eq_true, ↓reduceIte] at hEvalC2
      rcases error_and_decision_flip_dichotomy20 y0 bV hBV with
        ⟨hErr1, hHalf1, hFlip1⟩ | ⟨hErr2, hHalf2, hFlip2⟩
      · refine ⟨c1, qFin, ?_⟩
        dsimp only [qFin]
        change bV / 2 ≤ iabs (y0 - _) ∧ bV ≤ iabs (y0 - _) ∧ decide (0 < y0) ≠ decide (0 < _)
        rw [hEvalC1]
        exact ⟨hHalf1, hErr1, hFlip1⟩
      · refine ⟨c2, qFin, ?_⟩
        dsimp only [qFin]
        rw [← hPayCodeEq, hEvalC2]
        exact ⟨hHalf2, hErr2, hFlip2⟩
    | false =>
      have hb2 : testBitNat20 c2.val tDiff = true := by
        cases h2 : testBitNat20 c2.val tDiff with
        | true => rfl
        | false => rw [hb1, h2] at htBitNe; exact False.elim (htBitNe rfl)
      simp only [hb1, Bool.false_eq_true, ↓reduceIte] at hEvalC1
      simp only [hb2, ↓reduceIte] at hEvalC2
      rcases error_and_decision_flip_dichotomy20 y0 bV hBV with
        ⟨hErr1, hHalf1, hFlip1⟩ | ⟨hErr2, hHalf2, hFlip2⟩
      · refine ⟨c2, qFin, ?_⟩
        dsimp only [qFin]
        rw [← hPayCodeEq, hEvalC2]
        exact ⟨hHalf1, hErr1, hFlip1⟩
      · refine ⟨c1, qFin, ?_⟩
        dsimp only [qFin]
        change bV / 2 ≤ iabs (y0 - _) ∧ bV ≤ iabs (y0 - _) ∧ decide (0 < y0) ≠ decide (0 < _)
        rw [hEvalC1]
        exact ⟨hHalf2, hErr2, hFlip2⟩

/-! ## 5. Concrete Non-Vacuous Compiled Multi-Head Shifted-Softmax Attention Witness -/

/-- Concrete 2-token, 2-feature, 1-head (`dHead = 2`) causal attention specification with
    non-trivial 2D RoPE rotation, `expScale = 4`, PWL exponential on `[-4, 0]`, and `W_O = I_2`,
    ready for direct reuse in multi-layer Transformer compilation witnesses. -/
def miniLegalAttnHeadWeights20 : HeadWeights20 :=
  { wQ := [[1, 0], [0, 1]]
    bQ := [0, 0]
    wK := [[1, 0], [0, 1]]
    bK := [0, 0]
    wV := [[2, 0], [0, 2]]
    bV := [0, 0] }

def miniLegalRoPETable20 : Nat → List (Int × Int)
  | 0 => [(1, 0)]
  | _ => [(0, 1)]

def miniLegalAttnConfig20 : MultiHeadAttnConfig20 :=
  { numTokens     := 2
    dModel        := 2
    numHeads      := 1
    dHead         := 2
    projScaleDiv  := 1
    ropeScaleDiv  := 1
    scoreScaleDiv := 1
    outScaleDiv   := 1
    expScale      := 4
    expStepPred   := 0
    mExp          := 4
    heads         := [miniLegalAttnHeadWeights20]
    ropeTable     := miniLegalRoPETable20
    wOut          := [[1, 0], [0, 1]]
    bOut          := [0, 0]
    allowMask     := causalMask20 }

def miniLegalExpSample20 : Int → Int :=
  concreteDecayingExpSample20 4 2 (-4)

def miniLegalAttnDAG20 : MultiDAG19 :=
  compileMultiHeadAttentionToDAG20 miniLegalAttnConfig20 miniLegalExpSample20 1
    (AttnBoxes20.uniform 64)

/-- Non-vacuous concrete execution witness theorem:
    `miniLegalAttnConfig20` satisfies `ValidMultiHeadAttnConfig20 = true`, compiles via
    `compileMultiHeadAttentionToDAG20` to a `62`-node topological `MultiDAG19` passing
    `WellFormedDAG19 = true`, `checkDAGBoxesAndParamsBounded19 7 = true`, and
    `AllNodesInDomainBox19 = true` on `[2, 1, 1, 3]`, and succeeds on the strict zero-default
    `Array` executor `evalMultiArrayChecked19` matching `evalMultiHeadAttentionCompiledRef20`. -/
theorem concreteCompiledMultiHeadAttentionWitness20 :
    let flatIn : List Int := [2, 1, 1, 3]
    let outIds := compiledAttentionOutNodeIds20 miniLegalAttnConfig20 miniLegalExpSample20 1
      (AttnBoxes20.uniform 64)
    ValidMultiHeadAttnConfig20 miniLegalAttnConfig20 = true ∧
    miniLegalAttnDAG20.length = 62 ∧
    WellFormedDAG19 4 miniLegalAttnDAG20 = true ∧
    IsTopologicalDAG19 miniLegalAttnDAG20 = true ∧
    outIds.length = 4 ∧
    (∀ idx ∈ outIds, idx < miniLegalAttnDAG20.length) ∧
    checkDAGBoxesAndParamsBounded19 7 miniLegalAttnDAG20 = true ∧
    AllNodesInDomainBox19 miniLegalAttnDAG20 flatIn = true ∧
    (evalMultiArrayChecked19 miniLegalAttnDAG20 flatIn.toArray).isSome = true ∧
    outIds.map (fun idx => ((evalMulti19 miniLegalAttnDAG20 flatIn)[idx]?).getD 0) =
      flattenVecs20 (evalMultiHeadAttentionCompiledRef20 miniLegalAttnConfig20
        miniLegalExpSample20 (unflattenTokens20 2 2 flatIn)) := by
  have hValid : ValidMultiHeadAttnConfig20 miniLegalAttnConfig20 = true := by decide
  have hLen : miniLegalAttnDAG20.length = 62 := by decide
  have hBound7 : checkDAGBoxesAndParamsBounded19 7 miniLegalAttnDAG20 = true := by decide
  have hInBox : AllNodesInDomainBox19 miniLegalAttnDAG20 [2, 1, 1, 3] = true := by decide
  have hSampleSpec := concreteDecayingExpSample20_spec 4 2 (-4) (by decide) (by decide)
  have hMain := compileMultiHeadAttentionToDAG20_wellFormed_and_semantics
    miniLegalAttnConfig20 miniLegalExpSample20 1 (AttnBoxes20.uniform 64) [2, 1, 1, 3]
    hValid rfl hSampleSpec.1 hSampleSpec.2.2.1
  obtain ⟨outArr, hChkEq, _⟩ := hMain.2.2.2.2.2.2 hInBox
  refine ⟨hValid, hLen, hMain.1, hMain.2.1, hMain.2.2.1, hMain.2.2.2.1,
    hBound7, hInBox, ?_, hMain.2.2.2.2.1⟩
  change (evalMultiArrayChecked19 miniLegalAttnDAG20 ([2, 1, 1, 3] : List Int).toArray).isSome = true
  rw [hChkEq]
  rfl

end AttentionDAG20
