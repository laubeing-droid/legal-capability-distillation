import Spine19

namespace GroupB19
open LegalAnonymizer.Spec.DistillationBound
open Spine19

/-!
# Group B (`GroupB19`): Capacity, Rate-Distortion, Metric Entropy & Fidelity Bounds

All definitions and theorems in this module operate strictly within bare Lean 4.30.0 `Init`
plus `Closure18` and `Spine19`:
1. Combinatorial pigeonhole, `CutRepresentation19` signed/unsigned $2^{k \cdot b}$ bounds,
   pairwise $\varepsilon$-incompatibility fooling-set lower bounds, exact `↔` hypergraph
   covering characterization, 3-point Helly-failure counterexample, and dynamic receipt
   continuation $r$-bit floor (with 0-bit step-0 sufficiency witness).
2. Strictly discrete distributional Fano / excess-error weight floor, Top-$K$ sorted-fiber
   mass floor, scaled binary-trie Kraft inequality, and Kraft-Csiszar rate-distortion dual converse.
3. Three mandatory anti-misuse theorems and counterexamples (continuous differential entropy
   grid-scaling pathology vs discrete invariance; 2-point empirical power-law unidentifiability
   and $99.99\%$ skewed rare-authority-tail counterexample; refutation of universal constant
   compression ratio $\rho = p / q$).
4. Integer $L_\infty$-lattice ball packing lower bound, honest conditional error-propagation
   triangle bounds (`conditionalQuantizedPWLErrorPropagation19` and
   `sharedLowDimPWLConditionalFourTermBound19`) with explicit external realizability obligation
   `ExternalRealizabilityObligationsB19`, separable-additive spline XOR irreducible structural
   floor (`2 * S <= 4 * eps`, `separableAdditiveSplineXORFloor19`), genuinely constructive 1D
   uniform-grid quantized upper bound (`<= L * d + deltaQuant`, zero pre-supplied spline premise),
   constructive 2D cross-coordinate hinge interaction (`z_12 = max(0, x + y - 1)`, paying `+1`
   two-parent node and `+b` cutset bits to reduce XOR error to `0`), layerwise DAG error-budget
   to task-decision stability bridge, and 4-point XOR claim-offset affine non-realizability.
-/

/-! ## Section 1: Combinatorial Pigeonhole & $\varepsilon$-Loss Cutset Capacity Bounds -/

/-- Elementary finite injection bound (`Fin m -> Fin n` injective implies `m <= n`),
    proved directly in bare Lean 4.30.0 `Init` without external library imports. -/
theorem finiteInjectionBound19 {m n : Nat} (f : Fin m → Fin n)
    (hInj : ∀ i j : Fin m, f i = f j → i = j) : m ≤ n := by
  induction m generalizing n with
  | zero => exact Nat.zero_le n
  | succ m ih =>
    cases n with
    | zero => exact Fin.elim0 (f ⟨m, Nat.lt_succ_self m⟩)
    | succ n =>
      let up : Fin m → Fin (m + 1) := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let last : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
      let v : Fin m → Nat := fun i => (f (up i)).val
      let p : Nat := (f last).val
      have missing (i : Fin m) : v i ≠ p := by
        intro hEq
        have e : up i = last := hInj (up i) last (Fin.ext hEq)
        have hv : i.val = m := congrArg Fin.val e
        exact (Nat.ne_of_lt i.isLt) hv
      let shrink : Nat → Nat := fun t => if t < p then t else t - 1
      have bound (i : Fin m) : shrink (v i) < n := by
        have hi : v i < n + 1 := (f (up i)).isLt
        have hp : p < n + 1 := (f last).isLt
        have ne := missing i
        unfold shrink
        split <;> omega
      let g : Fin m → Fin n := fun i => ⟨shrink (v i), bound i⟩
      have gi : ∀ i j : Fin m, g i = g j → i = j := by
        intro i j hEq
        have eq : shrink (v i) = shrink (v j) := congrArg Fin.val hEq
        have ni := missing i
        have nj := missing j
        have ve : v i = v j := by
          unfold shrink at eq
          split at eq <;> split at eq <;> omega
        have e : up i = up j := hInj (up i) (up j) (Fin.ext ve)
        have hv : (up i).val = (up j).val := congrArg Fin.val e
        exact Fin.ext hv
      exact Nat.succ_le_succ (ih g gi)

/-- Finite pigeonhole collision theorem: any map `Fin m -> Fin n` with `n < m` collides. -/
theorem finitePigeonholeCollision19 {m n : Nat} (hLt : n < m) (f : Fin m → Fin n) :
    ∃ i j : Fin m, i ≠ j ∧ f i = f j := by
  classical
  by_cases h : ∃ i j : Fin m, i ≠ j ∧ f i = f j
  · exact h
  · have inj : ∀ i j : Fin m, f i = f j → i = j := by
      intro i j heq
      by_cases hij : i = j
      · exact hij
      · exact False.elim (h ⟨i, j, hij, heq⟩)
    have hle : m ≤ n := finiteInjectionBound19 f inj
    omega

private theorem zero_mul_nat (b : Nat) : 0 * b = 0 := by
  induction b with
  | zero => rfl
  | succ b ih => rw [Nat.mul_succ, ih]

private theorem lt_of_lt_eq_nat {a b c : Nat} (hLt : a < b) (hEq : b = c) : a < c := by
  subst hEq
  exact hLt

private theorem nat_mul_cast_int (a b : Nat) : ((a * b : Nat) : Int) = (a : Int) * (b : Int) := by
  induction b with
  | zero =>
    rw [show a * 0 = 0 by omega]
    change (0 : Int) = (a : Int) * 0
    rw [Int.mul_zero]
  | succ b ih =>
    have h1 : ((a * (b + 1) : Nat) : Int) = ((a * b : Nat) : Int) + (a : Int) := by
      rw [Nat.mul_succ]
      omega
    have h2 : (a : Int) * ((b + 1 : Nat) : Int) = (a : Int) * (b : Int) + (a : Int) := by
      have hb : ((b + 1 : Nat) : Int) = (b : Int) + 1 := by omega
      rw [hb, Int.mul_add, Int.mul_one]
    rw [h1, ih, h2]

private theorem pow2_pos (n : Nat) : 0 < 2 ^ n :=
  Nat.pow_pos (by decide : 0 < 2)

private theorem pow2_add (u v : Nat) : 2 ^ (u + v) = 2 ^ u * 2 ^ v := by
  induction v with
  | zero =>
    rw [show u + 0 = u by omega, Nat.pow_zero, Nat.mul_one]
  | succ v ih =>
    rw [show u + (v + 1) = (u + v) + 1 by omega, Nat.pow_succ, ih, Nat.pow_succ, Nat.mul_assoc]

private theorem pow2_strict_mono {j r : Nat} (h : j < r) : 2 ^ j < 2 ^ r := by
  have hle : 2 ^ (j + 1) ≤ 2 ^ r :=
    Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
  have hpos : 0 < 2 ^ j := pow2_pos j
  rw [Nat.pow_succ] at hle
  omega

private theorem int_pow2_add (u v : Nat) :
    ((2 ^ u : Nat) : Int) * ((2 ^ v : Nat) : Int) = ((2 ^ (u + v) : Nat) : Int) := by
  induction v with
  | zero =>
    rw [Nat.pow_zero, show u + 0 = u by omega]
    change ((2 ^ u : Nat) : Int) * 1 = ((2 ^ u : Nat) : Int)
    rw [Int.mul_one]
  | succ v ih =>
    have h1 : ((2 ^ (v + 1) : Nat) : Int) = ((2 ^ v : Nat) : Int) * 2 := by
      rw [Nat.pow_succ]
      omega
    have h2 : ((2 ^ (u + (v + 1)) : Nat) : Int) = ((2 ^ (u + v) : Nat) : Int) * 2 := by
      rw [show u + (v + 1) = (u + v) + 1 by omega, Nat.pow_succ]
      omega
    rw [h1, h2, ← Int.mul_assoc, ih]

/-- General `b`-bit integer interval `[lo, lo + 2^b)` covering both signed (`lo = bitLo19 b`)
    and unsigned (`lo = 0`) quantized coordinates. -/
def coordInOffsetRange19 (lo : Int) (b : Nat) (x : Int) : Bool :=
  decide (lo ≤ x ∧ x < lo + ((2 ^ b : Nat) : Int))

/-- Unsigned `b`-bit range check `[0, 2^b)` for `CutRepresentation19`. -/
def inUnsignedBitRange19 (c : CutRepresentation19) : Bool :=
  decide (c.coords.length = c.dim) && c.coords.all (coordInOffsetRange19 0 c.bitWidth)

/-- Mixed-radix base-`2^b` integer coordinate list encoder into `Nat`. -/
def packCoordsOffset19 (lo : Int) (b : Nat) : List Int → Nat
  | [] => 0
  | x :: xs => (x - lo).toNat + (2 ^ b) * packCoordsOffset19 lo b xs

private theorem coordInBitRange_to_offset {b : Nat} {x : Int}
    (h : coordInBitRange19 b x = true) :
    coordInOffsetRange19 (bitLo19 b) b x = true := by
  simp only [coordInBitRange19, decide_eq_true_eq] at h
  have hspan := bitSpan19_eq b
  simp only [coordInOffsetRange19, decide_eq_true_eq]
  omega

private theorem all_coordInBitRange_to_offset (b : Nat) (xs : List Int)
    (h : xs.all (coordInBitRange19 b) = true) :
    xs.all (coordInOffsetRange19 (bitLo19 b) b) = true :=
  List.all_eq_true.mpr (fun x hx => coordInBitRange_to_offset (List.all_eq_true.mp h x hx))

/-- Mixed-radix range bound: `k` coordinates in `[lo, lo + 2^b)` pack strictly below `2^(k * b)`. -/
theorem packCoordsOffset19_lt (lo : Int) (b : Nat) (xs : List Int)
    (hAll : xs.all (coordInOffsetRange19 lo b) = true) :
    packCoordsOffset19 lo b xs < 2 ^ (xs.length * b) := by
  induction xs with
  | nil =>
    simp only [packCoordsOffset19, List.length_nil]
    rw [show 0 * b = 0 by omega, Nat.pow_zero]
    omega
  | cons x xs ih =>
    have hx : coordInOffsetRange19 lo b x = true :=
      List.all_eq_true.mp hAll x (by simp)
    have hxs : xs.all (coordInOffsetRange19 lo b) = true :=
      List.all_eq_true.mpr (fun u hu => List.all_eq_true.mp hAll u (by simp [hu]))
    simp only [coordInOffsetRange19, decide_eq_true_eq] at hx
    have hRem : (x - lo).toNat < 2 ^ b := by omega
    have hTail : packCoordsOffset19 lo b xs < 2 ^ (xs.length * b) := ih hxs
    have hStep1 : (x - lo).toNat + (2 ^ b) * packCoordsOffset19 lo b xs <
        (2 ^ b) * (packCoordsOffset19 lo b xs + 1) := by
      rw [Nat.mul_add, Nat.mul_one]
      omega
    have hStep2 : (2 ^ b) * (packCoordsOffset19 lo b xs + 1) ≤
        (2 ^ b) * (2 ^ (xs.length * b)) :=
      Nat.mul_le_mul_left (2 ^ b) (by omega)
    have hPow : (2 ^ b) * (2 ^ (xs.length * b)) = 2 ^ ((x :: xs).length * b) := by
      rw [← pow2_add, List.length_cons, Nat.succ_mul]
      exact congrArg (fun t => 2 ^ t) (by omega)
    simp only [packCoordsOffset19]
    omega

/-- Mixed-radix injectivity on equal-length `[lo, lo + 2^b)` coordinate lists. -/
theorem packCoordsOffset19_inj (lo : Int) (b : Nat) :
    ∀ (xs ys : List Int),
      xs.length = ys.length →
      xs.all (coordInOffsetRange19 lo b) = true →
      ys.all (coordInOffsetRange19 lo b) = true →
      packCoordsOffset19 lo b xs = packCoordsOffset19 lo b ys →
      xs = ys
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, hLen, _, _, _ => by simp at hLen
  | _ :: _, [], hLen, _, _, _ => by simp at hLen
  | x :: xs, y :: ys, hLen, hX, hY, hEq => by
    simp only [List.length_cons] at hLen
    have hx : coordInOffsetRange19 lo b x = true :=
      List.all_eq_true.mp hX x (by simp)
    have hy : coordInOffsetRange19 lo b y = true :=
      List.all_eq_true.mp hY y (by simp)
    simp only [coordInOffsetRange19, decide_eq_true_eq] at hx hy
    have hrx : (x - lo).toNat < 2 ^ b := by omega
    have hry : (y - lo).toNat < 2 ^ b := by omega
    simp only [packCoordsOffset19] at hEq
    have hTailEq : packCoordsOffset19 lo b xs = packCoordsOffset19 lo b ys := by
      by_cases hlt : packCoordsOffset19 lo b xs < packCoordsOffset19 lo b ys
      · have hm := Nat.mul_le_mul_left (2 ^ b)
          (show packCoordsOffset19 lo b xs + 1 ≤ packCoordsOffset19 lo b ys by omega)
        rw [Nat.mul_add, Nat.mul_one] at hm
        omega
      · by_cases hgt : packCoordsOffset19 lo b ys < packCoordsOffset19 lo b xs
        · have hm := Nat.mul_le_mul_left (2 ^ b)
            (show packCoordsOffset19 lo b ys + 1 ≤ packCoordsOffset19 lo b xs by omega)
          rw [Nat.mul_add, Nat.mul_one] at hm
          omega
        · omega
    have hRemEq : (x - lo).toNat = (y - lo).toNat := by
      rw [hTailEq] at hEq
      omega
    have hxRecover : lo + (((x - lo).toNat : Nat) : Int) = x := by omega
    have hyRecover : lo + (((y - lo).toNat : Nat) : Int) = y := by omega
    rw [hRemEq] at hxRecover
    have hHeadEq : x = y := by omega
    have hXsAll : xs.all (coordInOffsetRange19 lo b) = true :=
      List.all_eq_true.mpr (fun u hu => List.all_eq_true.mp hX u (by simp [hu]))
    have hYsAll : ys.all (coordInOffsetRange19 lo b) = true :=
      List.all_eq_true.mpr (fun v hv => List.all_eq_true.mp hY v (by simp [hv]))
    have hRestEq : xs = ys :=
      packCoordsOffset19_inj lo b xs ys (by omega) hXsAll hYsAll hTailEq
    rw [hHeadEq, hRestEq]

private theorem cutRep_eq_of_parts {c1 c2 : CutRepresentation19}
    (hDim : c1.dim = c2.dim) (hBw : c1.bitWidth = c2.bitWidth) (hCoords : c1.coords = c2.coords) :
    c1 = c2 := by
  cases c1 with
  | mk d1 b1 xs1 =>
    cases c2 with
    | mk d2 b2 xs2 =>
      simp only at hDim hBw hCoords
      subst hDim; subst hBw; subst hCoords
      rfl

/-- Signed `CutRepresentation19` cardinality bound: any `M` pairwise-distinct `k`-dimensional
    signed `b`-bit `CutRepresentation19` codes satisfy `M <= 2^(k * b)`. -/
theorem cutRepSignedCardinalityBound19 (k b M : Nat)
    (codes : Fin M → CutRepresentation19)
    (hValid : ∀ i : Fin M,
      (codes i).dim = k ∧ (codes i).bitWidth = b ∧ inBitRange19 (codes i) = true)
    (hDistinct : ∀ i j : Fin M, i ≠ j → codes i ≠ codes j) :
    M ≤ 2 ^ (k * b) := by
  have hLen : ∀ i : Fin M, (codes i).coords.length = k := by
    intro i
    obtain ⟨hd, _, hok⟩ := hValid i
    simp only [inBitRange19, Bool.and_eq_true, decide_eq_true_eq] at hok
    omega
  have hOff : ∀ i : Fin M, (codes i).coords.all (coordInOffsetRange19 (bitLo19 b) b) = true := by
    intro i
    obtain ⟨_, hb, hok⟩ := hValid i
    simp only [inBitRange19, Bool.and_eq_true] at hok
    rw [hb] at hok
    exact all_coordInBitRange_to_offset b (codes i).coords hok.2
  let f : Fin M → Fin (2 ^ (k * b)) := fun i =>
    ⟨packCoordsOffset19 (bitLo19 b) b (codes i).coords, by
      have hlt := packCoordsOffset19_lt (bitLo19 b) b (codes i).coords (hOff i)
      rw [hLen i] at hlt
      exact hlt⟩
  apply finiteInjectionBound19 f
  intro i j hfeq
  by_cases hij : i = j
  · exact hij
  · have hValEq : packCoordsOffset19 (bitLo19 b) b (codes i).coords =
        packCoordsOffset19 (bitLo19 b) b (codes j).coords :=
      congrArg Fin.val hfeq
    have hCoordsEq : (codes i).coords = (codes j).coords :=
      packCoordsOffset19_inj (bitLo19 b) b (codes i).coords (codes j).coords
        (by rw [hLen i, hLen j]) (hOff i) (hOff j) hValEq
    have hCodeEq : codes i = codes j :=
      cutRep_eq_of_parts
        (by rw [(hValid i).1, (hValid j).1])
        (by rw [(hValid i).2.1, (hValid j).2.1])
        hCoordsEq
    exact False.elim (hDistinct i j hij hCodeEq)

/-- Unsigned `CutRepresentation19` cardinality bound: any `M` pairwise-distinct `k`-dimensional
    unsigned `b`-bit `CutRepresentation19` codes satisfy `M <= 2^(k * b)`. -/
theorem cutRepUnsignedCardinalityBound19 (k b M : Nat)
    (codes : Fin M → CutRepresentation19)
    (hValid : ∀ i : Fin M,
      (codes i).dim = k ∧ (codes i).bitWidth = b ∧ inUnsignedBitRange19 (codes i) = true)
    (hDistinct : ∀ i j : Fin M, i ≠ j → codes i ≠ codes j) :
    M ≤ 2 ^ (k * b) := by
  have hLen : ∀ i : Fin M, (codes i).coords.length = k := by
    intro i
    obtain ⟨hd, _, hok⟩ := hValid i
    simp only [inUnsignedBitRange19, Bool.and_eq_true, decide_eq_true_eq] at hok
    omega
  have hOff : ∀ i : Fin M, (codes i).coords.all (coordInOffsetRange19 0 b) = true := by
    intro i
    obtain ⟨_, hb, hok⟩ := hValid i
    simp only [inUnsignedBitRange19, Bool.and_eq_true] at hok
    rw [hb] at hok
    exact hok.2
  let f : Fin M → Fin (2 ^ (k * b)) := fun i =>
    ⟨packCoordsOffset19 0 b (codes i).coords, by
      have hlt := packCoordsOffset19_lt 0 b (codes i).coords (hOff i)
      rw [hLen i] at hlt
      exact hlt⟩
  apply finiteInjectionBound19 f
  intro i j hfeq
  by_cases hij : i = j
  · exact hij
  · have hValEq : packCoordsOffset19 0 b (codes i).coords =
        packCoordsOffset19 0 b (codes j).coords :=
      congrArg Fin.val hfeq
    have hCoordsEq : (codes i).coords = (codes j).coords :=
      packCoordsOffset19_inj 0 b (codes i).coords (codes j).coords
        (by rw [hLen i, hLen j]) (hOff i) (hOff j) hValEq
    have hCodeEq : codes i = codes j :=
      cutRep_eq_of_parts
        (by rw [(hValid i).1, (hValid j).1])
        (by rw [(hValid i).2.1, (hValid j).2.1])
        hCoordsEq
    exact False.elim (hDistinct i j hij hCodeEq)

/-- Necessary condition theorem (Fooling-set / Pairwise $\varepsilon$-incompatibility lower bound):
    if `M` admissible inputs in the same side-channel fiber are pairwise $\varepsilon$-incompatible
    under task loss `loss`, then ANY encoder-decoder factorization through `CutRepresentation19`
    of bit capacity `C_cut = k * b` achieving worst-case loss `<= eps` satisfies `M <= 2^(k * b)`. -/
theorem foolingSetCutsetLowerBound19 {X Side Action : Type}
    (admissible : X → Prop) (side : X → Side)
    (loss : X → Action → Int) (eps : Int)
    (k b M : Nat) (enc : X → CutRepresentation19)
    (dec : Side → CutRepresentation19 → Action)
    (w : Fin M → X)
    (hAdm : ∀ i : Fin M, admissible (w i))
    (hSameSide : ∀ i j : Fin M, side (w i) = side (w j))
    (hRepRange : ∀ x : X, admissible x →
      (enc x).dim = k ∧ (enc x).bitWidth = b ∧ inBitRange19 (enc x) = true)
    (hAchieves : ∀ x : X, admissible x → loss x (dec (side x) (enc x)) ≤ eps)
    (hIncompat : ∀ i j : Fin M, i ≠ j →
      ¬ ∃ a : Action, loss (w i) a ≤ eps ∧ loss (w j) a ≤ eps) :
    M ≤ 2 ^ (k * b) := by
  apply cutRepSignedCardinalityBound19 k b M (fun i => enc (w i))
  · intro i
    exact hRepRange (w i) (hAdm i)
  · intro i j hij hSameCode
    have h1 : loss (w i) (dec (side (w i)) (enc (w i))) ≤ eps :=
      hAchieves (w i) (hAdm i)
    have h2 : loss (w j) (dec (side (w j)) (enc (w j))) ≤ eps :=
      hAchieves (w j) (hAdm j)
    rw [hSameSide i j, hSameCode] at h1
    exact hIncompat i j hij ⟨dec (side (w j)) (enc (w j)), h1, h2⟩

/-- Logarithmic bit-capacity corollary of `foolingSetCutsetLowerBound19`. -/
theorem foolingSetBitFloor19 {X Side Action : Type}
    (admissible : X → Prop) (side : X → Side)
    (loss : X → Action → Int) (eps : Int)
    (k b M r : Nat) (enc : X → CutRepresentation19)
    (dec : Side → CutRepresentation19 → Action)
    (w : Fin M → X)
    (hAdm : ∀ i : Fin M, admissible (w i))
    (hSameSide : ∀ i j : Fin M, side (w i) = side (w j))
    (hRepRange : ∀ x : X, admissible x →
      (enc x).dim = k ∧ (enc x).bitWidth = b ∧ inBitRange19 (enc x) = true)
    (hAchieves : ∀ x : X, admissible x → loss x (dec (side x) (enc x)) ≤ eps)
    (hIncompat : ∀ i j : Fin M, i ≠ j →
      ¬ ∃ a : Action, loss (w i) a ≤ eps ∧ loss (w j) a ≤ eps)
    (hBracket : ∀ j : Nat, j < r → 2 ^ j < M) :
    M ≤ 2 ^ (k * b) ∧ r ≤ k * b := by
  have hCap := foolingSetCutsetLowerBound19 admissible side loss eps k b M enc dec w
    hAdm hSameSide hRepRange hAchieves hIncompat
  exact ⟨hCap, Capacity.bitFloor hCap hBracket⟩

/-- Exact `↔` covering characterization: excess $\varepsilon$-loss realizability through an
    `N`-state cutset holds if and only if the admissible domain admits an `N`-cover of
    $\varepsilon$-compatible task fibers. -/
theorem cutsetRealizableIffCompatibleCover19 {X Action : Type}
    (admissible : X → Prop) (loss : X → Action → Int) (optLoss : X → Int)
    (eps : Int) (N : Nat) (defaultAction : Action) :
    (∃ (enc : X → Fin N) (dec : Fin N → Action),
      ∀ x : X, admissible x → loss x (dec (enc x)) ≤ optLoss x + eps) ↔
    (∃ (coverIdx : X → Fin N),
      ∀ c : Fin N, (∃ x : X, admissible x ∧ coverIdx x = c) →
        ∃ a : Action, ∀ x : X, admissible x → coverIdx x = c → loss x a ≤ optLoss x + eps) := by
  constructor
  · rintro ⟨enc, dec, hFit⟩
    refine ⟨enc, ?_⟩
    intro c _hex
    refine ⟨dec c, ?_⟩
    intro x hx hEq
    rw [← hEq]
    exact hFit x hx
  · rintro ⟨coverIdx, hCover⟩
    classical
    refine ⟨coverIdx, fun c =>
      if h : ∃ x : X, admissible x ∧ coverIdx x = c
      then Classical.choose (hCover c h)
      else defaultAction, ?_⟩
    intro x hx
    have hex : ∃ y : X, admissible y ∧ coverIdx y = coverIdx x := ⟨x, hx, rfl⟩
    simp only [dif_pos hex]
    exact Classical.choose_spec (hCover (coverIdx x) hex) x hx rfl

/-- Task loss for the 3-point Helly-failure counterexample on `Fin 3`:
    case `i` forbids action `i` (loss `1`) and permits the other two actions (loss `0`). -/
def hellyThreePointLoss19 (i a : Fin 3) : Int :=
  if i.val = a.val then 1 else 0

/-- 3-point Helly-failure counterexample:
    (1) every pair `(i, j)` in `Fin 3` shares a zero-loss action (pairwise $0$-compatible);
    (2) hence every pairwise $0$-incompatible fooling set has cardinality `M <= 1` ($0$-bit floor);
    (3) yet 3-way compatibility fails, so NO $1$-state ($0$-bit, `Fin (2^0)`) cutset achieves loss `<= 0`;
    (4) while an explicit $2$-state ($1$-bit, `Fin (2^1)`) cutset achieves loss `<= 0` everywhere. -/
theorem hellyThreePointGapCounterexample19 :
    (∀ i j : Fin 3, ∃ a : Fin 3, hellyThreePointLoss19 i a ≤ 0 ∧ hellyThreePointLoss19 j a ≤ 0) ∧
    (∀ (M : Nat) (w : Fin M → Fin 3),
      (∀ u v : Fin M, u ≠ v →
        ¬ ∃ a : Fin 3, hellyThreePointLoss19 (w u) a ≤ 0 ∧ hellyThreePointLoss19 (w v) a ≤ 0) →
      M ≤ 1) ∧
    (¬ ∃ (enc : Fin 3 → Fin (2 ^ 0)) (dec : Fin (2 ^ 0) → Fin 3),
      ∀ i : Fin 3, hellyThreePointLoss19 i (dec (enc i)) ≤ 0) ∧
    (∃ (enc : Fin 3 → Fin (2 ^ 1)) (dec : Fin (2 ^ 1) → Fin 3),
      ∀ i : Fin 3, hellyThreePointLoss19 i (dec (enc i)) ≤ 0) := by
  have hPair : ∀ i j : Fin 3,
      ∃ a : Fin 3, hellyThreePointLoss19 i a ≤ 0 ∧ hellyThreePointLoss19 j a ≤ 0 := by
    intro i j
    by_cases h0 : i.val ≠ 0 ∧ j.val ≠ 0
    · refine ⟨⟨0, by omega⟩, ?_, ?_⟩
      · unfold hellyThreePointLoss19; rw [if_neg h0.1]; omega
      · unfold hellyThreePointLoss19; rw [if_neg h0.2]; omega
    · by_cases h1 : i.val ≠ 1 ∧ j.val ≠ 1
      · refine ⟨⟨1, by omega⟩, ?_, ?_⟩
        · unfold hellyThreePointLoss19; rw [if_neg h1.1]; omega
        · unfold hellyThreePointLoss19; rw [if_neg h1.2]; omega
      · have hi : i.val < 3 := i.isLt
        have hj : j.val < 3 := j.isLt
        have h2a : i.val ≠ 2 := by omega
        have h2b : j.val ≠ 2 := by omega
        refine ⟨⟨2, by omega⟩, ?_, ?_⟩
        · unfold hellyThreePointLoss19; rw [if_neg h2a]; omega
        · unfold hellyThreePointLoss19; rw [if_neg h2b]; omega
  refine ⟨hPair, ?_, ?_, ?_⟩
  · intro M w hDisj
    by_cases h2 : 2 ≤ M
    · let u0 : Fin M := ⟨0, by omega⟩
      let u1 : Fin M := ⟨1, by omega⟩
      have hne : u0 ≠ u1 := by
        intro heq
        have hv : (0 : Nat) = 1 := congrArg Fin.val heq
        omega
      exact False.elim (hDisj u0 u1 hne (hPair (w u0) (w u1)))
    · omega
  · rintro ⟨enc, dec, hFit⟩
    let c0 : Fin (2 ^ 0) := ⟨0, by rw [Nat.pow_zero]; omega⟩
    let a0 : Fin 3 := dec c0
    have hEncEq : enc a0 = c0 := by
      apply Fin.ext
      have hlt : (enc a0).val < 1 := lt_of_lt_eq_nat (enc a0).isLt (Nat.pow_zero 2)
      have hc0 : c0.val = 0 := rfl
      omega
    have hBad := hFit a0
    rw [hEncEq] at hBad
    change hellyThreePointLoss19 a0 a0 ≤ 0 at hBad
    unfold hellyThreePointLoss19 at hBad
    rw [if_pos rfl] at hBad
    omega
  · refine ⟨fun i => if i.val = 2 then ⟨1, by decide⟩ else ⟨0, by decide⟩,
            fun c => if c.val = 0 then ⟨2, by decide⟩ else ⟨0, by decide⟩, ?_⟩
    intro i
    dsimp only
    by_cases h2 : i.val = 2
    · rw [if_pos h2]
      change hellyThreePointLoss19 i ⟨0, by decide⟩ ≤ 0
      unfold hellyThreePointLoss19
      have hne0 : i.val ≠ 0 := by omega
      rw [if_neg hne0]
      exact Int.le_refl 0
    · rw [if_neg h2]
      change hellyThreePointLoss19 i ⟨2, by decide⟩ ≤ 0
      unfold hellyThreePointLoss19
      rw [if_neg h2]
      exact Int.le_refl 0

/-- Binary vector encoder `(Fin n -> Bool) -> Nat` below `2^n`. -/
def encodeBits19 : (n : Nat) → (Fin n → Bool) → Nat
  | 0, _ => 0
  | k + 1, v =>
    (if v ⟨0, by omega⟩ then 1 else 0) + 2 * encodeBits19 k (fun i => v ⟨i.val + 1, by omega⟩)

/-- Binary vector decoder `Nat -> (Fin n -> Bool)`. -/
def decodeBits19 : (n : Nat) → Nat → (Fin n → Bool)
  | 0, _, i => Fin.elim0 i
  | _ + 1, m, ⟨0, _⟩ => decide (m % 2 = 1)
  | k + 1, m, ⟨j + 1, _⟩ => decodeBits19 k (m / 2) ⟨j, by omega⟩

private theorem encodeBits19_congr :
    ∀ (n : Nat) (u v : Fin n → Bool), (∀ i : Fin n, u i = v i) → encodeBits19 n u = encodeBits19 n v
  | 0, _, _, _ => rfl
  | k + 1, u, v, hEq => by
    simp only [encodeBits19]
    rw [hEq ⟨0, by omega⟩]
    have hTail : encodeBits19 k (fun i => u ⟨i.val + 1, by omega⟩) =
        encodeBits19 k (fun i => v ⟨i.val + 1, by omega⟩) :=
      encodeBits19_congr k _ _ (fun i => hEq ⟨i.val + 1, by omega⟩)
    rw [hTail]

private theorem encodeBits19_decodeBits19 :
    ∀ (n : Nat) (m : Nat), m < 2 ^ n → encodeBits19 n (decodeBits19 n m) = m
  | 0, m, hm => by
    rw [Nat.pow_zero] at hm
    simp only [encodeBits19]
    omega
  | k + 1, m, hm => by
    rw [Nat.pow_succ] at hm
    simp only [encodeBits19]
    have hHead : (if decodeBits19 (k + 1) m ⟨0, by omega⟩ then 1 else 0) = m % 2 := by
      simp only [decodeBits19]
      by_cases hOdd : m % 2 = 1
      · simp [hOdd]
      · simp [hOdd]; omega
    have hShift : encodeBits19 k (fun i => decodeBits19 (k + 1) m ⟨i.val + 1, by omega⟩) =
        encodeBits19 k (decodeBits19 k (m / 2)) := by
      apply encodeBits19_congr k
      intro i
      simp only [decodeBits19]
    have hRec : encodeBits19 k (decodeBits19 k (m / 2)) = m / 2 :=
      encodeBits19_decodeBits19 k (m / 2) (by omega)
    rw [hHead, hShift, hRec]
    omega

/-- Dynamic receipt continuation lower bound: `2^r` legal cases share an identical step-0 optimal
    action (`step0Opt`), so step-0 alone is 0-bit realizable (`Fin (2^0)`), yet answering an
    unknown step-1 external receipt `Fin r` through a `CutRepresentation19` of dimension `k`
    and bitwidth `b` forces `2^r <= 2^(k*b)` and `r <= k*b`. -/
theorem dynamicReceiptContinuationBitFloor19 {X : Type}
    (r k b : Nat) (embed : (Fin r → Bool) → X)
    (step0Opt : X → Bool) (hStep0Const : ∀ u v : Fin r → Bool, step0Opt (embed u) = step0Opt (embed v))
    (enc0 : X → CutRepresentation19)
    (dec1 : CutRepresentation19 → Fin r → Bool)
    (hRange : ∀ v : Fin r → Bool,
      (enc0 (embed v)).dim = k ∧ (enc0 (embed v)).bitWidth = b ∧ inBitRange19 (enc0 (embed v)) = true)
    (hGoal : ∀ (v : Fin r → Bool) (receipt : Fin r),
      dec1 (enc0 (embed v)) receipt = v receipt) :
    (∃ (encStep0 : X → Fin (2 ^ 0)) (decStep0 : Fin (2 ^ 0) → Bool),
      ∀ v : Fin r → Bool, decStep0 (encStep0 (embed v)) = step0Opt (embed v)) ∧
    2 ^ r ≤ 2 ^ (k * b) ∧ r ≤ k * b := by
  have hStep0ZeroBit :
      ∃ (encStep0 : X → Fin (2 ^ 0)) (decStep0 : Fin (2 ^ 0) → Bool),
        ∀ v : Fin r → Bool, decStep0 (encStep0 (embed v)) = step0Opt (embed v) := by
    let v0 : Fin r → Bool := fun _ => false
    refine ⟨fun _ => ⟨0, by decide⟩, fun _ => step0Opt (embed v0), ?_⟩
    intro v
    exact hStep0Const v0 v
  have hCap : 2 ^ r ≤ 2 ^ (k * b) := by
    apply cutRepSignedCardinalityBound19 k b (2 ^ r) (fun idx => enc0 (embed (decodeBits19 r idx.val)))
    · intro idx
      exact hRange (decodeBits19 r idx.val)
    · intro idx1 idx2 hne hSameCode
      have hPointwise : ∀ q : Fin r,
          decodeBits19 r idx1.val q = decodeBits19 r idx2.val q := by
        intro q
        rw [← hGoal (decodeBits19 r idx1.val) q, ← hGoal (decodeBits19 r idx2.val) q, hSameCode]
      have hEncEq := encodeBits19_congr r _ _ hPointwise
      rw [encodeBits19_decodeBits19 r idx1.val idx1.isLt,
          encodeBits19_decodeBits19 r idx2.val idx2.isLt] at hEncEq
      exact hne (Fin.ext hEncEq)
  exact ⟨hStep0ZeroBit, hCap, Capacity.bitFloor hCap (fun _ hj => pow2_strict_mono hj)⟩

/-! ## Section 2: Strictly Discrete Fano / Tail-Mass Lower Bound & Prefix-Free Kraft / Csiszar Converse -/

/-- Total natural-number sum of `f` over a finite list `xs`. -/
def natSumList19 {α : Type} (xs : List α) (f : α → Nat) : Nat :=
  match xs with
  | [] => 0
  | x :: rest => f x + natSumList19 rest f

/-- Total integer sum of `f` over a finite list `xs`. -/
def intSumList19 {α : Type} (xs : List α) (f : α → Int) : Int :=
  match xs with
  | [] => 0
  | x :: rest => f x + intSumList19 rest f

/-- Total natural-number sum of `f` over `Fin M`. -/
def natSumFin19 : (M : Nat) → (Fin M → Nat) → Nat
  | 0, _ => 0
  | m + 1, f => natSumFin19 m (fun i => f ⟨i.val, by omega⟩) + f ⟨m, by omega⟩

/-- Total integer sum of `f` over `Fin M`. -/
def intSumFin19 : (M : Nat) → (Fin M → Int) → Int
  | 0, _ => 0
  | m + 1, f => intSumFin19 m (fun i => f ⟨i.val, by omega⟩) + f ⟨m, by omega⟩

private theorem natSumList19_add {α : Type} (xs : List α) (f g : α → Nat) :
    natSumList19 xs (fun x => f x + g x) = natSumList19 xs f + natSumList19 xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [natSumList19, ih]
    omega

private theorem natSumList19_le {α : Type} (xs : List α) (f g : α → Nat)
    (h : ∀ x ∈ xs, f x ≤ g x) : natSumList19 xs f ≤ natSumList19 xs g := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x rest ih =>
    have hx := h x (by simp)
    have hrest := ih (fun u hu => h u (by simp [hu]))
    simp only [natSumList19]
    omega

private theorem natSumFin19_zero :
    ∀ (M : Nat) (f : Fin M → Nat), (∀ i : Fin M, f i = 0) → natSumFin19 M f = 0
  | 0, _, _ => rfl
  | m + 1, f, hf => by
    simp only [natSumFin19]
    rw [natSumFin19_zero m _ (fun i => hf ⟨i.val, by omega⟩), hf ⟨m, by omega⟩]

private theorem natSumFin19_add :
    ∀ (M : Nat) (f g : Fin M → Nat),
      natSumFin19 M (fun i => f i + g i) = natSumFin19 M f + natSumFin19 M g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [natSumFin19]
    rw [natSumFin19_add m]
    omega

private theorem natSumFin19_const_le :
    ∀ (M : Nat) (f : Fin M → Nat) (cap : Nat),
      (∀ i : Fin M, f i ≤ cap) → natSumFin19 M f ≤ M * cap
  | 0, _, _, _ => by simp [natSumFin19]
  | m + 1, f, cap, hCap => by
    simp only [natSumFin19]
    have hPrev := natSumFin19_const_le m (fun i => f ⟨i.val, by omega⟩) cap
      (fun i => hCap ⟨i.val, by omega⟩)
    have hLast := hCap ⟨m, by omega⟩
    rw [Nat.succ_mul]
    omega

private theorem natSumFin19_indicator :
    ∀ (M : Nat) (target : Fin M) (val : Nat),
      natSumFin19 M (fun c => if target.val = c.val then val else 0) = val
  | 0, target, _ => Fin.elim0 target
  | m + 1, target, val => by
    simp only [natSumFin19]
    by_cases hLast : target.val = m
    · rw [if_pos hLast]
      have hZero : natSumFin19 m (fun i => if target.val = i.val then val else 0) = 0 := by
        apply natSumFin19_zero m
        intro i
        have hne : target.val ≠ i.val := by have := i.isLt; omega
        exact if_neg hne
      rw [hZero]
      omega
    · rw [if_neg hLast]
      let tPrev : Fin m := ⟨target.val, by have := target.isLt; omega⟩
      have hRec := natSumFin19_indicator m tPrev val
      change natSumFin19 m (fun i => if tPrev.val = i.val then val else 0) + 0 = val
      rw [hRec]
      omega

private theorem natSumList19_swap_fin {α : Type} (xs : List α) (M : Nat) (g : α → Fin M → Nat) :
    natSumList19 xs (fun x => natSumFin19 M (g x)) =
      natSumFin19 M (fun c => natSumList19 xs (fun x => g x c)) := by
  induction xs with
  | nil =>
    simp only [natSumList19]
    exact (natSumFin19_zero M _ (fun _ => rfl)).symm
  | cons x rest ih =>
    simp only [natSumList19, ih]
    exact (natSumFin19_add M (g x) (fun c => natSumList19 rest (fun y => g y c))).symm

/-- Total discrete weight of a finite sample list. -/
def totalWeight19 {Sample : Type} (samples : List Sample) (w : Sample → Nat) : Nat :=
  natSumList19 samples w

/-- Excess-error weight: total discrete weight of samples where `loss x (dec (enc x)) > eps`. -/
def errWeight19 {Sample Action : Type} (samples : List Sample) (w : Sample → Nat)
    (loss : Sample → Action → Int) (eps : Int) {K : Nat}
    (enc : Sample → Fin K) (dec : Fin K → Action) : Nat :=
  natSumList19 samples (fun x => if loss x (dec (enc x)) ≤ eps then 0 else w x)

/-- $\varepsilon$-compatible weight covered inside code cell `c : Fin K`. -/
def cellCoveredWeight19 {Sample Action : Type} (samples : List Sample) (w : Sample → Nat)
    (loss : Sample → Action → Int) (eps : Int) {K : Nat}
    (enc : Sample → Fin K) (dec : Fin K → Action) (c : Fin K) : Nat :=
  natSumList19 samples (fun x => if (enc x).val = c.val ∧ loss x (dec (enc x)) ≤ eps then w x else 0)

/-- $\varepsilon$-ball weight covered by a single candidate action `a`. -/
def ballWeight19 {Sample Action : Type} (samples : List Sample) (w : Sample → Nat)
    (loss : Sample → Action → Int) (eps : Int) (a : Action) : Nat :=
  natSumList19 samples (fun x => if loss x a ≤ eps then w x else 0)

/-- Exact discrete probability-mass conservation across error event and `K` cutset code cells. -/
theorem discreteFanoCellPartition19 {Sample Action : Type}
    (samples : List Sample) (w : Sample → Nat)
    (loss : Sample → Action → Int) (eps : Int) {K : Nat}
    (enc : Sample → Fin K) (dec : Fin K → Action) :
    totalWeight19 samples w =
      errWeight19 samples w loss eps enc dec +
      natSumFin19 K (cellCoveredWeight19 samples w loss eps enc dec) := by
  unfold totalWeight19 errWeight19 cellCoveredWeight19
  rw [← natSumList19_swap_fin, ← natSumList19_add]
  induction samples with
  | nil => rfl
  | cons x rest ih =>
    simp only [natSumList19]
    rw [ih]
    by_cases hOk : loss x (dec (enc x)) ≤ eps
    · rw [if_pos hOk]
      have hSimp : natSumFin19 K (fun c =>
          if (enc x).val = c.val ∧ loss x (dec (enc x)) ≤ eps then w x else 0) =
          natSumFin19 K (fun c => if (enc x).val = c.val then w x else 0) := by
        have hFun : (fun c : Fin K =>
            if (enc x).val = c.val ∧ loss x (dec (enc x)) ≤ eps then w x else 0) =
            (fun c : Fin K => if (enc x).val = c.val then w x else 0) := by
          funext c
          by_cases hc : (enc x).val = c.val
          · simp [hc, hOk]
          · simp [hc]
        rw [hFun]
      rw [hSimp, natSumFin19_indicator K (enc x) (w x)]
      omega
    · rw [if_neg hOk]
      have hZero : natSumFin19 K (fun c =>
          if (enc x).val = c.val ∧ loss x (dec (enc x)) ≤ eps then w x else 0) = 0 := by
        apply natSumFin19_zero K
        intro c
        simp [hOk]
      rw [hZero]
      omega

/-- Discrete Fano / excess-error weight floor (strictly discrete finite-support formulation):
    over arbitrary discrete sample weights `w : Sample -> Nat`, if every action's $\varepsilon$-ball
    covers weight at most `Wmax` and `K <= 2^Ccut`, then:
    (1) `W_total <= W_err + 2^Ccut * W_max`;
    (2) `W_total - 2^Ccut * W_max <= W_err` (both in `Nat` and signed `Int`);
    (3) any tolerance guarantee `W_err <= W_tol` forces `W_total - W_tol <= 2^Ccut * W_max`. -/
theorem discreteFanoWeightFloor19 {Sample Action : Type}
    (samples : List Sample) (w : Sample → Nat)
    (loss : Sample → Action → Int) (eps : Int)
    (K Ccut Wmax : Nat) (hCap : K ≤ 2 ^ Ccut)
    (enc : Sample → Fin K) (dec : Fin K → Action)
    (hBallCap : ∀ a : Action, ballWeight19 samples w loss eps a ≤ Wmax) :
    let wTot := totalWeight19 samples w
    let wErr := errWeight19 samples w loss eps enc dec
    wTot ≤ wErr + (2 ^ Ccut) * Wmax ∧
    wTot - (2 ^ Ccut) * Wmax ≤ wErr ∧
    (wTot : Int) - ((2 ^ Ccut : Nat) : Int) * (Wmax : Int) ≤ (wErr : Int) ∧
    (∀ wTol : Nat, wErr ≤ wTol →
      wTot - wTol ≤ (2 ^ Ccut) * Wmax ∧
      (wTot : Int) - (wTol : Int) ≤ ((2 ^ Ccut : Nat) : Int) * (Wmax : Int)) := by
  have hPart := discreteFanoCellPartition19 samples w loss eps enc dec
  have hCellLeBall : ∀ c : Fin K,
      cellCoveredWeight19 samples w loss eps enc dec c ≤ Wmax := by
    intro c
    refine Nat.le_trans ?_ (hBallCap (dec c))
    unfold cellCoveredWeight19 ballWeight19
    apply natSumList19_le
    intro x _hx
    by_cases h1 : (enc x).val = c.val ∧ loss x (dec (enc x)) ≤ eps
    · have hEncEq : enc x = c := Fin.ext h1.1
      have hLossC : loss x (dec c) ≤ eps := by rw [← hEncEq]; exact h1.2
      rw [if_pos h1, if_pos hLossC]
      exact Nat.le_refl _
    · rw [if_neg h1]
      exact Nat.zero_le _
  have hSumCells : natSumFin19 K (cellCoveredWeight19 samples w loss eps enc dec) ≤ K * Wmax :=
    natSumFin19_const_le K _ Wmax hCellLeBall
  have hCapMul : K * Wmax ≤ (2 ^ Ccut) * Wmax :=
    Nat.mul_le_mul_right Wmax hCap
  have hMain : totalWeight19 samples w ≤ errWeight19 samples w loss eps enc dec + (2 ^ Ccut) * Wmax := by
    omega
  refine ⟨hMain, by omega, by omega, ?_⟩
  intro wTol hTol
  exact ⟨by omega, by omega⟩

/-- Non-increasing sortedness predicate for discrete fiber weights (zero `True` placeholder). -/
inductive SortedGe19 : List Nat → Prop where
  | nil : SortedGe19 []
  | cons (w : Nat) (ws : List Nat) (hHead : ∀ u ∈ ws, u ≤ w) (hTail : SortedGe19 ws) :
      SortedGe19 (w :: ws)

/-- Sum of the top `k` weights of a sorted weight list. -/
def topKSum19 : Nat → List Nat → Nat
  | 0, _ => 0
  | _, [] => 0
  | k + 1, w :: ws => w + topKSum19 k ws

private theorem topKSum19_mono :
    ∀ (ws : List Nat) {k1 k2 : Nat}, k1 ≤ k2 → topKSum19 k1 ws ≤ topKSum19 k2 ws
  | [], k1, k2, _ => by
    cases k1 <;> cases k2 <;> simp [topKSum19]
  | w :: ws, 0, 0, _ => Nat.le_refl 0
  | w :: ws, 0, _ + 1, _ => by simp only [topKSum19]; omega
  | _ :: _, _ + 1, 0, h => by omega
  | w :: ws, k1 + 1, k2 + 1, h => by
    simp only [topKSum19]
    have ih := topKSum19_mono ws (show k1 ≤ k2 by omega)
    omega

private theorem topKSum19_succ_le_head_add :
    ∀ (us : List Nat) (k w : Nat), (∀ u ∈ us, u ≤ w) → topKSum19 (k + 1) us ≤ w + topKSum19 k us
  | [], k, w, _ => by cases k <;> simp [topKSum19]
  | u :: us, 0, w, hHead => by
    simp only [topKSum19]
    have hu := hHead u (by simp)
    omega
  | u :: us, k + 1, w, hHead => by
    simp only [topKSum19]
    have ih := topKSum19_succ_le_head_add us k w (fun v hv => hHead v (by simp [hv]))
    omega

private def maskedCount19 {Q : Type} (qs : List Q) (mask : Q → Bool) : Nat :=
  natSumList19 qs (fun q => if mask q then 1 else 0)

private def maskedWeight19 {Q : Type} (qs : List Q) (fw : Q → Nat) (mask : Q → Bool) : Nat :=
  natSumList19 qs (fun q => if mask q then fw q else 0)

private theorem natSumList19_const_zero {α : Type} :
    ∀ (xs : List α), natSumList19 xs (fun _ => 0) = 0
  | [] => rfl
  | _ :: rest => by
    simp only [natSumList19]
    rw [natSumList19_const_zero rest]

private theorem maskedWeight19_zero_of_count_zero {Q : Type} :
    ∀ (qs : List Q) (fw : Q → Nat) (mask : Q → Bool),
      maskedCount19 qs mask ≤ 0 → maskedWeight19 qs fw mask = 0
  | [], _, _, _ => rfl
  | q :: qs, fw, mask, hCnt => by
    unfold maskedCount19 at hCnt
    unfold maskedWeight19
    simp only [natSumList19] at hCnt ⊢
    cases hm : mask q with
    | true =>
      rw [hm] at hCnt
      rw [if_pos rfl] at hCnt
      omega
    | false =>
      have hFT : ¬ (false = true) := fun h => by cases h
      rw [hm] at hCnt
      rw [if_neg hFT] at hCnt ⊢
      have hTail : maskedCount19 qs mask ≤ 0 := by
        unfold maskedCount19
        omega
      have hTailZero : natSumList19 qs (fun q' => if mask q' = true then fw q' else 0) = 0 :=
        maskedWeight19_zero_of_count_zero qs fw mask hTail
      rw [hTailZero]

private theorem maskedWeight19_le_topKSum19 {Q : Type} :
    ∀ (qs : List Q) (fw : Q → Nat) (mask : Q → Bool) (k : Nat),
      SortedGe19 (qs.map fw) →
      maskedCount19 qs mask ≤ k →
      maskedWeight19 qs fw mask ≤ topKSum19 k (qs.map fw)
  | qs, fw, mask, 0, _, hCnt => by
    rw [maskedWeight19_zero_of_count_zero qs fw mask hCnt]
    exact Nat.zero_le _
  | [], _, _, _ + 1, _, _ => by
    simp only [maskedWeight19, natSumList19, List.map_nil, topKSum19]
    exact Nat.le_refl 0
  | q :: qs, fw, mask, k + 1, hSort, hCnt => by
    simp only [List.map_cons] at hSort ⊢
    cases hSort with
    | cons _ _ hHead hTail =>
      unfold maskedCount19 at hCnt
      unfold maskedWeight19
      simp only [natSumList19, topKSum19] at hCnt ⊢
      cases hm : mask q with
      | true =>
        rw [hm] at hCnt
        rw [if_pos rfl] at hCnt ⊢
        have hCntTail : maskedCount19 qs mask ≤ k := by
          unfold maskedCount19
          omega
        have ih := maskedWeight19_le_topKSum19 qs fw mask k hTail hCntTail
        unfold maskedWeight19 at ih
        omega
      | false =>
        have hFT : ¬ (false = true) := fun h => by cases h
        rw [hm] at hCnt
        rw [if_neg hFT] at hCnt ⊢
        have hCntTail : maskedCount19 qs mask ≤ k + 1 := by
          unfold maskedCount19
          omega
        have ih := maskedWeight19_le_topKSum19 qs fw mask (k + 1) hTail hCntTail
        have hStep := topKSum19_succ_le_head_add (qs.map fw) k (fw q) hHead
        unfold maskedWeight19 at ih
        omega

private def finList19 : (K : Nat) → List (Fin K)
  | 0 => []
  | k + 1 => ⟨0, by omega⟩ :: (finList19 k).map (fun i => ⟨i.val + 1, by omega⟩)

private theorem finList19_length : ∀ (K : Nat), (finList19 K).length = K
  | 0 => rfl
  | k + 1 => by simp [finList19, List.length_map, finList19_length k]

private theorem mem_finList19 : ∀ (K : Nat) (c : Fin K), c ∈ finList19 K
  | 0, c => Fin.elim0 c
  | k + 1, c => by
    simp only [finList19]
    cases hv : c.val with
    | zero =>
      have hc : c = ⟨0, by omega⟩ := Fin.ext hv
      rw [hc]
      simp
    | succ v =>
      let prev : Fin k := ⟨v, by have := c.isLt; omega⟩
      have hmem := mem_finList19 k prev
      apply List.mem_cons_of_mem
      refine List.mem_map.mpr ⟨prev, hmem, ?_⟩
      apply Fin.ext
      simp [prev, hv]

private theorem maskedCount19_any_le {Q α : Type} (qs : List Q) (bEps : Nat)
    (compat : Q → α → Bool) :
    ∀ (cs : List α),
      (∀ c ∈ cs, maskedCount19 qs (fun q => compat q c) ≤ bEps) →
      maskedCount19 qs (fun q => cs.any (fun c => compat q c)) ≤ cs.length * bEps
  | [], _ => by
    change natSumList19 qs (fun _ => 0) ≤ List.length ([] : List α) * bEps
    rw [natSumList19_const_zero]
    exact Nat.zero_le _
  | c :: cs, hOne => by
    have hPoint : maskedCount19 qs (fun q => (c :: cs).any (fun d => compat q d)) ≤
        maskedCount19 qs (fun q => compat q c) +
        maskedCount19 qs (fun q => cs.any (fun d => compat q d)) := by
      unfold maskedCount19
      rw [← natSumList19_add]
      apply natSumList19_le
      intro q _hq
      change (if (compat q c || cs.any (fun d => compat q d)) = true then 1 else 0) ≤
        (if compat q c = true then 1 else 0) +
        (if cs.any (fun d => compat q d) = true then 1 else 0)
      cases compat q c <;> cases cs.any (fun d => compat q d) <;> decide
    have hHead := hOne c (by simp)
    have hTail := maskedCount19_any_le qs bEps compat cs (fun d hd => hOne d (by simp [hd]))
    rw [List.length_cons, Nat.succ_mul]
    omega

/-- Pairwise distinctness predicate for finite lists (zero `True` placeholder). -/
def PairwiseNe19 {α : Type} : List α → Prop
  | [] => 0 = 0
  | x :: xs => (∀ y ∈ xs, x ≠ y) ∧ PairwiseNe19 xs

private theorem natSumList19_unique_hit {Q : Type} (beqQ : Q → Q → Bool)
    (hRefl : ∀ q : Q, beqQ q q = true)
    (hEq : ∀ q1 q2 : Q, beqQ q1 q2 = true → q1 = q2) :
    ∀ (qs : List Q) (target : Q) (val : Nat),
      PairwiseNe19 qs → target ∈ qs →
      natSumList19 qs (fun q => if beqQ target q then val else 0) = val
  | [], _, _, _, hMem => by simp at hMem
  | q :: qs, target, val, hNe, hMem => by
    simp only [natSumList19]
    rcases List.mem_cons.mp hMem with rfl | hTail
    · rw [if_pos (hRefl target)]
      have hZero : natSumList19 qs (fun q' => if beqQ target q' then val else 0) = 0 := by
        have hDisj : ∀ q' ∈ qs, beqQ target q' = false := by
          intro q' hq'
          cases hb : beqQ target q' with
          | false => rfl
          | true => exact False.elim (hNe.1 q' hq' (hEq target q' hb))
        clear hNe hMem
        induction qs with
        | nil => rfl
        | cons r rs ihr =>
          simp only [natSumList19]
          rw [hDisj r (by simp), ihr (fun q' hq' => hDisj q' (by simp [hq']))]
          rfl
      rw [hZero]
      omega
    · have hNotHead : beqQ target q = false := by
        cases hb : beqQ target q with
        | false => rfl
        | true => exact False.elim (hNe.1 target hTail (hEq target q hb).symm)
      rw [if_neg (by simp [hNotHead])]
      rw [natSumList19_unique_hit beqQ hRefl hEq qs target val hNe.2 hTail]
      omega

private theorem natSumList19_swap_list {α β : Type} (xs : List α) (ys : List β) (g : α → β → Nat) :
    natSumList19 xs (fun x => natSumList19 ys (g x)) =
      natSumList19 ys (fun y => natSumList19 xs (fun x => g x y)) := by
  induction xs with
  | nil =>
    simp only [natSumList19]
    exact (natSumList19_const_zero ys).symm
  | cons x rest ih =>
    simp only [natSumList19, ih]
    exact (natSumList19_add ys (g x) (fun y => natSumList19 rest (fun z => g z y))).symm

/-- Tighter Top-$K$ ($K = 2^{C_{\mathrm{cut}}} \cdot b_\varepsilon$) sorted-fiber discrete Fano floor:
    over arbitrary skewed discrete distribution `w : Sample -> Nat` partitioned into classes `qs`
    sorted by non-increasing class weight, `W_total <= W_err + topKSum19 (2^Ccut * bEps) fiberWeights`. -/
theorem discreteFanoTopMassFloor19 {Sample Q Action : Type}
    (beqQ : Q → Q → Bool) (hReflQ : ∀ q : Q, beqQ q q = true)
    (hEqQ : ∀ q1 q2 : Q, beqQ q1 q2 = true → q1 = q2)
    (samples : List Sample) (qs : List Q)
    (hPairwiseQ : PairwiseNe19 qs)
    (w : Sample → Nat) (cls : Sample → Q) (hClsMem : ∀ x ∈ samples, cls x ∈ qs)
    (loss : Sample → Action → Int) (eps : Int)
    (compat : Q → Action → Bool)
    (hSoundCompat : ∀ x ∈ samples, ∀ a : Action, loss x a ≤ eps → compat (cls x) a = true)
    (bEps K Ccut : Nat) (hCap : K ≤ 2 ^ Ccut)
    (hMult : ∀ a : Action, natSumList19 qs (fun q => if compat q a then 1 else 0) ≤ bEps)
    (enc : Sample → Fin K) (dec : Fin K → Action)
    (hSorted : SortedGe19 (qs.map (fun q => natSumList19 samples (fun x => if beqQ (cls x) q then w x else 0)))) :
    let fiberWt := fun q => natSumList19 samples (fun x => if beqQ (cls x) q then w x else 0)
    totalWeight19 samples w ≤
      errWeight19 samples w loss eps enc dec + topKSum19 ((2 ^ Ccut) * bEps) (qs.map fiberWt) := by
  let fiberWt : Q → Nat := fun q => natSumList19 samples (fun x => if beqQ (cls x) q then w x else 0)
  let mask : Q → Bool := fun q => (finList19 K).any (fun c => compat q (dec c))
  have hCount : maskedCount19 qs mask ≤ K * bEps := by
    have hBound := maskedCount19_any_le qs bEps (fun q c => compat q (dec c)) (finList19 K)
      (fun c _hc => hMult (dec c))
    rw [finList19_length K] at hBound
    exact hBound
  have hMaskLeTop : maskedWeight19 qs fiberWt mask ≤ topKSum19 ((2 ^ Ccut) * bEps) (qs.map fiberWt) := by
    have h1 := maskedWeight19_le_topKSum19 qs fiberWt mask (K * bEps) hSorted hCount
    have h2 := topKSum19_mono (qs.map fiberWt) (Nat.mul_le_mul_right bEps hCap)
    omega
  have hGoodLeMask : totalWeight19 samples w ≤
      errWeight19 samples w loss eps enc dec + maskedWeight19 qs fiberWt mask := by
    unfold maskedWeight19 fiberWt
    have hRewriteMask : natSumList19 qs (fun q =>
        if mask q then natSumList19 samples (fun x => if beqQ (cls x) q then w x else 0) else 0) =
        natSumList19 samples (fun x =>
          natSumList19 qs (fun q => if mask q && beqQ (cls x) q then w x else 0)) := by
      rw [← natSumList19_swap_list]
      apply congrArg (natSumList19 qs)
      funext q
      cases mask q with
      | true =>
        rw [if_pos rfl]
        have hTrueAnd : ∀ (b : Bool), (true && b) = b := fun b => by cases b <;> rfl
        simp only [hTrueAnd]
      | false =>
        have hFT : ¬ (false = true) := fun h => by cases h
        rw [if_neg hFT]
        have hZeroRhs :
            (natSumList19 samples fun x => if (false && beqQ (cls x) q) = true then w x else 0) =
            natSumList19 samples (fun _ => 0) := by
          apply congrArg (natSumList19 samples)
          funext x
          change (if false = true then w x else 0) = 0
          exact if_neg hFT
        rw [hZeroRhs]
        exact (natSumList19_const_zero samples).symm
    rw [hRewriteMask]
    unfold totalWeight19 errWeight19
    rw [← natSumList19_add]
    apply natSumList19_le
    intro x hx
    by_cases hOk : loss x (dec (enc x)) ≤ eps
    · rw [if_pos hOk]
      have hComp : compat (cls x) (dec (enc x)) = true := hSoundCompat x hx (dec (enc x)) hOk
      have hMaskTrue : mask (cls x) = true :=
        List.any_eq_true.mpr ⟨enc x, mem_finList19 K (enc x), hComp⟩
      have hHit := natSumList19_unique_hit beqQ hReflQ hEqQ qs (cls x) (w x) hPairwiseQ (hClsMem x hx)
      have hPointLe : natSumList19 qs (fun q => if beqQ (cls x) q then w x else 0) ≤
          natSumList19 qs (fun q => if mask q && beqQ (cls x) q then w x else 0) := by
        apply natSumList19_le
        intro q _hq
        cases hb : beqQ (cls x) q with
        | false =>
          have hFalse : (mask q && false) = false := by cases mask q <;> rfl
          rw [hFalse]
          exact Nat.le_refl 0
        | true =>
          have hqEq : cls x = q := hEqQ (cls x) q hb
          rw [← hqEq, hMaskTrue]
          exact Nat.le_refl _
      omega
    · rw [if_neg hOk]
      omega
  dsimp only [fiberWt] at hMaskLeTop hGoodLeMask ⊢
  omega

/-- Executable binary prefix test on `List Bool`. -/
def isPrefixBits19 : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => (a == b) && isPrefixBits19 as bs

/-- Pairwise prefix-free predicate for variable-length binary code lists (zero `True` placeholder). -/
def PairwisePrefixFree19 : List (List Bool) → Prop
  | [] => 0 = 0
  | c :: cs =>
    (∀ d ∈ cs, isPrefixBits19 c d = false ∧ isPrefixBits19 d c = false) ∧ PairwisePrefixFree19 cs

private def hasEmptyCode19 : List (List Bool) → Bool
  | [] => false
  | [] :: _ => true
  | (_ :: _) :: cs => hasEmptyCode19 cs

private def leftTrieBranch19 : List (List Bool) → List (List Bool)
  | [] => []
  | [] :: cs => leftTrieBranch19 cs
  | (false :: s) :: cs => s :: leftTrieBranch19 cs
  | (true :: _) :: cs => leftTrieBranch19 cs

private def rightTrieBranch19 : List (List Bool) → List (List Bool)
  | [] => []
  | [] :: cs => rightTrieBranch19 cs
  | (false :: _) :: cs => rightTrieBranch19 cs
  | (true :: s) :: cs => s :: rightTrieBranch19 cs

private theorem hasEmptyCode19_true_mem :
    ∀ (codes : List (List Bool)), hasEmptyCode19 codes = true → [] ∈ codes
  | [], h => by simp [hasEmptyCode19] at h
  | [] :: _, _ => by simp
  | (_ :: _) :: cs, h => List.mem_cons_of_mem _ (hasEmptyCode19_true_mem cs h)

private theorem prefixFree_with_empty_singleton :
    ∀ (codes : List (List Bool)),
      PairwisePrefixFree19 codes → [] ∈ codes → codes = [[]]
  | [], _, hMem => by simp at hMem
  | c :: cs, hPF, hMem => by
    rcases List.mem_cons.mp hMem with hHead | hTail
    · rw [← hHead] at hPF ⊢
      cases cs with
      | nil => rfl
      | cons d ds =>
        have hBad := (hPF.1 d (by simp)).1
        simp [isPrefixBits19] at hBad
    · have hBad := (hPF.1 [] hTail).2
      simp [isPrefixBits19] at hBad

private theorem mem_leftTrieBranch19 :
    ∀ {s : List Bool} {codes : List (List Bool)},
      s ∈ leftTrieBranch19 codes → (false :: s) ∈ codes
  | _, [], h => by simp [leftTrieBranch19] at h
  | _, [] :: cs, h => List.mem_cons_of_mem _ (mem_leftTrieBranch19 (codes := cs) h)
  | s, (false :: t) :: cs, h => by
    simp only [leftTrieBranch19] at h
    rcases List.mem_cons.mp h with rfl | hTail
    · simp
    · exact List.mem_cons_of_mem _ (mem_leftTrieBranch19 hTail)
  | _, (true :: _) :: cs, h => List.mem_cons_of_mem _ (mem_leftTrieBranch19 (codes := cs) h)

private theorem mem_rightTrieBranch19 :
    ∀ {s : List Bool} {codes : List (List Bool)},
      s ∈ rightTrieBranch19 codes → (true :: s) ∈ codes
  | _, [], h => by simp [rightTrieBranch19] at h
  | _, [] :: cs, h => List.mem_cons_of_mem _ (mem_rightTrieBranch19 (codes := cs) h)
  | _, (false :: _) :: cs, h => List.mem_cons_of_mem _ (mem_rightTrieBranch19 (codes := cs) h)
  | s, (true :: t) :: cs, h => by
    simp only [rightTrieBranch19] at h
    rcases List.mem_cons.mp h with rfl | hTail
    · simp
    · exact List.mem_cons_of_mem _ (mem_rightTrieBranch19 hTail)

private theorem pairwisePrefixFree_leftTrieBranch19 :
    ∀ {codes : List (List Bool)},
      PairwisePrefixFree19 codes → PairwisePrefixFree19 (leftTrieBranch19 codes)
  | [], _ => rfl
  | [] :: cs, hPF => pairwisePrefixFree_leftTrieBranch19 (codes := cs) hPF.2
  | (true :: _) :: cs, hPF => pairwisePrefixFree_leftTrieBranch19 (codes := cs) hPF.2
  | (false :: s) :: cs, hPF => by
    simp only [leftTrieBranch19, PairwisePrefixFree19]
    refine ⟨?_, pairwisePrefixFree_leftTrieBranch19 hPF.2⟩
    intro d hd
    have h := hPF.1 (false :: d) (mem_leftTrieBranch19 hd)
    simpa [isPrefixBits19] using h

private theorem pairwisePrefixFree_rightTrieBranch19 :
    ∀ {codes : List (List Bool)},
      PairwisePrefixFree19 codes → PairwisePrefixFree19 (rightTrieBranch19 codes)
  | [], _ => rfl
  | [] :: cs, hPF => pairwisePrefixFree_rightTrieBranch19 (codes := cs) hPF.2
  | (false :: _) :: cs, hPF => pairwisePrefixFree_rightTrieBranch19 (codes := cs) hPF.2
  | (true :: s) :: cs, hPF => by
    simp only [rightTrieBranch19, PairwisePrefixFree19]
    refine ⟨?_, pairwisePrefixFree_rightTrieBranch19 hPF.2⟩
    intro d hd
    have h := hPF.1 (true :: d) (mem_rightTrieBranch19 hd)
    simpa [isPrefixBits19] using h

private theorem kraftSum_split_nonempty (L : Nat) :
    ∀ (codes : List (List Bool)),
      hasEmptyCode19 codes = false →
      natSumList19 codes (fun c => 2 ^ ((L + 1) - c.length)) =
        natSumList19 (leftTrieBranch19 codes) (fun s => 2 ^ (L - s.length)) +
        natSumList19 (rightTrieBranch19 codes) (fun s => 2 ^ (L - s.length))
  | [], _ => rfl
  | [] :: _, hNo => by simp [hasEmptyCode19] at hNo
  | (false :: s) :: cs, hNo => by
    simp only [hasEmptyCode19] at hNo
    simp only [leftTrieBranch19, rightTrieBranch19, natSumList19, List.length_cons]
    rw [show (L + 1) - (s.length + 1) = L - s.length by omega, kraftSum_split_nonempty L cs hNo]
    omega
  | (true :: s) :: cs, hNo => by
    simp only [hasEmptyCode19] at hNo
    simp only [leftTrieBranch19, rightTrieBranch19, natSumList19, List.length_cons]
    rw [show (L + 1) - (s.length + 1) = L - s.length by omega, kraftSum_split_nonempty L cs hNo]
    omega

/-- Exact integer $2^{L_{\max}}$-scaled Kraft inequality for variable-length prefix-free binary codes,
    proved constructively by induction on `Lmax` via binary-trie branching. -/
theorem kraftInequalityScaled19 (Lmax : Nat) :
    ∀ (codes : List (List Bool)),
      PairwisePrefixFree19 codes →
      (∀ c ∈ codes, c.length ≤ Lmax) →
      natSumList19 codes (fun c => 2 ^ (Lmax - c.length)) ≤ 2 ^ Lmax := by
  induction Lmax with
  | zero =>
    intro codes hPF hLen
    cases codes with
    | nil =>
      simp only [natSumList19, Nat.pow_zero]
      omega
    | cons c cs =>
      have hc0 : c = [] := by
        have hlc := hLen c (by simp)
        cases c with
        | nil => rfl
        | cons _ _ => simp at hlc
      have hSingle := prefixFree_with_empty_singleton (c :: cs) hPF (by rw [hc0]; simp)
      rw [hSingle]
      simp [natSumList19, Nat.pow_zero]
  | succ L ih =>
    intro codes hPF hLen
    cases hEmp : hasEmptyCode19 codes with
    | true =>
      have hSingle := prefixFree_with_empty_singleton codes hPF (hasEmptyCode19_true_mem codes hEmp)
      rw [hSingle]
      simp [natSumList19]
    | false =>
      rw [kraftSum_split_nonempty L codes hEmp]
      have hLeft := ih (leftTrieBranch19 codes) (pairwisePrefixFree_leftTrieBranch19 hPF)
        (fun s hs => by
          have hm := hLen (false :: s) (mem_leftTrieBranch19 hs)
          simp only [List.length_cons] at hm
          omega)
      have hRight := ih (rightTrieBranch19 codes) (pairwisePrefixFree_rightTrieBranch19 hPF)
        (fun s hs => by
          have hm := hLen (true :: s) (mem_rightTrieBranch19 hs)
          simp only [List.length_cons] at hm
          omega)
      rw [Nat.pow_succ]
      omega

private def finCodesList19 : (M : Nat) → (Fin M → List Bool) → List (List Bool)
  | 0, _ => []
  | m + 1, code => code ⟨m, by omega⟩ :: finCodesList19 m (fun i => code ⟨i.val, by omega⟩)

private theorem mem_finCodesList19 :
    ∀ (M : Nat) (code : Fin M → List Bool) (d : List Bool),
      d ∈ finCodesList19 M code → ∃ i : Fin M, code i = d
  | 0, _, _, h => by simp [finCodesList19] at h
  | m + 1, code, d, h => by
    simp only [finCodesList19] at h
    rcases List.mem_cons.mp h with rfl | hTail
    · exact ⟨⟨m, by omega⟩, rfl⟩
    · obtain ⟨j, rfl⟩ := mem_finCodesList19 m (fun i => code ⟨i.val, by omega⟩) d hTail
      exact ⟨⟨j.val, by omega⟩, rfl⟩

private theorem finCodesList19_prefixFree :
    ∀ (M : Nat) (code : Fin M → List Bool),
      (∀ i j : Fin M, i ≠ j → isPrefixBits19 (code i) (code j) = false) →
      PairwisePrefixFree19 (finCodesList19 M code)
  | 0, _, _ => rfl
  | m + 1, code, hPF => by
    simp only [finCodesList19, PairwisePrefixFree19]
    refine ⟨?_, finCodesList19_prefixFree m (fun i => code ⟨i.val, by omega⟩) ?_⟩
    · intro d hd
      obtain ⟨j, rfl⟩ := mem_finCodesList19 m (fun i => code ⟨i.val, by omega⟩) d hd
      have hne1 : (⟨m, by omega⟩ : Fin (m + 1)) ≠ ⟨j.val, by omega⟩ := by
        intro heq
        have hv : m = j.val := congrArg Fin.val heq
        have hjlt := j.isLt
        omega
      exact ⟨hPF _ _ hne1, hPF _ _ hne1.symm⟩
    · intro i j hij
      apply hPF
      intro heq
      have hv := congrArg Fin.val heq
      exact hij (Fin.ext hv)

private theorem finCodesList19_kraftSum :
    ∀ (M : Nat) (Lmax : Nat) (code : Fin M → List Bool),
      natSumList19 (finCodesList19 M code) (fun c => 2 ^ (Lmax - c.length)) =
        natSumFin19 M (fun i => 2 ^ (Lmax - (code i).length))
  | 0, _, _ => rfl
  | m + 1, Lmax, code => by
    simp only [finCodesList19, natSumList19, natSumFin19]
    rw [finCodesList19_kraftSum m Lmax (fun i => code ⟨i.val, by omega⟩)]
    omega

/-- Indexed `Fin M` form of the $2^{L_{\max}}$-scaled Kraft inequality. -/
theorem kraftInequalityFin19 {M : Nat} (code : Fin M → List Bool) (Lmax : Nat)
    (hPrefixFree : ∀ i j : Fin M, i ≠ j → isPrefixBits19 (code i) (code j) = false)
    (hLen : ∀ i : Fin M, (code i).length ≤ Lmax) :
    natSumFin19 M (fun i => 2 ^ (Lmax - (code i).length)) ≤ 2 ^ Lmax := by
  rw [← finCodesList19_kraftSum M Lmax code]
  apply kraftInequalityScaled19 Lmax (finCodesList19 M code)
    (finCodesList19_prefixFree M code hPrefixFree)
  intro d hd
  obtain ⟨i, rfl⟩ := mem_finCodesList19 M code d hd
  exact hLen i

private theorem nat_succ_le_pow2 (m : Nat) : m + 1 ≤ 2 ^ m := by
  induction m with
  | zero =>
    rw [Nat.pow_zero]
    omega
  | succ m ih =>
    have hpos : 0 < 2 ^ m := pow2_pos m
    rw [Nat.pow_succ]
    omega

/-- Global exact integer base-2 tangent inequality: `(1 + k) * 2^M0 <= 2^((M0 + k).toNat)`
    whenever `0 <= M0 + k` (tight with equality at both `k = 0` and `k = 1`). -/
theorem intExp2Tangent19 (M0 : Nat) (k : Int) (hNonneg : 0 ≤ (M0 : Int) + k) :
    (1 + k) * ((2 ^ M0 : Nat) : Int) ≤ ((2 ^ ((M0 : Int) + k).toNat : Nat) : Int) := by
  have hPosM0 : 0 < 2 ^ M0 := pow2_pos M0
  by_cases hk : 0 ≤ k
  · have hmNat : k.toNat + 1 ≤ 2 ^ k.toNat := nat_succ_le_pow2 k.toNat
    have hmInt : 1 + k ≤ ((2 ^ k.toNat : Nat) : Int) := by omega
    have hMul : (1 + k) * ((2 ^ M0 : Nat) : Int) ≤
        ((2 ^ k.toNat : Nat) : Int) * ((2 ^ M0 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right hmInt (by omega)
    rw [int_pow2_add k.toNat M0] at hMul
    have hExpEq : k.toNat + M0 = ((M0 : Int) + k).toNat := by omega
    rw [hExpEq] at hMul
    exact hMul
  · have hPosTgt : 0 < 2 ^ ((M0 : Int) + k).toNat := pow2_pos ((M0 : Int) + k).toNat
    have hNeg : (1 + k) * ((2 ^ M0 : Nat) : Int) ≤ 0 * ((2 ^ M0 : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right (by omega : 1 + k ≤ 0) (by omega)
    rw [Int.zero_mul] at hNeg
    omega

private theorem int_le_of_mul_le_mul_pos_right {a b p : Int}
    (hp : 0 < p) (h : a * p ≤ b * p) : a ≤ b := by
  by_cases hgt : b < a
  · have hm := Int.mul_le_mul_of_nonneg_right (show b + 1 ≤ a by omega) (by omega : 0 ≤ p)
    rw [Int.add_mul, Int.one_mul] at hm
    omega
  · omega

private theorem intSumList19_add {α : Type} (xs : List α) (f g : α → Int) :
    intSumList19 xs (fun x => f x + g x) = intSumList19 xs f + intSumList19 xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [intSumList19, ih]; omega

private theorem intSumList19_sub {α : Type} (xs : List α) (f g : α → Int) :
    intSumList19 xs (fun x => f x - g x) = intSumList19 xs f - intSumList19 xs g := by
  induction xs with
  | nil => rfl
  | cons x rest ih => simp only [intSumList19, ih]; omega

private theorem intSumList19_mul_right {α : Type} (xs : List α) (f : α → Int) (c : Int) :
    intSumList19 xs (fun x => f x * c) = intSumList19 xs f * c := by
  induction xs with
  | nil => simp [intSumList19]
  | cons x rest ih => simp only [intSumList19, ih, Int.add_mul]

private theorem intSumList19_mul_left {α : Type} (xs : List α) (c : Int) (f : α → Int) :
    intSumList19 xs (fun x => c * f x) = c * intSumList19 xs f := by
  induction xs with
  | nil => simp [intSumList19]
  | cons x rest ih => simp only [intSumList19, ih, Int.mul_add]

private theorem intSumList19_le {α : Type} (xs : List α) (f g : α → Int)
    (h : ∀ x ∈ xs, f x ≤ g x) : intSumList19 xs f ≤ intSumList19 xs g := by
  induction xs with
  | nil => exact Int.le_refl 0
  | cons x rest ih =>
    have hx := h x (by simp)
    have hrest := ih (fun u hu => h u (by simp [hu]))
    simp only [intSumList19]
    omega

private theorem intSumList19_natCast {α : Type} (xs : List α) (f : α → Nat) :
    (natSumList19 xs f : Int) = intSumList19 xs (fun x => (f x : Int)) := by
  induction xs with
  | nil => rfl
  | cons _ rest ih => simp only [natSumList19, intSumList19, ← ih]; omega

private theorem intSumFin19_zero :
    ∀ (M : Nat) (f : Fin M → Int), (∀ i : Fin M, f i = 0) → intSumFin19 M f = 0
  | 0, _, _ => rfl
  | m + 1, f, hf => by
    simp only [intSumFin19]
    rw [intSumFin19_zero m _ (fun i => hf ⟨i.val, by omega⟩), hf ⟨m, by omega⟩]
    rfl

private theorem intSumFin19_add :
    ∀ (M : Nat) (f g : Fin M → Int),
      intSumFin19 M (fun i => f i + g i) = intSumFin19 M f + intSumFin19 M g
  | 0, _, _ => rfl
  | m + 1, f, g => by
    simp only [intSumFin19]
    rw [intSumFin19_add m]
    omega

private theorem intSumFin19_le :
    ∀ (M : Nat) (f g : Fin M → Int), (∀ i : Fin M, f i ≤ g i) → intSumFin19 M f ≤ intSumFin19 M g
  | 0, _, _, _ => Int.le_refl 0
  | m + 1, f, g, h => by
    simp only [intSumFin19]
    have h1 := intSumFin19_le m _ _ (fun i => h ⟨i.val, by omega⟩)
    have h2 := h ⟨m, by omega⟩
    omega

private theorem intSumFin19_mul_right :
    ∀ (M : Nat) (f : Fin M → Int) (c : Int),
      intSumFin19 M (fun i => f i * c) = intSumFin19 M f * c
  | 0, _, _ => by simp [intSumFin19]
  | m + 1, f, c => by
    simp only [intSumFin19, intSumFin19_mul_right m, Int.add_mul]

private theorem intSumFin19_natCast :
    ∀ (M : Nat) (f : Fin M → Nat),
      (natSumFin19 M f : Int) = intSumFin19 M (fun i => (f i : Int))
  | 0, _ => rfl
  | m + 1, f => by
    simp only [natSumFin19, intSumFin19, ← intSumFin19_natCast m]
    omega

private theorem intSumFin19_indicator :
    ∀ (M : Nat) (target : Fin M) (val : Int),
      intSumFin19 M (fun c => if target.val = c.val then val else 0) = val
  | 0, target, _ => Fin.elim0 target
  | m + 1, target, val => by
    simp only [intSumFin19]
    by_cases hLast : target.val = m
    · rw [if_pos hLast]
      have hZero : intSumFin19 m (fun i => if target.val = i.val then val else 0) = 0 := by
        apply intSumFin19_zero m
        intro i
        have hne : target.val ≠ i.val := by have := i.isLt; omega
        exact if_neg hne
      rw [hZero]
      omega
    · rw [if_neg hLast]
      let tPrev : Fin m := ⟨target.val, by have := target.isLt; omega⟩
      have hRec := intSumFin19_indicator m tPrev val
      change intSumFin19 m (fun i => if tPrev.val = i.val then val else 0) + 0 = val
      rw [hRec]
      omega

private theorem intSumList19_swap_fin {α : Type} (xs : List α) (M : Nat) (g : α → Fin M → Int) :
    intSumList19 xs (fun x => intSumFin19 M (g x)) =
      intSumFin19 M (fun c => intSumList19 xs (fun x => g x c)) := by
  induction xs with
  | nil =>
    simp only [intSumList19]
    exact (intSumFin19_zero M _ (fun _ => rfl)).symm
  | cons x rest ih =>
    simp only [intSumList19, ih]
    exact (intSumFin19_add M (g x) (fun c => intSumList19 rest (fun y => g y c))).symm

/-- Variable-length prefix-free source coding average bit-length lower bound:
    if total discrete mass is `2^r` and every codeword fiber carries mass at most `2^m`
    (`m <= r <= Lmax`), then weighted codeword bit-length is at least `(r - m) * 2^r`
    (yielding exact `>= r * 2^r` when `m = 0` on `2^r` unit-weight distinguishable classes). -/
theorem prefixFreeBoundedFiberBitFloor19 {Sample : Type}
    (samples : List Sample) (w : Sample → Nat)
    {M : Nat} (enc : Sample → Fin M) (code : Fin M → List Bool)
    (m r Lmax : Nat) (hmr : m ≤ r) (hrL : r ≤ Lmax)
    (hPrefixFree : ∀ i j : Fin M, i ≠ j → isPrefixBits19 (code i) (code j) = false)
    (hLen : ∀ i : Fin M, (code i).length ≤ Lmax)
    (hTotalMass : totalWeight19 samples w = 2 ^ r)
    (hFiberCap : ∀ i : Fin M,
      natSumList19 samples (fun x => if (enc x).val = i.val then w x else 0) ≤ 2 ^ m) :
    ((r - m) * (2 ^ r) : Nat) ≤ natSumList19 samples (fun x => w x * (code (enc x)).length) := by
  let M0 : Nat := Lmax - (r - m)
  have hStep1 : intSumList19 samples
      (fun x => ((w x : Int) * (1 + ((r - m : Nat) : Int) - ((code (enc x)).length : Int))) *
        ((2 ^ M0 : Nat) : Int)) ≤
      intSumList19 samples (fun x => (w x : Int) * ((2 ^ (Lmax - (code (enc x)).length) : Nat) : Int)) := by
    apply intSumList19_le
    intro x _hx
    have hl := hLen (enc x)
    have hNonneg : 0 ≤ (M0 : Int) + (((r - m : Nat) : Int) - ((code (enc x)).length : Int)) := by
      omega
    have hTan := intExp2Tangent19 M0 (((r - m : Nat) : Int) - ((code (enc x)).length : Int)) hNonneg
    have hExp : ((M0 : Int) + (((r - m : Nat) : Int) - ((code (enc x)).length : Int))).toNat =
        Lmax - (code (enc x)).length := by omega
    rw [hExp] at hTan
    have hAssocSub :
        1 + ((r - m : Nat) : Int) - ((code (enc x)).length : Int) =
        1 + (((r - m : Nat) : Int) - ((code (enc x)).length : Int)) := by
      omega
    rw [hAssocSub, Int.mul_assoc]
    exact Int.mul_le_mul_of_nonneg_left hTan (by omega : 0 ≤ (w x : Int))
  have hPartition : intSumList19 samples
      (fun x => (w x : Int) * ((2 ^ (Lmax - (code (enc x)).length) : Nat) : Int)) =
      intSumFin19 M (fun i =>
        (natSumList19 samples (fun x => if (enc x).val = i.val then w x else 0) : Int) *
        ((2 ^ (Lmax - (code i).length) : Nat) : Int)) := by
    have hPoint : intSumList19 samples
        (fun x => (w x : Int) * ((2 ^ (Lmax - (code (enc x)).length) : Nat) : Int)) =
        intSumList19 samples (fun x =>
          intSumFin19 M (fun i =>
            if (enc x).val = i.val
            then (w x : Int) * ((2 ^ (Lmax - (code i).length) : Nat) : Int)
            else 0)) := by
      apply congrArg (intSumList19 samples)
      funext x
      have hFun : (fun i : Fin M =>
          if (enc x).val = i.val
          then (w x : Int) * ((2 ^ (Lmax - (code i).length) : Nat) : Int)
          else 0) =
          (fun i : Fin M =>
          if (enc x).val = i.val
          then (w x : Int) * ((2 ^ (Lmax - (code (enc x)).length) : Nat) : Int)
          else 0) := by
        funext i
        by_cases hi : (enc x).val = i.val
        · have heq : enc x = i := Fin.ext hi
          simp [heq]
        · simp [hi]
      rw [hFun, intSumFin19_indicator M (enc x)]
    rw [hPoint, intSumList19_swap_fin]
    apply congrArg (intSumFin19 M)
    funext i
    rw [intSumList19_natCast]
    rw [← intSumList19_mul_right]
    apply congrArg (intSumList19 samples)
    funext x
    by_cases hi : (enc x).val = i.val <;> simp [hi]
  have hStep2 : intSumFin19 M (fun i =>
      (natSumList19 samples (fun x => if (enc x).val = i.val then w x else 0) : Int) *
      ((2 ^ (Lmax - (code i).length) : Nat) : Int)) ≤
      ((2 ^ r : Nat) : Int) * ((2 ^ M0 : Nat) : Int) := by
    have hFib : intSumFin19 M (fun i =>
        (natSumList19 samples (fun x => if (enc x).val = i.val then w x else 0) : Int) *
        ((2 ^ (Lmax - (code i).length) : Nat) : Int)) ≤
        intSumFin19 M (fun i =>
          ((2 ^ (Lmax - (code i).length) : Nat) : Int) * ((2 ^ m : Nat) : Int)) := by
      apply intSumFin19_le
      intro i
      have hci : (natSumList19 samples (fun x => if (enc x).val = i.val then w x else 0) : Int) ≤
          ((2 ^ m : Nat) : Int) := by
        have hNat := hFiberCap i
        omega
      have hPosPow : 0 < 2 ^ (Lmax - (code i).length) := pow2_pos (Lmax - (code i).length)
      rw [Int.mul_comm ((2 ^ (Lmax - (code i).length) : Nat) : Int)]
      exact Int.mul_le_mul_of_nonneg_right hci (by omega)
    rw [intSumFin19_mul_right, ← intSumFin19_natCast] at hFib
    have hKraft : (natSumFin19 M (fun i => 2 ^ (Lmax - (code i).length)) : Int) ≤
        ((2 ^ Lmax : Nat) : Int) := by
      have hk := kraftInequalityFin19 code Lmax hPrefixFree hLen
      omega
    have hPosPowM : 0 < 2 ^ m := pow2_pos m
    have hKraftMul : (natSumFin19 M (fun i => 2 ^ (Lmax - (code i).length)) : Int) * ((2 ^ m : Nat) : Int) ≤
        ((2 ^ Lmax : Nat) : Int) * ((2 ^ m : Nat) : Int) :=
      Int.mul_le_mul_of_nonneg_right hKraft (by omega)
    rw [int_pow2_add Lmax m] at hKraftMul
    have hPowEq : ((2 ^ (Lmax + m) : Nat) : Int) = ((2 ^ r : Nat) : Int) * ((2 ^ M0 : Nat) : Int) := by
      rw [int_pow2_add r M0]
      exact congrArg (fun t : Nat => ((2 ^ t : Nat) : Int)) (by omega)
    rw [hPowEq] at hKraftMul
    omega
  rw [intSumList19_mul_right] at hStep1
  have hCombined : intSumList19 samples
      (fun x => (w x : Int) * (1 + ((r - m : Nat) : Int) - ((code (enc x)).length : Int))) *
        ((2 ^ M0 : Nat) : Int) ≤
      ((2 ^ r : Nat) : Int) * ((2 ^ M0 : Nat) : Int) := by
    rw [hPartition] at hStep1
    omega
  have hPosM0 : 0 < ((2 ^ M0 : Nat) : Int) := by
    have hp := pow2_pos M0
    omega
  have hCancel := int_le_of_mul_le_mul_pos_right hPosM0 hCombined
  have hExpand : intSumList19 samples
      (fun x => (w x : Int) * (1 + ((r - m : Nat) : Int) - ((code (enc x)).length : Int))) =
      intSumList19 samples (fun x => (w x : Int)) +
      intSumList19 samples (fun x => (w x : Int) * ((r - m : Nat) : Int)) -
      intSumList19 samples (fun x => (w x : Int) * ((code (enc x)).length : Int)) := by
    rw [← intSumList19_add, ← intSumList19_sub]
    apply congrArg (intSumList19 samples)
    funext x
    simp only [Int.mul_sub, Int.mul_add, Int.mul_one]
  rw [hExpand, intSumList19_mul_right] at hCancel
  have hWTot : intSumList19 samples (fun x => (w x : Int)) = ((2 ^ r : Nat) : Int) := by
    rw [← intSumList19_natCast]
    unfold totalWeight19 at hTotalMass
    rw [hTotalMass]
  have hBitSum : (natSumList19 samples (fun x => w x * (code (enc x)).length) : Int) =
      intSumList19 samples (fun x => (w x : Int) * ((code (enc x)).length : Int)) := by
    have hGen : ∀ (xs : List Sample),
        (natSumList19 xs (fun x => w x * (code (enc x)).length) : Int) =
        intSumList19 xs (fun x => (w x : Int) * ((code (enc x)).length : Int)) := by
      intro xs
      induction xs with
      | nil => rfl
      | cons x rest ih =>
        simp only [natSumList19, intSumList19]
        have hAddCast :
            ((w x * (code (enc x)).length +
              natSumList19 rest (fun y => w y * (code (enc y)).length) : Nat) : Int) =
            ((w x * (code (enc x)).length : Nat) : Int) +
            (natSumList19 rest (fun y => w y * (code (enc y)).length) : Int) := by
          omega
        rw [hAddCast, nat_mul_cast_int, ih]
    exact hGen samples
  have hLhsCast : (((r - m) * (2 ^ r) : Nat) : Int) =
      ((2 ^ r : Nat) : Int) * ((r - m : Nat) : Int) := by
    rw [Nat.mul_comm (r - m) (2 ^ r)]
    exact nat_mul_cast_int (2 ^ r) (r - m)
  rw [hWTot, ← hBitSum, ← hLhsCast] at hCancel
  omega

/-- Kraft-Csiszar discrete Lagrangian rate-distortion converse:
    for any prefix-free variable-length binary code `code` of max length `Lmax` and any dual
    potential `a : Sample -> Int` and slope `lam : Int` satisfying Csiszar's partition bound
    `sum_x w(x) 2^(S0 + a(x) - lam * loss(x, u)) <= W_tot * 2^S0` for all `u`,
    expected codeword bit-length satisfies
    `sum_x w(x) * a(x) - lam * sum_x w(x) * loss(x, dec(enc(x))) <= sum_x w(x) * |code(enc(x))|`. -/
theorem kraftCsiszarRateDistortionConverse19 {Sample Action : Type}
    (samples : List Sample) (w : Sample → Nat) (loss : Sample → Action → Int)
    {M : Nat} (enc : Sample → Fin M) (code : Fin M → List Bool) (dec : Fin M → Action)
    (Lmax S0 : Nat) (a : Sample → Int) (lam : Int)
    (hPrefixFree : ∀ i j : Fin M, i ≠ j → isPrefixBits19 (code i) (code j) = false)
    (hLen : ∀ i : Fin M, (code i).length ≤ Lmax)
    (hShift : ∀ x ∈ samples, ∀ u : Action, 0 ≤ (S0 : Int) + a x - lam * loss x u)
    (hDual : ∀ u : Action,
      natSumList19 samples (fun x => w x * (2 ^ ((S0 : Int) + a x - lam * loss x u).toNat)) ≤
        totalWeight19 samples w * (2 ^ S0)) :
    intSumList19 samples (fun x => (w x : Int) * a x) -
      lam * intSumList19 samples (fun x => (w x : Int) * loss x (dec (enc x))) ≤
    intSumList19 samples (fun x => (w x : Int) * ((code (enc x)).length : Int)) := by
  let M0 : Nat := Lmax + S0
  let e2 : Sample → Action → Nat := fun x u => ((S0 : Int) + a x - lam * loss x u).toNat
  have hStep1 : intSumList19 samples
      (fun x => ((w x : Int) * (1 + (a x - lam * loss x (dec (enc x)) - ((code (enc x)).length : Int)))) *
        ((2 ^ M0 : Nat) : Int)) ≤
      intSumList19 samples (fun x =>
        ((w x : Int) * ((2 ^ (e2 x (dec (enc x))) : Nat) : Int)) *
        ((2 ^ (Lmax - (code (enc x)).length) : Nat) : Int)) := by
    apply intSumList19_le
    intro x hx
    have hl := hLen (enc x)
    have hs := hShift x hx (dec (enc x))
    let k : Int := a x - lam * loss x (dec (enc x)) - ((code (enc x)).length : Int)
    have hNonneg : 0 ≤ (M0 : Int) + k := by omega
    have hTan := intExp2Tangent19 M0 k hNonneg
    have hExp : ((M0 : Int) + k).toNat = e2 x (dec (enc x)) + (Lmax - (code (enc x)).length) := by
      unfold M0 k e2
      omega
    rw [hExp, ← int_pow2_add (e2 x (dec (enc x))) (Lmax - (code (enc x)).length)] at hTan
    dsimp only [k] at hTan
    rw [Int.mul_assoc (w x : Int), Int.mul_assoc (w x : Int)]
    exact Int.mul_le_mul_of_nonneg_left hTan (by omega : 0 ≤ (w x : Int))
  have hPartition : intSumList19 samples (fun x =>
      ((w x : Int) * ((2 ^ (e2 x (dec (enc x))) : Nat) : Int)) *
      ((2 ^ (Lmax - (code (enc x)).length) : Nat) : Int)) =
      intSumFin19 M (fun i =>
        intSumList19 samples (fun x =>
          if (enc x).val = i.val
          then (w x : Int) * ((2 ^ (e2 x (dec i)) : Nat) : Int)
          else 0) *
        ((2 ^ (Lmax - (code i).length) : Nat) : Int)) := by
    have hPoint : intSumList19 samples (fun x =>
        ((w x : Int) * ((2 ^ (e2 x (dec (enc x))) : Nat) : Int)) *
        ((2 ^ (Lmax - (code (enc x)).length) : Nat) : Int)) =
        intSumList19 samples (fun x =>
          intSumFin19 M (fun i =>
            if (enc x).val = i.val
            then ((w x : Int) * ((2 ^ (e2 x (dec i)) : Nat) : Int)) *
                 ((2 ^ (Lmax - (code i).length) : Nat) : Int)
            else 0)) := by
      apply congrArg (intSumList19 samples)
      funext x
      have hFun : (fun i : Fin M =>
          if (enc x).val = i.val
          then ((w x : Int) * ((2 ^ (e2 x (dec i)) : Nat) : Int)) *
               ((2 ^ (Lmax - (code i).length) : Nat) : Int)
          else 0) =
          (fun i : Fin M =>
          if (enc x).val = i.val
          then ((w x : Int) * ((2 ^ (e2 x (dec (enc x))) : Nat) : Int)) *
               ((2 ^ (Lmax - (code (enc x)).length) : Nat) : Int)
          else 0) := by
        funext i
        by_cases hi : (enc x).val = i.val
        · have heq : enc x = i := Fin.ext hi
          simp [heq]
        · simp [hi]
      rw [hFun, intSumFin19_indicator M (enc x)]
    rw [hPoint, intSumList19_swap_fin]
    apply congrArg (intSumFin19 M)
    funext i
    rw [← intSumList19_mul_right]
    apply congrArg (intSumList19 samples)
    funext x
    by_cases hi : (enc x).val = i.val <;> simp [hi]
  have hDualInt : ∀ u : Action,
      intSumList19 samples (fun x => (w x : Int) * ((2 ^ (e2 x u) : Nat) : Int)) ≤
        (totalWeight19 samples w : Int) * ((2 ^ S0 : Nat) : Int) := by
    intro u
    have hNat := hDual u
    have hLhs : (natSumList19 samples (fun x => w x * (2 ^ (e2 x u))) : Int) =
        intSumList19 samples (fun x => (w x : Int) * ((2 ^ (e2 x u) : Nat) : Int)) := by
      rw [intSumList19_natCast]
      apply congrArg (intSumList19 samples)
      funext x
      exact nat_mul_cast_int (w x) (2 ^ (e2 x u))
    have hRhs : ((totalWeight19 samples w * (2 ^ S0) : Nat) : Int) =
        (totalWeight19 samples w : Int) * ((2 ^ S0 : Nat) : Int) :=
      nat_mul_cast_int (totalWeight19 samples w) (2 ^ S0)
    dsimp only [e2] at hLhs ⊢
    omega
  have hStep2 : intSumFin19 M (fun i =>
      intSumList19 samples (fun x =>
        if (enc x).val = i.val
        then (w x : Int) * ((2 ^ (e2 x (dec i)) : Nat) : Int)
        else 0) *
      ((2 ^ (Lmax - (code i).length) : Nat) : Int)) ≤
      (totalWeight19 samples w : Int) * ((2 ^ M0 : Nat) : Int) := by
    have hDropFilter : intSumFin19 M (fun i =>
        intSumList19 samples (fun x =>
          if (enc x).val = i.val
          then (w x : Int) * ((2 ^ (e2 x (dec i)) : Nat) : Int)
          else 0) *
        ((2 ^ (Lmax - (code i).length) : Nat) : Int)) ≤
        intSumFin19 M (fun i =>
          ((2 ^ (Lmax - (code i).length) : Nat) : Int) *
          ((totalWeight19 samples w : Int) * ((2 ^ S0 : Nat) : Int))) := by
      apply intSumFin19_le
      intro i
      have hSub : intSumList19 samples (fun x =>
          if (enc x).val = i.val
          then (w x : Int) * ((2 ^ (e2 x (dec i)) : Nat) : Int)
          else 0) ≤
          intSumList19 samples (fun x => (w x : Int) * ((2 ^ (e2 x (dec i)) : Nat) : Int)) := by
        apply intSumList19_le
        intro x _hx
        by_cases hi : (enc x).val = i.val
        · rw [if_pos hi]; exact Int.le_refl _
        · rw [if_neg hi]
          have hp1 : 0 < 2 ^ (e2 x (dec i)) := pow2_pos (e2 x (dec i))
          exact Int.mul_nonneg (by omega) (by omega)
      have hCapI : intSumList19 samples (fun x =>
          if (enc x).val = i.val
          then (w x : Int) * ((2 ^ (e2 x (dec i)) : Nat) : Int)
          else 0) ≤
          (totalWeight19 samples w : Int) * ((2 ^ S0 : Nat) : Int) :=
        Int.le_trans hSub (hDualInt (dec i))
      have hp2 : 0 < 2 ^ (Lmax - (code i).length) := pow2_pos (Lmax - (code i).length)
      rw [Int.mul_comm ((2 ^ (Lmax - (code i).length) : Nat) : Int)]
      exact Int.mul_le_mul_of_nonneg_right hCapI (by omega)
    rw [intSumFin19_mul_right, ← intSumFin19_natCast] at hDropFilter
    have hKraft : (natSumFin19 M (fun i => 2 ^ (Lmax - (code i).length)) : Int) ≤
        ((2 ^ Lmax : Nat) : Int) := by
      have hk := kraftInequalityFin19 code Lmax hPrefixFree hLen
      omega
    have hp3 : 0 < 2 ^ S0 := pow2_pos S0
    have hNonnegW : 0 ≤ (totalWeight19 samples w : Int) * ((2 ^ S0 : Nat) : Int) :=
      Int.mul_nonneg (by omega) (by omega)
    have hKraftMul := Int.mul_le_mul_of_nonneg_right hKraft hNonnegW
    have hRearr : ((2 ^ Lmax : Nat) : Int) * ((totalWeight19 samples w : Int) * ((2 ^ S0 : Nat) : Int)) =
        (totalWeight19 samples w : Int) * ((2 ^ M0 : Nat) : Int) := by
      rw [← Int.mul_assoc, Int.mul_comm ((2 ^ Lmax : Nat) : Int) (totalWeight19 samples w : Int),
          Int.mul_assoc, int_pow2_add Lmax S0]
    rw [hRearr] at hKraftMul
    omega
  rw [intSumList19_mul_right] at hStep1
  rw [hPartition] at hStep1
  have hCombined : intSumList19 samples
      (fun x => (w x : Int) * (1 + (a x - lam * loss x (dec (enc x)) - ((code (enc x)).length : Int)))) *
        ((2 ^ M0 : Nat) : Int) ≤
      (totalWeight19 samples w : Int) * ((2 ^ M0 : Nat) : Int) :=
    Int.le_trans hStep1 hStep2
  have hPosM0 : 0 < ((2 ^ M0 : Nat) : Int) := by
    have hp := pow2_pos M0
    omega
  have hCancel := int_le_of_mul_le_mul_pos_right hPosM0 hCombined
  have hExpand : intSumList19 samples
      (fun x => (w x : Int) * (1 + (a x - lam * loss x (dec (enc x)) - ((code (enc x)).length : Int)))) =
      intSumList19 samples (fun x => (w x : Int)) +
      intSumList19 samples (fun x => (w x : Int) * a x) -
      lam * intSumList19 samples (fun x => (w x : Int) * loss x (dec (enc x))) -
      intSumList19 samples (fun x => (w x : Int) * ((code (enc x)).length : Int)) := by
    rw [← intSumList19_mul_left samples lam, ← intSumList19_add, ← intSumList19_sub, ← intSumList19_sub]
    apply congrArg (intSumList19 samples)
    funext x
    simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
    rw [← Int.mul_assoc, Int.mul_comm (w x : Int) lam, Int.mul_assoc]
    omega
  have hWTot : (totalWeight19 samples w : Int) = intSumList19 samples (fun x => (w x : Int)) :=
    intSumList19_natCast samples w
  rw [hExpand, hWTot] at hCancel
  omega

/-! ## Section 3: Three Mandatory Anti-Misuse Theorems & Counterexamples -/

/-- Dyadic grid-scaled continuous differential entropy functional
    `h_diff(2^(-k) X) = h_disc - d * k` illustrating coordinate-scaling divergence to `-infty`. -/
def dyadicDiffEntropy19 (hDisc : Int) (d k : Nat) : Int :=
  hDisc - (d : Int) * (k : Int)

/-- Anti-Misuse Theorem 1 (Refutation of Continuous Differential Entropy Misuse on Discrete Domains):
    (1) True discrete $N$-state $\varepsilon$-loss realizability is strictly invariant (`↔`) under
        any injective coordinate rescaling `rescale : X -> Y`;
    (2) By contrast, dyadic grid differential entropy shifts by `-d * k2` under `2^(-k2)` rescaling
        and plunges below any arbitrary negative bound `-B < 0 < r`, while on a rescaled $2^r$-state
        legal task any cutset with `< r` bits STILL necessarily fails! -/
theorem refuteDifferentialEntropyMisuse19 {X Y Action : Type}
    (rescale : X → Y) (hRescaleInj : ∀ x1 x2 : X, rescale x1 = rescale x2 → x1 = x2)
    (lossX : X → Action → Int) (lossY : Y → Action → Int)
    (hLossInv : ∀ (x : X) (a : Action), lossY (rescale x) a = lossX x a)
    (eps : Int) (N : Nat)
    (hDisc : Int) (d r B : Nat) (hd : 1 ≤ d) (hr : 1 ≤ r) :
    ((∃ (encY : {y : Y // ∃ x : X, rescale x = y} → Fin N) (decY : Fin N → Action),
        ∀ x : X, lossY (rescale x) (decY (encY ⟨rescale x, x, rfl⟩)) ≤ eps) ↔
      (∃ (encX : X → Fin N) (decX : Fin N → Action),
        ∀ x : X, lossX x (decX (encX x)) ≤ eps)) ∧
    (∀ k1 k2 : Nat,
      dyadicDiffEntropy19 hDisc d (k1 + k2) =
        dyadicDiffEntropy19 hDisc d k1 - (d : Int) * (k2 : Int)) ∧
    (∃ k : Nat,
      dyadicDiffEntropy19 hDisc d k ≤ -(B : Int) ∧
      -(B : Int) < (r : Int) ∧
      ∀ (b : Nat), b < r →
        ∀ (enc : Fin (2 ^ r) → Fin (2 ^ b)) (dec : Fin (2 ^ b) → Fin (2 ^ r)),
          ∃ idx : Fin (2 ^ r), dec (enc idx) ≠ idx) := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · rintro ⟨encY, decY, hFitY⟩
      refine ⟨fun x => encY ⟨rescale x, x, rfl⟩, decY, ?_⟩
      intro x
      rw [← hLossInv x]
      exact hFitY x
    · rintro ⟨encX, decX, hFitX⟩
      classical
      refine ⟨fun sub => encX (Classical.choose sub.2), decX, ?_⟩
      intro x
      have hSpec : rescale (Classical.choose (⟨x, rfl⟩ : ∃ x0 : X, rescale x0 = rescale x)) =
          rescale x :=
        Classical.choose_spec (⟨x, rfl⟩ : ∃ x0 : X, rescale x0 = rescale x)
      have hEq : Classical.choose (⟨x, rfl⟩ : ∃ x0 : X, rescale x0 = rescale x) = x :=
        hRescaleInj _ x hSpec
      rw [hLossInv x]
      dsimp only
      rw [hEq]
      exact hFitX x
  · intro k1 k2
    unfold dyadicDiffEntropy19
    have hCast : ((k1 + k2 : Nat) : Int) = (k1 : Int) + (k2 : Int) := by omega
    rw [hCast, Int.mul_add]
    omega
  · let k : Nat := hDisc.toNat + B + 1
    refine ⟨k, ?_, by omega, ?_⟩
    · unfold dyadicDiffEntropy19
      have hkPos : (hDisc.toNat + B + 1 : Int) ≤ (d : Int) * (k : Int) := by
        have hm := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (d : Int) by omega)
          (show (0 : Int) ≤ (k : Int) by omega)
        rw [Int.one_mul] at hm
        omega
      omega
    · intro b hb enc dec
      have hLt : 2 ^ b < 2 ^ r := pow2_strict_mono hb
      obtain ⟨i, j, hij, hSame⟩ := finitePigeonholeCollision19 hLt enc
      by_cases hdi : dec (enc i) = i
      · refine ⟨j, ?_⟩
        rw [← hSame, hdi]
        exact hij
      · exact ⟨i, hdi⟩

/-- Anti-Misuse Theorem 2a (Refutation of Empirical Power-Law via 2-Point Exact Interpolation):
    `E_1(N) = 1 + 12 / N` and `E_2(N) = 5 + 8 / N^2` match identically at `N = 1` (`13`)
    and `N = 2` (`7`), yet have distinct asymptotic floors `1 != 5` and opposite reachability
    at target tolerance `4` (`E_1(4) = 4 <= 4` while `E_2(N) > 5 > 4` for all `N >= 1`). -/
theorem refutePowerLawTwoPointInterpolation19 :
    let e1At1 : Nat := 1 + 12 / 1
    let e1At2 : Nat := 1 + 12 / 2
    let e2At1 : Nat := 5 + 8 / (1 * 1)
    let e2At2 : Nat := 5 + 8 / (2 * 2)
    e1At1 = 13 ∧ e2At1 = 13 ∧
    e1At2 = 7 ∧ e2At2 = 7 ∧
    (1 : Nat) ≠ 5 ∧
    (1 * 4 + 12 ≤ 4 * 4) ∧
    (∀ N : Nat, 1 ≤ N → 4 * (N * N) < 5 * (N * N) + 8 ∧ 5 * (N * N) < 5 * (N * N) + 8) := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide, ?_⟩
  intro N hN
  have hSq : 1 ≤ N * N := Nat.mul_le_mul hN hN
  omega

/-- Skewed legal weight distribution on `Fin (1 + 2^r)`: default routine class `0` carries mass
    `Mbig` (e.g., `9999 * 2^r` = exact `99.99%` of total mass), while each of the `2^r` rare
    statutory authority/exception cases carries unit mass `1`. -/
def skewedAuthorityWeight19 (r Mbig : Nat) (i : Fin (1 + 2 ^ r)) : Nat :=
  if i.val = 0 then Mbig else 1

/-- Catastrophic statutory loss on `Fin (1 + 2^r)`: exact match has loss `0`, mismatch incurs `Lcat`. -/
def skewedAuthorityLoss19 (r : Nat) (Lcat : Int) (i a : Fin (1 + 2 ^ r)) : Int :=
  if i.val = a.val then 0 else Lcat

private theorem mapSucc_pairwiseNe (k : Nat) :
    ∀ (ls : List (Fin k)), PairwiseNe19 ls →
      PairwiseNe19 (ls.map (fun i => (⟨i.val + 1, by omega⟩ : Fin (k + 1))))
  | [], _ => rfl
  | x :: xs, h => by
    simp only [List.map_cons, PairwiseNe19]
    refine ⟨?_, mapSucc_pairwiseNe k xs h.2⟩
    intro y hy heq
    obtain ⟨j, hjMem, rfl⟩ := List.mem_map.mp hy
    have hv : x.val + 1 = j.val + 1 := congrArg Fin.val heq
    have hxEq : x = j := Fin.ext (by omega)
    exact h.1 j hjMem hxEq

private theorem finList19_pairwiseNe :
    ∀ (K : Nat), PairwiseNe19 (finList19 K)
  | 0 => rfl
  | k + 1 => by
    simp only [finList19, PairwiseNe19]
    refine ⟨?_, mapSucc_pairwiseNe k (finList19 k) (finList19_pairwiseNe k)⟩
    intro y hy heq
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    have hv : 0 = j.val + 1 := congrArg Fin.val heq
    omega

/-- Anti-Misuse Theorem 2b (Refutation of Empirical Power-Law via Skewed `99.99%` Legal Tail):
    (1) When `Mbig = 9999 * 2^r`, `99.99%` of total probability mass sits on default class `0`
        (`10000 * w(0) = 9999 * W_total`);
    (2) Yet for ANY `Mbig >= 1` and catastrophic statutory exception penalty `Lcat > 0`, any
        cutset of `Ccut` bits achieving total weighted expected loss strictly below
        `(1 + 2^(r - 1)) * Lcat` MUST satisfy `r <= Ccut` regardless of head dominance! -/
theorem refutePowerLawSkewedAuthorityTail19
    (r Mbig Ccut : Nat) (hr : 1 ≤ r) (hMbig : 1 ≤ Mbig)
    (Lcat : Int) (hLcat : 0 < Lcat)
    (enc : Fin (1 + 2 ^ r) → Fin (2 ^ Ccut))
    (dec : Fin (2 ^ Ccut) → Fin (1 + 2 ^ r))
    (hExpectedBudget :
      intSumList19 (finList19 (1 + 2 ^ r))
        (fun i => (skewedAuthorityWeight19 r Mbig i : Int) *
          skewedAuthorityLoss19 r Lcat i (dec (enc i))) <
      ((1 + 2 ^ (r - 1) : Nat) : Int) * Lcat) :
    (let m9999 := 9999 * (2 ^ r)
     10000 * skewedAuthorityWeight19 r m9999 ⟨0, by have hp := pow2_pos r; omega⟩ =
       9999 * totalWeight19 (finList19 (1 + 2 ^ r)) (skewedAuthorityWeight19 r m9999)) ∧
    r ≤ Ccut := by
  have hOnes : ∀ (ls : List (Fin (1 + 2 ^ r))), natSumList19 ls (fun _ => 1) = ls.length := by
    intro ls
    induction ls with
    | nil => rfl
    | cons _ rest ih => simp only [natSumList19, List.length_cons, ih]; omega
  refine ⟨?_, ?_⟩
  · dsimp only
    let m9999 : Nat := 9999 * (2 ^ r)
    let ls : List (Fin (1 + 2 ^ r)) := finList19 (1 + 2 ^ r)
    let z0 : Fin (1 + 2 ^ r) := ⟨0, by have hp := pow2_pos r; omega⟩
    have hHit1 : natSumList19 ls (fun i => if decide (z0.val = i.val) then 1 else 0) = 1 :=
      natSumList19_unique_hit
        (fun u v : Fin (1 + 2 ^ r) => decide (u.val = v.val))
        (fun _ => by simp only [decide_eq_true_eq])
        (fun _ _ h => Fin.ext (of_decide_eq_true h))
        ls z0 1 (finList19_pairwiseNe (1 + 2 ^ r)) (mem_finList19 (1 + 2 ^ r) z0)
    have hHitM : natSumList19 ls (fun i => if decide (z0.val = i.val) then m9999 else 0) = m9999 :=
      natSumList19_unique_hit
        (fun u v : Fin (1 + 2 ^ r) => decide (u.val = v.val))
        (fun _ => by simp only [decide_eq_true_eq])
        (fun _ _ h => Fin.ext (of_decide_eq_true h))
        ls z0 m9999 (finList19_pairwiseNe (1 + 2 ^ r)) (mem_finList19 (1 + 2 ^ r) z0)
    have hLenLs : natSumList19 ls (fun _ => 1) = 1 + 2 ^ r := by
      rw [hOnes ls, finList19_length]
    have hSplitSum :
        natSumList19 ls (skewedAuthorityWeight19 r m9999) +
        natSumList19 ls (fun i => if decide (z0.val = i.val) then 1 else 0) =
        natSumList19 ls (fun i => if decide (z0.val = i.val) then m9999 else 0) +
        natSumList19 ls (fun _ => 1) := by
      rw [← natSumList19_add, ← natSumList19_add]
      apply congrArg (natSumList19 ls)
      funext i
      unfold skewedAuthorityWeight19
      by_cases hi : i.val = 0
      · have hDec : decide (z0.val = i.val) = true := by
          simp only [decide_eq_true_eq]
          dsimp only [z0]
          exact hi.symm
        rw [if_pos hi, hDec]
        rfl
      · have hDec : decide (z0.val = i.val) = false :=
          Bool.eq_false_iff.mpr (fun ht => hi (of_decide_eq_true ht).symm)
        have hFT : ¬ (false = true) := fun h => by cases h
        rw [if_neg hi, hDec, if_neg hFT, if_neg hFT]
    rw [hHit1, hHitM, hLenLs] at hSplitSum
    unfold totalWeight19
    have hHead0 : skewedAuthorityWeight19 r (9999 * 2 ^ r) z0 = 9999 * 2 ^ r := rfl
    dsimp only [ls, m9999] at hSplitSum
    dsimp only [z0] at hHead0
    rw [hHead0]
    have hp := pow2_pos r
    omega
  · let samples := finList19 (1 + 2 ^ r)
    let unitW : Fin (1 + 2 ^ r) → Nat := fun _ => 1
    have hUnitTot : totalWeight19 samples unitW = 1 + 2 ^ r := by
      unfold totalWeight19 samples unitW
      rw [hOnes, finList19_length]
    have hUnitBall : ∀ a : Fin (1 + 2 ^ r),
        ballWeight19 samples unitW (skewedAuthorityLoss19 r Lcat) 0 a ≤ 1 := by
      intro a
      unfold ballWeight19 skewedAuthorityLoss19 unitW
      have hHit := natSumList19_unique_hit
        (fun u v : Fin (1 + 2 ^ r) => decide (u.val = v.val))
        (fun _ => by simp only [decide_eq_true_eq])
        (fun _ _ h => Fin.ext (of_decide_eq_true h))
        samples a 1
        (finList19_pairwiseNe (1 + 2 ^ r))
        (mem_finList19 (1 + 2 ^ r) a)
      have hLe : natSumList19 samples
          (fun x => if (if x.val = a.val then (0 : Int) else Lcat) ≤ 0 then 1 else 0) ≤
          natSumList19 samples (fun x => if decide (a.val = x.val) then 1 else 0) := by
        apply natSumList19_le
        intro x _hx
        by_cases hxa : x.val = a.val
        · rw [if_pos hxa]
          have hax : decide (a.val = x.val) = true := by
            simp only [decide_eq_true_eq]
            exact hxa.symm
          rw [hax]
          simp
        · rw [if_neg hxa, if_neg (by omega)]
          exact Nat.zero_le _
      exact Nat.le_trans hLe (Nat.le_of_eq hHit)
    have hFano := (discreteFanoWeightFloor19 samples unitW (skewedAuthorityLoss19 r Lcat) 0
      (2 ^ Ccut) Ccut 1 (Nat.le_refl _) enc dec hUnitBall).1
    rw [hUnitTot, Nat.mul_one] at hFano
    let errCnt := errWeight19 samples unitW (skewedAuthorityLoss19 r Lcat) 0 enc dec
    have hLossGeErr : (errCnt : Int) * Lcat ≤
        intSumList19 samples (fun i =>
          (skewedAuthorityWeight19 r Mbig i : Int) * skewedAuthorityLoss19 r Lcat i (dec (enc i))) := by
      unfold errCnt errWeight19
      rw [intSumList19_natCast, ← intSumList19_mul_right]
      apply intSumList19_le
      intro i _hi
      have hWi : (1 : Int) ≤ (skewedAuthorityWeight19 r Mbig i : Int) := by
        unfold skewedAuthorityWeight19
        split <;> omega
      unfold skewedAuthorityLoss19 unitW
      by_cases hEq : i.val = (dec (enc i)).val
      · simp [hEq]
      · rw [if_neg hEq, if_neg (by omega)]
        exact Int.mul_le_mul_of_nonneg_right hWi (by omega)
    by_cases hLow : Ccut < r
    · have hPowLe : 2 ^ Ccut ≤ 2 ^ (r - 1) :=
        Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
      have hPowR : 2 ^ r = 2 ^ (r - 1) * 2 := by
        rw [← Nat.pow_succ]
        exact congrArg (fun t => 2 ^ t) (by omega)
      have hpPrev : 0 < 2 ^ (r - 1) := pow2_pos (r - 1)
      have hErrFloor : 1 + 2 ^ (r - 1) ≤ errCnt := by
        dsimp only [errCnt]
        omega
      have hErrInt : ((1 + 2 ^ (r - 1) : Nat) : Int) ≤ (errCnt : Int) := by omega
      have hMulFloor : ((1 + 2 ^ (r - 1) : Nat) : Int) * Lcat ≤ (errCnt : Int) * Lcat :=
        Int.mul_le_mul_of_nonneg_right hErrInt (by omega)
      dsimp only [samples] at hLossGeErr
      omega
    · omega

/-- Computable coordinatewise equality test on `n`-bit statutory profiles `Fin n -> Bool`. -/
def sameBitProfile19 : (n : Nat) → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => true
  | k + 1, u, v =>
    (u ⟨0, by omega⟩ == v ⟨0, by omega⟩) &&
    sameBitProfile19 k (fun i => u ⟨i.val + 1, by omega⟩) (fun i => v ⟨i.val + 1, by omega⟩)

private theorem sameBitProfile19_eq_encode :
    ∀ (n : Nat) (u v : Fin n → Bool),
      sameBitProfile19 n u v = true → encodeBits19 n u = encodeBits19 n v
  | 0, _, _, _ => rfl
  | k + 1, u, v, h => by
    simp only [sameBitProfile19, Bool.and_eq_true] at h
    rcases h with ⟨hb, hTail⟩
    have h0 : u ⟨0, by omega⟩ = v ⟨0, by omega⟩ := by
      cases hu : u ⟨0, by omega⟩ <;> cases hv : v ⟨0, by omega⟩
      · rfl
      · rw [hu, hv] at hb; cases hb
      · rw [hu, hv] at hb; cases hb
      · rfl
    simp only [encodeBits19, h0]
    rw [sameBitProfile19_eq_encode k _ _ hTail]

/-- Explicit `n`-clause statutory task loss with tolerance `eps`:
    matching all `n` independent statutory bits incurs loss `0`, any mismatch incurs `eps + 1`. -/
def fullStatutoryTaskLoss19 (n : Nat) (eps : Int) (v a : Fin n → Bool) : Int :=
  if sameBitProfile19 n v a then 0 else eps + 1

/-- Single-clause task loss on the same `n`-bit input space (`1 <= n`). -/
def singleClauseTaskLoss19 {n : Nat} (hn : 1 ≤ n) (eps : Int) (v : Fin n → Bool) (b : Bool) : Int :=
  if v ⟨0, by omega⟩ == b then 0 else eps + 1

/-- Anti-Misuse Theorem 3 (Refutation of Universal Constant Compression Ratio):
    for ANY proposed universal constant compression ratio `rho = p / q` with `0 < p < q`,
    any input bit-length `n >= 1`, and any tolerance `eps >= 0`:
    (1) `0 < p * n` and `bRatio = (p * n) / q < n`;
    (2) the `2^n` inputs `decodeBits19 n` form an explicit `2^n`-element fooling set that is
        pairwise $\varepsilon$-incompatible under `fullStatutoryTaskLoss19 n eps`;
    (3) ANY `bRatio`-bit encoder-decoder necessarily incurs loss `> eps` on at least one input;
    (4) while `singleClauseTaskLoss19` on the same `n`-bit domain succeeds with `1` bit! -/
theorem refuteUniversalCompressionRatio19
    (p q n : Nat) (eps : Int)
    (hp : 0 < p) (hpq : p < q) (hn : 1 ≤ n) (hEps : 0 ≤ eps) :
    let bRatio : Nat := (p * n) / q
    let w : Fin (2 ^ n) → (Fin n → Bool) := fun idx => decodeBits19 n idx.val
    0 < p * n ∧
    bRatio < n ∧
    (∀ i j : Fin (2 ^ n), i ≠ j →
      ¬ ∃ a : Fin n → Bool,
        fullStatutoryTaskLoss19 n eps (w i) a ≤ eps ∧
        fullStatutoryTaskLoss19 n eps (w j) a ≤ eps) ∧
    (∀ (enc : (Fin n → Bool) → Fin (2 ^ bRatio))
       (dec : Fin (2 ^ bRatio) → (Fin n → Bool)),
      ∃ v : Fin n → Bool, eps < fullStatutoryTaskLoss19 n eps v (dec (enc v))) ∧
    (∃ (enc1 : (Fin n → Bool) → Fin (2 ^ 1)) (dec1 : Fin (2 ^ 1) → Bool),
      ∀ v : Fin n → Bool, singleClauseTaskLoss19 hn eps v (dec1 (enc1 v)) ≤ eps) := by
  let bRatio : Nat := (p * n) / q
  let w : Fin (2 ^ n) → (Fin n → Bool) := fun idx => decodeBits19 n idx.val
  have hPosPN : 0 < p * n := scale_mul_pos hp (by omega)
  have hRatioLt : bRatio < n := by
    have hq : 0 < q := by omega
    unfold bRatio
    rw [Nat.div_lt_iff_lt_mul hq, Nat.mul_comm n q]
    have hle : (p + 1) * n ≤ q * n := Nat.mul_le_mul_right n (by omega)
    rw [Nat.succ_mul] at hle
    omega
  have hIncompat : ∀ i j : Fin (2 ^ n), i ≠ j →
      ¬ ∃ a : Fin n → Bool,
        fullStatutoryTaskLoss19 n eps (w i) a ≤ eps ∧
        fullStatutoryTaskLoss19 n eps (w j) a ≤ eps := by
    intro i j hij ⟨a, ha1, ha2⟩
    unfold fullStatutoryTaskLoss19 at ha1 ha2
    cases hs1 : sameBitProfile19 n (w i) a with
    | false =>
      simp [hs1] at ha1
      omega
    | true =>
      cases hs2 : sameBitProfile19 n (w j) a with
      | false =>
        simp [hs2] at ha2
        omega
      | true =>
        have he1 := sameBitProfile19_eq_encode n (w i) a hs1
        have he2 := sameBitProfile19_eq_encode n (w j) a hs2
        unfold w at he1 he2
        rw [encodeBits19_decodeBits19 n i.val i.isLt] at he1
        rw [encodeBits19_decodeBits19 n j.val j.isLt] at he2
        exact hij (Fin.ext (he1.trans he2.symm))
  refine ⟨hPosPN, hRatioLt, hIncompat, ?_, ?_⟩
  · intro enc dec
    have hPowLt : 2 ^ bRatio < 2 ^ n := pow2_strict_mono hRatioLt
    obtain ⟨i, j, hij, hSameCode⟩ := finitePigeonholeCollision19 hPowLt (fun idx => enc (w idx))
    by_cases hi : fullStatutoryTaskLoss19 n eps (w i) (dec (enc (w i))) ≤ eps
    · by_cases hj : fullStatutoryTaskLoss19 n eps (w j) (dec (enc (w j))) ≤ eps
      · rw [hSameCode] at hi
        exact False.elim (hIncompat i j hij ⟨dec (enc (w j)), hi, hj⟩)
      · exact ⟨w j, by omega⟩
    · exact ⟨w i, by omega⟩
  · refine ⟨fun v => if v ⟨0, by omega⟩ then ⟨1, by decide⟩ else ⟨0, by decide⟩,
            fun c => decide (c.val = 1), ?_⟩
    intro v
    unfold singleClauseTaskLoss19
    cases hv : v ⟨0, by omega⟩ <;> simp [hv, hEps]

/-! ## Section 4: Metric Entropy ($L_\infty$ Packing), Conditional & Constructive PWL Bounds, and Non-Realizable Error-Budget Bridge -/

private theorem one_mul_nat (b : Nat) : 1 * b = b := by
  omega

private def splitProdFin19 : {A B : Nat} → Fin (A * B) → Fin A × Fin B
  | 0, B, u =>
    Fin.elim0 ⟨u.val, lt_of_lt_eq_nat u.isLt (zero_mul_nat B)⟩
  | a + 1, B, u =>
    if h : u.val < a * B then
      let sub := splitProdFin19 (A := a) (B := B) ⟨u.val, h⟩
      (⟨sub.1.val, by omega⟩, sub.2)
    else
      (⟨a, by omega⟩, ⟨u.val - a * B, by
        have hu : u.val < a * B + B := lt_of_lt_eq_nat u.isLt (Nat.succ_mul a B)
        omega⟩)

private def joinProdNat19 {A B : Nat} (p : Fin A × Fin B) : Nat :=
  p.1.val * B + p.2.val

private theorem joinProdNat19_splitProdFin19 :
    ∀ {A B : Nat} (u : Fin (A * B)), joinProdNat19 (splitProdFin19 u) = u.val
  | 0, B, u =>
    Fin.elim0 ⟨u.val, lt_of_lt_eq_nat u.isLt (zero_mul_nat B)⟩
  | a + 1, B, u => by
    dsimp only [splitProdFin19]
    split
    · rename_i hLt
      unfold joinProdNat19
      exact joinProdNat19_splitProdFin19 (A := a) (B := B) ⟨u.val, hLt⟩
    · unfold joinProdNat19
      dsimp only
      omega

private def unpackCube19 : (d : Nat) → (S : Nat) → Fin (S ^ d) → (Fin d → Fin S)
  | 0, _, _, j => Fin.elim0 j
  | k + 1, S, idx, j =>
    let p := splitProdFin19 (A := S ^ k) (B := S)
      ⟨idx.val, lt_of_lt_eq_nat idx.isLt (Nat.pow_succ S k)⟩
    if hj : j.val < k then unpackCube19 k S p.1 ⟨j.val, hj⟩
    else p.2

private def packCube19 : (d : Nat) → (B : Nat) → (Fin d → Fin B) → Fin (B ^ d)
  | 0, S, _ => ⟨0, by have h0 : S ^ 0 = 1 := Nat.pow_zero S; omega⟩
  | k + 1, B, coords =>
    ⟨(packCube19 k B (fun j => coords ⟨j.val, by omega⟩)).val * B + (coords ⟨k, by omega⟩).val, by
      have h1 : (packCube19 k B (fun j => coords ⟨j.val, by omega⟩)).val + 1 ≤ B ^ k := by
        have hLt := (packCube19 k B (fun j => coords ⟨j.val, by omega⟩)).isLt
        omega
      have h2 : ((packCube19 k B (fun j => coords ⟨j.val, by omega⟩)).val + 1) * B ≤ (B ^ k) * B :=
        Nat.mul_le_mul_right B h1
      rw [Nat.add_mul, one_mul_nat] at h2
      have hPow : B ^ (k + 1) = (B ^ k) * B := Nat.pow_succ B k
      have h3 := (coords ⟨k, by omega⟩).isLt
      omega⟩

private theorem packCube19_congr :
    ∀ (d B : Nat) (c1 c2 : Fin d → Fin B),
      (∀ j : Fin d, c1 j = c2 j) → packCube19 d B c1 = packCube19 d B c2
  | 0, _, _, _, _ => rfl
  | k + 1, B, c1, c2, hEq => by
    apply Fin.ext
    simp only [packCube19]
    have hHead := congrArg Fin.val (packCube19_congr k B
      (fun j => c1 ⟨j.val, by omega⟩) (fun j => c2 ⟨j.val, by omega⟩)
      (fun j => hEq ⟨j.val, by omega⟩))
    have hLast := congrArg Fin.val (hEq ⟨k, by omega⟩)
    rw [hHead, hLast]

private theorem packCube19_unpackCube19 :
    ∀ (d S : Nat) (idx : Fin (S ^ d)), packCube19 d S (unpackCube19 d S idx) = idx
  | 0, S, idx => by
    apply Fin.ext
    have h : idx.val < 1 := lt_of_lt_eq_nat idx.isLt (Nat.pow_zero S)
    simp only [packCube19]
    omega
  | k + 1, S, idx => by
    let idxCast : Fin ((S ^ k) * S) :=
      ⟨idx.val, lt_of_lt_eq_nat idx.isLt (Nat.pow_succ S k)⟩
    let p := splitProdFin19 idxCast
    apply Fin.ext
    simp only [packCube19]
    have hHeadCongr : packCube19 k S
        (fun j : Fin k => unpackCube19 (k + 1) S idx ⟨j.val, by omega⟩) =
        packCube19 k S (unpackCube19 k S p.1) := by
      apply packCube19_congr k S
      intro j
      dsimp only [unpackCube19]
      split
      · exact congrArg (unpackCube19 k S p.1) (Fin.ext rfl)
      · rename_i hNotLt
        exact False.elim (hNotLt j.isLt)
    have hLast : unpackCube19 (k + 1) S idx ⟨k, by omega⟩ = p.2 := by
      dsimp only [unpackCube19]
      split
      · omega
      · rfl
    rw [hHeadCongr, packCube19_unpackCube19 k S p.1, hLast]
    exact joinProdNat19_splitProdFin19 idxCast

private theorem packCube19_inj :
    ∀ (d B : Nat) (c1 c2 : Fin d → Fin B),
      packCube19 d B c1 = packCube19 d B c2 → ∀ j : Fin d, c1 j = c2 j
  | 0, _, _, _, _, j => Fin.elim0 j
  | k + 1, B, c1, c2, hEq, j => by
    have hVal : (packCube19 k B (fun u => c1 ⟨u.val, by omega⟩)).val * B + (c1 ⟨k, by omega⟩).val =
        (packCube19 k B (fun u => c2 ⟨u.val, by omega⟩)).val * B + (c2 ⟨k, by omega⟩).val :=
      congrArg Fin.val hEq
    let h1 := packCube19 k B (fun u => c1 ⟨u.val, by omega⟩)
    let h2 := packCube19 k B (fun u => c2 ⟨u.val, by omega⟩)
    change h1.val * B + (c1 ⟨k, by omega⟩).val = h2.val * B + (c2 ⟨k, by omega⟩).val at hVal
    have hr1 : (c1 ⟨k, by omega⟩).val < B := (c1 ⟨k, by omega⟩).isLt
    have hr2 : (c2 ⟨k, by omega⟩).val < B := (c2 ⟨k, by omega⟩).isLt
    have hHeadVal : h1.val = h2.val := by
      by_cases hlt : h1.val < h2.val
      · have hm := Nat.mul_le_mul_right B (show h1.val + 1 ≤ h2.val by omega)
        rw [Nat.add_mul, one_mul_nat] at hm
        omega
      · by_cases hgt : h2.val < h1.val
        · have hm := Nat.mul_le_mul_right B (show h2.val + 1 ≤ h1.val by omega)
          rw [Nat.add_mul, one_mul_nat] at hm
          omega
        · omega
    have hLastVal : (c1 ⟨k, by omega⟩).val = (c2 ⟨k, by omega⟩).val := by
      rw [hHeadVal] at hVal
      omega
    by_cases hjk : j.val = k
    · have hjEq : j = ⟨k, by omega⟩ := Fin.ext hjk
      rw [hjEq]
      exact Fin.ext hLastVal
    · let jPrev : Fin k := ⟨j.val, by have := j.isLt; omega⟩
      have hSub := packCube19_inj k B
        (fun u => c1 ⟨u.val, by omega⟩) (fun u => c2 ⟨u.val, by omega⟩)
        (Fin.ext hHeadVal) jPrev
      have hjEq : (⟨jPrev.val, by omega⟩ : Fin (k + 1)) = j := Fin.ext rfl
      simpa [hjEq] using hSub

/-- Integer $L_\infty$-box ball packing lower bound: `m` pairwise-disjoint radius-`rho`
    integer $L_\infty$-balls centered inside `[-R, R]^d` satisfy
    `m * (2 * rho + 1)^d <= (2 * (R + rho) + 1)^d`. -/
theorem linfDisjointBallsVolumeBound19
    (m d R rho : Nat) (centers : Fin m → Fin d → Int)
    (hBox : ∀ (i : Fin m) (j : Fin d), iabs (centers i j) ≤ (R : Int))
    (hDisjoint : ∀ i1 i2 : Fin m, i1 ≠ i2 →
      ¬ ∃ z : Fin d → Int,
        (∀ j : Fin d, iabs (z j - centers i1 j) ≤ (rho : Int)) ∧
        (∀ j : Fin d, iabs (z j - centers i2 j) ≤ (rho : Int))) :
    m * (2 * rho + 1) ^ d ≤ (2 * (R + rho) + 1) ^ d := by
  let S : Nat := 2 * rho + 1
  let B : Nat := 2 * (R + rho) + 1
  let zPt : Fin (m * S ^ d) → Fin d → Int := fun u j =>
    let p := splitProdFin19 (A := m) (B := S ^ d) u
    let off := unpackCube19 d S p.2 j
    centers p.1 j + (off.val : Int) - (rho : Int)
  have hInBall : ∀ (u : Fin (m * S ^ d)) (j : Fin d),
      iabs (zPt u j - centers (splitProdFin19 u).1 j) ≤ (rho : Int) := by
    intro u j
    have hoff : (unpackCube19 d S (splitProdFin19 (A := m) (B := S ^ d) u).2 j).val < 2 * rho + 1 :=
      (unpackCube19 d S (splitProdFin19 (A := m) (B := S ^ d) u).2 j).isLt
    have hDiff : zPt u j - centers (splitProdFin19 u).1 j =
        ((unpackCube19 d S (splitProdFin19 (A := m) (B := S ^ d) u).2 j).val : Int) - (rho : Int) := by
      unfold zPt
      dsimp only
      omega
    rw [hDiff]
    apply (iabs_le_iff _ _).mpr
    omega
  have hShiftedBounds : ∀ (u : Fin (m * S ^ d)) (j : Fin d),
      0 ≤ zPt u j + ((R + rho : Nat) : Int) ∧
      (zPt u j + ((R + rho : Nat) : Int)).toNat < B := by
    intro u j
    have hc := (iabs_le_iff _ _).mp (hBox (splitProdFin19 u).1 j)
    have hb := (iabs_le_iff _ _).mp (hInBall u j)
    unfold B
    omega
  let shifted : Fin (m * S ^ d) → Fin d → Fin B := fun u j =>
    ⟨(zPt u j + ((R + rho : Nat) : Int)).toNat, (hShiftedBounds u j).2⟩
  let f : Fin (m * S ^ d) → Fin (B ^ d) := fun u => packCube19 d B (shifted u)
  apply finiteInjectionBound19 f
  intro u1 u2 hfEq
  have hCoordEq : ∀ j : Fin d, shifted u1 j = shifted u2 j :=
    packCube19_inj d B (shifted u1) (shifted u2) hfEq
  have hZEq : ∀ j : Fin d, zPt u1 j = zPt u2 j := by
    intro j
    have hv := congrArg Fin.val (hCoordEq j)
    dsimp only [shifted] at hv
    have hnn1 := (hShiftedBounds u1 j).1
    have hnn2 := (hShiftedBounds u2 j).1
    have hr1 : ((zPt u1 j + ((R + rho : Nat) : Int)).toNat : Int) =
        zPt u1 j + ((R + rho : Nat) : Int) := by omega
    have hr2 : ((zPt u2 j + ((R + rho : Nat) : Int)).toNat : Int) =
        zPt u2 j + ((R + rho : Nat) : Int) := by omega
    rw [hv] at hr1
    omega
  let p1 := splitProdFin19 (A := m) (B := S ^ d) u1
  let p2 := splitProdFin19 (A := m) (B := S ^ d) u2
  have hCenterIdxEq : p1.1 = p2.1 := by
    by_cases hne : p1.1 = p2.1
    · exact hne
    · refine False.elim (hDisjoint p1.1 p2.1 hne ⟨zPt u1, hInBall u1, ?_⟩)
      intro j
      rw [hZEq j]
      exact hInBall u2 j
  have hOffEq : ∀ j : Fin d, unpackCube19 d S p1.2 j = unpackCube19 d S p2.2 j := by
    intro j
    have hz := hZEq j
    unfold zPt at hz
    change centers p1.1 j + ((unpackCube19 d S p1.2 j).val : Int) - (rho : Int) =
      centers p2.1 j + ((unpackCube19 d S p2.2 j).val : Int) - (rho : Int) at hz
    rw [hCenterIdxEq] at hz
    exact Fin.ext (by omega)
  have hQEq : p1.2 = p2.2 := by
    rw [← packCube19_unpackCube19 d S p1.2, ← packCube19_unpackCube19 d S p2.2]
    exact packCube19_congr d S _ _ hOffEq
  have hPairEq : p1 = p2 := Prod.ext hCenterIdxEq hQEq
  have hJoin := congrArg (joinProdNat19 (A := m) (B := S ^ d)) hPairEq
  rw [joinProdNat19_splitProdFin19 u1, joinProdNat19_splitProdFin19 u2] at hJoin
  exact Fin.ext hJoin

/-- Task-level metric entropy lower bound: if a `d`-dimensional representation in `[-R, R]^d`
    tolerates $L_\infty$ noise `<= rho` while achieving task loss `<= eps` on `m` pairwise
    $\varepsilon$-incompatible inputs, then `m * (2 * rho + 1)^d <= (2 * (R + rho) + 1)^d`. -/
theorem metricEntropyTaskPackingLowerBound19 {X Action : Type}
    (m d R rho : Nat) (rep : X → Fin d → Int) (readout : (Fin d → Int) → Action)
    (loss : X → Action → Int) (eps : Int) (w : Fin m → X)
    (hBox : ∀ (i : Fin m) (j : Fin d), iabs (rep (w i) j) ≤ (R : Int))
    (hRobust : ∀ (i : Fin m) (z : Fin d → Int),
      (∀ j : Fin d, iabs (z j - rep (w i) j) ≤ (rho : Int)) →
      loss (w i) (readout z) ≤ eps)
    (hIncompat : ∀ i1 i2 : Fin m, i1 ≠ i2 →
      ¬ ∃ a : Action, loss (w i1) a ≤ eps ∧ loss (w i2) a ≤ eps) :
    m * (2 * rho + 1) ^ d ≤ (2 * (R + rho) + 1) ^ d := by
  apply linfDisjointBallsVolumeBound19 m d R rho (fun i => rep (w i)) hBox
  intro i1 i2 hne ⟨z, hz1, hz2⟩
  exact hIncompat i1 i2 hne ⟨readout z, hRobust i1 z hz1, hRobust i2 z hz2⟩

/-- Constructive shared multi-coordinate piecewise-linear readout over arbitrary dimension `d`
    and variable knot counts per coordinate (zero fixed-depth assumption, directly reusing `Cell18.pieces`). -/
def evalSharedPWL19 (bias : Int) : List Cell18.Knots → List Int → Int
  | [], _ => bias
  | _, [] => bias
  | ks :: kRest, x :: xRest => Cell18.pieces x ks + evalSharedPWL19 bias kRest xRest

/-- Total slope-variation Lipschitz constant `L_dec = sum_j variation(ks_j)` of `evalSharedPWL19`. -/
def totalVariationPWL19 : List Cell18.Knots → Int
  | [] => 0
  | ks :: kRest => Cell18.variation ks + totalVariationPWL19 kRest

private theorem cell18_variation_nonneg : ∀ (ks : Cell18.Knots), 0 ≤ Cell18.variation ks
  | [] => Int.le_refl 0
  | (_, w) :: rest => by
    simp only [Cell18.variation]
    have hw := iabs_nonneg w
    have hrest := cell18_variation_nonneg rest
    omega

/-- Constructive $L_\infty$-Lipschitz perturbation theorem for `evalSharedPWL19`. -/
theorem evalSharedPWL19_lipschitz (bias : Int) (knotBanks : List Cell18.Knots)
    {xs ys : List Int} {deltaQuant : Int}
    (hDelta : 0 ≤ deltaQuant) (hClose : VecClose19 deltaQuant xs ys) :
    iabs (evalSharedPWL19 bias knotBanks xs - evalSharedPWL19 bias knotBanks ys) ≤
      totalVariationPWL19 knotBanks * deltaQuant := by
  induction hClose generalizing knotBanks with
  | nil =>
    have hNil : ∀ (bs : List Cell18.Knots), evalSharedPWL19 bias bs [] = bias := by
      intro bs
      cases bs <;> rfl
    have hVarNonneg : ∀ (bs : List Cell18.Knots), 0 ≤ totalVariationPWL19 bs := by
      intro bs
      induction bs with
      | nil => exact Int.le_refl 0
      | cons ks rest ih =>
        simp only [totalVariationPWL19]
        have h1 := cell18_variation_nonneg ks
        omega
    rw [hNil knotBanks, Int.sub_self, iabs_zero]
    exact Int.mul_nonneg (hVarNonneg knotBanks) hDelta
  | @cons x y xsTail ysTail hxy _ ih =>
    cases knotBanks with
    | nil =>
      simp [evalSharedPWL19, totalVariationPWL19]
    | cons ks kRest =>
      simp only [evalSharedPWL19, totalVariationPWL19, Int.add_mul]
      have hSplit : (Cell18.pieces x ks + evalSharedPWL19 bias kRest xsTail) -
          (Cell18.pieces y ks + evalSharedPWL19 bias kRest ysTail) =
          (Cell18.pieces x ks - Cell18.pieces y ks) +
          (evalSharedPWL19 bias kRest xsTail - evalSharedPWL19 bias kRest ysTail) := by
        omega
      rw [hSplit]
      have hTri := iabs_add_le (Cell18.pieces x ks - Cell18.pieces y ks)
        (evalSharedPWL19 bias kRest xsTail - evalSharedPWL19 bias kRest ysTail)
      have hHead := Cell18.hinge x y deltaQuant hxy ks
      have hTail := ih kRest
      omega

/-- Explicit non-vacuous external structural-realizability and knot-approximation obligations
    for conditional separable piecewise-linear error propagation over `samples : List X`.
    When no cross-coordinate interaction features are constructed, `epsUnreal` captures the
    uneliminated external representation residual between the true target `targetFn` and the
    separable additive ideal response `idealFn ∘ zTrueFn`. -/
structure ExternalRealizabilityObligationsB19 {X : Type}
    (samples : List X)
    (targetFn : X → Int)
    (zTrueFn : X → List Int)
    (zQuantFn : X → CutRepresentation19)
    (idealFn : List Int → Int)
    (bias : Int)
    (knotBanks : List Cell18.Knots)
    (epsUnreal deltaQuant epsPwl : Int) : Prop where
  nonemptyDomain : samples ≠ []
  quantNonneg : 0 ≤ deltaQuant
  quantClose : ∀ x ∈ samples, VecClose19 deltaQuant (zQuantFn x).coords (zTrueFn x)
  structuralRealizability : ∀ x ∈ samples, iabs (idealFn (zTrueFn x) - targetFn x) ≤ epsUnreal
  splineApproximation :
    ∀ x ∈ samples, iabs (evalSharedPWL19 bias knotBanks (zTrueFn x) - idealFn (zTrueFn x)) ≤ epsPwl

/-- Conditional triangle error-propagation bound for separable quantized `evalSharedPWL19`
    readouts: given external structural-realizability obligation `hUnreal` and external 1D
    knot-approximation obligation `hPwl`, derives `0 <= epsUnreal` and bounds total score
    deviation by `epsUnreal + totalVariationPWL19 knotBanks * deltaQuant + epsPwl`.
    Note: `epsUnreal` is an external structural obligation, NOT automatically zero and NOT
    eliminated merely by widening 1D per-coordinate knot banks. -/
theorem conditionalQuantizedPWLErrorPropagation19
    (targetVal idealAtZ bias : Int)
    (knotBanks : List Cell18.Knots)
    (zTrue : List Int) (zQuant : CutRepresentation19)
    (epsUnreal deltaQuant epsPwl : Int)
    (hDeltaNonneg : 0 ≤ deltaQuant)
    (hClose : VecClose19 deltaQuant zQuant.coords zTrue)
    (hUnreal : iabs (idealAtZ - targetVal) ≤ epsUnreal)
    (hPwl : iabs (evalSharedPWL19 bias knotBanks zTrue - idealAtZ) ≤ epsPwl) :
    0 ≤ epsUnreal ∧
    iabs (evalSharedPWL19 bias knotBanks zQuant.coords - targetVal) ≤
      epsUnreal + totalVariationPWL19 knotBanks * deltaQuant + epsPwl := by
  have hUnrealNonneg : 0 ≤ epsUnreal :=
    Int.le_trans (iabs_nonneg (idealAtZ - targetVal)) hUnreal
  have hQuantErr := evalSharedPWL19_lipschitz bias knotBanks hDeltaNonneg hClose
  have hTri1 := distillation_pointwise_triangle
    (evalSharedPWL19 bias knotBanks zQuant.coords)
    (evalSharedPWL19 bias knotBanks zTrue)
    idealAtZ
    (totalVariationPWL19 knotBanks * deltaQuant)
    epsPwl
    hQuantErr
    hPwl
  have hTri2 := distillation_pointwise_triangle
    (evalSharedPWL19 bias knotBanks zQuant.coords)
    idealAtZ
    targetVal
    (totalVariationPWL19 knotBanks * deltaQuant + epsPwl)
    epsUnreal
    hTri1
    hUnreal
  exact ⟨hUnrealNonneg, by omega⟩

/-- Per-coordinate heterogeneous 4-term conditional error-propagation bound for separable splines
    (`epsUnreal + sum_j L_j * deltaQ_j + sum_j epsSpline_j + deltaArith`), where `hUnreal` and
    `hSpline` are explicit external structural-realizability and 1D spline obligations. -/
theorem sharedLowDimPWLConditionalFourTermBound19
    (d : Nat) (gStar fHat c0 : Int)
    (zTrue zQuant : Fin d → Int)
    (fIdeal fSpline : Fin d → Int → Int)
    (lip deltaQ epsSpline : Fin d → Nat)
    (epsUnreal deltaArith : Nat)
    (hUnreal : iabs ((c0 + intSumFin19 d (fun j => fIdeal j (zTrue j))) - gStar) ≤ (epsUnreal : Int))
    (hQuant : ∀ j : Fin d, iabs (zQuant j - zTrue j) ≤ (deltaQ j : Int))
    (hLip : ∀ (j : Fin d) (u v : Int),
      iabs (fIdeal j u - fIdeal j v) ≤ (lip j : Int) * iabs (u - v))
    (hSpline : ∀ j : Fin d, iabs (fSpline j (zQuant j) - fIdeal j (zQuant j)) ≤ (epsSpline j : Int))
    (hArith : iabs (fHat - (c0 + intSumFin19 d (fun j => fSpline j (zQuant j)))) ≤ (deltaArith : Int)) :
    iabs (fHat - gStar) ≤
      (epsUnreal : Int) +
      intSumFin19 d (fun j => (lip j : Int) * (deltaQ j : Int)) +
      intSumFin19 d (fun j => (epsSpline j : Int)) +
      (deltaArith : Int) := by
  have hCoordSum : ∀ (k : Nat) (g1 g2 : Fin k → Int) (bnd : Fin k → Int),
      (∀ j : Fin k, iabs (g1 j - g2 j) ≤ bnd j) →
      iabs (intSumFin19 k g1 - intSumFin19 k g2) ≤ intSumFin19 k bnd := by
    intro k
    induction k with
    | zero =>
      intro _ _ _ _
      simp [intSumFin19]
    | succ m ih =>
      intro g1 g2 bnd hB
      simp only [intSumFin19]
      have hSplit : (intSumFin19 m (fun i => g1 ⟨i.val, by omega⟩) + g1 ⟨m, by omega⟩) -
          (intSumFin19 m (fun i => g2 ⟨i.val, by omega⟩) + g2 ⟨m, by omega⟩) =
          (intSumFin19 m (fun i => g1 ⟨i.val, by omega⟩) - intSumFin19 m (fun i => g2 ⟨i.val, by omega⟩)) +
          (g1 ⟨m, by omega⟩ - g2 ⟨m, by omega⟩) := by
        omega
      rw [hSplit]
      have hTri := iabs_add_le
        (intSumFin19 m (fun i => g1 ⟨i.val, by omega⟩) - intSumFin19 m (fun i => g2 ⟨i.val, by omega⟩))
        (g1 ⟨m, by omega⟩ - g2 ⟨m, by omega⟩)
      have hPrev := ih _ _ _ (fun i => hB ⟨i.val, by omega⟩)
      have hLast := hB ⟨m, by omega⟩
      omega
  have hSplineSum : iabs ((c0 + intSumFin19 d (fun j => fSpline j (zQuant j))) -
      (c0 + intSumFin19 d (fun j => fIdeal j (zQuant j)))) ≤
      intSumFin19 d (fun j => (epsSpline j : Int)) := by
    rw [show (c0 + intSumFin19 d (fun j => fSpline j (zQuant j))) -
      (c0 + intSumFin19 d (fun j => fIdeal j (zQuant j))) =
      intSumFin19 d (fun j => fSpline j (zQuant j)) - intSumFin19 d (fun j => fIdeal j (zQuant j)) by omega]
    exact hCoordSum d _ _ _ hSpline
  have hLipSum : iabs ((c0 + intSumFin19 d (fun j => fIdeal j (zQuant j))) -
      (c0 + intSumFin19 d (fun j => fIdeal j (zTrue j)))) ≤
      intSumFin19 d (fun j => (lip j : Int) * (deltaQ j : Int)) := by
    rw [show (c0 + intSumFin19 d (fun j => fIdeal j (zQuant j))) -
      (c0 + intSumFin19 d (fun j => fIdeal j (zTrue j))) =
      intSumFin19 d (fun j => fIdeal j (zQuant j)) - intSumFin19 d (fun j => fIdeal j (zTrue j)) by omega]
    apply hCoordSum d
    intro j
    have hl := hLip j (zQuant j) (zTrue j)
    have hq := Int.mul_le_mul_of_nonneg_left (hQuant j) (show 0 ≤ (lip j : Int) by omega)
    omega
  have h1 := distillation_pointwise_triangle fHat
    (c0 + intSumFin19 d (fun j => fSpline j (zQuant j)))
    (c0 + intSumFin19 d (fun j => fIdeal j (zQuant j)))
    (deltaArith : Int)
    (intSumFin19 d (fun j => (epsSpline j : Int)))
    hArith hSplineSum
  have h2 := distillation_pointwise_triangle fHat
    (c0 + intSumFin19 d (fun j => fIdeal j (zQuant j)))
    (c0 + intSumFin19 d (fun j => fIdeal j (zTrue j)))
    ((deltaArith : Int) + intSumFin19 d (fun j => (epsSpline j : Int)))
    (intSumFin19 d (fun j => (lip j : Int) * (deltaQ j : Int)))
    h1 hLipSum
  have h3 := distillation_pointwise_triangle fHat
    (c0 + intSumFin19 d (fun j => fIdeal j (zTrue j)))
    gStar
    ((deltaArith : Int) + intSumFin19 d (fun j => (epsSpline j : Int)) +
      intSumFin19 d (fun j => (lip j : Int) * (deltaQ j : Int)))
    (epsUnreal : Int)
    h2 hUnreal
  omega

/-- Scaled binary XOR target on `{0, 1} x {0, 1}`: `g_S(0,0) = 0`, `g_S(1,1) = 0`,
    `g_S(0,1) = S`, `g_S(1,0) = S` (unit XOR corresponds to `S = 1`, where `g_1(0,1) + g_1(1,0) = 2`). -/
def scaledXorTarget19 (S x y : Int) : Int :=
  if x + y = 1 then S else 0

/-- Separable-additive spline XOR irreducible structural-error floor:
    (1) Any separable additive model `s(x, y) = c + f(x) + h(y)` (regardless of 1D knot count or
        functional complexity of `f` and `h`) satisfies the exact identity
        `s(0,0) + s(1,1) = s(0,1) + s(1,0)`;
    (2) Against `scaledXorTarget19 S` (`S > 0`), uniform 4-point error `<= eps` on `{0,1}^2`
        forces `2 * S <= 4 * eps` and `0 < eps` (at unit `S = 1`, `2 <= 4 * eps`, i.e., `eps >= 1/2`);
    (3) Specifically, `evalSharedPWL19 bias [ksX, ksY] [x, y]` with ANY 1D `Cell18.Knots` banks
        `ksX, ksY` of arbitrary width obeys `2 * S <= 4 * eps` whenever all 4 binary points
        have pointwise error `<= eps`. -/
theorem separableAdditiveSplineXORFloor19
    (c S eps : Int) (f h : Int → Int)
    (bias : Int) (ksX ksY : Cell18.Knots)
    (hS : 0 < S) :
    let s : Int → Int → Int := fun x y => c + f x + h y
    (s 0 0 + s 1 1 = s 0 1 + s 1 0) ∧
    ((iabs (s 0 0 - scaledXorTarget19 S 0 0) ≤ eps ∧
      iabs (s 0 1 - scaledXorTarget19 S 0 1) ≤ eps ∧
      iabs (s 1 0 - scaledXorTarget19 S 1 0) ≤ eps ∧
      iabs (s 1 1 - scaledXorTarget19 S 1 1) ≤ eps) →
      2 * S ≤ 4 * eps ∧ 0 < eps) ∧
    ((∀ p ∈ ([(0, 0), (0, 1), (1, 0), (1, 1)] : List (Int × Int)),
        iabs (evalSharedPWL19 bias [ksX, ksY] [p.1, p.2] - scaledXorTarget19 S p.1 p.2) ≤ eps) →
      2 * S ≤ 4 * eps ∧ 0 < eps) := by
  dsimp only
  refine ⟨by omega, ?_, ?_⟩
  · intro ⟨h00, h01, h10, h11⟩
    have hv00 : scaledXorTarget19 S 0 0 = 0 := rfl
    have hv01 : scaledXorTarget19 S 0 1 = S := rfl
    have hv10 : scaledXorTarget19 S 1 0 = S := rfl
    have hv11 : scaledXorTarget19 S 1 1 = 0 := rfl
    rw [hv00] at h00
    rw [hv01] at h01
    rw [hv10] at h10
    rw [hv11] at h11
    have b00 := (iabs_le_iff _ _).mp h00
    have b01 := (iabs_le_iff _ _).mp h01
    have b10 := (iabs_le_iff _ _).mp h10
    have b11 := (iabs_le_iff _ _).mp h11
    omega
  · intro hAll
    have h00 := hAll (0, 0) (by simp)
    have h01 := hAll (0, 1) (by simp)
    have h10 := hAll (1, 0) (by simp)
    have h11 := hAll (1, 1) (by simp)
    simp only [evalSharedPWL19] at h00 h01 h10 h11
    have hv00 : scaledXorTarget19 S 0 0 = 0 := rfl
    have hv01 : scaledXorTarget19 S 0 1 = S := rfl
    have hv10 : scaledXorTarget19 S 1 0 = S := rfl
    have hv11 : scaledXorTarget19 S 1 1 = 0 := rfl
    rw [hv00] at h00
    rw [hv01] at h01
    rw [hv10] at h10
    rw [hv11] at h11
    have b00 := (iabs_le_iff _ _).mp h00
    have b01 := (iabs_le_iff _ _).mp h01
    have b10 := (iabs_le_iff _ _).mp h10
    have b11 := (iabs_le_iff _ _).mp h11
    omega

/-- Total bit capacity `dim * bitWidth` of a quantized `CutRepresentation19`. -/
def cutBitCapacity19 (c : CutRepresentation19) : Nat :=
  c.dim * c.bitWidth

private theorem pow2_int_pos : ∀ (n : Nat), 1 ≤ (2 ^ n : Int)
  | 0 => by decide
  | k + 1 => by
    have ih := pow2_int_pos k
    rw [Int.pow_succ]
    omega

private theorem binary_coordInBitRange19 {b : Nat} (hb : 2 ≤ b) {v : Int}
    (hv : v = 0 ∨ v = 1) : coordInBitRange19 b v = true := by
  cases b with
  | zero => omega
  | succ m =>
    cases m with
    | zero => omega
    | succ k =>
      simp only [coordInBitRange19, bitLo19, bitHi19, decide_eq_true_eq]
      have hPos : 1 ≤ (2 ^ k : Int) := pow2_int_pos k
      rw [Int.pow_succ]
      rcases hv with rfl | rfl <;> omega

/-- Explicit two-parent piecewise-linear interaction feature `z_12(x, y) = max(0, x + y - 1)`. -/
def crossHingeFeature19 (x y : Int) : Int :=
  Program.act true (x + y - 1)

/-- 2-coordinate separable cutset representation `[x, y]` (`dim = 2`, bit cost `2 * b`). -/
def sepBinaryCutRep19 (b : Nat) (x y : Int) : CutRepresentation19 :=
  { dim := 2, bitWidth := b, coords := [x, y] }

/-- 3-coordinate cross-interaction cutset representation `[x, y, max(0, x + y - 1)]`
    (`dim = 3`, adding `+1` two-parent hinge operator node and `+b` cutset bits). -/
def crossXorCutRep19 (b : Nat) (x y : Int) : CutRepresentation19 :=
  { dim := 3, bitWidth := b, coords := [x, y, crossHingeFeature19 x y] }

/-- Explicit 3-coordinate `Cell18.Knots` readout `S * max(0, x) + S * max(0, y) - 2 * S * max(0, z_12)`. -/
def crossXorKnotBanks19 (S : Int) : List Cell18.Knots :=
  [[(0, S)], [(0, S)], [(0, -2 * S)]]

/-- Non-vacuity theorem for `ExternalRealizabilityObligationsB19`:
    (1) Satisfiable with `epsUnreal = 0, deltaQuant = 0, epsPwl = 0` on additive binary sum `x + y`;
    (2) Refutable (`¬ ExternalRealizabilityObligationsB19 ...`) with `epsUnreal = 0` on unit binary
        XOR `scaledXorTarget19 1` for EVERY separable additive ideal model `c + f x + h y`. -/
theorem externalRealizabilityObligationsB19NonVacuous :
    let domain : List (Int × Int) := [(0, 0), (0, 1), (1, 0), (1, 1)]
    let zTrueFn : Int × Int → List Int := fun p => [p.1, p.2]
    let zQuantFn : Int × Int → CutRepresentation19 := fun p => sepBinaryCutRep19 2 p.1 p.2
    (ExternalRealizabilityObligationsB19 domain
      (fun p => p.1 + p.2) zTrueFn zQuantFn
      (evalSharedPWL19 0 [[(0, 1)], [(0, 1)]])
      0 [[(0, 1)], [(0, 1)]] 0 0 0) ∧
    (∀ (c deltaQuant epsPwl : Int) (f h : Int → Int) (bias : Int) (knotBanks : List Cell18.Knots),
      ¬ ExternalRealizabilityObligationsB19 domain
          (fun p => scaledXorTarget19 1 p.1 p.2) zTrueFn zQuantFn
          (fun zs => match zs with | [x, y] => c + f x + h y | _ => 0)
          bias knotBanks 0 deltaQuant epsPwl) := by
  refine ⟨?_, ?_⟩
  · refine
      { nonemptyDomain := by decide
        quantNonneg := Int.le_refl 0
        quantClose := ?_
        structuralRealizability := ?_
        splineApproximation := ?_ }
    · intro p hp
      have hCases : p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 1) := by simpa using hp
      rcases hCases with rfl | rfl | rfl | rfl <;>
        exact VecClose19.cons (by decide) (VecClose19.cons (by decide) VecClose19.nil)
    · intro p hp
      have hCases : p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 1) := by simpa using hp
      rcases hCases with rfl | rfl | rfl | rfl <;> decide
    · intro p hp
      have hCases : p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 1) := by simpa using hp
      rcases hCases with rfl | rfl | rfl | rfl <;> decide
  · intro c deltaQuant epsPwl f h bias knotBanks hOb
    have h00 := hOb.structuralRealizability (0, 0) (by simp)
    have h01 := hOb.structuralRealizability (0, 1) (by simp)
    have h10 := hOb.structuralRealizability (1, 0) (by simp)
    have h11 := hOb.structuralRealizability (1, 1) (by simp)
    dsimp only at h00 h01 h10 h11
    have hFloor := (separableAdditiveSplineXORFloor19 c 1 0 f h bias [] [] (by omega)).2.1
      ⟨h00, h01, h10, h11⟩
    omega

/-- Constructive uniform-grid cell selector on `[x0, x0 + m * d]`, scanning `(m + 1)` grid nodes
    `x0 + k * d` (`k : Fin (m + 1)`) without floating-point or division operators. -/
def gridCellIndex19 (x0 : Int) (d : Nat) : (m : Nat) → Int → Fin (m + 1)
  | 0, _ => ⟨0, by omega⟩
  | k + 1, x =>
    if x ≤ x0 + (d : Int) then ⟨0, by omega⟩
    else
      let sub := gridCellIndex19 (x0 + (d : Int)) d k x
      ⟨sub.val + 1, by omega⟩

/-- Constructive 1D quantized uniform-grid table evaluator reading the selected grid sample. -/
def evalUniformGridLookup19 (x0 : Int) (d m : Nat) (qVals : Fin (m + 1) → Int) (x : Int) : Int :=
  qVals (gridCellIndex19 x0 d m x)

private theorem gridCellIndex19_dist_le :
    ∀ (m : Nat) (x0 : Int) (d : Nat) (x : Int),
      x0 ≤ x → x ≤ x0 + (m : Int) * (d : Int) →
      iabs (x - (x0 + ((gridCellIndex19 x0 d m x).val : Int) * (d : Int))) ≤ (d : Int)
  | 0, x0, d, x, hLo, hHi => by
    simp only [gridCellIndex19]
    have hZero : ((0 : Nat) : Int) * (d : Int) = 0 := by simp
    rw [hZero] at hHi ⊢
    apply (iabs_le_iff _ _).mpr
    omega
  | k + 1, x0, d, x, hLo, hHi => by
    simp only [gridCellIndex19]
    by_cases hFirst : x ≤ x0 + (d : Int)
    · rw [if_pos hFirst]
      dsimp only
      have hZero : ((0 : Nat) : Int) * (d : Int) = 0 := by simp
      rw [hZero]
      apply (iabs_le_iff _ _).mpr
      omega
    · rw [if_neg hFirst]
      dsimp only
      have hStepHi : x ≤ (x0 + (d : Int)) + (k : Int) * (d : Int) := by
        have h1 := nat_mul_cast_int (k + 1) d
        have h2 := nat_mul_cast_int k d
        have hNatCast : (((k + 1) * d : Nat) : Int) = ((k * d : Nat) : Int) + (d : Int) := by
          rw [Nat.succ_mul]
          omega
        omega
      have hSub := gridCellIndex19_dist_le k (x0 + (d : Int)) d x (by omega) hStepHi
      have hShiftEq :
          (x0 + (d : Int)) + (((gridCellIndex19 (x0 + (d : Int)) d k x).val : Int) * (d : Int)) =
          x0 + ((((gridCellIndex19 (x0 + (d : Int)) d k x).val + 1 : Nat) : Int) * (d : Int)) := by
        let idx := (gridCellIndex19 (x0 + (d : Int)) d k x).val
        change (x0 + (d : Int)) + (idx : Int) * (d : Int) = x0 + ((idx + 1 : Nat) : Int) * (d : Int)
        have h1 := nat_mul_cast_int (idx + 1) d
        have h2 := nat_mul_cast_int idx d
        have hNatCast : (((idx + 1) * d : Nat) : Int) = ((idx * d : Nat) : Int) + (d : Int) := by
          rw [Nat.succ_mul]
          omega
        omega
      rw [← hShiftEq]
      exact hSub

/-- Constructive 1D uniform-grid quantized representation upper bound on `[x0, x0 + m * d]`
    (ZERO pre-supplied spline residual `hSpline`!):
    given an `L`-Lipschitz target `g : Int -> Int` and an explicit `(m + 1)`-entry `b`-bit
    `CutRepresentation19` table `qRep` storing quantized grid samples within `deltaQuant` of
    `g (x0 + k * d)`, proves:
    (1) valid `(m + 1)`-coordinate `b`-bit table range and exact bit capacity `(m + 1) * b`;
    (2) grid-node localization `|x - (x0 + k(x) * d)| <= d` for every `x in [x0, x0 + m * d]`;
    (3) pointwise reconstruction bound `|evalUniformGridLookup19 x0 d m qVals x - g x| <= L * d + deltaQuant`
        derived purely from grid construction, Lipschitz continuity, and the triangle inequality. -/
theorem constructiveUniformGridQuantizedUpperBound19
    (x0 : Int) (d m b L : Nat) (deltaQuant : Int)
    (g : Int → Int)
    (qRep : CutRepresentation19) (qVals : Fin (m + 1) → Int)
    (hRep : qRep.dim = m + 1 ∧ qRep.bitWidth = b ∧ inBitRange19 qRep = true)
    (hLip : ∀ u v : Int, iabs (g u - g v) ≤ (L : Int) * iabs (u - v))
    (hQuantSample : ∀ k : Fin (m + 1),
      iabs (qVals k - g (x0 + (k.val : Int) * (d : Int))) ≤ deltaQuant) :
    qRep.coords.length = m + 1 ∧
    qRep.coords.all (coordInBitRange19 b) = true ∧
    cutBitCapacity19 qRep = (m + 1) * b ∧
    (∀ x : Int, x0 ≤ x → x ≤ x0 + (m : Int) * (d : Int) →
      iabs (x - (x0 + ((gridCellIndex19 x0 d m x).val : Int) * (d : Int))) ≤ (d : Int) ∧
      iabs (evalUniformGridLookup19 x0 d m qVals x - g x) ≤
        (L : Int) * (d : Int) + deltaQuant) := by
  have hRange := hRep.2.2
  simp only [inBitRange19, Bool.and_eq_true, decide_eq_true_eq] at hRange
  have hLen : qRep.coords.length = m + 1 := by rw [← hRep.1]; exact hRange.1
  have hAll : qRep.coords.all (coordInBitRange19 b) = true := by rw [← hRep.2.1]; exact hRange.2
  refine ⟨hLen, hAll, ?_, ?_⟩
  · unfold cutBitCapacity19
    rw [hRep.1, hRep.2.1]
  · intro x hLo hHi
    let kIdx := gridCellIndex19 x0 d m x
    let nodeX := x0 + (kIdx.val : Int) * (d : Int)
    have hDist : iabs (x - nodeX) ≤ (d : Int) :=
      gridCellIndex19_dist_le m x0 d x hLo hHi
    refine ⟨hDist, ?_⟩
    have hSampleErr : iabs (evalUniformGridLookup19 x0 d m qVals x - g nodeX) ≤ deltaQuant :=
      hQuantSample kIdx
    have hLipStep : iabs (g nodeX - g x) ≤ (L : Int) * iabs (nodeX - x) :=
      hLip nodeX x
    have hSymDist : iabs (nodeX - x) ≤ (d : Int) := by
      have hb := (iabs_le_iff _ _).mp hDist
      apply (iabs_le_iff _ _).mpr
      omega
    have hMulStep : (L : Int) * iabs (nodeX - x) ≤ (L : Int) * (d : Int) :=
      Int.mul_le_mul_of_nonneg_left hSymDist (by omega)
    have hGridErr : iabs (g nodeX - g x) ≤ (L : Int) * (d : Int) :=
      Int.le_trans hLipStep hMulStep
    have hTri := distillation_pointwise_triangle
      (evalUniformGridLookup19 x0 d m qVals x) (g nodeX) (g x)
      deltaQuant ((L : Int) * (d : Int)) hSampleErr hGridErr
    omega

/-- Constructive 2D XOR shared cross-coordinate interaction theorem:
    augmenting `[x, y]` with `+1` two-parent hinge interaction feature `z_12 = max(0, x + y - 1)`
    (paying `+1` cutset coordinate / two-parent operator node and `+b` cutset bits, `3 * b = 2 * b + b`)
    reduces structural XOR approximation error on `{0, 1}^2` from `>= S / 2` down to `0`, and
    bounds quantized score deviation under `deltaQuant` coordinate quantization by `4 * S * deltaQuant`. -/
theorem crossCoordinateHingeXORZeroError19
    (b : Nat) (S deltaQuant : Int)
    (hb : 2 ≤ b) (hS : 0 < S) (hDelta : 0 ≤ deltaQuant) :
    let states : List (Int × Int) := [(0, 0), (0, 1), (1, 0), (1, 1)]
    totalVariationPWL19 (crossXorKnotBanks19 S) = 4 * S ∧
    ∀ p ∈ states,
      inBitRange19 (sepBinaryCutRep19 b p.1 p.2) = true ∧
      inBitRange19 (crossXorCutRep19 b p.1 p.2) = true ∧
      (crossXorCutRep19 b p.1 p.2).dim = (sepBinaryCutRep19 b p.1 p.2).dim + 1 ∧
      cutBitCapacity19 (crossXorCutRep19 b p.1 p.2) =
        cutBitCapacity19 (sepBinaryCutRep19 b p.1 p.2) + b ∧
      evalSharedPWL19 0 (crossXorKnotBanks19 S) (crossXorCutRep19 b p.1 p.2).coords =
        scaledXorTarget19 S p.1 p.2 ∧
      (∀ zQuant : List Int,
        VecClose19 deltaQuant zQuant (crossXorCutRep19 b p.1 p.2).coords →
        iabs (evalSharedPWL19 0 (crossXorKnotBanks19 S) zQuant - scaledXorTarget19 S p.1 p.2) ≤
          4 * S * deltaQuant) := by
  have hAbs1 : iabs S = S := by
    unfold iabs
    rw [if_pos (by omega)]
  have hAbs2 : iabs (-2 * S) = 2 * S := by
    unfold iabs
    rw [if_neg (by omega)]
    omega
  have hVar : totalVariationPWL19 (crossXorKnotBanks19 S) = 4 * S := by
    simp only [crossXorKnotBanks19, totalVariationPWL19, Cell18.variation]
    rw [hAbs1, hAbs2]
    omega
  refine ⟨hVar, ?_⟩
  intro p hp
  have hBit0 : coordInBitRange19 b 0 = true := binary_coordInBitRange19 hb (Or.inl rfl)
  have hBit1 : coordInBitRange19 b 1 = true := binary_coordInBitRange19 hb (Or.inr rfl)
  have hAct0 : Program.act true ((0 : Int) - 0) = 0 := rfl
  have hAct1 : Program.act true ((1 : Int) - 0) = 1 := rfl
  have hCapEq : ∀ (x y : Int),
      cutBitCapacity19 (crossXorCutRep19 b x y) =
      cutBitCapacity19 (sepBinaryCutRep19 b x y) + b := by
    intro _ _
    simp only [cutBitCapacity19, crossXorCutRep19, sepBinaryCutRep19]
    omega
  have hCases : p = (0, 0) ∨ p = (0, 1) ∨ p = (1, 0) ∨ p = (1, 1) := by
    simpa using hp
  rcases hCases with rfl | rfl | rfl | rfl
  · have hH : crossHingeFeature19 0 0 = 0 := rfl
    have hTgt : scaledXorTarget19 S 0 0 = 0 := rfl
    have hExact :
        evalSharedPWL19 0 (crossXorKnotBanks19 S) (crossXorCutRep19 b 0 0).coords =
          scaledXorTarget19 S 0 0 := by
      dsimp only [crossXorCutRep19, crossXorKnotBanks19, evalSharedPWL19, Cell18.pieces]
      rw [hH, hAct0, hTgt]
      omega
    refine ⟨?_, ?_, rfl, hCapEq 0 0, hExact, ?_⟩
    · simp [inBitRange19, sepBinaryCutRep19, hBit0]
    · simp [inBitRange19, crossXorCutRep19, hH, hBit0]
    · intro zQuant hClose
      rw [← hExact, ← hVar]
      exact evalSharedPWL19_lipschitz 0 (crossXorKnotBanks19 S) hDelta hClose
  · have hH : crossHingeFeature19 0 1 = 0 := rfl
    have hTgt : scaledXorTarget19 S 0 1 = S := rfl
    have hExact :
        evalSharedPWL19 0 (crossXorKnotBanks19 S) (crossXorCutRep19 b 0 1).coords =
          scaledXorTarget19 S 0 1 := by
      dsimp only [crossXorCutRep19, crossXorKnotBanks19, evalSharedPWL19, Cell18.pieces]
      rw [hH, hAct0, hAct1, hTgt]
      omega
    refine ⟨?_, ?_, rfl, hCapEq 0 1, hExact, ?_⟩
    · simp [inBitRange19, sepBinaryCutRep19, hBit0, hBit1]
    · simp [inBitRange19, crossXorCutRep19, hH, hBit0, hBit1]
    · intro zQuant hClose
      rw [← hExact, ← hVar]
      exact evalSharedPWL19_lipschitz 0 (crossXorKnotBanks19 S) hDelta hClose
  · have hH : crossHingeFeature19 1 0 = 0 := rfl
    have hTgt : scaledXorTarget19 S 1 0 = S := rfl
    have hExact :
        evalSharedPWL19 0 (crossXorKnotBanks19 S) (crossXorCutRep19 b 1 0).coords =
          scaledXorTarget19 S 1 0 := by
      dsimp only [crossXorCutRep19, crossXorKnotBanks19, evalSharedPWL19, Cell18.pieces]
      rw [hH, hAct0, hAct1, hTgt]
      omega
    refine ⟨?_, ?_, rfl, hCapEq 1 0, hExact, ?_⟩
    · simp [inBitRange19, sepBinaryCutRep19, hBit0, hBit1]
    · simp [inBitRange19, crossXorCutRep19, hH, hBit0, hBit1]
    · intro zQuant hClose
      rw [← hExact, ← hVar]
      exact evalSharedPWL19_lipschitz 0 (crossXorKnotBanks19 S) hDelta hClose
  · have hH : crossHingeFeature19 1 1 = 1 := rfl
    have hTgt : scaledXorTarget19 S 1 1 = 0 := rfl
    have hExact :
        evalSharedPWL19 0 (crossXorKnotBanks19 S) (crossXorCutRep19 b 1 1).coords =
          scaledXorTarget19 S 1 1 := by
      dsimp only [crossXorCutRep19, crossXorKnotBanks19, evalSharedPWL19, Cell18.pieces]
      rw [hH, hAct1, hTgt]
      omega
    refine ⟨?_, ?_, rfl, hCapEq 1 1, hExact, ?_⟩
    · simp [inBitRange19, sepBinaryCutRep19, hBit1]
    · simp [inBitRange19, crossXorCutRep19, hH, hBit1]
    · intro zQuant hClose
      rw [← hExact, ← hVar]
      exact evalSharedPWL19_lipschitz 0 (crossXorKnotBanks19 S) hDelta hClose

/-- Sensitivity-weighted layerwise/nodewise DAG error budget `sum_l S_l * delta_l`. -/
def layerErrorBudget19 : List Nat → List Nat → Int
  | [], _ => 0
  | _, [] => 0
  | s :: ss, d :: ds => (s : Int) * (d : Int) + layerErrorBudget19 ss ds

/-- Layerwise DAG error-budget to task-decision stability theorem (without assuming realizability!):
    if `2 * (epsUnreal + sum_l S_l * delta_l) < deltaMargin`, then every non-acceptable legal
    action `b` is strictly beaten under perturbed scores `muHat` by an acceptable action `a`,
    and ANY greedy argmax action `uHat in menu` satisfies `uHat in acceptable` (zero task decision flip). -/
theorem layerwiseErrorBudgetDecisionStability19 {Action : Type}
    (menu acceptable : List Action)
    (hSub : ∀ a ∈ acceptable, a ∈ menu)
    (muStar muArch muHat : Action → Int)
    (epsUnreal deltaMargin : Int) (sens deltas : List Nat)
    (hMargin : ∀ b ∈ menu, b ∉ acceptable →
      ∃ a ∈ acceptable, deltaMargin ≤ muStar a - muStar b)
    (hUnreal : ∀ u ∈ menu, iabs (muArch u - muStar u) ≤ epsUnreal)
    (hDag : ∀ u ∈ menu, iabs (muHat u - muArch u) ≤ layerErrorBudget19 sens deltas)
    (hSafeBudget : 2 * (epsUnreal + layerErrorBudget19 sens deltas) < deltaMargin) :
    (∀ b ∈ menu, b ∉ acceptable → ∃ a ∈ acceptable, muHat b < muHat a) ∧
    (∀ uHat ∈ menu, (∀ v ∈ menu, muHat v ≤ muHat uHat) → uHat ∈ acceptable) := by
  have hPair : ∀ b ∈ menu, b ∉ acceptable → ∃ a ∈ acceptable, muHat b < muHat a := by
    intro b hbMenu hbNotAcc
    obtain ⟨a, haAcc, hGap⟩ := hMargin b hbMenu hbNotAcc
    have haMenu : a ∈ menu := hSub a haAcc
    have hTotA := (iabs_le_iff _ _).mp (distillation_pointwise_triangle
      (muHat a) (muArch a) (muStar a) (layerErrorBudget19 sens deltas) epsUnreal
      (hDag a haMenu) (hUnreal a haMenu))
    have hTotB := (iabs_le_iff _ _).mp (distillation_pointwise_triangle
      (muHat b) (muArch b) (muStar b) (layerErrorBudget19 sens deltas) epsUnreal
      (hDag b hbMenu) (hUnreal b hbMenu))
    exact ⟨a, haAcc, by omega⟩
  refine ⟨hPair, ?_⟩
  intro uHat huMenu hMax
  classical
  by_cases hIn : uHat ∈ acceptable
  · exact hIn
  · obtain ⟨a, haAcc, hStrict⟩ := hPair uHat huMenu hIn
    have hLe := hMax a (hSub a haAcc)
    omega

/-- Direct half-margin integer-division corollary:
    `epsUnreal + sum_l S_l * delta_l < deltaMargin / 2` implies zero task decision flip. -/
theorem layerwiseErrorBudgetHalfMarginCorollary19 {Action : Type}
    (menu acceptable : List Action)
    (hSub : ∀ a ∈ acceptable, a ∈ menu)
    (muStar muArch muHat : Action → Int)
    (epsUnreal deltaMargin : Int) (sens deltas : List Nat)
    (hMarginNonneg : 0 ≤ deltaMargin)
    (hMargin : ∀ b ∈ menu, b ∉ acceptable →
      ∃ a ∈ acceptable, deltaMargin ≤ muStar a - muStar b)
    (hUnreal : ∀ u ∈ menu, iabs (muArch u - muStar u) ≤ epsUnreal)
    (hDag : ∀ u ∈ menu, iabs (muHat u - muArch u) ≤ layerErrorBudget19 sens deltas)
    (hHalf : epsUnreal + layerErrorBudget19 sens deltas < deltaMargin / 2) :
    ∀ uHat ∈ menu, (∀ v ∈ menu, muHat v ≤ muHat uHat) → uHat ∈ acceptable := by
  have hEqM : (if 0 ≤ deltaMargin then deltaMargin else 0) = deltaMargin :=
    if_pos hMarginNonneg
  have hLtIf : 2 * (epsUnreal + layerErrorBudget19 sens deltas) <
      (if 0 ≤ deltaMargin then deltaMargin else 0) := by
    rw [hEqM]
    omega
  rw [hEqM] at hLtIf
  exact (layerwiseErrorBudgetDecisionStability19 menu acceptable hSub muStar muArch muHat
    epsUnreal deltaMargin sens deltas hMargin hUnreal hDag hLtIf).2

private theorem decide_false_of_not19 {P : Prop} [Decidable P] (h : ¬ P) : decide P = false :=
  Bool.eq_false_iff.mpr (fun ht => h (of_decide_eq_true ht))

/-- Discrete distributional margin-violation error-weight bound: across any discrete distribution
    `w : Sample -> Nat`, total decision-failure weight is bounded by the weight of samples whose
    layerwise error budget breaches half of the local score margin. -/
theorem distributionalMarginViolationBound19 {Sample Action : Type}
    (samples : List Sample) (w : Sample → Nat)
    (menu : Sample → List Action)
    (isAcceptable : Sample → Action → Bool)
    (hSub : ∀ x ∈ samples, ∀ a : Action, isAcceptable x a = true → a ∈ menu x)
    (muStar muArch muHat : Sample → Action → Int)
    (epsUnreal deltaMargin : Sample → Int) (sens deltas : List Nat)
    (choice : Sample → Action)
    (hGreedy : ∀ x ∈ samples, choice x ∈ menu x ∧ ∀ v ∈ menu x, muHat x v ≤ muHat x (choice x))
    (hMargin : ∀ x ∈ samples, ∀ b ∈ menu x, isAcceptable x b = false →
      ∃ a : Action, isAcceptable x a = true ∧ deltaMargin x ≤ muStar x a - muStar x b)
    (hUnreal : ∀ x ∈ samples, ∀ u ∈ menu x, iabs (muArch x u - muStar x u) ≤ epsUnreal x)
    (hDag : ∀ x ∈ samples, ∀ u ∈ menu x,
      iabs (muHat x u - muArch x u) ≤ layerErrorBudget19 sens deltas) :
    natSumList19 samples (fun x => if isAcceptable x (choice x) then 0 else w x) ≤
      natSumList19 samples (fun x =>
        if decide (2 * (epsUnreal x + layerErrorBudget19 sens deltas) < deltaMargin x)
        then 0 else w x) := by
  apply natSumList19_le
  intro x hx
  by_cases hSafe : 2 * (epsUnreal x + layerErrorBudget19 sens deltas) < deltaMargin x
  · have hDecSafe : decide (2 * (epsUnreal x + layerErrorBudget19 sens deltas) < deltaMargin x) = true := by
      simp only [decide_eq_true_eq]
      exact hSafe
    rw [hDecSafe]
    let accList := (menu x).filter (fun a => isAcceptable x a)
    have hAccSub : ∀ a ∈ accList, a ∈ menu x :=
      fun a ha => (List.mem_filter.mp ha).1
    have hMarginList : ∀ b ∈ menu x, b ∉ accList →
        ∃ a ∈ accList, deltaMargin x ≤ muStar x a - muStar x b := by
      intro b hbMenu hbNot
      have hbFalse : isAcceptable x b = false := by
        cases hb : isAcceptable x b with
        | false => rfl
        | true =>
          exact False.elim (hbNot (List.mem_filter.mpr ⟨hbMenu, hb⟩))
      obtain ⟨a, haTrue, hGap⟩ := hMargin x hx b hbMenu hbFalse
      exact ⟨a, List.mem_filter.mpr ⟨hSub x hx a haTrue, haTrue⟩, hGap⟩
    have hStab := (layerwiseErrorBudgetDecisionStability19 (menu x) accList hAccSub
      (muStar x) (muArch x) (muHat x) (epsUnreal x) (deltaMargin x) sens deltas
      hMarginList (hUnreal x hx) (hDag x hx) hSafe).2
      (choice x) (hGreedy x hx).1 (hGreedy x hx).2
    have hChoiceOk : isAcceptable x (choice x) = true :=
      (List.mem_filter.mp hStab).2
    rw [hChoiceOk]
    simp
  · have hDecUnsafe : decide (2 * (epsUnreal x + layerErrorBudget19 sens deltas) < deltaMargin x) = false :=
      decide_false_of_not19 hSafe
    have hFT : ¬ (false = true) := fun h => by cases h
    rw [hDecUnsafe, if_neg hFT]
    split <;> omega

/-- Target legal claim-offset XOR score on `{(0,0), (1,0), (0,1), (1,1)}` with margin `20`:
    returns `+10` (grant restitution) when exactly one party paid without offsetting repayment,
    and `-10` (deny restitution) when neither paid or equal mutual set-off occurred. -/
def xorClaimOffsetScoreStar19 (p : Int × Int) : Int :=
  if p.1 + p.2 = 1 then 10 else -10

/-- Constructive 1-hinge `Cell18.pieces` readout on `f1 + f2` realizing `xorClaimOffsetScoreStar19`. -/
def xorClaimOffsetHingeModel19 (p : Int × Int) : Int :=
  -10 + 20 * (p.1 + p.2) + Cell18.pieces (p.1 + p.2) [(1, -40)]

/-- 4-point XOR legal claim-offset non-realizability counterexample:
    (1) ANY affine linear model `w0 + w1 * f1 + w2 * f2` has irreducible non-realizability floor
        `epsUnreal >= 10 = deltaMargin / 2 > 0` across `[(0,0), (1,0), (0,1), (1,1)]`;
    (2) Even when all layerwise quantization errors shrink to `0` (`delta_l = 0`), EVERY affine
        model flips the binary legal decision on at least one of the 4 states;
    (3) Adding 1 controlled `Cell18.pieces` hinge on the same 2-bit state `(f1, f2)` achieves
        exact zero non-realizability (`epsUnreal = 0`) and zero decision flip for all `|eta| <= 9`. -/
theorem xorClaimOffsetNonrealizableCounterexample19 :
    let states : List (Int × Int) := [(0, 0), (1, 0), (0, 1), (1, 1)]
    (∀ w0 w1 w2 : Int,
      ∃ p ∈ states, 10 ≤ iabs ((w0 + w1 * p.1 + w2 * p.2) - xorClaimOffsetScoreStar19 p)) ∧
    (∀ w0 w1 w2 : Int,
      ∃ p ∈ states,
        decide (0 ≤ w0 + w1 * p.1 + w2 * p.2) ≠ decide (0 ≤ xorClaimOffsetScoreStar19 p)) ∧
    (∀ p ∈ states,
      xorClaimOffsetHingeModel19 p = xorClaimOffsetScoreStar19 p ∧
      ∀ eta : Int, iabs eta ≤ 9 →
        decide (0 ≤ xorClaimOffsetHingeModel19 p + eta) =
          decide (0 ≤ xorClaimOffsetScoreStar19 p)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro w0 w1 w2
    by_cases h00 : 10 ≤ iabs ((w0 + w1 * 0 + w2 * 0) - xorClaimOffsetScoreStar19 (0, 0))
    · exact ⟨(0, 0), by simp, h00⟩
    · by_cases h10 : 10 ≤ iabs ((w0 + w1 * 1 + w2 * 0) - xorClaimOffsetScoreStar19 (1, 0))
      · exact ⟨(1, 0), by simp, h10⟩
      · by_cases h01 : 10 ≤ iabs ((w0 + w1 * 0 + w2 * 1) - xorClaimOffsetScoreStar19 (0, 1))
        · exact ⟨(0, 1), by simp, h01⟩
        · refine ⟨(1, 1), by simp, ?_⟩
          simp only [xorClaimOffsetScoreStar19] at h00 h10 h01 ⊢
          unfold iabs at h00 h10 h01 ⊢
          split at h00 <;> split at h10 <;> split at h01 <;> split <;> omega
  · intro w0 w1 w2
    by_cases h00 : 0 ≤ w0
    · refine ⟨(0, 0), by simp, ?_⟩
      have hL : decide (0 ≤ w0 + w1 * 0 + w2 * 0) = true := by
        simp only [decide_eq_true_eq]; omega
      have hR : decide (0 ≤ xorClaimOffsetScoreStar19 (0, 0)) = false := by decide
      rw [hL, hR]
      decide
    · by_cases h10 : 0 ≤ w0 + w1
      · by_cases h01 : 0 ≤ w0 + w2
        · refine ⟨(1, 1), by simp, ?_⟩
          have hL : decide (0 ≤ w0 + w1 * 1 + w2 * 1) = true := by
            simp only [decide_eq_true_eq]; omega
          have hR : decide (0 ≤ xorClaimOffsetScoreStar19 (1, 1)) = false := by decide
          rw [hL, hR]
          decide
        · refine ⟨(0, 1), by simp, ?_⟩
          have hL : decide (0 ≤ w0 + w1 * 0 + w2 * 1) = false :=
            decide_false_of_not19 (by omega)
          have hR : decide (0 ≤ xorClaimOffsetScoreStar19 (0, 1)) = true := by decide
          rw [hL, hR]
          decide
      · refine ⟨(1, 0), by simp, ?_⟩
        have hL : decide (0 ≤ w0 + w1 * 1 + w2 * 0) = false :=
          decide_false_of_not19 (by omega)
        have hR : decide (0 ≤ xorClaimOffsetScoreStar19 (1, 0)) = true := by decide
        rw [hL, hR]
        decide
  · intro p hp
    have hCases : p = (0, 0) ∨ p = (1, 0) ∨ p = (0, 1) ∨ p = (1, 1) := by
      simpa using hp
    rcases hCases with rfl | rfl | rfl | rfl
    · refine ⟨by decide, ?_⟩
      intro eta heta
      have hb := (iabs_le_iff _ _).mp heta
      have hVal : xorClaimOffsetHingeModel19 (0, 0) = -10 := by decide
      have hTgt : decide (0 ≤ xorClaimOffsetScoreStar19 (0, 0)) = false := by decide
      rw [hVal, hTgt]
      exact decide_false_of_not19 (by omega)
    · refine ⟨by decide, ?_⟩
      intro eta heta
      have hb := (iabs_le_iff _ _).mp heta
      have hVal : xorClaimOffsetHingeModel19 (1, 0) = 10 := by decide
      have hTgt : decide (0 ≤ xorClaimOffsetScoreStar19 (1, 0)) = true := by decide
      rw [hVal, hTgt]
      simp only [decide_eq_true_eq]
      omega
    · refine ⟨by decide, ?_⟩
      intro eta heta
      have hb := (iabs_le_iff _ _).mp heta
      have hVal : xorClaimOffsetHingeModel19 (0, 1) = 10 := by decide
      have hTgt : decide (0 ≤ xorClaimOffsetScoreStar19 (0, 1)) = true := by decide
      rw [hVal, hTgt]
      simp only [decide_eq_true_eq]
      omega
    · refine ⟨by decide, ?_⟩
      intro eta heta
      have hb := (iabs_le_iff _ _).mp heta
      have hVal : xorClaimOffsetHingeModel19 (1, 1) = -10 := by decide
      have hTgt : decide (0 ≤ xorClaimOffsetScoreStar19 (1, 1)) = false := by decide
      rw [hVal, hTgt]
      exact decide_false_of_not19 (by omega)

end GroupB19
