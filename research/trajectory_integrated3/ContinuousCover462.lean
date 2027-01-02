import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Order.Lattice
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import GroupB19

open MeasureTheory Set Metric
open scoped BigOperators

namespace ContinuousCover462

abbrev Vec (d : Nat) := Fin d → ℝ
def cube (d : Nat) : Set (Vec d) := Icc (0 : Vec d) (fun _ => 1)

theorem cube_volume (d : Nat) : volume (cube d) = 1 := by
  rw [cube, Real.volume_Icc_pi]
  simp

theorem cover_volume_exact (d M : Nat) (samples : Fin M → Vec d) (r : ℝ)
    (hr : 0 ≤ r) (hcover : ∀ x ∈ cube d, ∃ i, dist x (samples i) ≤ r) :
    1 ≤ (M : ℝ)*(2*r)^d := by
  have hsub : cube d ⊆ ⋃ i, closedBall (samples i) r := by
    intro x hx
    obtain ⟨i,hi⟩ := hcover x hx
    exact mem_iUnion.2 ⟨i,hi⟩
  have hv : volume (cube d) ≤ ∑' i : Fin M, volume (closedBall (samples i) r) :=
    (measure_mono hsub).trans (measure_iUnion_le _)
  simp_rw [cube_volume, Real.volume_pi_closedBall _ hr, Fintype.card_fin, tsum_fintype, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hv
  have hnonnegative : 0 ≤ (M : ℝ)*(2*r)^d := by positivity
  have hv' : ENNReal.ofReal 1 ≤ ENNReal.ofReal ((M : ℝ)*(2*r)^d) := by
    simpa only [ENNReal.ofReal_one, ENNReal.ofReal_mul (by positivity : 0 ≤ (M : ℝ)),
      ENNReal.ofReal_natCast] using hv
  exact (ENNReal.ofReal_le_ofReal_iff hnonnegative).1 hv'

private theorem univ_nonempty_fin {M : Nat} (hM : 0 < M) :
    (Finset.univ : Finset (Fin M)).Nonempty :=
  ⟨⟨0,hM⟩, Finset.mem_univ _⟩

noncomputable def nearest {d M : Nat} (hM : 0 < M) (s : Fin M → Vec d) (x : Vec d) : ℝ :=
    Finset.univ.inf' (univ_nonempty_fin hM) (fun i => dist x (s i))

theorem nearest_continuous {d M : Nat} (hM : 0 < M) (s : Fin M → Vec d) :
    Continuous (nearest hM s) := by
  unfold nearest
  apply Continuous.finset_inf'_apply
  intro i _
  exact continuous_id.dist continuous_const

theorem nearest_attained {d M : Nat} (hM : 0 < M) (s : Fin M → Vec d) (x : Vec d) :
    ∃ i, nearest hM s x = dist x (s i) := by
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' (univ_nonempty_fin hM) (fun i => dist x (s i))
  exact ⟨i,hi⟩

theorem nearest_nonneg {d M : Nat} (hM : 0 < M) (s : Fin M → Vec d) (x : Vec d) :
    0 ≤ nearest hM s x := by
  obtain ⟨i,hi⟩ := nearest_attained hM s x
  rw [hi]
  exact dist_nonneg

theorem nearest_le_distance {d M : Nat} (hM : 0 < M) (s : Fin M → Vec d) (x : Vec d) (i : Fin M) :
    nearest hM s x ≤ dist x (s i) :=
  Finset.inf'_le _ (Finset.mem_univ i)

theorem actual_max_gap {d M : Nat} (hM : 0 < M) (samples : Fin M → Vec d) :
    ∃ x ∈ cube d, (∀ y ∈ cube d, nearest hM samples y ≤ nearest hM samples x) ∧
      (1 ≤ (M : ℝ)*(2*nearest hM samples x)^d) ∧
      (∀ i, nearest hM samples x ≤ dist x (samples i)) := by
  have hcompact : IsCompact (cube d) := isCompact_Icc
  have hne : (cube d).Nonempty := by
    refine ⟨0,?_⟩
    simp [cube,Pi.le_def]
  obtain ⟨x,hx,hmax⟩ := hcompact.exists_isMaxOn hne (nearest_continuous hM samples).continuousOn
  have hmax' : ∀ y ∈ cube d, nearest hM samples y ≤ nearest hM samples x :=
    fun y hy => hmax hy
  have hv := cover_volume_exact d M samples (nearest hM samples x) (nearest_nonneg hM samples x) (by
    intro y hy
    obtain ⟨i,hi⟩ := nearest_attained hM samples y
    exact ⟨i,hi.symm ▸ hmax' y hy⟩)
  exact ⟨x,hx,hmax',hv,nearest_le_distance hM samples x⟩

theorem volume_implies_root_bound (d M : Nat) (hd : 0 < d) (hM : 0 < M) (r : ℝ)
    (hr : 0 ≤ r) (h : 1 ≤ (M : ℝ)*(2*r)^d) :
    1/(2*((M : ℝ)^(1/(d : ℝ)))) ≤ r := by
  have hdq : 0 < (d : ℝ) := by exact_mod_cast hd
  have hMq : 0 < (M : ℝ) := by exact_mod_cast hM
  let q : ℝ := (M : ℝ)^(1/(d : ℝ))
  have hq : 0 < q := Real.rpow_pos_of_pos hMq _
  have hqpow : q^d = (M : ℝ) := by
    dsimp [q]
    rw [←Real.rpow_natCast, ←Real.rpow_mul hMq.le]
    have hh : 1/(d : ℝ) * (d : ℝ) = 1 := by field_simp
    rw [hh, Real.rpow_one]
  have hp : 1 ≤ (q*(2*r))^d := by
    rw [mul_pow,hqpow]
    exact h
  have hl : 1 ≤ q*(2*r) := by
    by_contra! hz
    have hlt := pow_lt_pow_left₀ hz (by positivity : 0 ≤ q*(2*r)) (by omega : d ≠ 0)
    norm_num at hlt
    linarith
  change 1/(2*q) ≤ r
  apply (div_le_iff₀ (by positivity : 0 < 2*q)).2
  linarith

theorem sharp_covering_gap {d M : Nat} (hd : 0 < d) (hM : 0 < M) (s : Fin M → Vec d) :
    ∃ x ∈ cube d, (∀ y ∈ cube d, nearest hM s y ≤ nearest hM s x) ∧
      (1/(2*((M : ℝ)^(1/(d : ℝ)))) ≤ nearest hM s x) ∧
      (∀ i, nearest hM s x ≤ dist x (s i)) := by
  obtain ⟨x,hx,hmax,hv,hnear⟩ := actual_max_gap hM s
  exact ⟨x,hx,hmax,volume_implies_root_bound d M hd hM _ (nearest_nonneg hM s x) hv,hnear⟩

-- Real-valued capacity bridge; avoid redoing the old finite pigeonhole proof.
theorem fixed_observation_real_capacity (d M bits : Nat)
    (target : Fin M → Vec d) (decode : Fin (2^bits) → Vec d)
    (encode : Fin M → Fin (2^bits)) (e : ℝ)
    (hsep : ∀ i j, i ≠ j → 2*e < dist (target i) (target j))
    (hcover : ∀ i, dist (target i) (decode (encode i)) ≤ e) :
    M ≤ 2^bits := by
  apply GroupB19.finiteInjectionBound19 encode
  intro i j heq
  by_contra hij
  have h1 := hcover i
  have h2 := hcover j
  rw [←heq] at h2
  have ht := dist_triangle (target i) (decode (encode i)) (target j)
  rw [dist_comm (decode (encode i)) (target j)] at ht
  have hs := hsep i j hij
  linarith

-- Actual ReLU norm circuit, with one ReLU per max node and two per abs node.
noncomputable def relu (x : ℝ) := max 0 x
noncomputable def reluAbs (x : ℝ) := relu x + relu (-x)
noncomputable def reluMax (x y : ℝ) := x + relu (y-x)

private theorem real_relu_abs (x : ℝ) : reluAbs x = |x| := by
  unfold reluAbs relu
  by_cases hx : 0 ≤ x
  · rw [max_eq_right hx, max_eq_left (by linarith),abs_of_nonneg hx]
    ring
  · rw [max_eq_left (le_of_not_ge hx), max_eq_right (by linarith),abs_of_neg (lt_of_not_ge hx)]
    ring

private theorem real_relu_max (x y : ℝ) : reluMax x y = max x y := by
  unfold reluMax relu
  by_cases h : x ≤ y
  · rw [max_eq_right (sub_nonneg.mpr h), max_eq_right h]
    ring
  · rw [max_eq_left (by linarith), max_eq_left (le_of_not_ge h)]
    ring

noncomputable def foldCircuit : List ℝ → ℝ × Nat
  | [] => (0,0)
  | y::ys =>
    let ysval := foldCircuit ys
    (reluMax (reluAbs y) ysval.1, ysval.2+3)

private theorem fold_nonneg (xs : List ℝ) : 0 ≤ (foldCircuit xs).1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 0 ≤ reluMax (reluAbs x) (foldCircuit xs).1
    rw [real_relu_abs,real_relu_max]
    exact (abs_nonneg x).trans (le_max_left _ _)

private theorem fold_contains (xs : List ℝ) (x : ℝ) (hx : x ∈ xs) :
    |x| ≤ (foldCircuit xs).1 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    change |x| ≤ reluMax (reluAbs y) (foldCircuit ys).1
    rw [real_relu_abs,real_relu_max]
    rcases List.mem_cons.1 hx with hxy|hmem
    · rw [hxy]; exact le_max_left _ _
    · exact (ih hmem).trans (le_max_right _ _)

private theorem fold_upper (xs : List ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ x ∈ xs, |x| ≤ r) :
    (foldCircuit xs).1 ≤ r := by
  induction xs with
  | nil => exact hr
  | cons x xs ih =>
    change reluMax (reluAbs x) (foldCircuit xs).1 ≤ r
    rw [real_relu_abs,real_relu_max]
    exact max_le (h x (by simp)) (ih (fun y hy => h y (by simp [hy])))

theorem real_circuit_gate_count (xs : List ℝ) :
    (foldCircuit xs).2 = 3*xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change (foldCircuit xs).2+3 = 3*(xs.length+1)
    rw [ih]
    omega

noncomputable def realNormCircuit {d : Nat} (x y : Vec d) : ℝ × Nat :=
    foldCircuit ((List.finRange d).map fun i => x i-y i)

theorem real_circuit_norm_exact {d : Nat} (x y : Vec d) :
    (realNormCircuit x y).1 = dist x y ∧ (realNormCircuit x y).2 = 3*d := by
  unfold realNormCircuit
  constructor
  · apply le_antisymm
    · apply fold_upper _ _ dist_nonneg
      intro a ha
      obtain ⟨i,_,hi⟩ := List.mem_map.1 ha
      rw [←hi, ←Real.dist_eq]
      exact (dist_pi_le_iff dist_nonneg).1 le_rfl i
    · apply (dist_pi_le_iff (fold_nonneg _)).2
      intro i
      rw [Real.dist_eq]
      apply fold_contains
      exact List.mem_map.2 ⟨i,List.mem_finRange i,rfl⟩
  · rw [real_circuit_gate_count,List.length_map,List.length_finRange]

noncomputable def tent {d : Nat} (L r : ℝ) (center x : Vec d) : ℝ :=
  relu (L*r - L*(realNormCircuit x center).1)
noncomputable def tentN {d : Nat} (L r : ℝ) (center x : Vec d) : ℝ := -tent L r center x

theorem real_tent_gates {d : Nat} (center x : Vec d) :
    (realNormCircuit x center).2+1 = 3*d+1 := by rw [(real_circuit_norm_exact x center).2]

theorem real_tent_formula {d : Nat} (L r : ℝ) (center x : Vec d) :
    tent L r center x = max 0 (L*r-L*dist x center) := by
  unfold tent relu
  rw [(real_circuit_norm_exact x center).1]

theorem real_tent_center {d : Nat} (L r : ℝ) (center : Vec d)
    (hL : 0 ≤ L) (hr : 0 ≤ r) :
    tent L r center center = L*r ∧ tentN L r center center = -(L*r) := by
  rw [real_tent_formula,dist_self,mul_zero,sub_zero,max_eq_right (mul_nonneg hL hr)]
  unfold tentN
  rw [real_tent_formula,dist_self,mul_zero,sub_zero,max_eq_right (mul_nonneg hL hr)]
  exact ⟨rfl,rfl⟩

theorem real_tent_zero {d : Nat} (L r : ℝ) (center x : Vec d)
    (hL : 0 ≤ L) (hgap : r ≤ dist x center) :
    tent L r center x = 0 ∧ tentN L r center x = 0 := by
  have h := mul_le_mul_of_nonneg_left hgap hL
  have hz : max 0 (L*r-L*dist x center) = 0 := max_eq_left (sub_nonpos.mpr h)
  unfold tentN
  rw [real_tent_formula,hz,neg_zero]
  exact ⟨rfl,rfl⟩

private theorem max_zero_absdiff (a b : ℝ) :
    |max 0 a-max 0 b| ≤ |a-b| := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · rw [max_eq_right ha,max_eq_right hb]
    · rw [max_eq_right ha,max_eq_left (le_of_not_ge hb),sub_zero,abs_of_nonneg ha,
          abs_of_nonneg (by linarith)]
      linarith
  · by_cases hb : 0 ≤ b
    · rw [max_eq_left (le_of_not_ge ha),max_eq_right hb,zero_sub,abs_neg,
          abs_of_nonneg hb,abs_of_nonpos (by linarith)]
      linarith
    · rw [max_eq_left (le_of_not_ge ha),max_eq_left (le_of_not_ge hb),sub_self,abs_zero]
      exact abs_nonneg _

theorem real_tent_lipschitz {d : Nat} (L r : ℝ) (center x y : Vec d)
    (hL : 0 ≤ L) :
    |tent L r center x - tent L r center y| ≤ L*dist x y := by
  rw [real_tent_formula,real_tent_formula]
  have h := max_zero_absdiff (L*r-L*dist x center) (L*r-L*dist y center)
  have hs : (L*r-L*dist x center)-(L*r-L*dist y center) =
      -(L*(dist x center-dist y center)) := by ring
  rw [hs,abs_neg,abs_mul,abs_of_nonneg hL] at h
  have hdiff : |dist x center-dist y center| ≤ dist x y := by
    apply abs_le.2
    have h1 := dist_triangle x y center
    have h2 := dist_triangle y x center
    rw [dist_comm y x] at h2
    constructor <;> linarith
  exact h.trans (mul_le_mul_of_nonneg_left hdiff hL)

theorem real_tent_negative_lipschitz {d : Nat} (L r : ℝ) (center x y : Vec d)
    (hL : 0 ≤ L) :
    |tentN L r center x - tentN L r center y| ≤ L*dist x y := by
  unfold tentN
  have hh : -tent L r center x - -tent L r center y =
      -(tent L r center x-tent L r center y) := by ring
  rw [hh,abs_neg]
  exact real_tent_lipschitz L r center x y hL

theorem continuous_identical_samples {d M : Nat} (L r : ℝ) (center : Vec d)
    (s : Fin M → Vec d) (hL : 0 ≤ L) (hgap : ∀ i, r ≤ dist (s i) center) :
    (fun i => (s i,tent L r center (s i))) = (fun i => (s i,tentN L r center (s i))) := by
  funext i
  rw [(real_tent_zero L r center (s i) hL (hgap i)).1, (real_tent_zero L r center (s i) hL (hgap i)).2]

theorem real_center_error {d : Nat} (L r : ℝ) (center : Vec d) (v : ℝ)
    (hL : 0 ≤ L) (hr : 0 ≤ r) :
    L*r ≤ max |v-tent L r center center| |v-tentN L r center center| := by
  rw [(real_tent_center L r center hL hr).1,(real_tent_center L r center hL hr).2]
  have h1 : v-L*r ≤ |v-L*r| := le_abs_self _
  have h2 : -(v-L*r) ≤ |v-L*r| := neg_le_abs _
  have h3 : v- -(L*r) ≤ |v- -(L*r)| := le_abs_self _
  have hl := le_max_left |v-L*r| |v- -(L*r)|
  have hr' := le_max_right |v-L*r| |v- -(L*r)|
  linarith

-- Unconditional mathematical minimax lower bound for any sample-only fitter.
theorem real_sample_only_floor {d M : Nat} (hd : 0 < d) (hM : 0 < M)
    (samples : Fin M → Vec d) (L : ℝ) (hL : 0 < L)
    (fit : (Fin M → Vec d × ℝ) → Vec d → ℝ) :
    ∃ x ∈ cube d, ∃ r > 0,
      (∀ i, tent L r x (samples i)=0 ∧ tentN L r x (samples i)=0) ∧
      (1/(2*((M : ℝ)^(1/(d : ℝ)))) ≤ r) ∧
      (let vp := fit (fun i => (samples i,tent L r x (samples i))) x
       let vn := fit (fun i => (samples i,tentN L r x (samples i))) x
       vp=vn ∧ L/(2*((M : ℝ)^(1/(d : ℝ)))) ≤ max |vp-tent L r x x| |vn-tentN L r x x|) := by
  obtain ⟨x,hx,hmax,hr,hnear⟩ := sharp_covering_gap hd hM samples
  let r := nearest hM samples x
  have hp : 0 < 1/(2*((M : ℝ)^(1/(d : ℝ)))) := by positivity
  have hr0 : 0 < r := hp.trans_le hr
  have hgap : ∀ i, r ≤ dist (samples i) x := fun i => by rw [dist_comm]; exact hnear i
  refine ⟨x,hx,r,hr0,fun i => real_tent_zero L r x (samples i) hL.le (hgap i),hr,?_⟩
  dsimp only
  rw [←continuous_identical_samples L r x samples hL.le hgap]
  refine ⟨rfl,?_⟩
  have hh := mul_le_mul_of_nonneg_left hr hL.le
  have hv := real_center_error L r x (fit (fun i => (samples i,tent L r x (samples i))) x) hL.le hr0.le
  rw [mul_one_div] at hh
  exact hh.trans hv

end ContinuousCover462
