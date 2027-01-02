import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace RealRoPESoftMask
noncomputable section
open Real
open scoped BigOperators

abbrev Vec2 := ℝ × ℝ

def square (v : Vec2) : ℝ := v.1^2 + v.2^2

def len (v : Vec2) : ℝ := Real.sqrt (square v)

def rotCoeff (c s : ℝ) (v : Vec2) : Vec2 :=
  (c*v.1 - s*v.2, s*v.1 + c*v.2)

def rot (a : ℝ) (v : Vec2) : Vec2 := rotCoeff (Real.cos a) (Real.sin a) v

def subV (u v : Vec2) : Vec2 := (u.1-v.1,u.2-v.2)

def addV (u v : Vec2) : Vec2 := (u.1+v.1,u.2+v.2)

def dot (u v : Vec2) : ℝ := u.1*v.1+u.2*v.2

theorem square_nonneg (v : Vec2) : 0 ≤ square v := by unfold square; positivity

theorem len_nonneg (v : Vec2) : 0 ≤ len v := Real.sqrt_nonneg _

theorem coeff_squared (c s : ℝ) (v : Vec2) :
    square (rotCoeff c s v) = (c^2+s^2)*square v := by
  simp [square,rotCoeff]
  ring

theorem rot_square (a : ℝ) (v : Vec2) : square (rot a v) = square v := by
  rw [rot,coeff_squared, add_comm,Real.sin_sq_add_cos_sq,one_mul]

theorem rot_norm (a : ℝ) (v : Vec2) : len (rot a v) = len v := by
  unfold len
  rw [rot_square]

theorem relative_dot (a b : ℝ) (u v : Vec2) :
    dot (rot a u) (rot b v) = dot u (rot (b-a) v) := by
  simp [dot,rot,rotCoeff,Real.sin_sub,Real.cos_sub]
  ring

theorem rotation_sub (a : ℝ) (u v : Vec2) :
    subV (rot a u) (rot a v) = rot a (subV u v) := by
  ext <;> simp [subV,rot,rotCoeff] <;> ring

theorem coeff_diff (c s d t : ℝ) (v : Vec2) :
    subV (rotCoeff c s v) (rotCoeff d t v) = rotCoeff (c-d) (s-t) v := by
  ext <;> simp [subV,rotCoeff] <;> ring

theorem actual_angle_coef (a b : ℝ) :
    (Real.cos a - Real.cos b)^2 + (Real.sin a - Real.sin b)^2 =
      (2*Real.sin ((a-b)/2))^2 := by
  have h1 := Real.sin_sq_add_cos_sq a
  have h2 := Real.sin_sq_add_cos_sq b
  have h3 := Real.cos_sub a b
  have h4 := Real.cos_two_mul_eq_one_sub ((a-b)/2)
  rw [show 2*((a-b)/2) = a-b by ring] at h4
  nlinarith

theorem angle_sqnorm (a b : ℝ) (v : Vec2) :
    square (subV (rot a v) (rot b v)) = (2*Real.sin ((a-b)/2))^2 * square v := by
  rw [rot,rot,coeff_diff,coeff_squared,actual_angle_coef]

theorem angle_norm (a b : ℝ) (v : Vec2) :
    len (subV (rot a v) (rot b v)) =
      2 * |Real.sin ((a-b)/2)| * len v := by
  unfold len
  rw [angle_sqnorm,Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq_eq_abs,abs_mul]
  norm_num

theorem angle_factor_bound (a b : ℝ) :
    2 * |Real.sin ((a-b)/2)| ≤ min 2 |a-b| := by
  apply le_min
  · have h := Real.abs_sin_le_one ((a-b)/2)
    linarith
  · have h := Real.abs_sin_le_abs (x := (a-b)/2)
    rw [abs_div] at h
    norm_num at h
    linarith

theorem angle_bound (a b : ℝ) (v : Vec2) :
    len (subV (rot a v) (rot b v)) ≤ min 2 |a-b| * len v := by
  rw [angle_norm]
  exact mul_le_mul_of_nonneg_right (angle_factor_bound a b) (len_nonneg v)

theorem frequency_bound (p omega omega' eps : ℝ) (he : |omega'-omega| ≤ eps) (v : Vec2) :
    len (subV (rot (p*omega') v) (rot (p*omega) v)) ≤ min 2 (|p| * eps) * len v := by
  apply (angle_bound _ _ _).trans
  have h : |p*omega' - p*omega| ≤ |p| * eps := by
    rw [show p*omega' - p*omega = p*(omega'-omega) by ring,abs_mul]
    exact mul_le_mul_of_nonneg_left he (abs_nonneg p)
  exact mul_le_mul_of_nonneg_right (min_le_min_left _ h) (len_nonneg v)

theorem coefficient_norm (c s d t : ℝ) (v : Vec2) :
    len (subV (rotCoeff c s v) (rotCoeff d t v)) =
      Real.sqrt ((c-d)^2+(s-t)^2) * len v := by
  unfold len
  rw [coeff_diff,coeff_squared,Real.sqrt_mul (by positivity)]

theorem quantization_bound (a c s eta : ℝ) (he : 0 ≤ eta)
    (hc : |c-Real.cos a| ≤ eta) (hs : |s-Real.sin a| ≤ eta) (v : Vec2) :
    len (subV (rotCoeff c s v) (rot a v)) ≤ Real.sqrt 2 * eta * len v := by
  rw [rot,coefficient_norm]
  have wc : (c-Real.cos a)^2 ≤ eta^2 := by
    rw [← sq_abs (c-Real.cos a)]
    exact pow_le_pow_left₀ (abs_nonneg _) hc _
  have ws : (s-Real.sin a)^2 ≤ eta^2 := by
    rw [← sq_abs (s-Real.sin a)]
    exact pow_le_pow_left₀ (abs_nonneg _) hs _
  have r := Real.sqrt_le_sqrt (show (c-Real.cos a)^2+(s-Real.sin a)^2 ≤ 2*eta^2 by linarith)
  rw [Real.sqrt_mul (by norm_num),Real.sqrt_sq he] at r
  exact mul_le_mul_of_nonneg_right r (len_nonneg v)

def toComplex (v : Vec2) : ℂ := ⟨v.1,v.2⟩

theorem complex_norm (v : Vec2) : ‖toComplex v‖ = len v := by
  rw [Complex.norm_def,Complex.normSq_apply,len,square]
  simp [toComplex,pow_two]

theorem len_triangle (u v : Vec2) : len (addV u v) ≤ len u + len v := by
  rw [← complex_norm,← complex_norm,← complex_norm]
  have h : toComplex (addV u v) = toComplex u + toComplex v := by
    exact Complex.ext rfl rfl
  rw [h]
  exact norm_add_le _ _

theorem sub_triangle (a b c : Vec2) :
    len (subV a c) ≤ len (subV a b)+len (subV b c) := by
  have h : subV a c = addV (subV a b) (subV b c) := by
    ext <;> simp [subV,addV]
  rw [h];exact len_triangle _ _

theorem combined_error (p omega omega' c s eps eta : ℝ) (u v : Vec2)
    (he : |omega'-omega| ≤ eps) (hn : 0 ≤ eta)
    (hc : |c-Real.cos (p*omega')| ≤ eta) (hs : |s-Real.sin (p*omega')| ≤ eta) :
    len (subV (rotCoeff c s v) (rot (p*omega) u)) ≤
      len (subV v u) + (min 2 (|p| * eps)+Real.sqrt 2*eta)*len v := by
  have a := sub_triangle (rotCoeff c s v) (rot (p*omega') v) (rot (p*omega) u)
  have b := sub_triangle (rot (p*omega') v) (rot (p*omega) v) (rot (p*omega) u)
  have c' := quantization_bound (p*omega') c s eta hn hc hs v
  have d := frequency_bound p omega omega' eps he v
  rw [rotation_sub,rot_norm] at b
  nlinarith

-- The actual finite block-diagonal action, followed by the unrotated tail.
def blockSq {n m : ℕ} (u : Fin n → Vec2) (tail : Fin m → ℝ) : ℝ :=
  (∑ i, square (u i)) + ∑ i, (tail i)^2

theorem all_axes_isometry {n m : ℕ} (a : Fin n → ℝ) (u : Fin n → Vec2) (tail : Fin m → ℝ) :
    blockSq (fun i => rot (a i) (u i)) tail = blockSq u tail := by
  simp [blockSq,rot_square]

theorem all_axes_angle_sq {n : ℕ} (a b : Fin n → ℝ) (u : Fin n → Vec2)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, 2 * |Real.sin ((a i-b i)/2)| ≤ C) :
    (∑ i, square (subV (rot (a i) (u i)) (rot (b i) (u i)))) ≤
      C^2 * ∑ i, square (u i) := by
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [angle_sqnorm,← sq_abs (2 * Real.sin ((a i-b i)/2)),abs_mul]
  norm_num
  apply mul_le_mul_of_nonneg_right _ (square_nonneg _)
  exact pow_le_pow_left₀ (by positivity) (h i) _

theorem unit_axis_sharp (a b : ℝ) :
    len (subV (rot a (1,0)) (rot b (1,0))) = 2 * |Real.sin ((a-b)/2)| := by
  rw [angle_norm]
  simp [len,square]

theorem preserved_norm_wrong_angle :
    len (rot Real.pi (1,0)) = len (1,0) ∧ dot (rot Real.pi (1,0)) (1,0) = -1 := by
  refine ⟨rot_norm _ _,?_⟩
  simp [dot,rot,rotCoeff,Real.cos_pi,Real.sin_pi]


-- A unit vector entirely on a selected block attains that block coefficient.
theorem block_attains {n : ℕ} (a b : Fin n → ℝ) (k : Fin n) :
    let u := fun i : Fin n => if i = k then ((1,0) : Vec2) else (0,0)
    (∑ i, square (u i)) = 1 ∧
    (∑ i, square (subV (rot (a i) (u i)) (rot (b i) (u i)))) =
      (2 * Real.sin ((a k-b k)/2))^2 := by
  dsimp only
  have q (i : Fin n) : square (if i = k then ((1,0) : Vec2) else (0,0)) =
      if i = k then 1 else 0 := by split <;> norm_num [square]
  simp_rw [angle_sqnorm,q,mul_ite,mul_one,mul_zero]
  simp

def blockLen {n : ℕ} (v : Fin n → Vec2) : ℝ := Real.sqrt (∑ i, square (v i))

def blockComplex {n : ℕ} (v : Fin n → Vec2) : EuclideanSpace ℂ (Fin n) :=
  WithLp.toLp 2 (fun i => toComplex (v i))

theorem block_len_norm {n : ℕ} (v : Fin n → Vec2) :
    ‖blockComplex v‖ = blockLen v := by
  rw [EuclideanSpace.norm_eq,blockLen]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  change ‖toComplex (v i)‖ ^ 2 = _
  rw [complex_norm,len,Real.sq_sqrt (square_nonneg _)]

theorem block_sub_complex {n : ℕ} (u v : Fin n → Vec2) :
    blockComplex (fun i => subV (u i) (v i)) = blockComplex u - blockComplex v := by
  apply PiLp.ext
  intro i
  exact Complex.ext rfl rfl

theorem block_triangle {n : ℕ} (u v w : Fin n → Vec2) :
    blockLen (fun i => subV (u i) (w i)) ≤
    blockLen (fun i => subV (u i) (v i)) + blockLen (fun i => subV (v i) (w i)) := by
  simp_rw [← block_len_norm,block_sub_complex]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

theorem block_angle_bound {n : ℕ} (a b : Fin n → ℝ) (v : Fin n → Vec2)
    (C : ℝ) (hC : 0 ≤ C) (h : ∀ i, 2 * |Real.sin ((a i-b i)/2)| ≤ C) :
    blockLen (fun i => subV (rot (a i) (v i)) (rot (b i) (v i))) ≤ C * blockLen v := by
  have q := Real.sqrt_le_sqrt (all_axes_angle_sq a b v C hC h)
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq hC] at q
  exact q

theorem block_coeff_bound {n : ℕ} (a c s : Fin n → ℝ) (v : Fin n → Vec2) (eta : ℝ)
    (he : 0 ≤ eta) (hc : ∀ i, |c i-Real.cos (a i)| ≤ eta)
    (hs : ∀ i, |s i-Real.sin (a i)| ≤ eta) :
    blockLen (fun i => subV (rotCoeff (c i) (s i) (v i)) (rot (a i) (v i))) ≤
      (Real.sqrt 2*eta) * blockLen v := by
  have q (i : Fin n) := quantization_bound (a i) (c i) (s i) eta he (hc i) (hs i) (v i)
  have squares (i : Fin n) :
      square (subV (rotCoeff (c i) (s i) (v i)) (rot (a i) (v i))) ≤
        (Real.sqrt 2*eta)^2 * square (v i) := by
    have h := pow_le_pow_left₀ (len_nonneg _) (q i) 2
    rw [mul_pow,len,len,Real.sq_sqrt (square_nonneg _),Real.sq_sqrt (square_nonneg _)] at h
    exact h
  have b : (∑ i, square (subV (rotCoeff (c i) (s i) (v i)) (rot (a i) (v i)))) ≤
      (Real.sqrt 2*eta)^2 * ∑ i, square (v i) := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum (fun i _ => squares i)
  have e := Real.sqrt_le_sqrt b
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (by positivity : 0 ≤ Real.sqrt 2*eta)] at e
  exact e

theorem block_input_difference {n : ℕ} (a : Fin n → ℝ) (u v : Fin n → Vec2) :
    blockLen (fun i => subV (rot (a i) (v i)) (rot (a i) (u i))) =
      blockLen (fun i => subV (v i) (u i)) := by
  simp [blockLen,rotation_sub,rot_square]

-- Pointwise position/frequency errors give a common physical factor before the
-- block diagonal action; output rounding is charged separately.
theorem block_combined_rounded {n : ℕ} (p omega omega' c s : Fin n → ℝ)
    (P eps eta rnd : ℝ) (u v out : Fin n → Vec2)
    (hp : 0 ≤ P) (he : 0 ≤ eps) (heta : 0 ≤ eta)
    (pa : ∀ i, |p i| ≤ P) (fa : ∀ i, |omega' i-omega i| ≤ eps)
    (hc : ∀ i, |c i-Real.cos (p i*omega' i)| ≤ eta)
    (hs : ∀ i, |s i-Real.sin (p i*omega' i)| ≤ eta)
    (round : blockLen (fun i => subV (out i) (rotCoeff (c i) (s i) (v i))) ≤ rnd) :
    blockLen (fun i => subV (out i) (rot (p i*omega i) (u i))) ≤
      blockLen (fun i => subV (v i) (u i)) +
        (min 2 (P*eps)+Real.sqrt 2*eta)*blockLen v + rnd := by
  let a : Fin n → ℝ := fun i => p i*omega i
  let b : Fin n → ℝ := fun i => p i*omega' i
  let approx : Fin n → Vec2 := fun i => rotCoeff (c i) (s i) (v i)
  let exactB : Fin n → Vec2 := fun i => rot (b i) (v i)
  let exactA : Fin n → Vec2 := fun i => rot (a i) (v i)
  let refA : Fin n → Vec2 := fun i => rot (a i) (u i)
  have q := block_coeff_bound b c s v eta heta hc hs
  have bnd : ∀ i, 2 * |Real.sin ((b i-a i)/2)| ≤ min 2 (P*eps) := by
    intro i
    apply (angle_factor_bound _ _).trans
    apply min_le_min_left
    change |p i*omega' i - p i*omega i| ≤ P*eps
    rw [show p i*omega' i-p i*omega i = p i*(omega' i-omega i) by ring,abs_mul]
    exact mul_le_mul (pa i) (fa i) (abs_nonneg _) hp
  have r := block_angle_bound b a v (min 2 (P*eps)) (by positivity) bnd
  have t := block_input_difference a u v
  have h1 := block_triangle out approx refA
  have h2 := block_triangle approx exactB refA
  have h3 := block_triangle exactB exactA refA
  dsimp [approx,exactB,exactA,refA,a,b] at h1 h2 h3 q r t
  nlinarith

section Mask

variable {I : Type} [DecidableEq I]

def mass (J : Finset I) (s : I → ℝ) : ℝ := ∑ i ∈ J, Real.exp (s i)

theorem mass_nonneg (J : Finset I) (s : I → ℝ) : 0 ≤ mass J s := by
  unfold mass
  exact Finset.sum_nonneg (fun i _ => (Real.exp_pos (s i)).le)

theorem mass_pos (J : Finset I) (s : I → ℝ) (h : J.Nonempty) : 0 < mass J s := by
  unfold mass
  exact Finset.sum_pos (fun i _ => Real.exp_pos (s i)) h

def hardRow (J : Finset I) (s : I → ℝ) : Option (I → ℝ) :=
  if J.Nonempty then some (fun i => if i ∈ J then Real.exp (s i) / mass J s else 0) else none

theorem hard_empty (s : I → ℝ) : hardRow ∅ s = none := by simp [hardRow]

theorem hard_hidden_zero (J : Finset I) (s : I → ℝ) (i : I) (hidden : i ∉ J)
    (p : I → ℝ) (h : hardRow J s = some p) : p i = 0 := by
  unfold hardRow at h
  split at h
  · have e := Option.some.inj h
    rw [← e]
    simp [hidden]
  · cases h

theorem masked_mass_bound (J U : Finset I) (s q : I → ℝ) (anchor : I)
    (ha : anchor ∈ J) (G : ℝ) (gap : ∀ i ∈ U, q i ≤ s anchor - G) :
    mass U q ≤ ((U.card : ℝ)*Real.exp (-G))*mass J s := by
  have a : Real.exp (s anchor) ≤ mass J s := by
    unfold mass
    exact Finset.single_le_sum (fun i _ => (Real.exp_pos (s i)).le) ha
  calc
    mass U q ≤ ∑ i ∈ U, Real.exp (s anchor)*Real.exp (-G) := by
      unfold mass
      apply Finset.sum_le_sum
      intro i hi
      rw [← Real.exp_add, ← sub_eq_add_neg]
      exact Real.exp_le_exp.mpr (gap i hi)
    _ = ((U.card : ℝ)*Real.exp (-G))*Real.exp (s anchor) := by
      simp
      ring
    _ ≤ ((U.card : ℝ)*Real.exp (-G))*mass J s :=
      mul_le_mul_of_nonneg_left a (by positivity)

def visibleHard (J : Finset I) (s : I → ℝ) (i : I) := Real.exp (s i)/mass J s

def visibleSoft (J U : Finset I) (s q : I → ℝ) (i : I) :=
  Real.exp (s i)/(mass J s+mass U q)

def hiddenSoft (J U : Finset I) (s q : I → ℝ) (i : I) :=
  Real.exp (q i)/(mass J s+mass U q)

def l1gap (J U : Finset I) (s q : I → ℝ) : ℝ :=
  (∑ i ∈ J, |visibleSoft J U s q i-visibleHard J s i|) +
    ∑ i ∈ U, |hiddenSoft J U s q i|

theorem exp_l1_exact (J U : Finset I) (s q : I → ℝ) (hne : J.Nonempty) :
    l1gap J U s q = 2*mass U q/(mass J s+mass U q) := by
  have hp := mass_pos J s hne
  have hu := mass_nonneg U q
  have hd : 0 < mass J s+mass U q := by linarith
  have vis (i : I) : visibleSoft J U s q i ≤ visibleHard J s i := by
    unfold visibleSoft visibleHard
    exact div_le_div_of_nonneg_left (Real.exp_pos _).le hp (by linarith)
  have hid (i : I) : 0 ≤ hiddenSoft J U s q i := by unfold hiddenSoft; positivity
  unfold l1gap
  simp_rw [abs_sub_comm (visibleSoft J U s q _) (visibleHard J s _),
    abs_of_nonneg (sub_nonneg.mpr (vis _)), abs_of_nonneg (hid _)]
  unfold visibleSoft visibleHard hiddenSoft
  rw [Finset.sum_sub_distrib]
  -- The three sums share denominators; expand division as multiplication.
  simp_rw [div_eq_mul_inv, ← Finset.sum_mul]
  change mass J s * (mass J s)⁻¹ - mass J s * (mass J s+mass U q)⁻¹ +
      mass U q * (mass J s+mass U q)⁻¹ = _
  field_simp
  ring

theorem soft_leak_bound (J U : Finset I) (s q : I → ℝ) (anchor : I)
    (ha : anchor ∈ J) (G : ℝ) (gap : ∀ i ∈ U, q i ≤ s anchor - G) :
    l1gap J U s q ≤ 2*(U.card : ℝ)*Real.exp (-G)/(1+(U.card : ℝ)*Real.exp (-G)) := by
  have hp : 0 < mass J s := mass_pos J s ⟨anchor,ha⟩
  have hu := mass_nonneg U q
  have hd : 0 < mass J s+mass U q := by linarith
  have h := masked_mass_bound J U s q anchor ha G gap
  rw [exp_l1_exact J U s q ⟨anchor,ha⟩]
  apply (div_le_div_iff₀ hd (by positivity)).mpr
  nlinarith

theorem strict_soft_leak (J U : Finset I) (s q : I → ℝ)
    (hj : J.Nonempty) (hu : U.Nonempty) :
    0 < l1gap J U s q := by
  rw [exp_l1_exact J U s q hj]
  have h1 := mass_pos J s hj
  have h2 := mass_pos U q hu
  positivity

theorem empty_hidden_zero (J : Finset I) (s q : I → ℝ) (hj : J.Nonempty) :
    l1gap J ∅ s q = 0 := by
  rw [exp_l1_exact J ∅ s q hj]
  simp [mass]


theorem output_l1_bound {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (J U : Finset I) (s q : I → ℝ) (v : I → V) (B : ℝ)
    (hb : ∀ i, ‖v i‖ ≤ B) :
    ‖(∑ i ∈ J, (visibleSoft J U s q i-visibleHard J s i) • v i) +
      ∑ i ∈ U, hiddenSoft J U s q i • v i‖ ≤ l1gap J U s q * B := by
  have a : ‖∑ i ∈ J, (visibleSoft J U s q i-visibleHard J s i) • v i‖ ≤
      ∑ i ∈ J, |visibleSoft J U s q i-visibleHard J s i| * B := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
  have b : ‖∑ i ∈ U, hiddenSoft J U s q i • v i‖ ≤
      ∑ i ∈ U, |hiddenSoft J U s q i| * B := by
    apply (norm_sum_le _ _).trans
    apply Finset.sum_le_sum
    intro i _
    rw [norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hb i) (abs_nonneg _)
  apply (norm_add_le _ _).trans
  have c := add_le_add a b
  unfold l1gap
  simpa only [add_mul,Finset.sum_mul] using c

theorem output_soft_gap_bound {V : Type} [SeminormedAddCommGroup V] [NormedSpace ℝ V]
    (J U : Finset I) (s q : I → ℝ) (v : I → V) (anchor : I) (G B : ℝ)
    (ha : anchor ∈ J) (gap : ∀ i ∈ U, q i ≤ s anchor - G) (hB : 0 ≤ B)
    (hb : ∀ i, ‖v i‖ ≤ B) :
    ‖(∑ i ∈ J, (visibleSoft J U s q i-visibleHard J s i) • v i) +
      ∑ i ∈ U, hiddenSoft J U s q i • v i‖ ≤
      (2*(U.card : ℝ)*Real.exp (-G)/(1+(U.card : ℝ)*Real.exp (-G)))*B :=
  (output_l1_bound J U s q v B hb).trans (mul_le_mul_of_nonneg_right
    (soft_leak_bound J U s q anchor ha G gap) hB)

end Mask
end
end RealRoPESoftMask
