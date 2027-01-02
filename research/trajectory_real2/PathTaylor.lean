import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity.Basic

open Set MeasureTheory intervalIntegral
namespace PathTaylor
noncomputable section

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]

/-- The signed vector integral remainder on the actual line parameter. -/
theorem line_taylor_integral (g g' g'' : ℝ→F)
    (h1 : ∀ t∈Icc (0:ℝ) 1,HasDerivAt g (g' t) t)
    (h2 : ∀ t∈Icc (0:ℝ) 1,HasDerivAt g' (g'' t) t)
    (hc : ContinuousOn g'' (Icc (0:ℝ) 1)) :
    g 1-g 0-g' 0 = ∫ t in (0:ℝ)..1, (1-t) • g'' t := by
  have h01 : (0:ℝ)≤1 := by norm_num
  have h1' : ∀ t∈uIcc (0:ℝ) 1,HasDerivAt g (g' t) t := by simpa [uIcc_of_le h01] using h1
  have h2' : ∀ t∈uIcc (0:ℝ) 1,HasDerivAt g' (g'' t) t := by simpa [uIcc_of_le h01] using h2
  have hc' : ContinuousOn g'' (uIcc (0:ℝ) 1) := by simpa [uIcc_of_le h01] using hc
  have hcg' : ContinuousOn g' (uIcc (0:ℝ) 1) :=
    fun t ht => (h2' t ht).continuousAt.continuousWithinAt
  have hder : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun z : ℝ => 1-z) (-1 : ℝ) t := by
    intro t ht
    simpa using (hasDerivAt_const t (1:ℝ)).sub (hasDerivAt_id t)
  have hbase := integral_eq_sub_of_hasDerivAt h1' hcg'.intervalIntegrable
  have hips := integral_smul_deriv_eq_deriv_smul
    (u:=fun z : ℝ=>1-z) (u':=fun _ : ℝ => (-1:ℝ)) (v:=g') (v':=g'')
    hder h2' intervalIntegrable_const hc'.intervalIntegrable
  simp at hips
  rw [hbase] at hips
  rw [hips]
  abel

/-- Continuous second derivative with norm bound supplies a genuine uniform
second-order bound, with coefficient 1/2 rather than a guessed absolute bound. -/
theorem line_taylor_norm (g g' g'' : ℝ→F) (B : ℝ) (hB : 0≤B)
    (h1 : ∀ t∈Icc (0:ℝ) 1,HasDerivAt g (g' t) t)
    (h2 : ∀ t∈Icc (0:ℝ) 1,HasDerivAt g' (g'' t) t)
    (hc : ContinuousOn g'' (Icc (0:ℝ) 1))
    (hb : ∀ t∈Icc (0:ℝ) 1, ‖g'' t‖≤B) :
    ‖g 1-g 0-g' 0‖ ≤ B/2 := by
  rw [line_taylor_integral g g' g'' h1 h2 hc]
  have h01 : (0:ℝ)≤1 := by norm_num
  have hi1 : ContinuousOn (fun t : ℝ => (1-t) • g'' t) (uIcc (0:ℝ) 1) := by
    rw [uIcc_of_le h01]
    exact (by fun_prop : ContinuousOn (fun t : ℝ=>1-t) (Icc (0:ℝ) 1)).smul hc
  have hi2 : ContinuousOn (fun t : ℝ => (1-t)*B) (uIcc (0:ℝ) 1) := by fun_prop
  have hlo := intervalIntegral.norm_integral_le_integral_norm (f:=fun t : ℝ => (1-t) • g'' t) (μ:=volume) h01
  have hmono := intervalIntegral.integral_mono_on (μ:=volume) h01 hi1.norm.intervalIntegrable hi2.intervalIntegrable
    (fun t ht => by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr ht.2)]
      exact mul_le_mul_of_nonneg_left (hb t ht) (sub_nonneg.mpr ht.2))
  have hder : ∀ t∈uIcc (0:ℝ) 1,HasDerivAt (fun z : ℝ => B*(z-z^2/2)) ((1-t)*B) t := by
    intro t ht
    convert (((hasDerivAt_id t).sub (((hasDerivAt_id t).pow 2).div_const 2)).const_mul B) using 1 <;> simp only [id_eq] <;> ring
  have heq := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hi2.intervalIntegrable
  have heq' : (∫ t in (0:ℝ)..1, (1-t)*B)=B/2 := by rw [heq]; ring
  exact le_trans hlo (le_trans hmono (le_of_eq heq'))

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def path (u h : E) (t : ℝ) : E := u+t • h

theorem path_derivative (u h : E) (t : ℝ) :
    HasDerivAt (path u h) h t := by
  simpa [path,one_smul] using (hasDerivAt_const t u).add ((hasDerivAt_id t).smul_const h)

def alongFirst (D : E→E→L[ℝ]F) (u h : E) (t : ℝ) : F :=
  D (path u h t) h

def alongSecond (H : E→E→L[ℝ](E→L[ℝ]F)) (u h : E) (t : ℝ) : F :=
  H (path u h t) h h

theorem actual_path_deriv (f : E→F) (D : E→E→L[ℝ]F) (u h : E) (t : ℝ)
    (hf : HasFDerivAt f (D (path u h t)) (path u h t)) :
    HasDerivAt (fun z => f (path u h z)) (alongFirst D u h t) t :=
  hf.comp_hasDerivAt t (path_derivative u h t)

theorem actual_second_path_deriv (D : E→E→L[ℝ]F) (H : E→E→L[ℝ](E→L[ℝ]F))
    (u h : E) (t : ℝ) (hD : HasFDerivAt D (H (path u h t)) (path u h t)) :
    HasDerivAt (alongFirst D u h) (alongSecond H u h t) t := by
  have h1 := hD.comp_hasDerivAt t (path_derivative u h t)
  simpa [alongFirst,alongSecond] using h1.clm_apply (hasDerivAt_const t h)

/-- Apply the true Fréchet derivative and Hessian to one shared direction;
the resulting contribution includes every parent, not independent resampling. -/
theorem shared_hessian_bound (H : E→E→L[ℝ](E→L[ℝ]F)) (u h : E) (t M : ℝ)
    (hb : ‖H (path u h t)‖≤M) :
    ‖alongSecond H u h t‖≤ M*‖h‖^2 := by
  unfold alongSecond
  have h1 := (H (path u h t)).le_opNorm h
  have h2 := (H (path u h t) h).le_opNorm h
  have hh := mul_le_mul_of_nonneg_right (le_trans h1 (mul_le_mul_of_nonneg_right hb (norm_nonneg _))) (norm_nonneg h)
  exact le_trans h2 (by simpa [pow_two,mul_assoc] using hh)

theorem multivariate_signed_taylor (f : E→F) (D : E→E→L[ℝ]F)
    (H : E→E→L[ℝ](E→L[ℝ]F)) (u h : E)
    (hf : ∀ t∈Icc (0:ℝ) 1,HasFDerivAt f (D (path u h t)) (path u h t))
    (hD : ∀ t∈Icc (0:ℝ) 1,HasFDerivAt D (H (path u h t)) (path u h t))
    (hc : ContinuousOn (alongSecond H u h) (Icc (0:ℝ) 1)) :
    f (u+h)-f u-D u h = ∫ t in (0:ℝ)..1, (1-t) • alongSecond H u h t := by
  have h1 := line_taylor_integral (fun t=>f (path u h t)) (alongFirst D u h) (alongSecond H u h)
      (fun t ht=>actual_path_deriv f D u h t (hf t ht))
      (fun t ht=>actual_second_path_deriv D H u h t (hD t ht)) hc
  simpa [path,alongFirst] using h1

theorem multivariate_taylor_norm (f : E→F) (D : E→E→L[ℝ]F)
    (H : E→E→L[ℝ](E→L[ℝ]F)) (u h : E) (M : ℝ) (hM : 0≤M)
    (hf : ∀ t∈Icc (0:ℝ) 1,HasFDerivAt f (D (path u h t)) (path u h t))
    (hD : ∀ t∈Icc (0:ℝ) 1,HasFDerivAt D (H (path u h t)) (path u h t))
    (hc : ContinuousOn (alongSecond H u h) (Icc (0:ℝ) 1))
    (hbound : ∀ t∈Icc (0:ℝ) 1, ‖H (path u h t)‖≤M) :
    ‖f (u+h)-f u-D u h‖≤M*‖h‖^2/2 := by
  have h1 := line_taylor_norm (fun t=>f (path u h t)) (alongFirst D u h) (alongSecond H u h)
    (M*‖h‖^2) (by positivity)
    (fun t ht=>actual_path_deriv f D u h t (hf t ht))
    (fun t ht=>actual_second_path_deriv D H u h t (hD t ht)) hc
    (fun t ht=>shared_hessian_bound H u h t M (hbound t ht))
  simpa [path,alongFirst] using h1

/-- Connect propagated signed linear error, local numerical defect and derived
quadratic remainder without claiming the actual defect certificate is automatic. -/
theorem total_error_bound (f : E→F) (D : E→E→L[ℝ]F)
    (H : E→E→L[ℝ](E→L[ℝ]F)) (u h : E) (M δ A : ℝ) (hM : 0≤M)
    (out : F) (hd : ‖out-f (u+h)‖≤δ) (hl : ‖D u h‖≤A)
    (hf : ∀ t∈Icc (0:ℝ) 1,HasFDerivAt f (D (path u h t)) (path u h t))
    (hD : ∀ t∈Icc (0:ℝ) 1,HasFDerivAt D (H (path u h t)) (path u h t))
    (hc : ContinuousOn (alongSecond H u h) (Icc (0:ℝ) 1))
    (hbound : ∀ t∈Icc (0:ℝ) 1, ‖H (path u h t)‖≤M) :
    ‖out-f u‖≤δ+A+M*‖h‖^2/2 := by
  have ht := multivariate_taylor_norm f D H u h M hM hf hD hc hbound
  have he : out-f u = (out-f (u+h))+D u h+(f (u+h)-f u-D u h) := by abel
  rw [he]
  have h1 := norm_add_le (out-f (u+h)) (D u h)
  have h2 := norm_add_le (out-f (u+h)+D u h) (f (u+h)-f u-D u h)
  linarith

end
end PathTaylor
