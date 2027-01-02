import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
namespace RealMaskSoftmax366
open scoped BigOperators
open Finset

variable {ι : Type*} [Fintype ι] [Nonempty ι]
noncomputable section

def Z (x : ι → ℝ) : ℝ := ∑ i, Real.exp (x i)
def p (x : ι → ℝ) (i : ι) : ℝ := Real.exp (x i) / Z x

theorem den_pos (x : ι → ℝ) : 0 < Z x := by
  exact Finset.sum_pos (fun i _ => Real.exp_pos (x i)) Finset.univ_nonempty

theorem prob_pos (x : ι → ℝ) (i : ι) : 0 < p x i :=
  div_pos (Real.exp_pos _) (den_pos x)

theorem prob_sum (x : ι → ℝ) : ∑ i, p x i = 1 := by
  simp only [p,div_eq_mul_inv,← Finset.sum_mul]
  change Z x * (Z x)⁻¹ = 1
  exact mul_inv_cancel₀ (ne_of_gt (den_pos x))

def eD (x : ι → ℝ) (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  Real.exp (x i) • ContinuousLinearMap.proj i

def zD (x : ι → ℝ) : (ι → ℝ) →L[ℝ] ℝ := ∑ i, eD x i

def componentD (x : ι → ℝ) (i : ι) : (ι → ℝ) →L[ℝ] ℝ :=
  Real.exp (x i) • (-(Z x ^ 2)⁻¹ • zD x) +
  (Z x)⁻¹ • eD x i

def D (x : ι → ℝ) : (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  ContinuousLinearMap.pi (componentD x)

theorem exp_component_deriv (x : ι → ℝ) (i : ι) :
    HasFDerivAt (fun x : ι → ℝ => Real.exp (x i)) (eD x i) x := by
  exact ((ContinuousLinearMap.proj i : (ι → ℝ) →L[ℝ] ℝ).hasFDerivAt).exp

theorem denom_deriv (x : ι → ℝ) : HasFDerivAt Z (zD x) x := by
  have h := HasFDerivAt.sum (u := (Finset.univ : Finset ι)) (fun i _ => exp_component_deriv x i)
  convert h using 1
  funext z
  simp [Z,Finset.sum_apply]

theorem component_deriv (x : ι → ℝ) (i : ι) :
    HasFDerivAt (fun z : ι → ℝ => p z i) (componentD x i) x := by
  have invD := (hasDerivAt_inv (ne_of_gt (den_pos x))).comp_hasFDerivAt x (denom_deriv x)
  have h := (exp_component_deriv x i).mul invD
  convert h using 1

theorem actual_frechet_derivative (x : ι → ℝ) : HasFDerivAt p (D x) x := by
  exact hasFDerivAt_pi.mpr (component_deriv x)

def mean (x u : ι → ℝ) : ℝ := ∑ j, p x j * u j

theorem derivative_action (x u : ι → ℝ) (i : ι) :
    D x u i = p x i * (u i - mean x u) := by
  classical
  simp only [D,ContinuousLinearMap.pi_apply,componentD,ContinuousLinearMap.add_apply,
    ContinuousLinearMap.smul_apply, eD, zD,ContinuousLinearMap.sum_apply,
    ContinuousLinearMap.proj_apply,smul_eq_mul]
  simp only [p,mean]
  have hsum : (∑ j, Real.exp (x j) / Z x * u j) =
      (∑ j, Real.exp (x j)*u j) / Z x := by
    simp only [div_eq_mul_inv]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro j hj
    ring
  rw [hsum]
  field_simp [ne_of_gt (den_pos x)]
  <;> ring

variable [DecidableEq ι]

def J (x : ι → ℝ) : Matrix ι ι ℝ := fun i j =>
  p x i * ((if j=i then 1 else 0)-p x j)

theorem matrix_action (x u : ι → ℝ) (i : ι) :
    (J x).mulVecLin u i = p x i * (u i - mean x u) := by
  simp only [Matrix.mulVecLin_apply,Matrix.mulVec,dotProduct,J]
  calc
    (∑ j, p x i * ((if j=i then 1 else 0)-p x j)*u j) =
        ∑ j, p x i * ((if j=i then u j else 0) - p x j*u j) := by
          apply Finset.sum_congr rfl
          intro j hj
          split <;> ring
    _ = _ := by
      rw [← Finset.mul_sum,Finset.sum_sub_distrib,Fintype.sum_ite_eq']
      rfl

theorem actual_jacobian_matrix (x : ι → ℝ) :
    (D x).toLinearMap = (J x).mulVecLin := by
  apply LinearMap.ext
  intro u
  funext i
  change D x u i = (J x).mulVecLin u i
  rw [derivative_action,matrix_action]

theorem prob_at_most_one (x : ι → ℝ) (i : ι) : p x i ≤ 1 := by
  have h := Finset.sum_erase_add Finset.univ (p x) (Finset.mem_univ i)
  have nn : 0 ≤ ∑ j ∈ Finset.univ.erase i, p x j :=
    Finset.sum_nonneg (fun j _ => le_of_lt (prob_pos x j))
  rw [prob_sum] at h
  linarith

theorem row_abs_exact (x : ι → ℝ) (i : ι) :
    (∑ j, |J x i j|) = 2*p x i*(1-p x i) := by
  have hp := le_of_lt (prob_pos x i)
  have h1 := prob_at_most_one x i
  have hsum := Finset.sum_erase_add Finset.univ (p x) (Finset.mem_univ i)
  rw [prob_sum] at hsum
  have diag : |J x i i| = p x i*(1-p x i) := by
    simp [J,abs_of_nonneg (mul_nonneg hp (sub_nonneg.mpr h1))]
  have off : (∑ j ∈ Finset.univ.erase i, |J x i j|) =
      ∑ j ∈ Finset.univ.erase i, p x i * p x j := by
    apply Finset.sum_congr rfl
    intro j hj
    have ne := (Finset.mem_erase.mp hj).1
    unfold J
    simp only [ne,if_false,zero_sub,mul_neg,abs_neg]
    exact abs_of_nonneg (mul_nonneg hp (le_of_lt (prob_pos x j)))
  rw [← Finset.sum_erase_add Finset.univ (fun j => |J x i j|) (Finset.mem_univ i),diag,off,
    ← Finset.mul_sum]
  have z : (∑ j ∈ Finset.univ.erase i, p x j) = 1-p x i := by linarith
  rw [z]
  ring

theorem row_half (x : ι → ℝ) (i : ι) :
    (∑ j, |J x i j|) ≤ 1/2 := by
  rw [row_abs_exact]
  nlinarith [sq_nonneg (2*p x i-1)]

theorem jacobian_kernel_constant (x : ι → ℝ) (u : ι → ℝ) :
    (J x).mulVecLin u = 0 ↔ ∃ a : ℝ, ∀ i, u i=a := by
  constructor
  · intro h
    refine ⟨mean x u,fun i=>?_⟩
    have hi := congrFun h i
    rw [matrix_action] at hi
    have z : u i - mean x u = 0 := (mul_eq_zero.mp hi).resolve_left (ne_of_gt (prob_pos x i))
    linarith
  · rintro ⟨a,h⟩
    have m : mean x u = a := by
      unfold mean
      simp only [h,← Finset.sum_mul,prob_sum,one_mul]
    funext i
    rw [matrix_action,m,h,sub_self,mul_zero]
    rfl

theorem jacobian_kernel_span (x : ι → ℝ) :
    (J x).mulVecLin.ker = ℝ ∙ (fun _ : ι => (1 : ℝ)) := by
  ext u
  rw [LinearMap.mem_ker,jacobian_kernel_constant,Submodule.mem_span_singleton]
  constructor
  · rintro ⟨a,h⟩; refine ⟨a,?_⟩; funext i; simp [h i]
  · rintro ⟨a,h⟩; refine ⟨a,fun i=>?_⟩; rw [← h]; simp

theorem active_rank (x : ι → ℝ) : (J x).rank = Fintype.card ι - 1 := by
  have nonzero : (fun _ : ι => (1 : ℝ)) ≠ 0 := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    intro e
    have h := congrFun e i
    norm_num at h
  have hk : Module.finrank ℝ ↥((J x).mulVecLin.ker) = 1 := by
    rw [jacobian_kernel_span]
    exact finrank_span_singleton nonzero
  have hr := LinearMap.finrank_range_add_finrank_ker (J x).mulVecLin
  rw [hk,Module.finrank_fintype_fun_eq_card] at hr
  unfold Matrix.rank
  omega

end
end RealMaskSoftmax366
