import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.Positivity

open scoped BigOperators Matrix
open Polynomial
namespace CauchyRigidity

noncomputable section

def cauchy (x y : Fin k → ℚ) : Matrix (Fin k) (Fin k) ℚ :=
  fun i j => (x i + y j)⁻¹

def numPoly (y a : Fin k → ℚ) : ℚ[X] :=
  ∑ j : Fin k, (C (a j) * ∏ l ∈ (Finset.univ.erase j), (X + C (y l)))

theorem numerator_degree_bound (y a : Fin k → ℚ) :
    (numPoly y a).natDegree ≤ k-1 := by
  unfold numPoly
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j _
  have h : (C (a j) * ∏ l ∈ Finset.univ.erase j, (X + C (y l))).natDegree ≤
      (C (a j)).natDegree + (∏ l ∈ Finset.univ.erase j, (X + C (y l))).natDegree := Polynomial.natDegree_mul_le
  have hp := Polynomial.natDegree_prod_le (Finset.univ.erase j) (fun l => X + C (y l))
  simp only [Polynomial.natDegree_C,zero_add] at h
  exact h.trans (hp.trans (by simp))

theorem numerator_eval (x : ℚ) (y a : Fin k → ℚ)
    (h : ∀ j, x + y j ≠ 0) :
    (numPoly y a).eval x =
      (∏ l : Fin k, (x+y l)) * (∑ j : Fin k, ((x+y j)⁻¹*a j)) := by
  rw [numPoly,Polynomial.eval_finset_sum,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X]
  have hp := Finset.prod_erase_mul Finset.univ (fun l : Fin k => x+y l) (Finset.mem_univ j)
  rw [← hp]
  rw [mul_assoc,← mul_assoc (x+y j),mul_inv_cancel₀ (h j),one_mul,mul_comm]

theorem numerator_zero_of_annihilation (x y a : Fin k → ℚ)
    (hx : Function.Injective x)
    (hden : ∀ i j, x i + y j ≠ 0)
    (hann : (cauchy x y).mulVec a = 0) :
    numPoly y a = 0 := by
  by_contra hne
  have hcard : ((Finset.univ : Finset (Fin k)).image x).card = k := by
    rw [Finset.card_image_of_injective _ hx]
    simp
  have hroots : ((Finset.univ : Finset (Fin k)).image x).val ⊆ (numPoly y a).roots := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp (Finset.mem_val.mp hv)
    apply (Polynomial.mem_roots hne).2
    change (numPoly y a).eval (x i) = 0
    rw [numerator_eval _ _ _ (hden i)]
    have hi := congrFun hann i
    change (∑ j : Fin k, ((x i+y j)⁻¹*a j)) = 0 at hi
    simp [hi]
  have hdeg := Polynomial.card_le_degree_of_subset_roots hroots
  rw [hcard] at hdeg
  have hbound := numerator_degree_bound y a
  by_cases hk : k = 0
  · subst k; simp [numPoly] at hne
  · omega

theorem numerator_at_pole (y a : Fin k → ℚ) (j : Fin k) :
    (numPoly y a).eval (-y j) =
      a j * ∏ l ∈ Finset.univ.erase j, (-y j+y l) := by
  rw [numPoly,Polynomial.eval_finset_sum]
  rw [Finset.sum_eq_single j]
  · simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X]
  · intro i _ hi
    simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_prod,Polynomial.eval_add,Polynomial.eval_X]
    have hj : j ∈ (Finset.univ.erase i : Finset (Fin k)) := by simp [Ne.symm hi]
    have hz := Finset.prod_eq_zero hj (f := fun l => -y j+y l) (neg_add_cancel _)
    simp [hz]
  · simp

theorem cauchy_kernel_zero (x y a : Fin k → ℚ)
    (hx : Function.Injective x) (hy : Function.Injective y)
    (hden : ∀ i j, x i+y j ≠ 0)
    (hann : (cauchy x y).mulVec a = 0) : a = 0 := by
  have hn := numerator_zero_of_annihilation x y a hx hden hann
  funext j
  have hp := numerator_at_pole y a j
  rw [hn,Polynomial.eval_zero] at hp
  have hprod : (∏ l ∈ Finset.univ.erase j, (-y j+y l)) ≠ 0 := by
    apply Finset.prod_ne_zero_iff.mpr
    intro l hl
    have hl' : l ≠ j := (Finset.mem_erase.mp hl).1
    intro hzero
    apply hl'
    apply hy
    exact (neg_add_eq_zero.mp hzero).symm
  exact (mul_eq_zero.mp hp.symm).resolve_right hprod

theorem cauchy_mulVec_injective (x y : Fin k → ℚ)
    (hx : Function.Injective x) (hy : Function.Injective y) (hden : ∀ i j, x i+y j ≠ 0) :
    Function.Injective ((cauchy x y).mulVec) := by
  intro a b h
  have hz : (cauchy x y).mulVec (a-b) = 0 := by
    rw [Matrix.mulVec_sub,h,sub_self]
  exact sub_eq_zero.mp (cauchy_kernel_zero x y (a-b) hx hy hden hz)

theorem cauchy_full_rank (x y : Fin k → ℚ)
    (hx : Function.Injective x) (hy : Function.Injective y) (hden : ∀ i j, x i+y j ≠ 0) :
    (cauchy x y).rank = k := by
  have hunit := Matrix.mulVec_injective_iff_isUnit.mp (cauchy_mulVec_injective x y hx hy hden)
  simpa using Matrix.rank_of_isUnit (cauchy x y) hunit

end
end CauchyRigidity
