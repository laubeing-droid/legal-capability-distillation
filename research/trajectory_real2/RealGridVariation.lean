import RealGridEnclosure
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Sqrt

open Set
open scoped BigOperators
namespace RealGridVariation
open RealChordBounds RealGridEnclosure

def grid (a h : ℝ) (j : ℕ) : ℝ := a+(j:ℝ)*h

def second (y : ℕ → ℝ) (j : ℕ) : ℝ := y (j+2)-2*y (j+1)+y j

noncomputable def variation (m : ℕ) (y : ℕ → ℝ) : ℝ :=
  |y 1-y 0|+∑ j ∈ Finset.range (m-1), |second y j|

theorem grid_mem {a h : ℝ} {m j : ℕ} (hh : 0≤h) (hj : j≤m) :
    grid a h j ∈ Icc a (grid a h m) := by
  have hj' : (j:ℝ)≤m := by exact_mod_cast hj
  constructor
  · unfold grid; have hprod : 0≤(j:ℝ)*h := mul_nonneg (Nat.cast_nonneg _) hh; linarith
  · unfold grid; linarith [mul_le_mul_of_nonneg_right hj' hh]

theorem grid_succ (a h : ℝ) (j : ℕ) : grid a h (j+1)=grid a h j+h := by
  unfold grid; push_cast; ring

theorem first_sample_bound (f : ℝ→ℝ) (y : ℕ→ℝ) {a h L η : ℝ} {m : ℕ}
    (hm : 0<m) (hh : 0≤h)
    (hLip : ∀ u∈Icc a (grid a h m),∀ v∈Icc a (grid a h m), |f u-f v|≤L*|u-v|)
    (hy : ∀ j≤m, |y j-f (grid a h j)|≤η) :
    |y 1-y 0|≤L*h+2*η := by
  have h1 := hy 1 (by omega)
  have h0 := hy 0 (by omega)
  have hg := hLip (grid a h 1) (grid_mem hh (by omega)) (grid a h 0) (grid_mem hh (by omega))
  have he : grid a h 1-grid a h 0 = h := by simp [grid]
  rw [he,abs_of_nonneg hh] at hg
  have he' : y 1-y 0 =
      (y 1-f (grid a h 1))+(f (grid a h 1)-f (grid a h 0))+(f (grid a h 0)-y 0) := by ring
  have h0' : |f (grid a h 0)-y 0|≤η := by rwa [abs_sub_comm]
  rw [he']
  have ht1 := abs_add_le (y 1-f (grid a h 1)) (f (grid a h 1)-f (grid a h 0))
  have ht2 := abs_add_le (y 1-f (grid a h 1)+(f (grid a h 1)-f (grid a h 0))) (f (grid a h 0)-y 0)
  linarith

theorem second_sample_bound (f f' f'' : ℝ→ℝ) (y : ℕ→ℝ)
    {a h M η : ℝ} {m j : ℕ} (hh : 0≤h) (hM0 : 0≤M) (hj : j+2≤m)
    (hf : ∀ x∈Icc a (grid a h m),HasDerivAt f (f' x) x)
    (hf' : ∀ x∈Icc a (grid a h m),HasDerivAt f' (f'' x) x)
    (hM : ∀ x∈Icc a (grid a h m), |f'' x|≤M)
    (hy : ∀ j≤m, |y j-f (grid a h j)|≤η) :
    |second y j|≤M*h^2+4*η := by
  let x := grid a h (j+1)
  have hleft : x-h = grid a h j := by unfold x; rw [grid_succ]; ring
  have hright : x+h = grid a h (j+2) := by unfold x; rw [←grid_succ]
  have hsub : Icc (x-h) (x+h) ⊆ Icc a (grid a h m) := by
    rw [hleft,hright]
    intro u hu
    exact ⟨le_trans (grid_mem hh (by omega : j≤m)).1 hu.1,
      le_trans hu.2 (grid_mem hh hj).2⟩
  have hideal := equal_grid_second_difference f f' f'' (x:=x) hh hM0
      (fun u hu=>hf u (hsub hu)) (fun u hu=>hf' u (hsub hu)) (fun u hu=>hM u (hsub hu))
  rw [hleft,hright] at hideal
  have he0 := hy j (by omega)
  have he1 := hy (j+1) (by omega)
  have he2 := hy (j+2) hj
  let e0 := y j-f (grid a h j)
  let e1 := y (j+1)-f x
  let e2 := y (j+2)-f (grid a h (j+2))
  have h0 : |e0|≤η := he0
  have h1 : |e1|≤η := he1
  have h2 : |e2|≤η := he2
  have hdiff : second y j =
      (f (grid a h (j+2))-2*f x+f (grid a h j))+(e2-2*e1+e0) := by
    unfold second e0 e1 e2 x; ring
  have ht : |e2-2*e1|≤3*η := by
    have he := abs_add_le e2 (-(2*e1))
    rw [abs_neg,abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)] at he
    rw [sub_eq_add_neg]
    linarith
  rw [hdiff]
  have hs := abs_add_le (e2-2*e1) e0
  have hall := abs_add_le (f (grid a h (j+2))-2*f x+f (grid a h j)) (e2-2*e1+e0)
  linarith

theorem variation_from_bounds (m : ℕ) (y : ℕ→ℝ) {h L M η : ℝ}
    (hm : 0<m) (hM0 : 0≤M)
    (hfirst : |y 1-y 0|≤L*h+2*η)
    (hsecond : ∀ j<m-1, |second y j|≤M*h^2+4*η) :
    variation m y≤ L*h+(m:ℝ)*M*h^2+(4*(m:ℝ)-2)*η := by
  unfold variation
  have hs : ∑ j∈Finset.range (m-1), |second y j| ≤
      ∑ _j∈Finset.range (m-1), (M*h^2+4*η) := by
    exact Finset.sum_le_sum (fun j hj => hsecond j (Finset.mem_range.mp hj))
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul] at hs
  rw [Nat.cast_sub (by omega : 1≤m),Nat.cast_one] at hs
  -- The bound retains m instead of m−1 only when M and h² are nonnegative;
  -- retain the exact expression first, then require the original curvature M≥0.
  have hexact : |y 1-y 0| + ∑ j∈Finset.range (m-1), |second y j| ≤
      L*h+((m:ℝ)-1)*M*h^2+(4*(m:ℝ)-2)*η := by linarith
  have hnn : 0≤M*h^2 := by positivity
  nlinarith

theorem continuous_variation (f f' f'' : ℝ→ℝ) (y : ℕ→ℝ)
    {a h L M η : ℝ} {m : ℕ} (hm : 0<m) (hh : 0<h) (hM0 : 0≤M)
    (hLip : ∀ u∈Icc a (grid a h m),∀ v∈Icc a (grid a h m), |f u-f v|≤L*|u-v|)
    (hf : ∀ x∈Icc a (grid a h m),HasDerivAt f (f' x) x)
    (hf' : ∀ x∈Icc a (grid a h m),HasDerivAt f' (f'' x) x)
    (hM : ∀ x∈Icc a (grid a h m), |f'' x|≤M)
    (hy : ∀ j≤m, |y j-f (grid a h j)|≤η) :
    variation m y/h ≤ L+M*((m:ℝ)*h)+(4*(m:ℝ)-2)*η/h := by
  have ht := variation_from_bounds m y hm hM0
    (first_sample_bound f y hm hh.le hLip hy)
    (fun j hj => second_sample_bound f f' f'' y hh.le hM0 (by omega) hf hf' hM hy)
  apply (div_le_iff₀ hh).mpr
  have he : (L+M*((m:ℝ)*h)+(4*(m:ℝ)-2)*η/h)*h =
    L*h+(m:ℝ)*M*h^2+(4*(m:ℝ)-2)*η := by field_simp <;> ring
  rw [he]
  exact ht

/-- The paper's normalization V/d is exactly the variation of the real
scaled node heights divided by h=d/S. -/
theorem variation_scaling (m : ℕ) (y : ℕ→ℝ) (S : ℝ) (hS : 0<S) :
    variation m (fun j=>y j/S)=variation m y/S := by
  unfold variation
  have he : ∀ j, second (fun j=>y j/S) j=second y j/S := by
    intro j; unfold second; ring
  have h0 : y 1/S-y 0/S=(y 1-y 0)/S := by ring
  simp only [h0,he,abs_div,abs_of_pos hS]
  simp [div_eq_mul_inv,Finset.sum_mul,add_mul]

theorem C4_precision (ε L W M m S b : ℝ)
    (hε : 0<ε) (hL : 0≤L) (hW : 0<W) (hM : 0≤M) (hm : 0<m) (hS : 0<S)
    (hm_req : W * Real.sqrt (M/(4*ε)) ≤ m)
    (hb : b≤1/(2*S))
    (hSreq : (3+L)/ε ≤ S) :
    b+1/S+M*W^2/(8*m^2)+L/(2*S)≤ε := by
  have hs0 : 0≤M/(4*ε) := by positivity
  have hsq := Real.sq_sqrt hs0
  have hx : 0≤W*Real.sqrt (M/(4*ε)) := by positivity
  have hsq_req : (W*Real.sqrt (M/(4*ε)))^2≤m^2 := by nlinarith
  rw [mul_pow,hsq] at hsq_req
  have hh : W^2*M ≤ 4*ε*m^2 := by
    have hs := mul_le_mul_of_nonneg_right hsq_req (show 0≤4*ε by positivity)
    convert hs using 1 <;> field_simp <;> ring
  have hmBound : M*W^2/(8*m^2)≤ε/2 := (div_le_iff₀ (by positivity)).mpr (by nlinarith)
  have hS1 : 3+L ≤ S*ε := (div_le_iff₀ hε).mp hSreq
  have hRest : (3+L)/(2*S)≤ε/2 := (div_le_iff₀ (by positivity)).mpr (by linarith)
  have he : 1/(2*S)+1/S+L/(2*S)=(3+L)/(2*S) := by field_simp <;> ring
  linarith

end RealGridVariation
