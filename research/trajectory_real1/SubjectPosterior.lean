import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

open scoped BigOperators
namespace SubjectPosterior

variable {R S : Type} [Fintype R] [Fintype S] [DecidableEq S]

-- Entire finite weighted observation mechanism. Record rows can share a
-- principal; user/task conditional likelihood is a genuine independent input.
noncomputable def observedWeight (prior likelihood : R → ℝ) (r : R) : ℝ :=
  prior r * likelihood r
noncomputable def total (prior likelihood : R → ℝ) : ℝ :=
  ∑ r, observedWeight prior likelihood r
noncomputable def numerator (principal : R → S) (prior likelihood : R → ℝ) (s : S) : ℝ :=
  ∑ r, if principal r = s then observedWeight prior likelihood r else 0
noncomputable def posterior (principal : R → S) (prior likelihood : R → ℝ) (s : S) : ℝ :=
  numerator principal prior likelihood s / total prior likelihood

omit [Fintype S] in
theorem posterior_is_grouped_conditional (principal : R → S) (prior likelihood : R → ℝ)
    (s : S) :
    posterior principal prior likelihood s =
      ∑ r, if principal r=s then observedWeight prior likelihood r / total prior likelihood else 0 := by
  unfold posterior numerator
  simp only [div_eq_mul_inv,Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro r _
  split <;> simp_all

theorem numerator_sum (principal : R → S) (prior likelihood : R → ℝ) :
    (∑ s, numerator principal prior likelihood s) = total prior likelihood := by
  unfold numerator total
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro r _
  simp

theorem posterior_sums_to_one (principal : R → S) (prior likelihood : R → ℝ)
    (ht : 0 < total prior likelihood) :
    (∑ s, posterior principal prior likelihood s) = 1 := by
  simp only [posterior,div_eq_mul_inv,←Finset.sum_mul,numerator_sum]
  exact mul_inv_cancel₀ ht.ne' 

omit [Fintype S] in
theorem posterior_nonneg (principal : R → S) (prior likelihood : R → ℝ)
    (hp : ∀ r, 0 ≤ prior r) (hl : ∀ r, 0 ≤ likelihood r) (ht : 0 < total prior likelihood)
    (s : S) : 0 ≤ posterior principal prior likelihood s := by
  unfold posterior numerator
  apply div_nonneg _ ht.le
  apply Finset.sum_nonneg
  intro r _
  split
  · exact mul_nonneg (hp r) (hl r)
  · exact le_rfl

def riskGate (principal : R → S) (prior likelihood : R → ℝ) (theta : ℝ) : Prop :=
  ∀ s, posterior principal prior likelihood s ≤ theta

omit [Fintype S] in
theorem risk_gate_exact (principal : R → S) (prior likelihood : R → ℝ)
    (theta : ℝ) (ht : 0 < total prior likelihood) :
    riskGate principal prior likelihood theta ↔
    ∀ s, numerator principal prior likelihood s ≤ theta*total prior likelihood := by
  unfold riskGate posterior
  simp only [div_le_iff₀ ht]

-- Two distinct subjects both certainly emit the same observation. Nonuniform
-- prior (1-e,e) gives support count 2 but max posterior arbitrarily near one.
noncomputable def twoPrior (e : ℝ) (b : Bool) : ℝ := if b then 1-e else e
def twoLikelihood (_ : Bool) : ℝ := 1

theorem two_supported (e : ℝ) (he : 0 < e) (he1 : e < 1) :
    ∀ b : Bool, 0 < observedWeight (twoPrior e) twoLikelihood b := by
  intro b
  cases b <;> simp [observedWeight,twoPrior,twoLikelihood] <;> linarith

theorem two_total (e : ℝ) : total (twoPrior e) twoLikelihood = 1 := by
  unfold total
  rw [Fintype.sum_bool]
  simp [observedWeight,twoPrior,twoLikelihood]

theorem two_distinct_high_risk (e : ℝ) (he : 0 < e) (he1 : e < 1) :
    (∀ b : Bool, 0 < observedWeight (twoPrior e) twoLikelihood b) ∧
    posterior id (twoPrior e) twoLikelihood true = 1-e := by
  refine ⟨two_supported e he he1,?_⟩
  unfold posterior numerator
  rw [two_total,Fintype.sum_bool]
  simp [observedWeight,twoPrior,twoLikelihood]

theorem any_threshold_below_one_can_fail_despite_two_subjects
    (theta : ℝ) (ht : theta < 1) :
    ∃ e : ℝ, 0 < e ∧ e < 1 ∧
      (∀ b : Bool, 0 < observedWeight (twoPrior e) twoLikelihood b) ∧
      ¬ riskGate id (twoPrior e) twoLikelihood theta := by
  let e := min (1/2 : ℝ) ((1-theta)/2)
  have he : 0 < e := by
    dsimp [e]
    exact lt_min (by norm_num) (by linarith)
  have he1 : e < 1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨hs,htrue⟩ := two_distinct_high_risk e he he1
  refine ⟨e,he,he1,hs,?_⟩
  intro hh
  have h := hh true
  rw [htrue] at h
  have heBound : e ≤ (1-theta)/2 := min_le_right _ _
  linarith

-- General k+1 subject witness, each with positive mass and identical likelihood.
noncomputable def manyPrior (k : Nat) (e : ℝ) (i : Fin (k+1)) : ℝ :=
    if i=0 then 1-e else e/(k : ℝ)
def manyLikelihood {k : Nat} (_ : Fin (k+1)) : ℝ := 1

theorem many_supported (k : Nat) (hk : 0 < k) (e : ℝ) (he : 0 < e) (he1 : e<1) :
    ∀ i : Fin (k+1), 0 < observedWeight (manyPrior k e) manyLikelihood i := by
  intro i
  have hkq : 0 < (k : ℝ) := by exact_mod_cast hk
  unfold observedWeight manyPrior manyLikelihood
  by_cases hi : i=0
  · simp [hi]; linarith
  · simp [hi]; exact div_pos he hkq

theorem many_total (k : Nat) (hk : 0 < k) (e : ℝ) :
    total (manyPrior k e) manyLikelihood = 1 := by
  have hkq : (k : ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  unfold total
  rw [Fin.sum_univ_succ]
  simp [observedWeight,manyPrior,manyLikelihood, Fin.succ_ne_zero, nsmul_eq_mul]
  field_simp
  ring

theorem many_high_risk (k : Nat) (hk : 0<k) (e : ℝ) (he : 0<e) (he1 : e<1) :
    (∀ i : Fin (k+1), 0 < observedWeight (manyPrior k e) manyLikelihood i) ∧
    posterior id (manyPrior k e) manyLikelihood (0 : Fin (k+1)) = 1-e := by
  refine ⟨many_supported k hk e he he1,?_⟩
  unfold posterior numerator
  rw [many_total k hk e,Fin.sum_univ_succ]
  simp [observedWeight,manyPrior,manyLikelihood,Fin.succ_ne_zero]

noncomputable def maximalRisk [Nonempty S] (principal : R → S)
    (prior likelihood : R → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (posterior principal prior likelihood)

theorem maximal_gate_eq [Nonempty S] (principal : R → S)
    (prior likelihood : R → ℝ) (theta : ℝ) :
    maximalRisk principal prior likelihood ≤ theta ↔ riskGate principal prior likelihood theta := by
  constructor
  · intro h s
    exact (Finset.le_sup' (posterior principal prior likelihood) (Finset.mem_univ s)).trans h
  · intro h
    apply Finset.sup'_le
    intro s _
    exact h s

theorem any_number_supported_high_risk (k : Nat) (hk : 0<k)
    (theta : ℝ) (ht : theta<1) :
    ∃ e : ℝ, 0<e ∧ e<1 ∧
      (∀ i : Fin (k+1), 0<observedWeight (manyPrior k e) manyLikelihood i) ∧
      ¬ riskGate id (manyPrior k e) manyLikelihood theta := by
  let e := min (1/2 : ℝ) ((1-theta)/2)
  have he : 0 < e := lt_min (by norm_num) (by linarith)
  have he1 : e<1 := (min_le_left _ _).trans_lt (by norm_num)
  obtain ⟨hs,htrue⟩ := many_high_risk k hk e he he1
  refine ⟨e,he,he1,hs,?_⟩
  intro hh
  have h := hh 0
  rw [htrue] at h
  have hbound : e≤(1-theta)/2 := min_le_right _ _
  linarith

end SubjectPosterior
