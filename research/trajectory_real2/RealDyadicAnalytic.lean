import Mathlib.Analysis.Analytic.Binomial
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Data.Nat.Choose.Central
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

namespace RealDyadicAnalytic
noncomputable section
open scoped BigOperators
open Real

def cutoff : ℝ := 3/4

def normalized (L z : ℝ) : ℝ := 1-z/L

theorem normalization (L z : ℝ) (hL : 0 < L) (lo : L/4 ≤ z) (hi : z ≤ L) :
    0 ≤ normalized L z ∧ normalized L z ≤ cutoff ∧
    z = L*(1-normalized L z) := by
  have le : z/L ≤ 1 := (div_le_iff₀ hL).mpr (by simpa using hi)
  have ge : (1:ℝ)/4 ≤ z/L := (le_div_iff₀ hL).mpr (by nlinarith)
  unfold normalized cutoff
  refine ⟨by linarith,by linarith,?_⟩
  field_simp
  ring

def logSeries (t : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range n, t^(i+1)/(i+1)

def inverseSeries (t : ℝ) (n : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (n+1), t^i

theorem geometric_exact (t : ℝ) (n : ℕ) (h : t < 1) :
    1/(1-t) - inverseSeries t n = t^(n+1)/(1-t) := by
  unfold inverseSeries
  have ne : 1-t ≠ 0 := by linarith
  induction n with
  | zero => simp; field_simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ]
    rw [show 1/(1-t) - ((∑ i ∈ Finset.range (n+1), t^i)+t^(n+1)) =
      (1/(1-t) - (∑ i ∈ Finset.range (n+1), t^i))-t^(n+1) by ring,ih,pow_succ _ (n+1)]
    field_simp
    ring

theorem uniform_geometric (t : ℝ) (n : ℕ) (h0 : 0 ≤ t) (h1 : t ≤ cutoff) :
    0 ≤ t^(n+1)/(1-t) ∧ t^(n+1)/(1-t) ≤ 4*cutoff^(n+1) := by
  have hp : 0 < 1-t := by unfold cutoff at h1; linarith
  have zp : 0 ≤ cutoff := by norm_num [cutoff]
  have b := pow_le_pow_left₀ h0 h1 (n+1)
  have d : (1:ℝ)/4 ≤ 1-t := by unfold cutoff at h1; linarith
  refine ⟨by positivity,?_⟩
  calc
    t^(n+1)/(1-t) ≤ cutoff^(n+1)/(1-t) := div_le_div_of_nonneg_right b hp.le
    _ ≤ cutoff^(n+1)/(1/4) := div_le_div_of_nonneg_left (by positivity) (by norm_num) d
    _ = 4*cutoff^(n+1) := by ring

theorem log_series_bound (t : ℝ) (n : ℕ) (h0 : 0 ≤ t) (h1 : t ≤ cutoff) :
    |logSeries t n + Real.log (1-t)| ≤ 4*cutoff^(n+1) := by
  have h : |t| < 1 := by rw [abs_of_nonneg h0]; unfold cutoff at h1; linarith
  have e := Real.abs_log_sub_add_sum_range_le h n
  rw [abs_of_nonneg h0] at e
  exact e.trans (uniform_geometric t n h0 h1).2

theorem real_log_series (t : ℝ) (h : |t| < 1) :
    HasSum (fun i : ℕ => t^(i+1)/(i+1)) (-Real.log (1-t)) :=
  Real.hasSum_pow_div_log_of_abs_lt_one h

-- The odd-series formula used by the accepted rational B151 kernel is a
-- reparametrization, not a replacement without an algebraic bridge.
def oddParam (t : ℝ) := t/(2-t)

theorem odd_transform (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ cutoff) :
    0 ≤ oddParam t ∧ oddParam t < 1 ∧
    (1+oddParam t)/(1-oddParam t) = 1/(1-t) := by
  have h : t < 1 := by unfold cutoff at h1; linarith
  have p : 0 < 2-t := by linarith
  have r : oddParam t < 1 := by
    unfold oddParam; apply (div_lt_iff₀ p).mpr; linarith
  refine ⟨by unfold oddParam; positivity,r,?_⟩
  unfold oddParam
  have h2 : 2-t ≠ 0 := p.ne'
  have h1' : 1-t ≠ 0 := by linarith
  have H : 1+t/(2-t) = 2/(2-t) := by field_simp; ring
  have K : 1-t/(2-t) = 2*(1-t)/(2-t) := by field_simp; ring
  rw [H,K]
  field_simp [h2,h1']

theorem odd_real_log (t : ℝ) (h0 : 0 ≤ t) (h1 : t ≤ cutoff) :
    HasSum (fun k : ℕ => (2:ℝ)*(1/(2*k+1))*oddParam t^(2*k+1)) (-Real.log (1-t)) := by
  obtain ⟨nonneg,lt,eq⟩ := odd_transform t h0 h1
  have h := Real.hasSum_log_sub_log_of_abs_lt_one (x := oddParam t) (by rw [abs_of_nonneg nonneg]; exact lt)
  rw [← Real.log_div (by linarith) (by linarith),eq,one_div,Real.log_inv] at h
  exact h

def halfCoeff (n : ℕ) : ℝ := (Nat.centralBinom n : ℝ)/(4:ℝ)^n

theorem coeff_nonneg (n : ℕ) : 0 ≤ halfCoeff n := by unfold halfCoeff; positivity

theorem coeff_le_one (n : ℕ) : halfCoeff n ≤ 1 := by
  unfold halfCoeff
  apply (div_le_iff₀ (by positivity)).mpr
  simpa using (show (Nat.centralBinom n : ℝ) ≤ (4:ℝ)^n by exact_mod_cast Nat.centralBinom_le_four_pow n)

private theorem multi_step (r : ℝ) (n : ℕ) :
    ((n:ℝ)+1) * Ring.multichoose r (n+1) = (r+n)*Ring.multichoose r n := by
  have one (k : ℕ) : (k.factorial : ℝ)*Ring.multichoose r k =
      (ascPochhammer ℝ k).eval r := by
    rw [← Polynomial.ascPochhammer_smeval_eq_eval]
    simpa [nsmul_eq_mul] using Ring.factorial_nsmul_multichoose_eq_ascPochhammer r k
  have a := one (n+1)
  rw [ascPochhammer_succ_right,Polynomial.eval_mul,
      Polynomial.eval_add,Polynomial.eval_X,Polynomial.eval_natCast,← one n,
      Nat.factorial_succ,Nat.cast_mul,Nat.cast_add,Nat.cast_one] at a
  have ne : (n.factorial : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ ne
  nlinarith only [a]

private theorem central_step (n : ℕ) :
    ((n:ℝ)+1)*halfCoeff (n+1) = ((n:ℝ)+1/2)*halfCoeff n := by
  have h : ((n:ℝ)+1)*(Nat.centralBinom (n+1):ℝ) =
      2*(2*(n:ℝ)+1)*Nat.centralBinom n := by exact_mod_cast Nat.succ_mul_centralBinom_succ n
  unfold halfCoeff
  rw [pow_succ]
  field_simp
  nlinarith only [h]

theorem halfCoeff_exact (n : ℕ) :
    Ring.choose ((1/2:ℝ)+n-1) n = halfCoeff n := by
  rw [← Ring.multichoose_eq]
  induction n with
  | zero => norm_num [halfCoeff,Ring.multichoose_zero_right,Nat.centralBinom_zero]
  | succ n ih =>
    have a := multi_step (1/2) n
    rw [ih] at a
    have b := central_step n
    apply mul_left_cancel₀ (show (n:ℝ)+1 ≠ 0 by positivity)
    rw [a,b]
    ring

theorem root_series (t : ℝ) (h : |t| < 1) :
    HasSum (fun n : ℕ => halfCoeff n*t^n) (1/Real.sqrt (1-t)) := by
  have hf := Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1/2:ℝ)
  have ht : t ∈ Metric.eball (0:ℝ) 1 := by simpa [Metric.mem_eball,edist_eq_enorm_sub,enorm_eq_nnnorm] using h
  have hh := hf.hasSum_sub ht
  rw [← Real.sqrt_eq_rpow] at hh
  convert hh using 1
  ext n
  simp [FormalMultilinearSeries.ofScalars, smul_eq_mul]
  exact Or.inl (by simpa using (halfCoeff_exact n).symm)

def rootApprox (t : ℝ) (n : ℕ) := ∑ i ∈ Finset.range (n+1), halfCoeff i*t^i

theorem root_tail (t : ℝ) (n : ℕ) (h0 : 0 ≤ t) (h1 : t ≤ cutoff) :
    0 ≤ 1/Real.sqrt (1-t)-rootApprox t n ∧
    1/Real.sqrt (1-t)-rootApprox t n ≤ 4*cutoff^(n+1) := by
  have ht : t < 1 := by unfold cutoff at h1; linarith
  have exact := root_series t (by rwa [abs_of_nonneg h0])
  let f : ℕ → ℝ := fun k => halfCoeff k*t^k
  have hs : Summable f := exact.summable
  have htail : Summable (fun i => f (i+(n+1))) := (summable_nat_add_iff (n+1)).mpr hs
  have geom : Summable (fun i : ℕ => t^i) := (hasSum_geometric_of_lt_one h0 ht).summable
  have gt : Summable (fun i : ℕ => t^(i+(n+1))) := (summable_nat_add_iff (n+1)).mpr geom
  have splitSum := hs.sum_add_tsum_nat_add (n+1)
  rw [exact.tsum_eq] at splitSum
  have e : 1/Real.sqrt (1-t)-rootApprox t n = ∑' i, f (i+(n+1)) := by
    change 1/Real.sqrt (1-t)-(∑ i ∈ Finset.range (n+1), f i) = _
    linarith
  rw [e]
  constructor
  · exact tsum_nonneg (fun i => mul_nonneg (coeff_nonneg _) (pow_nonneg h0 _))
  · apply le_trans (htail.tsum_le_tsum (fun i => mul_le_of_le_one_left (pow_nonneg h0 _) (coeff_le_one _)) gt)
    have z : (∑' i : ℕ, t^(i+(n+1))) = t^(n+1)/(1-t) := by
      simp_rw [pow_add]
      rw [tsum_mul_right,tsum_geometric_of_lt_one h0 ht,div_eq_mul_inv,mul_comm]
    rw [z]
    exact (uniform_geometric t n h0 h1).2

-- Actual real second derivatives of the three singular operators.
theorem second_rpow (p z : ℝ) :
    deriv (deriv (fun x : ℝ => x^p)) z = p*(p-1)*z^(p-2) := by
  rw [Real.deriv_rpow_const',deriv_const_mul_field,Real.deriv_rpow_const]
  rw [show p-1-1=p-2 by ring]
  ring

theorem inverse_curvature (L z : ℝ) (hp : 0 < L) (hz : L ≤ z) :
    |deriv (deriv (fun x : ℝ => x^(-1:ℝ))) z| ≤ 2*L^(-3:ℝ) := by
  rw [second_rpow]
  rw [show (-1:ℝ)*(-1-1)=2 by norm_num,show (-1:ℝ)-2= -3 by norm_num]
  have zp : 0 ≤ z := le_trans hp.le hz
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg zp _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp hz (by norm_num)) (by norm_num)

theorem root_curvature (L z : ℝ) (hp : 0 < L) (hz : L ≤ z) :
    |deriv (deriv (fun x : ℝ => x^(-(1/2):ℝ))) z| ≤ (3/4)*L^(-(5/2):ℝ) := by
  rw [second_rpow]
  rw [show (-(1/2):ℝ)*(-(1/2)-1)=3/4 by norm_num,show (-(1/2):ℝ)-2= -(5/2) by norm_num]
  have zp : 0 ≤ z := le_trans hp.le hz
  rw [abs_of_nonneg (mul_nonneg (by norm_num) (Real.rpow_nonneg zp _))]
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_nonpos hp hz (by norm_num)) (by norm_num)

theorem log_curvature (L z : ℝ) (hp : 0 < L) (hz : L ≤ z) :
    |deriv (deriv Real.log) z| ≤ L^(-2:ℝ) := by
  rw [Real.deriv_log']
  have e : (Inv.inv : ℝ → ℝ) = fun x => x^(-1:ℝ) := by
    funext x; rw [Real.rpow_neg_one]
  rw [e,Real.deriv_rpow_const]
  rw [show (-1:ℝ)-1= -2 by norm_num,abs_mul,abs_neg,abs_one,one_mul,
    abs_of_nonneg (Real.rpow_nonneg (le_trans hp.le hz) _)]
  exact Real.rpow_le_rpow_of_nonpos hp hz (by norm_num)

-- Global positive-scale normalization is the actual dyadic local formula.
theorem log_scaled (L t : ℝ) (hL : 0 < L) (ht : t < 1) :
    Real.log (L*(1-t)) = Real.log L + Real.log (1-t) :=
  Real.log_mul hL.ne' (by linarith)

theorem inverse_scaled (L t : ℝ) (hL : 0 < L) (ht : t < 1) :
    1/(L*(1-t)) = (1/L)*(1/(1-t)) := by rw [one_div_mul_one_div]

theorem root_scaled (L t : ℝ) (hL : 0 < L) (ht : t < 1) :
    1/Real.sqrt (L*(1-t)) = (1/Real.sqrt L)*(1/Real.sqrt (1-t)) := by
  rw [Real.sqrt_mul hL.le,one_div_mul_one_div]

theorem log_constant_error (k : ℤ) (c : ℝ) (E : ℝ) (h : |c-Real.log 2| ≤ E) :
    |(k:ℝ)*c-(k:ℝ)*Real.log 2| ≤ |(k:ℝ)| * E := by
  rw [show (k:ℝ)*c-(k:ℝ)*Real.log 2 = (k:ℝ)*(c-Real.log 2) by ring,abs_mul]
  exact mul_le_mul_of_nonneg_left h (abs_nonneg _)


-- Exact per-support-sector error, including scaled function and log2 coefficient.
theorem sector_inverse_error (L t : ℝ) (n : ℕ) (hL : 0 < L) (h0 : 0 ≤ t) (h1 : t ≤ cutoff) :
    |1/(L*(1-t))-(1/L)*inverseSeries t n| ≤ (1/L)*(4*cutoff^(n+1)) := by
  have ht : t < 1 := by unfold cutoff at h1; linarith
  rw [inverse_scaled L t hL ht,← mul_sub,geometric_exact t n ht,abs_mul,
    abs_of_nonneg (by positivity),abs_of_nonneg ((uniform_geometric t n h0 h1).1)]
  exact mul_le_mul_of_nonneg_left (uniform_geometric t n h0 h1).2 (by positivity)

theorem sector_root_error (L t : ℝ) (n : ℕ) (hL : 0 < L) (h0 : 0 ≤ t) (h1 : t ≤ cutoff) :
    |1/Real.sqrt (L*(1-t))-(1/Real.sqrt L)*rootApprox t n| ≤
      (1/Real.sqrt L)*(4*cutoff^(n+1)) := by
  have ht : t < 1 := by unfold cutoff at h1; linarith
  rw [root_scaled L t hL ht,← mul_sub,abs_mul,abs_of_nonneg (by positivity),
    abs_of_nonneg ((root_tail t n h0 h1).1)]
  exact mul_le_mul_of_nonneg_left (root_tail t n h0 h1).2 (by positivity)

theorem sector_log_error (k : ℤ) (t c E : ℝ) (n : ℕ)
    (h0 : 0 ≤ t) (h1 : t ≤ cutoff) (hc : |c-Real.log 2| ≤ E) :
    |(k:ℝ)*c-logSeries t n - Real.log ((2:ℝ)^k*(1-t))| ≤ |(k:ℝ)| * E + 4*cutoff^(n+1) := by
  have ht : t < 1 := by unfold cutoff at h1; linarith
  rw [log_scaled _ t (by positivity) ht,Real.log_zpow]
  rw [show (k:ℝ)*c-logSeries t n-((k:ℝ)*Real.log 2+Real.log (1-t)) =
      ((k:ℝ)*c-(k:ℝ)*Real.log 2) - (logSeries t n+Real.log (1-t)) by ring]
  exact (abs_sub _ _).trans (add_le_add (log_constant_error k c E hc) (log_series_bound t n h0 h1))

theorem hat_error {ι} (J : Finset ι) (w y : ι → ℝ) (target eps : ℝ)
    (nonneg : ∀ i ∈ J, 0 ≤ w i) (sumOne : (∑ i ∈ J, w i) = 1)
    (err : ∀ i ∈ J, w i ≠ 0 → |y i-target| ≤ eps) :
    |(∑ i ∈ J, w i*y i)-target| ≤ eps := by
  have eq : (∑ i ∈ J, w i*y i)-target =
      ∑ i ∈ J, w i*(y i-target) := by
    simp_rw [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul,sumOne,one_mul]
  rw [eq]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    (∑ i ∈ J, |w i*(y i-target)|) ≤ ∑ i ∈ J, w i*eps := by
      apply Finset.sum_le_sum
      intro i hi
      rw [abs_mul,abs_of_nonneg (nonneg i hi)]
      by_cases h : w i = 0
      · simp [h]
      · exact mul_le_mul_of_nonneg_left (err i hi h) (nonneg i hi)
    _ = eps := by rw [← Finset.sum_mul,sumOne,one_mul]

end
end RealDyadicAnalytic
