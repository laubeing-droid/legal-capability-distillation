import RealDyadicAnalytic
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Order.Floor.Ring
namespace DyadicSector67
open RealDyadicAnalytic
noncomputable section

def exponent (z : ℝ) : ℤ := ⌈Real.logb 2 z⌉
def upper (z : ℝ) : ℝ := (2:ℝ)^(exponent z)
def parameter (z : ℝ) := normalized (upper z) z

theorem dyadic_sector (z : ℝ) (hz : 0 < z) : 0 < upper z ∧ z≤upper z ∧ upper z<2*z := by
 have hbase : (1:ℝ)<2:=by norm_num
 have e1:=Int.le_ceil (Real.logb 2 z)
 have e2:=Int.ceil_lt_add_one (Real.logb 2 z)
 have l := (Real.logb_le_iff_le_rpow hbase hz).mp e1
 have lt : ((2:ℝ)^(exponent z):ℝ)<(2:ℝ)^(Real.logb 2 z+1) := by
   rw [← Real.rpow_intCast]
   exact Real.rpow_lt_rpow_of_exponent_lt hbase e2
 have eq : (2:ℝ)^(Real.logb 2 z+1)=z*2 := by
   rw [Real.rpow_add (by norm_num:0<(2:ℝ)),Real.rpow_logb (by norm_num:0<(2:ℝ)) (by norm_num:(2:ℝ)≠1) hz,Real.rpow_one]
 refine ⟨by unfold upper;positivity,?_,?_⟩
 · unfold upper;rw [←Real.rpow_intCast];exact l
 · rw [eq] at lt;simpa [upper,mul_comm] using lt

theorem normalized_global (z : ℝ) (hz : 0 < z) :
 0≤parameter z ∧ parameter z≤cutoff ∧ z=upper z*(1-parameter z) := by
 obtain ⟨p,l,u⟩:=dyadic_sector z hz
 exact normalization (upper z) z p (by linarith) l

-- Explicit order is the ceiling of logarithm in reciprocal contraction base.
def order (C eps : ℝ) : ℕ := ⌈Real.logb (4/3) (4*C/eps)⌉₊

theorem chosen_precision (C eps : ℝ) (c : 0≤C) (e : 0 < eps) :
 C*(4*cutoff^(order C eps+1))≤eps := by
 have hq0 : 0≤cutoff:=by norm_num [cutoff]
 have hq1 : cutoff≤1:=by norm_num [cutoff]
 by_cases zero:C=0
 · simp [zero,e.le]
 · have cp : 0<C:=lt_of_le_of_ne c (Ne.symm zero)
   let n:=order C eps
   have d : 0 < 4*C/eps := by positivity
   have le : Real.logb (4/3) (4*C/eps)≤(n:ℝ):=Nat.le_ceil _
   have p : 4*C/eps≤(4/3:ℝ)^n := by
     rw [←Real.rpow_natCast]
     exact (Real.logb_le_iff_le_rpow (by norm_num:1<(4/3:ℝ)) d).mp le
   have pe : 4*C≤(4/3:ℝ)^n*eps:=(div_le_iff₀ e).mp p
   have q:=mul_le_mul_of_nonneg_right pe (pow_nonneg hq0 n)
   have xy : (4/3:ℝ)^n*cutoff^n=1:=by rw [←mul_pow];norm_num [cutoff]
   have eq : ((4/3:ℝ)^n*eps)*cutoff^n=eps:=by calc _=eps*((4/3:ℝ)^n*cutoff^n):=by ring
                                                            _ = eps:=by rw [xy,mul_one]
   rw [eq] at q
   have leq : cutoff^(n+1)≤cutoff^n:=by rw [pow_succ];exact mul_le_of_le_one_right (pow_nonneg hq0 n) hq1
   have f:=mul_le_mul_of_nonneg_left leq (show 0≤4*C by positivity)
   change C*(4*cutoff^(n+1))≤eps
   linarith

def approxInverse (z eps : ℝ) := (1/upper z)*inverseSeries (parameter z) (order (1/upper z) eps)
def approxRoot (z eps : ℝ) := (1/Real.sqrt (upper z))*rootApprox (parameter z) (order (1/Real.sqrt (upper z)) eps)
def approxLog (z c eps : ℝ) := (exponent z:ℝ)*c-logSeries (parameter z) (order 1 (eps/2))

theorem global_inverse (z eps : ℝ) (hz : 0 < z) (he : 0 < eps) : |1/z-approxInverse z eps|≤eps := by
 obtain ⟨ho,_,_⟩:=dyadic_sector z hz
 obtain ⟨a,b,c⟩:=normalized_global z hz
 have h:=sector_inverse_error (upper z) (parameter z) (order (1/upper z) eps) ho a b
 rw [←c] at h
 exact h.trans (chosen_precision _ _ (by positivity) he)

theorem global_root (z eps : ℝ) (hz : 0 < z) (he : 0 < eps) : |1/Real.sqrt z-approxRoot z eps|≤eps := by
 obtain ⟨ho,_,_⟩:=dyadic_sector z hz
 obtain ⟨a,b,c⟩:=normalized_global z hz
 have h:=sector_root_error (upper z) (parameter z) (order (1/Real.sqrt (upper z)) eps) ho a b
 rw [←c] at h
 exact h.trans (chosen_precision _ _ (by positivity) he)

theorem global_log (z c eps E : ℝ) (hz : 0 < z) (he : 0 < eps)
 (hc : |c-Real.log 2|≤E) (scaled : |(exponent z:ℝ)| *E≤eps/2) :
 |approxLog z c eps-Real.log z|≤eps := by
 obtain ⟨a,b,h⟩:=normalized_global z hz
 have p:=sector_log_error (exponent z) (parameter z) c E (order 1 (eps/2)) a b hc
 change |approxLog z c eps-Real.log (upper z*(1-parameter z))|≤|(exponent z:ℝ)| *E+4*cutoff^(order 1 (eps/2)+1) at p
 rw [←h] at p
 have q:=chosen_precision 1 (eps/2) (by norm_num) (by positivity : 0<eps/2)
 linarith
end
end DyadicSector67
