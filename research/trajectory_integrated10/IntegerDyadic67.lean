import DyadicSector67
import Mathlib.Data.Nat.Log
namespace IntegerDyadic67
open RealDyadicAnalytic
open scoped BigOperators
noncomputable section

def baseExponent (p q : ℕ) : ℤ := (p.log2:ℤ)-(q.log2:ℤ)
def integerExponent (p q : ℕ) : ℤ :=
 let k:=baseExponent p q
 if (p:ℚ)/(q:ℚ) ≤ (2:ℚ)^k then k else k+1

theorem bit_bracket (p q : ℕ) (hp : 0<p) (hq : 0<q) :
 (2:ℝ)^(baseExponent p q) < 2*((p:ℝ)/(q:ℝ)) ∧
 (p:ℝ)/(q:ℝ) < 2*(2:ℝ)^(baseExponent p q) := by
 have pl : (2:ℝ)^p.log2 ≤ p := by exact_mod_cast Nat.log2_self_le hp.ne'
 have pu : (p:ℝ)<(2:ℝ)^(p.log2+1) := by exact_mod_cast Nat.lt_log2_self (n:=p)
 have ql : (2:ℝ)^q.log2 ≤ q := by exact_mod_cast Nat.log2_self_le hq.ne'
 have qu : (q:ℝ)<(2:ℝ)^(q.log2+1) := by exact_mod_cast Nat.lt_log2_self (n:=q)
 unfold baseExponent
 rw [zpow_sub₀ (by norm_num:(2:ℝ)≠0),zpow_natCast,zpow_natCast]
 rw [pow_succ] at pu qu
 have hqR : (0:ℝ)<q:=by exact_mod_cast hq
 have a : (0:ℝ)<(2:ℝ)^p.log2:=by positivity
 have b : (0:ℝ)<(2:ℝ)^q.log2:=by positivity
 constructor
 · rw [show 2*((p:ℝ)/q)= (2*(p:ℝ))/q by ring]
   apply (div_lt_div_iff₀ b hqR).mpr
   have t:=mul_lt_mul_of_pos_left qu a
   have s:=mul_le_mul_of_nonneg_right pl b.le
   nlinarith
 · rw [show 2*((2:ℝ)^p.log2/(2:ℝ)^q.log2) = (2*(2:ℝ)^p.log2)/(2:ℝ)^q.log2 by ring]
   apply (div_lt_div_iff₀ hqR b).mpr
   have t:=mul_lt_mul_of_pos_right pu b
   have s:=mul_le_mul_of_nonneg_left ql (show 0≤2*(2:ℝ)^p.log2 by positivity)
   nlinarith

theorem integer_sector (p q : ℕ) (hp : 0<p) (hq : 0<q) :
 (p:ℝ)/(q:ℝ) ≤ (2:ℝ)^(integerExponent p q) ∧
 (2:ℝ)^(integerExponent p q) < 2*((p:ℝ)/(q:ℝ)) := by
 let k:=baseExponent p q
 have ⟨l,h⟩:=bit_bracket p q hp hq
 unfold integerExponent
 change (p:ℝ)/(q:ℝ) ≤ (2:ℝ)^(if (p:ℚ)/(q:ℚ)≤(2:ℚ)^k then k else k+1) ∧ _ 
 by_cases c : (p:ℚ)/(q:ℚ)≤(2:ℚ)^k
 · rw [if_pos c]
   have cr : (((p:ℚ)/(q:ℚ):ℚ):ℝ)≤(((2:ℚ)^k:ℚ):ℝ):=Rat.cast_le.mpr c
   exact ⟨by simpa [Rat.cast_zpow] using cr,l⟩
 · rw [if_neg c,zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one]
   have cr : (((2:ℚ)^k:ℚ):ℝ)<(((p:ℚ)/(q:ℚ):ℚ):ℝ):=Rat.cast_lt.mpr (lt_of_not_ge c)
   have e : (2:ℝ)^k < (p:ℝ)/(q:ℝ):=by simpa [Rat.cast_zpow] using cr
   exact ⟨by simpa [k,mul_comm] using h.le,by linarith⟩

def rationalExponent (z:ℚ) : ℤ := integerExponent z.num.toNat z.den
def rationalScale (z:ℚ) : ℚ := (2:ℚ)^(rationalExponent z)

theorem rational_sector (z:ℚ) (hz:0<z) :
 (z:ℝ) ≤ (rationalScale z:ℝ) ∧ (rationalScale z:ℝ)<2*(z:ℝ) := by
 have p : 0<z.num:=Rat.num_pos.mpr hz
 have q : 0<z.den:=z.den_pos
 have n : 0<z.num.toNat:=by omega
 have eq : ((z.num.toNat:ℕ):ℝ)/(z.den:ℝ)=(z:ℝ) := by
   rw [←Int.cast_natCast,Int.toNat_of_nonneg p.le,Rat.cast_def]
 have h:=integer_sector z.num.toNat z.den n q
 rw [eq] at h
 simpa [rationalScale,rationalExponent] using h

def rootExponent (z : ℚ) : ℤ := (rationalExponent z+1)/2
def rootScale (z : ℚ) : ℚ := (2:ℚ)^(rootExponent z)

-- Even exponent avoids introducing an irrational normalization factor.
theorem even_sector (z : ℚ) (hz : 0<z) :
 (z:ℝ) ≤ (rootScale z:ℝ)^2 ∧ (rootScale z:ℝ)^2<4*(z:ℝ) := by
 let e:=rationalExponent z
 let k:=rootExponent z
 have le : e≤k*2:=by unfold k rootExponent e;omega
 have ue : k*2≤e+1:=by unfold k rootExponent e;omega
 have ⟨a,b⟩:=rational_sector z hz
 have a' : (z:ℝ)≤(2:ℝ)^e:=by simpa [rationalScale,e] using a
 have b' : (2:ℝ)^e<2*(z:ℝ):=by simpa [rationalScale,e] using b
 have eq : (rootScale z:ℝ)^2=(2:ℝ)^(k*2) := by
   unfold rootScale k
   rw [Rat.cast_zpow,zpow_mul]
   rfl
 rw [eq]
 refine ⟨a'.trans (zpow_le_zpow_right₀ (by norm_num:1≤(2:ℝ)) le),?_⟩
 apply lt_of_le_of_lt (zpow_le_zpow_right₀ (by norm_num:1≤(2:ℝ)) ue)
 rw [zpow_add₀ (by norm_num:(2:ℝ)≠0),zpow_one]
 linarith

-- Positive rational threshold computes a precision index using only bit lengths
-- and one comparison. No real logarithm is an execution primitive.
def intOrder (C eps:ℚ) : ℕ := if C≤0 then 0 else 3*(rationalExponent (4*C/eps)).toNat

theorem order_bound (C eps:ℚ) (hC:0≤C) (he:0<eps) :
 (C:ℝ)*(4*cutoff^(intOrder C eps+1))≤(eps:ℝ) := by
 by_cases cz:C=0
 · simp [cz,show 0≤(eps:ℝ) by exact_mod_cast he.le]
 have cp : 0<C:=lt_of_le_of_ne hC (Ne.symm cz)
 let z:=4*C/eps
 let k:=rationalExponent z
 let n:=k.toNat
 have e : k≤(n:ℤ):=by unfold n;omega
 have r : (z:ℝ)≤(2:ℝ)^k:=by
   have g:= (rational_sector z (by unfold z;positivity)).1
   simpa [rationalScale,k] using g
 have g:=r.trans (zpow_le_zpow_right₀ (by norm_num:1≤(2:ℝ)) e)
 rw [zpow_natCast] at g
 have ep : (0:ℝ)<eps:=by exact_mod_cast he
 have gc : 4*(C:ℝ)≤(2:ℝ)^n*(eps:ℝ) := by
   apply (div_le_iff₀ ep).mp
   simpa [z] using g
 have q0 : 0≤cutoff:=by norm_num [cutoff]
 have q1 : cutoff≤1:=by norm_num [cutoff]
 have q : cutoff^(3*n+1)≤((1:ℝ)/2)^n := by
   calc
    _ ≤ cutoff^(3*n) := by rw [pow_succ];exact mul_le_of_le_one_right (pow_nonneg q0 _) q1
    _ = (cutoff^3)^n := pow_mul _ _ _
    _ ≤ ((1:ℝ)/2)^n := pow_le_pow_left₀ (by positivity) (by norm_num [cutoff]) _
 have cN : 0≤(C:ℝ):=by exact_mod_cast hC
 have a:=mul_le_mul_of_nonneg_left q (show 0≤4*(C:ℝ) by positivity)
 have b:=mul_le_mul_of_nonneg_right gc (show 0≤((1:ℝ)/2)^n by positivity)
 have eq : (2:ℝ)^n*((1:ℝ)/2)^n=1:=by rw [←mul_pow];norm_num
 have final : (2:ℝ)^n*(eps:ℝ)*((1:ℝ)/2)^n=(eps:ℝ) := by linear_combination (eps:ℝ)*eq
 rw [final] at b
 unfold intOrder
 rw [if_neg (not_le.mpr cp)]
 change (C:ℝ)*(4*cutoff^(3*n+1))≤(eps:ℝ)
 linarith

end
end IntegerDyadic67
