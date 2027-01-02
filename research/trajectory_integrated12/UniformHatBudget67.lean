import HatPipeline67

namespace UniformHatBudget67
open RawCompose67 HatStages67 HatPipeline67
open BinaryRounded67 (precisionBits chosen_round_precision scale)

def localBudget (eps : ℚ) := eps/4
def stageBits (eps : ℚ) := precisionBits (eps/8)
def weightBits (M eps : ℚ) := precisionBits (eps/(2*(M+eps+1)))

theorem precision_sufficient (M eps : ℚ) (target : ℝ)
    (hM:0≤M) (he:0<eps) (bound:|target|≤(M:ℝ)) :
    envelope target (localBudget eps) (weightBits M eps) (stageBits eps) (stageBits eps) (stageBits eps)≤eps := by
  have ep:0<(eps:ℝ):=by exact_mod_cast he
  have mp:0≤(M:ℝ):=by exact_mod_cast hM
  have p:=chosen_round_precision (eps/8) (by positivity)
  have pp : eta (stageBits eps)≤(eps:ℝ)/16 := by
    norm_num [eta,stageBits,scale,div_div] at p ⊢
    exact p
  have w:=chosen_round_precision (eps/(2*(M+eps+1))) (by positivity)
  let D:ℝ:=(M:ℝ)+(eps:ℝ)+1
  have dp:0<D:=by unfold D;linarith
  have ww : eta (weightBits M eps)≤(eps:ℝ)/(4*D) := by
    have e : ((eps/(2*(M+eps+1)):ℚ):ℝ)/2=(eps:ℝ)/(4*D) := by
      push_cast
      change (eps:ℝ)/(2*D)/2=(eps:ℝ)/(4*D)
      field_simp
      ring
    rw [←e]
    simpa [eta,weightBits,scale] using w
  have es:0≤eta (stageBits eps):=by unfold eta;positivity
  have m : 0≤|target|+(eps:ℝ)/4+eta (stageBits eps) := by positivity
  have mm : |target|+(eps:ℝ)/4+eta (stageBits eps)≤D := by unfold D;linarith
  have eWeight : 2*eta (weightBits M eps)*(|target|+(eps:ℝ)/4+eta (stageBits eps))≤(eps:ℝ)/2 := by
    calc
      _≤2*((eps:ℝ)/(4*D))*(|target|+(eps:ℝ)/4+eta (stageBits eps)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ww (by norm_num)) m
      _≤2*((eps:ℝ)/(4*D))*D := mul_le_mul_of_nonneg_left mm (by positivity)
      _=(eps:ℝ)/2 := by field_simp <;> norm_num
  unfold envelope localBudget
  push_cast
  linarith

def inverseBound (σ : ℚ) := 1/σ
def rootBound (σ : ℚ) := 1+1/σ
def logBound (σ B : ℚ) := B+1/σ

theorem inverse_uniform_bound (σ z : ℚ) (hp:0<σ) (lo:σ≤z) :
    |1/(z:ℝ)|≤(inverseBound σ:ℝ) := by
  have h:0<(σ:ℝ):=by exact_mod_cast hp
  have l:(σ:ℝ)≤(z:ℝ):=by exact_mod_cast lo
  have zpos:0<(z:ℝ):=lt_of_lt_of_le h l
  rw [abs_of_nonneg (by positivity)]
  simpa [inverseBound] using one_div_le_one_div_of_le h l

theorem root_uniform_bound (σ z : ℚ) (hp:0<σ) (lo:σ≤z) :
    |1/Real.sqrt (z:ℝ)|≤(rootBound σ:ℝ) := by
  have h:0<(σ:ℝ):=by exact_mod_cast hp
  have l:(σ:ℝ)≤(z:ℝ):=by exact_mod_cast lo
  have zpos:0<(z:ℝ):=lt_of_lt_of_le h l
  have p:0<Real.sqrt (z:ℝ):=Real.sqrt_pos.2 zpos
  rw [abs_of_nonneg (by positivity)]
  have e:1/Real.sqrt (z:ℝ)≤1+1/(z:ℝ) := by
    by_cases t:1≤(z:ℝ)
    · have s:1≤Real.sqrt (z:ℝ):=(Real.le_sqrt (by norm_num) zpos.le).mpr (by linarith)
      have v : 1/Real.sqrt (z:ℝ)≤1 := (div_le_iff₀ p).mpr (by linarith)
      have u:0≤1/(z:ℝ):=by positivity
      linarith
    · have s:Real.sqrt (z:ℝ)≤1:=(Real.sqrt_le_iff).mpr ⟨by norm_num,by linarith [lt_of_not_ge t]⟩
      have sq:=Real.sq_sqrt zpos.le
      have m:=mul_le_mul_of_nonneg_left s p.le
      have v:(z:ℝ)≤Real.sqrt (z:ℝ):=by nlinarith
      have q:=one_div_le_one_div_of_le zpos v
      linarith
  have b:=one_div_le_one_div_of_le h l
  have bb : 1+1/(z:ℝ)≤1+1/(σ:ℝ) := by linarith
  simpa [rootBound] using e.trans bb

theorem log_uniform_bound (σ B z : ℚ) (hp:0<σ) (lo:σ≤z) (hi:z≤B) :
    |Real.log (z:ℝ)|≤(logBound σ B:ℝ) := by
  have h:0<(σ:ℝ):=by exact_mod_cast hp
  have l:(σ:ℝ)≤(z:ℝ):=by exact_mod_cast lo
  have u:(z:ℝ)≤(B:ℝ):=by exact_mod_cast hi
  have zp:0<(z:ℝ):=lt_of_lt_of_le h l
  have Bp:0<(B:ℝ):=lt_of_lt_of_le zp u
  have inv:1/(z:ℝ)≤1/(σ:ℝ):=one_div_le_one_div_of_le h l
  have up:=Real.log_le_sub_one_of_pos zp
  have down:=Real.log_le_sub_one_of_pos (inv_pos.mpr zp)
  rw [Real.log_inv] at down
  have hh:0<1/(σ:ℝ):=by positivity
  rw [show (logBound σ B:ℝ)=(B:ℝ)+1/(σ:ℝ) by simp [logBound]]
  apply abs_le.mpr
  constructor
  · rw [one_div] at inv; linarith
  · linarith

def uniformInverse (σ z eps : ℚ) : Raw :=
  selectedInverse z (localBudget eps) (weightBits (inverseBound σ) eps)
    (stageBits eps) (stageBits eps) (stageBits eps)

def uniformRoot (σ z eps : ℚ) : Raw :=
  selectedRoot z (localBudget eps) (weightBits (rootBound σ) eps)
    (stageBits eps) (stageBits eps) (stageBits eps)

def uniformLog (σ B z eps : ℚ) : Raw :=
  selectedLog z (localBudget eps) (weightBits (logBound σ B) eps)
    (stageBits eps) (stageBits eps) (stageBits eps)

theorem uniformInverse_actual (σ B z eps : ℚ) (hp:0<σ) (lo:σ≤z) (hi:z≤B) (he:0<eps) :
    positive (uniformInverse σ z eps) ∧ |R (uniformInverse σ z eps)-1/(z:ℝ)|≤eps := by
  have zp:=lt_of_lt_of_le hp lo
  obtain ⟨p,e⟩:=selectedInverse_actual z (localBudget eps) (weightBits (inverseBound σ) eps)
    (stageBits eps) (stageBits eps) (stageBits eps) zp (by unfold localBudget;positivity)
  exact ⟨p,e.trans (precision_sufficient (inverseBound σ) eps _ (by unfold inverseBound;positivity)
    he (inverse_uniform_bound σ z hp lo))⟩

theorem uniformRoot_actual (σ B z eps : ℚ) (hp:0<σ) (lo:σ≤z) (hi:z≤B) (he:0<eps) :
    positive (uniformRoot σ z eps) ∧ |R (uniformRoot σ z eps)-1/Real.sqrt (z:ℝ)|≤eps := by
  have zp:=lt_of_lt_of_le hp lo
  obtain ⟨p,e⟩:=selectedRoot_actual z (localBudget eps) (weightBits (rootBound σ) eps)
    (stageBits eps) (stageBits eps) (stageBits eps) zp (by unfold localBudget;positivity)
  exact ⟨p,e.trans (precision_sufficient (rootBound σ) eps _ (by unfold rootBound;positivity)
    he (root_uniform_bound σ z hp lo))⟩

theorem uniformLog_actual (σ B z eps : ℚ) (hp:0<σ) (lo:σ≤z) (hi:z≤B) (he:0<eps) :
    positive (uniformLog σ B z eps) ∧ |R (uniformLog σ B z eps)-Real.log (z:ℝ)|≤eps := by
  have zp:=lt_of_lt_of_le hp lo
  have bp:=lt_of_lt_of_le zp hi
  obtain ⟨p,e⟩:=selectedLog_actual z (localBudget eps) (weightBits (logBound σ B) eps)
    (stageBits eps) (stageBits eps) (stageBits eps) zp (by unfold localBudget;positivity)
  exact ⟨p,e.trans (precision_sufficient (logBound σ B) eps _ (by unfold logBound;positivity)
    he (log_uniform_bound σ B z hp lo hi))⟩

end UniformHatBudget67
