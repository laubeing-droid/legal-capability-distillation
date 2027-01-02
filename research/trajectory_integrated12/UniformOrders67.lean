import UniformHatBudget67

namespace UniformOrders67
open IntegerDyadic67 UniformHatBudget67 RawCompose67

theorem exponent_mono (x y : ℚ) (hx:0<x) (hxy:x≤y) :
    rationalExponent x≤rationalExponent y := by
  have hy:=lt_of_lt_of_le hx hxy
  have hxy' : (x:ℝ)≤(y:ℝ):=by exact_mod_cast hxy
  obtain ⟨lx,ux⟩:=rational_sector x hx
  obtain ⟨ly,uy⟩:=rational_sector y hy
  have ux' : (2:ℝ)^(rationalExponent x)<2*(x:ℝ) := by simpa [rationalScale] using ux
  have ly' : (y:ℝ)≤(2:ℝ)^(rationalExponent y) := by simpa [rationalScale] using ly
  by_contra h
  have k:rationalExponent y+1≤rationalExponent x:=by omega
  have p:=zpow_le_zpow_right₀ (by norm_num:1≤(2:ℝ)) k
  rw [zpow_add₀ (by norm_num:(2:ℝ)≠0)] at p
  norm_num at p
  linarith

theorem power_exponent (k : ℤ) : rationalExponent ((2:ℚ)^k)=k := by
  let x:ℚ:=(2:ℚ)^k
  have xPos:0<x:=by unfold x;positivity
  obtain ⟨lo,hi⟩:=rational_sector x xPos
  have l:(2:ℝ)^k≤(2:ℝ)^(rationalExponent x):=by simpa [x,rationalScale] using lo
  have u:(2:ℝ)^(rationalExponent x)<2*(2:ℝ)^k:=by simpa [x,rationalScale] using hi
  have le:= (zpow_le_zpow_iff_right₀ (by norm_num:1<(2:ℝ))).mp l
  have back : rationalExponent x≤k := by
    by_contra h
    have p:=zpow_le_zpow_right₀ (by norm_num:1≤(2:ℝ)) (show k+1≤rationalExponent x by omega)
    rw [zpow_add₀ (by norm_num:(2:ℝ)≠0)] at p
    norm_num at p
    linarith
  exact le_antisymm back le

theorem order_mono (C D e f : ℚ) (hC:0<C) (hCD:C≤D) (hf:0<f) (hfe:f≤e) :
    intOrder C e ≤ intOrder D f := by
  have hD:=lt_of_lt_of_le hC hCD
  have he:=lt_of_lt_of_le hf hfe
  have cp:0<4*C/e:=by positivity
  have le : 4*C/e≤4*D/f := by
    calc
      4*C/e≤4*D/e:=div_le_div_of_nonneg_right (by linarith) he.le
      _≤4*D/f:=div_le_div_of_nonneg_left (by positivity) hf hfe
  have h:=Int.toNat_le_toNat (exponent_mono _ _ cp le)
  unfold intOrder
  simp only [not_le.mpr hC,not_le.mpr hD,if_false]
  exact Nat.mul_le_mul_left _ h

-- Number of actual adjacent node addresses on the compact positive range, not
-- the length of a uniform grid near sigma.
def centers (σ B : ℚ) : ℕ := (rationalExponent B-rationalExponent σ).toNat+2

theorem centers_log_bound (σ B : ℚ) (hp:0<σ) (h:σ≤B) :
    centers σ B≤(rationalExponent (B/σ)).toNat+2 := by
  have bp:=lt_of_lt_of_le hp h
  have l:=exponent_mono _ _ hp h
  obtain ⟨ls,us⟩:=rational_sector σ hp
  obtain ⟨lb,ub⟩:=rational_sector B bp
  obtain ⟨lr,ur⟩:=rational_sector (B/σ) (by positivity)
  have low:(σ:ℝ)≤(2:ℝ)^(rationalExponent σ):=by simpa [rationalScale] using ls
  have high:(2:ℝ)^(rationalExponent B)<2*(B:ℝ):=by simpa [rationalScale] using ub
  have r:(B:ℝ)/(σ:ℝ)≤(2:ℝ)^(rationalExponent (B/σ)):=by simpa [rationalScale] using lr
  have sp:0<(σ:ℝ):=by exact_mod_cast hp
  have bPos:0<(B:ℝ):=by exact_mod_cast bp
  have d : (2:ℝ)^(rationalExponent B-rationalExponent σ)<2*((B:ℝ)/(σ:ℝ)) := by
    rw [zpow_sub₀ (by norm_num:(2:ℝ)≠0)]
    calc
      _< (2*(B:ℝ))/((2:ℝ)^(rationalExponent σ)) :=
        div_lt_div_of_pos_right high (by positivity)
      _≤ (2*(B:ℝ))/(σ:ℝ) := div_le_div_of_nonneg_left (by positivity) sp low
      _=_:=by ring
  have k : rationalExponent B-rationalExponent σ≤rationalExponent (B/σ) := by
    by_contra h
    have p:=zpow_le_zpow_right₀ (by norm_num:1≤(2:ℝ))
      (show rationalExponent (B/σ)+1≤rationalExponent B-rationalExponent σ by omega)
    rw [zpow_add₀ (by norm_num:(2:ℝ)≠0)] at p
    norm_num at p
    linarith
  exact Nat.add_le_add_right (Int.toNat_le_toNat k) _

theorem address_range (σ B z : ℚ) (hp:0<σ) (lo:σ≤z) (hi:z≤B) :
    rationalExponent σ-1≤HatPipeline67.lowerExponent z ∧
    HatPipeline67.lowerExponent z+1≤rationalExponent B := by
  have a:=exponent_mono σ z hp lo
  have b:=exponent_mono z B (lt_of_lt_of_le hp lo) hi
  unfold HatPipeline67.lowerExponent
  omega

def exponentBudget (σ B : ℚ) : ℚ := |(rationalExponent σ:ℚ)|+|(rationalExponent B:ℚ)|+2

theorem local_exponent_bound (σ B z : ℚ) (k : ℤ)
    (hp:0<σ) (lo:σ≤z) (hi:z≤B)
    (l:((2:ℚ)^k)/4≤z) (u:z≤(2:ℚ)^k) :
    |(k:ℚ)|≤exponentBudget σ B := by
  have bp:=lt_of_lt_of_le (lt_of_lt_of_le hp lo) hi
  have lower := exponent_mono σ ((2:ℚ)^k) hp (lo.trans u)
  rw [power_exponent] at lower
  have e : (2:ℚ)^k≤(2:ℚ)^(rationalExponent B+2) := by
    obtain ⟨bb,_⟩:=rational_sector B bp
    have bb' : B≤(2:ℚ)^(rationalExponent B):=by
      change B≤rationalScale B
      exact Rat.cast_le.mp bb
    rw [zpow_add₀ (by norm_num:(2:ℚ)≠0)]
    norm_num
    linarith
  have upper: k≤rationalExponent B+2 :=
    (zpow_le_zpow_iff_right₀ (by norm_num:1<(2:ℚ))).mp e
  have l' : (rationalExponent σ:ℚ)≤(k:ℚ):=by exact_mod_cast lower
  have u' : (k:ℚ)≤(rationalExponent B:ℚ)+2:=by exact_mod_cast upper
  unfold exponentBudget
  apply abs_le.mpr
  constructor
  · linarith [neg_abs_le (rationalExponent σ:ℚ),abs_nonneg (rationalExponent B:ℚ)]
  · linarith [le_abs_self (rationalExponent B:ℚ),abs_nonneg (rationalExponent σ:ℚ)]

def orderCap (σ B eps : ℚ) :=
  intOrder (rootBound σ) (eps/(32*(exponentBudget σ B+1)))

private theorem min_budget_pos (σ B eps : ℚ) (he:0<eps) :
    0<eps/(32*(exponentBudget σ B+1)) := by unfold exponentBudget;positivity

private theorem min_budget_le (σ B eps : ℚ) (he:0<eps) :
    eps/(32*(exponentBudget σ B+1))≤eps/32 := by
  have p:0<32*(exponentBudget σ B+1):=by unfold exponentBudget;positivity
  apply div_le_div_of_nonneg_left he.le (by norm_num)
  unfold exponentBudget
  nlinarith [abs_nonneg (rationalExponent σ:ℚ),abs_nonneg (rationalExponent B:ℚ)]

-- Actual local inverse series, true fixed-scale root series, additional
-- rational sqrt-scale constructor, and the two log series orders share one cap.
theorem local_orders (σ B z eps : ℚ) (k : ℤ)
    (hp:0<σ) (lo:σ≤z) (hi:z≤B) (he:0<eps)
    (l:((2:ℚ)^k)/4≤z) (u:z≤(2:ℚ)^k) :
    let L:ℚ:=(2:ℚ)^k
    let E:=localBudget eps
    let C:=rootBound σ
    let N:=orderCap σ B eps
    intOrder (1/L) E≤N ∧
    intOrder (1+1/L) (E/2)≤N ∧
    intOrder (1/rootScale L) (E/8)≤N ∧
    intOrder 1 (E/2)≤N ∧
    intOrder 1 (E/(2*(|(k:ℚ)|+1)))≤N := by
  let L:ℚ:=(2:ℚ)^k
  let E:=localBudget eps
  let F:=eps/(32*(exponentBudget σ B+1))
  have Lp:0<L:=by unfold L;positivity
  have ep:0<E:=by unfold E localBudget;positivity
  have fp:0<F:=min_budget_pos σ B eps he
  have fl:F≤eps/32:=min_budget_le σ B eps he
  have sl:σ≤L:=lo.trans u
  have inv : 1/L≤1/σ:=one_div_le_one_div_of_le hp sl
  have Cpos : 0<rootBound σ:=by unfold rootBound;positivity
  have b1:1/L≤rootBound σ:=by unfold rootBound;linarith
  have b2:1+1/L≤rootBound σ:=by unfold rootBound;linarith
  let v:=rootScale L
  have vp:0<v:=by unfold v rootScale;positivity
  have v2:(L:ℝ)≤(v:ℝ)^2:=(even_sector L Lp).1
  have vq:L≤v^2:=by exact_mod_cast v2
  have b3:1/v≤rootBound σ:=by
    by_cases h:1≤v
    · have e:1/v≤1:=by apply (div_le_iff₀ vp).mpr;linarith
      have ip:0<1/σ:=by positivity
      unfold rootBound;linarith
    · have lv:v^2≤v:=by nlinarith [mul_nonneg vp.le (show 0≤1-v by linarith)]
      have e:=one_div_le_one_div_of_le hp (sl.trans (vq.trans lv))
      unfold rootBound;linarith
  have b4:1≤rootBound σ:=by
    unfold rootBound
    exact le_add_of_nonneg_right (by positivity)
  have kB:=local_exponent_bound σ B z k hp lo hi l u
  have denp:0<2*(|(k:ℚ)|+1):=by positivity
  have Ebound:F≤E/(2*(|(k:ℚ)|+1)):=by
    have dm:0<32*(exponentBudget σ B+1):=by unfold exponentBudget;positivity
    unfold F E localBudget
    apply (div_le_div_iff₀ dm denp).mpr
    have q : 0≤eps*(exponentBudget σ B+1):=by unfold exponentBudget;positivity
    have e:=mul_le_mul_of_nonneg_left kB he.le
    nlinarith
  have fl1:F≤E:=by unfold E localBudget;linarith
  have fl2:F≤E/2:=by unfold E localBudget;linarith
  have fl3:F≤E/8:=by unfold E localBudget;linarith
  exact ⟨order_mono _ _ _ _ (by positivity) b1 fp fl1,
    order_mono _ _ _ _ (by positivity) b2 fp fl2,
    order_mono _ _ _ _ (by positivity) b3 fp fl3,
    order_mono _ _ _ _ (by norm_num) b4 fp fl2,
    order_mono _ _ _ _ (by norm_num) b4 fp Ebound⟩

-- A static atlas contains at most two actual series per one of these node
-- addresses. A sum of their true selected orders is bounded, not a free lookup.
theorem atlas_steps (σ B eps : ℚ) (xs : List (ℕ×ℕ))
    (hLen:xs.length≤centers σ B)
    (hOrders:∀ x∈xs,x.1≤orderCap σ B eps ∧ x.2≤orderCap σ B eps) :
    (xs.map (fun x=>x.1+x.2)).sum≤2*centers σ B*orderCap σ B eps := by
  have cap : (xs.map (fun x=>x.1+x.2)).sum≤xs.length*(2*orderCap σ B eps) := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      have h:=hOrders x (by simp)
      have t:=ih (by simp at hLen;omega) (fun y m=>hOrders y (by simp [m]))
      simp only [List.map_cons,List.sum_cons,List.length_cons]
      rw [Nat.succ_mul xs.length]
      omega
  have t:=cap.trans (Nat.mul_le_mul_right (2*orderCap σ B eps) hLen)
  convert t using 1;ring

end UniformOrders67
