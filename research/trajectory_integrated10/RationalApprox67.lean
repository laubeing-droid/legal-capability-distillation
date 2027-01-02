import IntegerDyadic67
namespace RationalApprox67
open RealDyadicAnalytic IntegerDyadic67
open scoped BigOperators
noncomputable section

def qnorm (L z:ℚ):ℚ:=1-z/L
def qInvSeries (t:ℚ) (n:ℕ):ℚ:=∑ i ∈ Finset.range (n+1),t^i
def qRootSeries (t:ℚ) (n:ℕ):ℚ:=∑ i ∈ Finset.range (n+1),((Nat.centralBinom i:ℚ)/(4:ℚ)^i)*t^i
def qLogSeries (t:ℚ) (n:ℕ):ℚ:=∑ i ∈ Finset.range n,t^(i+1)/(i+1)

theorem cast_qnorm (L z:ℚ) : (qnorm L z:ℝ)=normalized (L:ℝ) (z:ℝ) := by simp [qnorm,normalized]
theorem cast_qInv (t:ℚ) (n:ℕ) : (qInvSeries t n:ℝ)=inverseSeries (t:ℝ) n := by simp [qInvSeries,inverseSeries]
theorem cast_qRoot (t:ℚ) (n:ℕ) : (qRootSeries t n:ℝ)=rootApprox (t:ℝ) n := by simp [qRootSeries,rootApprox,halfCoeff]
theorem cast_qLog (t:ℚ) (n:ℕ) : (qLogSeries t n:ℝ)=logSeries (t:ℝ) n := by simp [qLogSeries,logSeries]

def qInverse (z eps:ℚ):ℚ:=
 let L:=rationalScale z
 let C:=1/L
 C*qInvSeries (qnorm L z) (intOrder C eps)

def qRoot (z eps:ℚ):ℚ:=
 let v:=rootScale z
 let C:=1/v
 C*qRootSeries (qnorm (v^2) z) (intOrder C eps)

def logBudget (z eps:ℚ):ℚ:=eps/(2*(|(rationalExponent z:ℚ)|+1))
def logConst (E:ℚ):ℚ:=qLogSeries (1/2) (intOrder 1 E)
def qLog (z eps:ℚ):ℚ:=
 let k:=rationalExponent z
 (k:ℚ)*logConst (logBudget z eps)-qLogSeries (qnorm (rationalScale z) z) (intOrder 1 (eps/2))

theorem qInverse_actual (z eps:ℚ) (hz:0<z) (he:0<eps) :
 |1/(z:ℝ)-(qInverse z eps:ℝ)|≤(eps:ℝ) := by
 let L:=rationalScale z
 let C:ℚ:=1/L
 have lp : 0<L:=by unfold L rationalScale;positivity
 have lpr : 0<(L:ℝ):=by exact_mod_cast lp
 obtain ⟨a,b⟩:=rational_sector z hz
 obtain ⟨x,y,eq⟩:=normalization (L:ℝ) (z:ℝ) lpr (by linarith) a
 have H:=sector_inverse_error (L:ℝ) (normalized (L:ℝ) (z:ℝ)) (intOrder C eps) lpr x y
 rw [←eq] at H
 have B:=order_bound C eps (by unfold C;positivity) he
 unfold qInverse
 rw [Rat.cast_mul,cast_qInv,cast_qnorm]
 have ce : (C:ℝ)=1/(L:ℝ):=by simp [C]
 rw [ce] at B
 simpa [L,C] using H.trans B

theorem qRoot_actual (z eps:ℚ) (hz:0<z) (he:0<eps) :
 |1/Real.sqrt (z:ℝ)-(qRoot z eps:ℝ)|≤(eps:ℝ) := by
 let v:=rootScale z
 let C:ℚ:=1/v
 have vp : 0<v:=by unfold v rootScale;positivity
 have vpr : 0<(v:ℝ):=by exact_mod_cast vp
 obtain ⟨a,b⟩:=even_sector z hz
 obtain ⟨x,y,eq⟩:=normalization ((v:ℝ)^2) (z:ℝ) (by positivity) (by linarith) a
 have H:=sector_root_error ((v:ℝ)^2) (normalized ((v:ℝ)^2) (z:ℝ)) (intOrder C eps) (by positivity) x y
 rw [←eq,Real.sqrt_sq_eq_abs,abs_of_pos vpr] at H
 have B:=order_bound C eps (by unfold C;positivity) he
 have ce : (C:ℝ)=1/(v:ℝ):=by simp [C]
 rw [ce] at B
 unfold qRoot
 rw [Rat.cast_mul,cast_qRoot,cast_qnorm,Rat.cast_pow]
 simpa [v,C] using H.trans B

theorem logConst_actual (E:ℚ) (he:0<E) :
 |(logConst E:ℝ)-Real.log 2|≤(E:ℝ) := by
 have h:=log_series_bound (1/2) (intOrder 1 E) (by norm_num) (by norm_num [cutoff])
 have e : (1:ℝ)-1/2=(2:ℝ)⁻¹:=by norm_num
 rw [e,Real.log_inv,←sub_eq_add_neg] at h
 have b:=order_bound 1 E (by norm_num) he
 unfold logConst
 rw [cast_qLog]
 norm_num at h b ⊢
 exact h.trans b

theorem qLog_actual (z eps:ℚ) (hz:0<z) (he:0<eps) :
 |(qLog z eps:ℝ)-Real.log (z:ℝ)|≤(eps:ℝ) := by
 let L:=rationalScale z
 let k:=rationalExponent z
 let E:=logBudget z eps
 have ep : 0<E:=by unfold E logBudget;positivity
 have lp : 0<L:=by unfold L rationalScale;positivity
 have lpr : 0<(L:ℝ):=by exact_mod_cast lp
 obtain ⟨a,b⟩:=rational_sector z hz
 obtain ⟨x,y,eq⟩:=normalization (L:ℝ) (z:ℝ) lpr (by linarith) a
 have e :=logConst_actual E ep
 have H:=sector_log_error k (normalized (L:ℝ) (z:ℝ)) (logConst E:ℝ) (E:ℝ) (intOrder 1 (eps/2)) x y e
 have lcast : (L:ℝ)=(2:ℝ)^k:=by simp [L,rationalScale,k]
 rw [←lcast,←eq] at H
 have hB:=order_bound 1 (eps/2) (by norm_num) (by positivity)
 norm_num at hB
 have hE : |(k:ℝ)| * (E:ℝ)≤(eps:ℝ)/2 := by
   unfold E logBudget
   push_cast
   have den : 0<2*(|(k:ℝ)|+1):=by positivity
   change |(k:ℝ)| * ((eps:ℝ)/(2*(|(k:ℝ)|+1)))≤(eps:ℝ)/2
   rw [←mul_div_assoc]
   apply (div_le_iff₀ den).mpr
   have hep:0<(eps:ℝ):=by exact_mod_cast he
   nlinarith [abs_nonneg (k:ℝ)]
 unfold qLog
 rw [Rat.cast_sub,Rat.cast_mul,Rat.cast_intCast,cast_qLog,cast_qnorm]
 change |(k:ℝ)*(logConst E:ℝ)-logSeries (normalized (L:ℝ) (z:ℝ)) (intOrder 1 (eps/2))-Real.log (z:ℝ)|≤(eps:ℝ)
 exact H.trans (by linarith)

end
end RationalApprox67
