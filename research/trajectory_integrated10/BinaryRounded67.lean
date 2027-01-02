import RationalApprox67
import Binary
namespace BinaryRounded67
open RationalApprox67 IntegerDyadic67
noncomputable section

def scale (bits:ℕ):ℕ:=2^bits
def scaledNum (q:ℚ) (bits:ℕ):ℤ:=q.num*scale bits
def width (q:ℚ) (bits:ℕ):ℕ:=(max q.den (scaledNum q bits).natAbs).log2+1

theorem actual_width (q:ℚ) (bits:ℕ) :
 (0<(q.den:ℤ) ∧ (q.den:ℤ)<2^(width q bits)) ∧
 (-(2^(width q bits):ℤ)<scaledNum q bits ∧ scaledNum q bits<2^(width q bits)) := by
 have h:=Nat.lt_log2_self (n:=max q.den (scaledNum q bits).natAbs)
 have hd : q.den<2^(width q bits):=(le_max_left _ _).trans_lt h
 have ha : (scaledNum q bits).natAbs<2^(width q bits):=(le_max_right _ _).trans_lt h
 have dp : (0:ℤ)<(q.den:ℤ):=by exact_mod_cast q.den_pos
 have du : (q.den:ℤ)<2^(width q bits):=by exact_mod_cast hd
 have hu : ((scaledNum q bits).natAbs:ℤ)<2^(width q bits):=by exact_mod_cast ha
 obtain e|e:=Int.natAbs_eq (scaledNum q bits)
 · exact ⟨⟨dp,du⟩,by omega,by omega⟩
 · exact ⟨⟨dp,du⟩,by omega,by omega⟩

def quantizedInt (q:ℚ) (bits:ℕ):ℤ:=Binary.nearest (width q bits) (q.den:ℤ) (scaledNum q bits)
def rounded (q:ℚ) (bits:ℕ):ℚ := (quantizedInt q bits:ℚ)/(scale bits:ℚ)

theorem actual_nearest (q:ℚ) (bits:ℕ) :
 quantizedInt q bits=Delta.nearest (q.den:ℤ) (scaledNum q bits) :=
 Binary.nearest_eq _ _ _ (actual_width q bits).1 (actual_width q bits).2

theorem rounded_error (q:ℚ) (bits:ℕ) :
 |(q:ℝ)-(rounded q bits:ℝ)|≤1/(2*(scale bits:ℝ)) := by
 let m:=quantizedInt q bits
 obtain ⟨lo,hi⟩:=Binary.centered (width q bits) (q.den:ℤ) (scaledNum q bits) (actual_width q bits).1 (actual_width q bits).2
 change -(q.den:ℤ)≤2*(scaledNum q bits-(q.den:ℤ)*m) at lo
 change 2*(scaledNum q bits-(q.den:ℤ)*m)<(q.den:ℤ) at hi
 have lr : -(q.den:ℝ)≤2*((q.num:ℝ)*(scale bits:ℝ)-(q.den:ℝ)*(m:ℝ)) := by
   unfold scaledNum at lo;exact_mod_cast lo
 have hr : 2*((q.num:ℝ)*(scale bits:ℝ)-(q.den:ℝ)*(m:ℝ))<(q.den:ℝ) := by
   unfold scaledNum at hi;exact_mod_cast hi
 have dp:0<(q.den:ℝ):=by exact_mod_cast q.den_pos
 have sp:0<(scale bits:ℝ):=by unfold scale;positivity
 have a : |(q.num:ℝ)*(scale bits:ℝ)-(q.den:ℝ)*(m:ℝ)|≤(q.den:ℝ)/2 := by
   apply abs_le.mpr;constructor <;> linarith
 have eq : (q:ℝ)-(rounded q bits:ℝ)=((q.num:ℝ)*(scale bits:ℝ)-(q.den:ℝ)*(m:ℝ))/((q.den:ℝ)*(scale bits:ℝ)) := by
   rw [Rat.cast_def q]
   unfold rounded
   push_cast
   change _ - (m:ℝ)/(scale bits:ℝ)=_
   field_simp
 rw [eq,abs_div,abs_of_pos (mul_pos dp sp)]
 apply (div_le_iff₀ (mul_pos dp sp)).mpr
 have e : 1/(2*(scale bits:ℝ))*((q.den:ℝ)*(scale bits:ℝ))=(q.den:ℝ)/2 := by field_simp
 rw [e];exact a

theorem actual_division_cost (q:ℚ) (bits:ℕ) :
 (Binary.divide (q.den:ℤ) (width q bits+1) (scaledNum q bits+(q.den:ℤ)/2)).calls=width q bits+2 ∧
 Binary.scanFee (width q bits) (Binary.divide (q.den:ℤ) (width q bits+1) (scaledNum q bits+(q.den:ℤ)/2)).calls ≤ Binary.fee (width q bits) := by
 obtain ⟨hd,ha⟩:=actual_width q bits
 have h : Binary.span (width q bits+1) (scaledNum q bits+(q.den:ℤ)/2):=by unfold Binary.span;rw [Int.pow_succ];omega
 exact ⟨(Binary.division_scan _ _ _ hd.1 h).2.2.2,Binary.nearest_fee _ _ _ hd ha⟩

def precisionBits (eps:ℚ):ℕ:=(rationalExponent (1/eps)).toNat

theorem chosen_round_precision (eps:ℚ) (he:0<eps) :
 1/(2*(scale (precisionBits eps):ℝ))≤(eps:ℝ)/2 := by
 let k:=rationalExponent (1/eps)
 let n:=precisionBits eps
 have e : k≤(n:ℤ):=by unfold n precisionBits k;omega
 have v:0<(1/eps:ℚ):=by positivity
 have g:1/(eps:ℝ)≤(2:ℝ)^k:=by simpa [rationalScale,k] using (rational_sector _ v).1
 have gb :=g.trans (zpow_le_zpow_right₀ (by norm_num:1≤(2:ℝ)) e)
 rw [zpow_natCast] at gb
 have ep:0<(eps:ℝ):=by exact_mod_cast he
 have sp:0<(scale n:ℝ):=by unfold scale;positivity
 have x : 1≤(scale n:ℝ)*(eps:ℝ):=by
   apply (div_le_iff₀ ep).mp
   simpa [scale] using gb
 apply (div_le_iff₀ (show 0<2*(scale n:ℝ) by positivity)).mpr
 nlinarith

def roundedInverse (z eps:ℚ):ℚ:=rounded (qInverse z (eps/2)) (precisionBits eps)
def roundedRoot (z eps:ℚ):ℚ:=rounded (qRoot z (eps/2)) (precisionBits eps)
def roundedLog (z eps:ℚ):ℚ:=rounded (qLog z (eps/2)) (precisionBits eps)

theorem roundedInverse_actual (z eps:ℚ) (hz:0<z) (he:0<eps) :
 |1/(z:ℝ)-(roundedInverse z eps:ℝ)|≤(eps:ℝ):=by
 have a:=qInverse_actual z (eps/2) hz (by positivity)
 have b:=(rounded_error (qInverse z (eps/2)) (precisionBits eps)).trans (chosen_round_precision eps he)
 have t:=abs_sub_le (1/(z:ℝ)) (qInverse z (eps/2):ℝ) (roundedInverse z eps:ℝ)
 unfold roundedInverse at t ⊢
 push_cast at a
 linarith

theorem roundedRoot_actual (z eps:ℚ) (hz:0<z) (he:0<eps) :
 |1/Real.sqrt (z:ℝ)-(roundedRoot z eps:ℝ)|≤(eps:ℝ):=by
 have a:=qRoot_actual z (eps/2) hz (by positivity)
 have b:=(rounded_error (qRoot z (eps/2)) (precisionBits eps)).trans (chosen_round_precision eps he)
 have t:=abs_sub_le (1/Real.sqrt (z:ℝ)) (qRoot z (eps/2):ℝ) (roundedRoot z eps:ℝ)
 unfold roundedRoot at t ⊢
 push_cast at a
 linarith

theorem roundedLog_actual (z eps:ℚ) (hz:0<z) (he:0<eps) :
 |(roundedLog z eps:ℝ)-Real.log (z:ℝ)|≤(eps:ℝ):=by
 have a:=qLog_actual z (eps/2) hz (by positivity)
 have b:=(rounded_error (qLog z (eps/2)) (precisionBits eps)).trans (chosen_round_precision eps he)
 rw [abs_sub_comm] at b
 have t:=abs_sub_le (roundedLog z eps:ℝ) (qLog z (eps/2):ℝ) (Real.log (z:ℝ))
 unfold roundedLog at t ⊢
 push_cast at a
 linarith

end
end BinaryRounded67
