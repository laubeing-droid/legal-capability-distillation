import CandidateSpace73

namespace CramerStatic73
open CramerMeter73 CramerWidth73 CandidateSpace73
open scoped Matrix

theorem width_le_pow (x : Int) (B : Nat) (h : |x|≤(2^B:Int)) :
    width x≤B+1 := by
  apply width_of_abs_lt _ _ (by omega)
  rw [pow_succ]
  have hpos : (0:Int)<2^B:=by positivity
  omega

theorem detWidth_positive (d B : Nat) : 0<detWidth d B := by unfold detWidth;omega

theorem merge_add_width (s t : Measured) (W : Nat)
    (hs : s.work.maxWidth≤W) (ht : t.work.maxWidth≤W)
    (hsv : width s.value≤W) (htv : width t.value≤W) :
    (mergeAdd s t).work.maxWidth≤W :=
  max_le (max_le hs ht) (max_le hsv htv)

theorem merge_mul_width (s t : Measured) (W : Nat)
    (hs : s.work.maxWidth≤W) (ht : t.work.maxWidth≤W)
    (hsv : width s.value≤W) (htv : width t.value≤W) :
    (mergeMul s t).work.maxWidth≤W :=
  max_le (max_le hs ht) (max_le hsv htv)

-- The intermediate, not just final, absolute values are bounded by
-- the available sum of absolute term envelopes. This is an induction
-- on the actual order of additions used by sumRun.
theorem sum_intermediate_width {α : Type} (f : α→Measured) (xs : List α) (s : Measured)
    (M : Int) (W : Nat) (hm : 0≤M) (hw : 0<W)
    (h : ∀ i∈xs, |(f i).value|≤M ∧ (f i).work.maxWidth≤W)
    (hs : s.work.maxWidth≤W)
    (htotal : |s.value|+(xs.length:Int)*M<(2^W:Int)) :
    (sumRun f xs s).work.maxWidth≤W := by
  induction xs generalizing s with
  | nil=>exact hs
  | cons i is ih=>
    have hi:=h i List.mem_cons_self
    have hspos : 0≤|s.value|:=abs_nonneg _
    have htail : 0≤(is.length:Int)*M:=by positivity
    have e : |s.value|+M+(is.length:Int)*M<(2^W:Int) := by
      simpa [Nat.cast_add,add_mul,add_assoc,add_comm,add_left_comm] using htotal
    have hsw:width s.value≤W:=width_of_abs_lt _ _ hw (by omega)
    have hiw:width (f i).value≤W:=width_of_abs_lt _ _ hw (by omega)
    rw [sumRun]
    apply ih (mergeAdd s (f i)) (fun j hj=>h j (List.mem_cons_of_mem _ hj))
      (merge_add_width _ _ W hs hi.2 hsw hiw)
    rw [(mergeAdd_exact _ _).1]
    have ha := abs_add_le s.value (f i).value
    omega

-- Explicit input-bit envelope for every level of actual Laplace
-- streaming determinant evaluation. The bound includes child subtree,
-- intermediate signed product and the full prefix sum envelope.
def detMeterWidth : Nat→Nat→Nat
  | 0,_=>1
  | n+1,B=>max (detMeterWidth n B) (B+detWidth n B+(n+1).log2+2)

theorem detMeterWidth_pos (d B : Nat) : 0<detMeterWidth d B := by
  cases d with
  | zero=>simp [detMeterWidth]
  | succ n=>
    have h : 0<B+detWidth n B+(n+1).log2+2:=by omega
    exact h.trans_le (Nat.le_max_right _ _)

theorem det_meter_input_width (d dep B : Nat) (A : Matrix (Fin d) (Fin d) Int)
    (h : ∀ i j, |A i j|≤(2^B:Int)) :
    (detRun d dep A).work.maxWidth≤detMeterWidth d B := by
  induction d generalizing dep with
  | zero=>exact Nat.zero_le _
  | succ n ih=>
    let D:=detWidth n B
    let W:=detMeterWidth (n+1) B
    let M:=(2^(B+D):Int)
    have hw:0<W:=detMeterWidth_pos _ _
    have hD:0<D:=detWidth_positive _ _
    have wbase : B+D+(n+1).log2+2≤W:=Nat.le_max_right _ _
    have wprev : detMeterWidth n B≤W:=Nat.le_max_left _ _
    have hBw : B+1≤W:=by omega
    have hDw : D≤W:=by omega
    rw [detRun]
    apply sum_intermediate_width _ _ _ M W (by dsimp [M];positivity) hw
    · intro i hi
      let x:=indexRead A i 0 dep
      let sg:=pureInt (paritySign i.val)
      let signed:=mergeMul x sg
      let child:=detRun n (dep+1) (A.submatrix i.succAbove Fin.succ)
      have hx : x.value=A i 0:=(indexRead_exact _ _ _ _).1
      have hsg : |sg.value|=1:=by
        unfold sg pureInt paritySign
        split <;> decide
      have hxw : width x.value≤W:=(width_le_pow _ _ (hx ▸ h i 0)).trans hBw
      have hsgw : width sg.value≤W:=by
        apply width_of_abs_lt _ _ hw
        rw [hsg]
        exact one_lt_pow₀ (by decide) (by omega)
      have hsub : ∀ j k, |(A.submatrix i.succAbove Fin.succ) j k|≤(2^B:Int):=by
        intro j k;exact h _ _
      have hc : |child.value|<(2^D:Int):=by
        rw [show child.value=(A.submatrix i.succAbove Fin.succ).det from detRun_exact _ _ _]
        exact determinant_width _ _ hsub
      have hcw : width child.value≤W:=(width_of_abs_lt _ _ hD hc).trans hDw
      have hsigned : |signed.value|=|x.value|:=by
        rw [show signed.value=x.value*sg.value from (mergeMul_exact _ _).1,abs_mul,hsg,mul_one]
      have hsw : width signed.value≤W:=by
        apply (width_le_pow _ _ _).trans hBw
        rw [hsigned,hx]; exact h _ _
      have hX : x.work.maxWidth≤W:=hxw
      have hS : signed.work.maxWidth≤W:=merge_mul_width _ _ _ hX (Nat.zero_le _) hxw hsgw
      have hcwork : child.work.maxWidth≤W:=(ih _ _ hsub).trans wprev
      change |(mergeMul signed child).value|≤M ∧ (mergeMul signed child).work.maxWidth≤W
      refine ⟨?_,merge_mul_width _ _ _ hS hcwork hsw hcw⟩
      rw [(mergeMul_exact _ _).1,abs_mul,hsigned,hx]
      calc
        _≤(2^B:Int)*(2^D:Int):=mul_le_mul (h _ _) hc.le (abs_nonneg _) (by positivity)
        _=M:=by rw [←pow_add]
    · exact Nat.zero_le _
    · simp only [pureInt,abs_zero,zero_add,List.length_finRange]
      have hn : ((n+1:Nat):Int)<(2^((n+1).log2+1):Int):=by exact_mod_cast (Nat.lt_log2_self (n:=n+1))
      calc
        _ < (2^((n+1).log2+1):Int)*M := mul_lt_mul_of_pos_right hn (by dsimp [M];positivity)
        _ = (2^(B+D+((n+1).log2+1)):Int):=by dsimp [M];rw [←pow_add];congr 1;omega
        _ ≤ (2^W:Int):=pow_le_pow_right₀ (by decide) (by omega)

end CramerStatic73
