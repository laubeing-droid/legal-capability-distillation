import HatStages67

namespace HatPipeline67
open RawCompose67 LocalSectors67 HatStages67 IntegerDyadic67

noncomputable def envelope (target : ℝ) (eps : ℝ) (bw byy bp bs : ℕ) : ℝ :=
  eps+eta byy+2*eta bw*(|target|+eps+eta byy)+2*eta bp+eta bs

def hatInverse (a z eps : ℚ) (bw byy bp bs : ℕ) : Raw :=
  (stages (weightLeft a z) (weightRight a z) (localInverse (2*a) z eps)
    (localInverse (4*a) z eps) bw byy bp bs).out

def hatRoot (a z eps : ℚ) (bw byy bp bs : ℕ) : Raw :=
  (stages (weightLeft a z) (weightRight a z) (localRoot (2*a) z eps)
    (localRoot (4*a) z eps) bw byy bp bs).out

def hatLog (k : ℤ) (z eps : ℚ) (bw byy bp bs : ℕ) : Raw :=
  let a:ℚ:=(2:ℚ)^k
  (stages (weightLeft a z) (weightRight a z) (localLog (k+1) z eps)
    (localLog (k+2) z eps) bw byy bp bs).out

theorem hatInverse_actual (a z eps : ℚ) (bw byy bp bs : ℕ) (ha:0<a)
    (lo:a≤z) (hi:z≤2*a) (he:0<eps) :
    positive (hatInverse a z eps bw byy bp bs) ∧
    |R (hatInverse a z eps bw byy bp bs)-1/(z:ℝ)|≤envelope (1/(z:ℝ)) eps bw byy bp bs := by
  obtain ⟨p,q,w1,w2,ws⟩:=weights_partition a z ha lo hi
  obtain ⟨x,ex⟩:=localInverse_error (2*a) z eps (by positivity) (by linarith) hi he
  obtain ⟨y,ey⟩:=localInverse_error (4*a) z eps (by positivity) (by linarith) (by linarith) he
  have e1 : |R (localInverse (2*a) z eps)-1/(z:ℝ)|≤eps := by
    unfold R;rw [abs_sub_comm];exact ex
  have e2 : |R (localInverse (4*a) z eps)-1/(z:ℝ)|≤eps := by
    unfold R;rw [abs_sub_comm];exact ey
  exact stages_error _ _ _ _ bw byy bp bs _ _ p q x y w1 w2 ws (by exact_mod_cast he.le) e1 e2

theorem hatRoot_actual (a z eps : ℚ) (bw byy bp bs : ℕ) (ha:0<a)
    (lo:a≤z) (hi:z≤2*a) (he:0<eps) :
    positive (hatRoot a z eps bw byy bp bs) ∧
    |R (hatRoot a z eps bw byy bp bs)-1/Real.sqrt (z:ℝ)|≤
      envelope (1/Real.sqrt (z:ℝ)) eps bw byy bp bs := by
  obtain ⟨p,q,w1,w2,ws⟩:=weights_partition a z ha lo hi
  obtain ⟨x,ex⟩:=localRoot_error (2*a) z eps (by positivity) (by linarith) hi he
  obtain ⟨y,ey⟩:=localRoot_error (4*a) z eps (by positivity) (by linarith) (by linarith) he
  have e1 : |R (localRoot (2*a) z eps)-1/Real.sqrt (z:ℝ)|≤eps := by
    unfold R;rw [abs_sub_comm];exact ex
  have e2 : |R (localRoot (4*a) z eps)-1/Real.sqrt (z:ℝ)|≤eps := by
    unfold R;rw [abs_sub_comm];exact ey
  exact stages_error _ _ _ _ bw byy bp bs _ _ p q x y w1 w2 ws (by exact_mod_cast he.le) e1 e2

theorem hatLog_actual (k : ℤ) (z eps : ℚ) (bw byy bp bs : ℕ)
    (lo:(2:ℚ)^k≤z) (hi:z≤2*(2:ℚ)^k) (he:0<eps) :
    positive (hatLog k z eps bw byy bp bs) ∧
    |R (hatLog k z eps bw byy bp bs)-Real.log (z:ℝ)|≤
      envelope (Real.log (z:ℝ)) eps bw byy bp bs := by
  let a:ℚ:=(2:ℚ)^k
  have ha:0<a:=by unfold a;positivity
  have l : (2:ℚ)^(k+1)=2*a := by rw [zpow_add₀ (by norm_num: (2:ℚ)≠0)];norm_num [a,mul_comm]
  have r : (2:ℚ)^(k+2)=4*a := by rw [zpow_add₀ (by norm_num: (2:ℚ)≠0)];norm_num [a,mul_comm]
  obtain ⟨p,q,w1,w2,ws⟩:=weights_partition a z ha lo hi
  obtain ⟨x,ex⟩:=localLog_error (k+1) z eps (by rw [l];linarith) (by rw [l];exact hi) he
  obtain ⟨y,ey⟩:=localLog_error (k+2) z eps (by rw [r];linarith) (by rw [r];linarith) he
  exact stages_error _ _ _ _ bw byy bp bs _ _ p q x y w1 w2 ws (by exact_mod_cast he.le) ex ey

-- Actual two adjacent hats only. Existing selector correctness and sparse
-- inactive hats are reused; no enumeration of an exponentially fine uniform grid.
def lowerExponent (z : ℚ) := rationalExponent z-1

theorem selected_window (z : ℚ) (hz:0<z) :
    let a:ℚ:=(2:ℚ)^(lowerExponent z)
    0<a ∧ a≤z ∧ z≤2*a := by
  let a:ℚ:=(2:ℚ)^(lowerExponent z)
  have e : rationalScale z=2*a := by
    unfold rationalScale a lowerExponent
    rw [zpow_sub₀ (by norm_num: (2:ℚ)≠0)]
    norm_num;ring
  obtain ⟨l,u⟩:=rational_sector z hz
  rw [e] at l u
  have l' : z≤2*a := by exact_mod_cast l
  have u' : 2*a<2*z := by exact_mod_cast u
  change 0<a ∧ a≤z ∧ z≤2*a
  exact ⟨by unfold a;positivity,by linarith,l'⟩

def selectedInverse (z eps : ℚ) (bw byy bp bs : ℕ) :=
  hatInverse ((2:ℚ)^(lowerExponent z)) z eps bw byy bp bs
def selectedRoot (z eps : ℚ) (bw byy bp bs : ℕ) :=
  hatRoot ((2:ℚ)^(lowerExponent z)) z eps bw byy bp bs
def selectedLog (z eps : ℚ) (bw byy bp bs : ℕ) :=
  hatLog (lowerExponent z) z eps bw byy bp bs

theorem selectedInverse_actual (z eps : ℚ) (bw byy bp bs : ℕ) (hz:0<z) (he:0<eps) :
    positive (selectedInverse z eps bw byy bp bs) ∧
    |R (selectedInverse z eps bw byy bp bs)-1/(z:ℝ)|≤envelope (1/(z:ℝ)) eps bw byy bp bs := by
  obtain ⟨p,l,u⟩:=selected_window z hz
  exact hatInverse_actual _ _ _ _ _ _ _ p l u he

theorem selectedRoot_actual (z eps : ℚ) (bw byy bp bs : ℕ) (hz:0<z) (he:0<eps) :
    positive (selectedRoot z eps bw byy bp bs) ∧
    |R (selectedRoot z eps bw byy bp bs)-1/Real.sqrt (z:ℝ)|≤envelope (1/Real.sqrt (z:ℝ)) eps bw byy bp bs := by
  obtain ⟨p,l,u⟩:=selected_window z hz
  exact hatRoot_actual _ _ _ _ _ _ _ p l u he

theorem selectedLog_actual (z eps : ℚ) (bw byy bp bs : ℕ) (hz:0<z) (he:0<eps) :
    positive (selectedLog z eps bw byy bp bs) ∧
    |R (selectedLog z eps bw byy bp bs)-Real.log (z:ℝ)|≤envelope (Real.log (z:ℝ)) eps bw byy bp bs := by
  obtain ⟨_,l,u⟩:=selected_window z hz
  exact hatLog_actual _ _ _ _ _ _ _ l u he

end HatPipeline67
