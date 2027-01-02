import SeriesBitKernel67

namespace SeriesRecurrence67
open SeriesBitKernel67 RationalApprox67
open scoped BigOperators

inductive Kind where
  | inv
  | root
  | log
  deriving DecidableEq

def coeff (k : Kind) (j : ℕ) : ℤ×ℤ :=
  match k with
  | .inv => (1,1)
  | .root => (2*(j:ℤ)+1,2*(j:ℤ)+2)
  | .log => ((j:ℤ)+1,(j:ℤ)+2)

def initial (k : Kind) (p q : ℤ) : State :=
  match k with
  | .inv | .root => ⟨1,1,1⟩
  | .log => ⟨p,p,q⟩

def rootCoeff (j : ℕ) : ℚ := (Nat.centralBinom j:ℚ)/(4:ℚ)^j

def termSpec (k : Kind) (t : ℚ) (j : ℕ) : ℚ :=
  match k with
  | .inv => t^j
  | .root => rootCoeff j*t^j
  | .log => t^(j+1)/(j+1)

def seriesSpec (k : Kind) (t : ℚ) (j : ℕ) : ℚ :=
  match k with
  | .inv => qInvSeries t j
  | .root => qRootSeries t j
  | .log => qLogSeries t (j+1)

theorem rootCoeff_step (j : ℕ) :
    rootCoeff (j+1)=rootCoeff j*((2*(j:ℚ)+1)/(2*(j:ℚ)+2)) := by
  have h : ((j:ℚ)+1)*(Nat.centralBinom (j+1):ℚ) =
      2*(2*(j:ℚ)+1)*(Nat.centralBinom j:ℚ) := by
    exact_mod_cast Nat.succ_mul_centralBinom_succ j
  unfold rootCoeff
  rw [pow_succ]
  have d : (2*(j:ℚ)+2)≠0 := by positivity
  have e : (4:ℚ)^j≠0 := by positivity
  field_simp
  nlinarith only [h]

theorem coefficient_positive (k : Kind) (j : ℕ) : 0<(coeff k j).1 ∧ 0<(coeff k j).2 := by
  cases k <;> simp [coeff] <;> omega

theorem term_step (k : Kind) (t : ℚ) (j : ℕ) :
    termSpec k t (j+1)=termSpec k t j*t*((((coeff k j).1:ℤ):ℚ)/((coeff k j).2:ℤ)) := by
  cases k
  · simp [termSpec,coeff,pow_succ]
  · simp only [termSpec,rootCoeff_step,pow_succ,coeff,Int.cast_add,Int.cast_mul,Int.cast_ofNat,
      Int.cast_natCast]
    ring
  · simp only [termSpec,coeff,Nat.cast_add,Nat.cast_one,Int.cast_add,Int.cast_natCast,Int.cast_one,
      Int.cast_ofNat,pow_succ]
    have h : (j:ℚ)+1≠0 := by positivity
    have e : (j:ℚ)+2≠0 := by positivity
    field_simp <;> ring

theorem series_step (k : Kind) (t : ℚ) (j : ℕ) :
    seriesSpec k t (j+1)=seriesSpec k t j+termSpec k t (j+1) := by
  cases k <;> simp [seriesSpec,termSpec,qInvSeries,qRootSeries,qLogSeries,rootCoeff,Finset.sum_range_succ]

-- Explicit small coefficient additions/doubling are billed at actual output width.
def coefficientFee (k : Kind) (j : ℕ) : ℕ :=
  3*128*Binary.frameBits (mulWidth (coeff k j).1 (coeff k j).2)

structure Run where
  state : State
  fee : ℕ
  steps : ℕ
  productCalls : ℕ

-- No rational arithmetic here, just actual Binary.times and signed integers.
def run (k : Kind) (p q : ℤ) : ℕ → Run
  | 0 => ⟨initial k p q,0,0,0⟩
  | j+1 =>
    let r := run k p q j
    let s := step p q (coeff k j).1 (coeff k j).2 r.state
    ⟨s.state,r.fee+s.fee+coefficientFee k j,r.steps+1,r.productCalls+s.mulCalls⟩

theorem run_exact (k : Kind) (p q : ℤ) (n : ℕ) (hq:0<q) :
    let r := run k p q n
    0<r.state.den ∧ termQ r.state=termSpec k ((p:ℚ)/q) n ∧
    totalQ r.state=seriesSpec k ((p:ℚ)/q) n ∧ r.steps=n := by
  induction n with
  | zero =>
    cases k <;> simp [run,initial,termQ,totalQ,termSpec,seriesSpec,rootCoeff,
      qInvSeries,qRootSeries,qLogSeries,Nat.centralBinom_zero,hq]
  | succ j ih =>
    obtain ⟨hd,ht,hs,steps⟩:=ih
    have hc:=coefficient_positive k j
    have e:=step_semantics p q (coeff k j).1 (coeff k j).2 (run k p q j).state hq hc.2 hd
    refine ⟨step_positive _ _ _ _ _ hq hc.2 hd,?_,?_,?_⟩
    · simp only [run]
      rw [e.1,ht,term_step]
    · simp only [run]
      rw [e.2,e.1,hs,ht,series_step,term_step]
    · simp [run,steps]

def inputWidth (p q : ℤ) := mulWidth p q

def coefficientWidth (N : ℕ) := width (2*(N:ℤ)+2)

theorem coefficient_fits (k : Kind) (j N : ℕ) (h:j≤N) :
    Fits (coefficientWidth N) (coeff k j).1 ∧ Fits (coefficientWidth N) (coeff k j).2 := by
  have cap:=width_fits (2*(N:ℤ)+2)
  have hc:=coefficient_positive k j
  have n1 : (coeff k j).1.natAbs≤(2*(N:ℤ)+2).natAbs := by
    have pos : 0≤2*(N:ℤ)+2 := by positivity
    apply Int.ofNat_le.mp
    rw [Int.natAbs_of_nonneg (le_of_lt hc.1),Int.natAbs_of_nonneg pos]
    cases k <;> simp [coeff] <;> omega
  have n2 : (coeff k j).2.natAbs≤(2*(N:ℤ)+2).natAbs := by
    have pos : 0≤2*(N:ℤ)+2 := by positivity
    apply Int.ofNat_le.mp
    rw [Int.natAbs_of_nonneg (le_of_lt hc.2),Int.natAbs_of_nonneg pos]
    cases k <;> simp [coeff] <;> omega
  exact ⟨lt_of_le_of_lt n1 cap,lt_of_le_of_lt n2 cap⟩

theorem initial_fits (k : Kind) (p q : ℤ) : StateFits (inputWidth p q+1) (initial k p q) := by
  have hp:=fits_mono (width_fits p) (show width p ≤ inputWidth p q+1 by
    unfold inputWidth mulWidth;omega)
  have hq:=fits_mono (width_fits q) (show width q ≤ inputWidth p q+1 by
    unfold inputWidth mulWidth;omega)
  have one : Fits (inputWidth p q+1) 1 := by
    unfold Fits
    have h : 0 < 2^(inputWidth p q) := by positivity
    rw [Nat.pow_succ]
    norm_num
    omega
  cases k <;> simp [StateFits,initial,one,hp,hq]

def stateWidth (p q : ℤ) (N j : ℕ) :=
  inputWidth p q+1+j*(inputWidth p q+coefficientWidth N+1)

theorem run_width (k : Kind) (p q : ℤ) (N j : ℕ) (h:j≤N) :
    StateFits (stateWidth p q N j) (run k p q j).state := by
  induction j with
  | zero => simpa [stateWidth,run] using initial_fits k p q
  | succ j ih =>
    have c:=coefficient_fits k j N (by omega)
    have hp:=fits_mono (width_fits p) (Nat.le_max_left (width p) (width q))
    have hq:=fits_mono (width_fits q) (Nat.le_max_right (width p) (width q))
    have t:=step_width p q (coeff k j).1 (coeff k j).2 (run k p q j).state
      (stateWidth p q N j) (inputWidth p q) (coefficientWidth N) hp hq c.1 c.2 (ih (by omega))
    change StateFits _ (step p q (coeff k j).1 (coeff k j).2 (run k p q j).state).state
    convert t using 1
    unfold stateWidth
    ring

theorem stepFee_mono {H K : ℕ} (h:H≤K) :
    stepFeeBound H≤stepFeeBound K := by
  unfold stepFeeBound Binary.frameBits
  exact Nat.add_le_add (Nat.mul_le_mul_left _ (scanFee_mono h (by omega)))
    (Nat.mul_le_mul_left _ (by omega))

def commonFeeBound (H : ℕ) := stepFeeBound H+3*128*Binary.frameBits H

theorem coefficient_fee_bound (k : Kind) (j N H : ℕ) (hj:j≤N) (hH:coefficientWidth N≤H) :
    coefficientFee k j≤3*128*Binary.frameBits H := by
  have c:=coefficient_fits k j N hj
  have pos:0<H:=by unfold coefficientWidth width at hH;omega
  have a:=fits_width H (coeff k j).1 pos (fits_mono c.1 hH)
  have b:=fits_width H (coeff k j).2 pos (fits_mono c.2 hH)
  unfold coefficientFee Binary.frameBits mulWidth
  exact Nat.mul_le_mul_left _ (by omega)

theorem run_fee (k : Kind) (p q : ℤ) (N j : ℕ) (hj:j≤N) :
    (run k p q j).fee≤j*commonFeeBound (stateWidth p q N N) := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    have c:=coefficient_fits k j N (by omega)
    have hp:=fits_mono (width_fits p) (Nat.le_max_left (width p) (width q))
    have hq:=fits_mono (width_fits q) (Nat.le_max_right (width p) (width q))
    have r:=run_width k p q N j (by omega)
    have t:=step_fee p q (coeff k j).1 (coeff k j).2 (run k p q j).state
      (stateWidth p q N j) (inputWidth p q) (coefficientWidth N) hp hq c.1 c.2 r
    have ep : stateWidth p q N j+inputWidth p q+coefficientWidth N+1 =
        stateWidth p q N (j+1) := by unfold stateWidth;ring
    rw [ep] at t
    have bound : stateWidth p q N (j+1)≤stateWidth p q N N := by
      unfold stateWidth
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
    have cf : coefficientWidth N≤stateWidth p q N N := by
      unfold stateWidth
      have a:=Nat.mul_le_mul_right (inputWidth p q+coefficientWidth N+1) (show 1≤N by omega)
      omega
    have fee:=coefficient_fee_bound k j N (stateWidth p q N N) (by omega) cf
    have tt:=t.trans (stepFee_mono bound)
    have prev := ih (by omega)
    simp only [run]
    rw [Nat.succ_mul j]
    unfold commonFeeBound at prev ⊢
    omega

def exactInv (t : ℚ) (n : ℕ) := run .inv t.num t.den n
def exactRoot (t : ℚ) (n : ℕ) := run .root t.num t.den n
def exactLog (t : ℚ) : ℕ → Run
  | 0 => ⟨⟨0,0,1⟩,0,0,0⟩
  | n+1 => run .log t.num t.den n

theorem inv_eq (t : ℚ) (n : ℕ) : totalQ (exactInv t n).state=qInvSeries t n := by
  have h:=run_exact .inv t.num t.den n (by exact_mod_cast t.den_pos)
  simpa [exactInv,seriesSpec,Rat.num_div_den,Int.cast_natCast] using h.2.2.1

theorem root_eq (t : ℚ) (n : ℕ) : totalQ (exactRoot t n).state=qRootSeries t n := by
  have h:=run_exact .root t.num t.den n (by exact_mod_cast t.den_pos)
  simpa [exactRoot,seriesSpec,Rat.num_div_den,Int.cast_natCast] using h.2.2.1

theorem log_eq (t : ℚ) (n : ℕ) : totalQ (exactLog t n).state=qLogSeries t n := by
  cases n with
  | zero => simp [exactLog,totalQ,qLogSeries]
  | succ n =>
    have h:=run_exact .log t.num t.den n (by exact_mod_cast t.den_pos)
    simpa [exactLog,seriesSpec,Rat.num_div_den,Int.cast_natCast] using h.2.2.1

end SeriesRecurrence67
