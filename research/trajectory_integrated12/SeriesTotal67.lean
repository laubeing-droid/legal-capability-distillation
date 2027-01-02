import SeriesRecurrence67

namespace SeriesTotal67
open SeriesBitKernel67 SeriesRecurrence67

-- Enumerate the five actual multiplication instructions in the original step,
-- with the previous instruction's actual returned integer as the next operand.
def operands (p q a b : ℤ) (s : State) : List (ℤ×ℤ) :=
  [(p,a),(q,b),(s.term,(product p a).value),
   (s.total,(product q b).value),(s.den,(product q b).value)]

theorem actual_calls (p q a b : ℤ) (s : State) :
    (step p q a b s).mulCalls = ((operands p q a b s).map (fun x => (product x.1 x.2).calls)).sum := by
  simp [step,operands]; omega

theorem operands_fit (p q a b : ℤ) (s : State) (W L C : ℕ)
    (hp:Fits L p) (hq:Fits L q) (ha:Fits C a) (hb:Fits C b) (hs:StateFits W s) :
    ∀ x∈operands p q a b s,Fits (W+L+C+1) x.1 ∧ Fits (W+L+C+1) x.2 := by
  obtain ⟨ht,hl,he⟩:=hs
  intro x hx
  simp [operands] at hx
  rcases hx with h|h|h|h|h <;> subst x
  · exact ⟨fits_mono hp (by omega),fits_mono ha (by omega)⟩
  · exact ⟨fits_mono hq (by omega),fits_mono hb (by omega)⟩
  · exact ⟨fits_mono ht (by omega),fits_mono (product_width hp ha) (by omega)⟩
  · exact ⟨fits_mono hl (by omega),fits_mono (product_width hq hb) (by omega)⟩
  · exact ⟨fits_mono he (by omega),fits_mono (product_width hq hb) (by omega)⟩

theorem operand_actual_width (H : ℕ) (x : ℤ×ℤ) (hH:0<H) (a:Fits H x.1) (b:Fits H x.2) :
    mulWidth x.1 x.2≤H ∧ (product x.1 x.2).calls≤H+1 ∧
    Binary.timesRoom (2*((2:ℤ)^mulWidth x.1 x.2*(2:ℤ)^mulWidth x.1 x.2))
      x.1 (mulWidth x.1 x.2) x.2 := by
  have w : mulWidth x.1 x.2≤H := max_le (fits_width H x.1 hH a) (fits_width H x.2 hH b)
  exact ⟨w,by rw [(product_exact x.1 x.2).2];omega,product_space _ _⟩

private theorem sumBound {α : Type} (xs : List α) (f : α→ℕ) (k : ℕ)
    (h : ∀ x∈xs,f x≤k) : (xs.map f).sum≤xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have a:=h x (by simp)
    have b:=ih (fun y m=>h y (by simp [m]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    omega

theorem step_calls_bound (p q a b : ℤ) (s : State) (W L C : ℕ)
    (hp:Fits L p) (hq:Fits L q) (ha:Fits C a) (hb:Fits C b) (hs:StateFits W s) :
    (step p q a b s).mulCalls≤5*(W+L+C+2) := by
  rw [actual_calls]
  let H:=W+L+C+1
  have h : ∀ x∈operands p q a b s,(product x.1 x.2).calls≤H+1 := by
    intro x hx
    obtain ⟨a,b⟩:=operands_fit p q a b s W L C hp hq ha hb hs x hx
    exact (operand_actual_width H x (by dsimp [H];omega) a b).2.1
  have e:=sumBound (operands p q a b s) (fun x=>(product x.1 x.2).calls) (H+1) h
  simpa [operands,H] using e

theorem run_calls_bound (k : Kind) (p q : ℤ) (N j : ℕ) (hj:j≤N) :
    (run k p q j).productCalls≤j*(5*(stateWidth p q N N+1)) := by
  induction j with
  | zero => simp [run]
  | succ j ih =>
    have c:=coefficient_fits k j N (by omega)
    have hp:=fits_mono (width_fits p) (Nat.le_max_left (width p) (width q))
    have hq:=fits_mono (width_fits q) (Nat.le_max_right (width p) (width q))
    have r:=run_width k p q N j (by omega)
    have t:=step_calls_bound p q (coeff k j).1 (coeff k j).2 (run k p q j).state
      (stateWidth p q N j) (inputWidth p q) (coefficientWidth N) hp hq c.1 c.2 r
    have ep : stateWidth p q N j+inputWidth p q+coefficientWidth N+2 =
        stateWidth p q N (j+1)+1 := by unfold stateWidth;ring
    rw [ep] at t
    have bound : stateWidth p q N (j+1)≤stateWidth p q N N := by
      unfold stateWidth
      exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hj) _
    have prev := ih (by omega)
    simp only [run]
    rw [Nat.succ_mul j]
    omega

theorem commonFee_quadratic (H : ℕ) :
    commonFeeBound H≤2048*(H+3)^2 := by
  unfold commonFeeBound stepFeeBound Binary.scanFee Binary.frameBits
  nlinarith

theorem actual_total (k : Kind) (p q : ℤ) (N : ℕ) (hq:0<q) :
    let r:=run k p q N
    let H:=stateWidth p q N N
    r.steps=N ∧ 0<r.state.den ∧ StateFits H r.state ∧
    r.productCalls≤5*N*(H+1) ∧ r.fee≤2048*N*(H+3)^2 := by
  obtain ⟨positive,_,_,steps⟩:=run_exact k p q N hq
  have calls:=run_calls_bound k p q N N (by omega)
  have fee:=(run_fee k p q N N (by omega)).trans
    (Nat.mul_le_mul_left N (commonFee_quadratic (stateWidth p q N N)))
  refine ⟨steps,positive,run_width k p q N N (by omega),?_,?_⟩
  · convert calls using 1;ring
  · convert fee using 1;ring

-- Every per-step product has a certified signed Binary span and its exact
-- internal product scratch space. State width grows only linearly in the
-- number of terms at fixed input and coefficient widths.
theorem full_intermediate (k : Kind) (p q : ℤ) (N j : ℕ) (h:j<N) :
    let H:=stateWidth p q N N
    ∀ x∈operands p q (coeff k j).1 (coeff k j).2 (run k p q j).state,
      mulWidth x.1 x.2≤H ∧ (product x.1 x.2).calls≤H+1 ∧
      Binary.timesRoom (2*((2:ℤ)^mulWidth x.1 x.2*(2:ℤ)^mulWidth x.1 x.2))
        x.1 (mulWidth x.1 x.2) x.2 := by
  dsimp only
  intro x hx
  let H:=stateWidth p q N N
  have c:=coefficient_fits k j N (by omega)
  have hp:=fits_mono (width_fits p) (Nat.le_max_left (width p) (width q))
  have hq:=fits_mono (width_fits q) (Nat.le_max_right (width p) (width q))
  have ht:=run_width k p q N j (by omega)
  have e:=operands_fit p q (coeff k j).1 (coeff k j).2 (run k p q j).state
    (stateWidth p q N j) (inputWidth p q) (coefficientWidth N) hp hq c.1 c.2 ht x hx
  have ep:stateWidth p q N j+inputWidth p q+coefficientWidth N+1=stateWidth p q N (j+1) := by
    unfold stateWidth;ring
  rw [ep] at e
  have bound : stateWidth p q N (j+1)≤H := by
    unfold H stateWidth
    exact Nat.add_le_add_left (Nat.mul_le_mul_right _ (by omega)) _
  have pos:0<H:=by unfold H stateWidth;omega
  exact operand_actual_width H x pos (fits_mono e.1 bound) (fits_mono e.2 bound)

end SeriesTotal67
