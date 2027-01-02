import Mathlib.Probability.Kernel.Basic
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Function.EssSup
import Mathlib.Tactic.Linarith

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal
namespace MeasureEnvelope
variable {Ω I : Type} [MeasurableSpace Ω] [MeasurableSpace I]

def Supported (S : Set Ω) (μ : Measure Ω) : Prop := μ Sᶜ=0

theorem ae_supported {μ : Measure Ω} {S : Set Ω} (h : Supported S μ) :
    ∀ᵐ ω ∂μ,ω∈S := by
  exact mem_ae_iff.mpr h

theorem expectation_bounds (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω→ℝ) (hf : Integrable f μ) (l u : ℝ)
    (hl : ∀ᵐ ω ∂μ,l≤f ω) (hu : ∀ᵐ ω ∂μ,f ω≤u) :
    l≤∫ ω,f ω ∂μ ∧ (∫ ω,f ω ∂μ)≤u := by
  have h1 := integral_mono_ae (integrable_const l) hf hl
  have h2 := integral_mono_ae hf (integrable_const u) hu
  simpa using And.intro h1 h2

theorem supported_bounds (S : Set Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω→ℝ) (hf : Integrable f μ) (hs : Supported S μ) (l u : ℝ)
    (h : ∀ ω∈S,l≤f ω ∧ f ω≤u) :
    l≤∫ ω,f ω ∂μ ∧ (∫ ω,f ω ∂μ)≤u := by
  apply expectation_bounds μ f hf l u
  · filter_upwards [ae_supported hs] with ω hω using (h ω hω).1
  · filter_upwards [ae_supported hs] with ω hω using (h ω hω).2

theorem essential_bounds (S : Set Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω→ℝ) (hf : Integrable f μ) (hs : Supported S μ)
    (l u : ℝ) (h : ∀ ω∈S,l≤f ω ∧ f ω≤u) :
    l≤essInf f μ ∧ essInf f μ≤(∫ ω,f ω ∂μ) ∧
    (∫ ω,f ω ∂μ)≤essSup f μ ∧ essSup f μ≤u := by
  have hl : ∀ᵐ ω ∂μ,l≤f ω := by
    filter_upwards [ae_supported hs] with ω hω using (h ω hω).1
  have hu : ∀ᵐ ω ∂μ,f ω≤u := by
    filter_upwards [ae_supported hs] with ω hω using (h ω hω).2
  have hb1 := isBoundedUnder_of_eventually_ge hl
  have hb2 := isBoundedUnder_of_eventually_le hu
  have he := expectation_bounds μ f hf (essInf f μ) (essSup f μ)
      (ae_essInf_le hb1) (ae_le_essSup hb2)
  exact ⟨le_essInf_of_ae_le l hl hb2.isCoboundedUnder_ge,he.1,he.2,essSup_le_of_ae_le u hu hb1.isCoboundedUnder_le⟩

theorem true_range_envelope (S : Set Ω) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (f : Ω→ℝ) (hf : Integrable f μ) (hs : Supported S μ)
    (hlo : BddBelow (f '' S)) (hhi : BddAbove (f '' S)) :
    sInf (f '' S)≤(∫ ω,f ω ∂μ) ∧ (∫ ω,f ω ∂μ)≤sSup (f '' S) :=
  supported_bounds S μ f hf hs _ _ (fun ω hw=>⟨csInf_le hlo ⟨ω,hw,rfl⟩,le_csSup hhi ⟨ω,hw,rfl⟩⟩)

/-- Actual Markov kernel and support at every input. All conditioning inputs
must have the stipulated legal support; no arbitrary marginal is inserted. -/
def LegalKernel (S : Set Ω) (f : Ω→ℝ) (κ : Kernel I Ω) : Prop :=
  IsMarkovKernel κ ∧ ∀ i,Supported S (κ i) ∧ Integrable f (κ i)

theorem kernel_bounds (S : Set Ω) (f : Ω→ℝ) (κ : Kernel I Ω) (hκ : LegalKernel S f κ)
    (l u : ℝ) (h : ∀ ω∈S,l≤f ω∧f ω≤u) (i : I) :
    l≤(∫ ω,f ω ∂κ i) ∧ (∫ ω,f ω ∂κ i)≤u := by
  letI : IsMarkovKernel κ := hκ.1
  exact supported_bounds S (κ i) f (hκ.2 i).2 (hκ.2 i).1 l u h

theorem dirac_legal [MeasurableSingletonClass Ω] (S : Set Ω) (f : Ω→ℝ) (ω : Ω) (hw : ω∈S) :
    LegalKernel S f (Kernel.const I (Measure.dirac ω)) := by
  refine ⟨inferInstance,?_⟩
  intro i
  simp only [Kernel.const_apply]
  refine ⟨?_,integrable_dirac (by simp)⟩
  unfold Supported
  rw [Measure.dirac_apply]
  simp [hw]

theorem all_kernel_reverse [MeasurableSingletonClass Ω] (S : Set Ω) (f : Ω→ℝ)
    (i₀ : I) (l u : ℝ) (h :
      ∀ κ : Kernel I Ω, LegalKernel S f κ → ∀ i,
        l≤(∫ ω,f ω ∂κ i)∧(∫ ω,f ω ∂κ i)≤u) :
    ∀ ω∈S,l≤f ω∧f ω≤u := by
  intro ω hw
  have he := h (Kernel.const I (Measure.dirac ω)) (dirac_legal (I:=I) S f ω hw) i₀
  simpa [Kernel.const_apply,integral_dirac] using he

theorem all_kernel_iff [MeasurableSingletonClass Ω] (S : Set Ω) (f : Ω→ℝ)
    (i₀ : I) (l u : ℝ) :
    (∀ ω∈S,l≤f ω∧f ω≤u) ↔
    (∀ κ : Kernel I Ω, LegalKernel S f κ → ∀ i,
        l≤(∫ ω,f ω ∂κ i)∧(∫ ω,f ω ∂κ i)≤u) :=
  ⟨fun h κ hκ i=>kernel_bounds S f κ hκ l u h i,
  all_kernel_reverse S f i₀ l u⟩

theorem attainable_atom [MeasurableSingletonClass Ω] (S : Set Ω) (f : Ω→ℝ) (ω : Ω) (hw : ω∈S) :
    ∃ κ : Kernel I Ω,LegalKernel S f κ ∧ ∀ i,(∫ v,f v ∂κ i)=f ω :=
  ⟨Kernel.const I (Measure.dirac ω),dirac_legal S f ω hw,fun i=>by simp [integral_dirac]⟩

theorem attainable_exact_endpoints [MeasurableSingletonClass Ω] (S : Set Ω) (f : Ω→ℝ)
    (hlo : sInf (f '' S)∈f '' S) (hhi : sSup (f '' S)∈f '' S) :
    ∃ κ η : Kernel I Ω,LegalKernel S f κ ∧ LegalKernel S f η ∧
      ∀ i,(∫ v,f v ∂κ i)=sInf (f '' S)∧(∫ v,f v ∂η i)=sSup (f '' S) := by
  obtain ⟨lo,hlo,he1⟩ := hlo
  obtain ⟨hi,hhi,he2⟩ := hhi
  obtain ⟨κ,hκ,hk⟩ := attainable_atom (I:=I) S f lo hlo
  obtain ⟨η,hη,hh⟩ := attainable_atom (I:=I) S f hi hhi
  exact ⟨κ,η,hκ,hη,fun i=>⟨(hk i).trans he1,(hh i).trans he2⟩⟩

theorem approximate_sharp [MeasurableSingletonClass Ω] (S : Set Ω) (f : Ω→ℝ)
    (hne : S.Nonempty) (hlo : BddBelow (f '' S)) (hhi : BddAbove (f '' S))
    (ε : ℝ) (hε : 0<ε) :
    ∃ κ η : Kernel I Ω,LegalKernel S f κ ∧ LegalKernel S f η ∧
      ∀ i,sInf (f '' S)≤(∫ v,f v ∂κ i) ∧ (∫ v,f v ∂κ i)<sInf (f '' S)+ε ∧
      sSup (f '' S)-ε<(∫ v,f v ∂η i) ∧ (∫ v,f v ∂η i)≤sSup (f '' S) := by
  have hn : (f '' S).Nonempty := hne.image f
  obtain ⟨_,⟨lo,hl,rfl⟩,he1⟩ := exists_lt_of_csInf_lt hn (by linarith : sInf (f '' S)<sInf (f '' S)+ε)
  obtain ⟨_,⟨hi,hh,rfl⟩,he2⟩ := exists_lt_of_lt_csSup hn (by linarith : sSup (f '' S)-ε<sSup (f '' S))
  obtain ⟨κ,hκ,hk⟩ := attainable_atom (I:=I) S f lo hl
  obtain ⟨η,hη,he⟩ := attainable_atom (I:=I) S f hi hh
  refine ⟨κ,η,hκ,hη,?_⟩
  intro i
  rw [hk i,he i]
  exact ⟨csInf_le hlo ⟨lo,hl,rfl⟩,he1,he2,le_csSup hhi ⟨hi,hh,rfl⟩⟩

theorem actual_tail_integral (μ : Measure Ω) (f : Ω→ℝ) (hf : Integrable f μ)
    (h : 0≤ᵐ[μ] f) :
    (∫ ω,f ω ∂μ)=∫ t in Ioi 0,μ.real {ω | t < f ω} :=
  hf.integral_eq_integral_meas_lt h

theorem actual_bounded_tail_integral (μ : Measure Ω) (f : Ω→ℝ) (hf : Integrable f μ)
    (h : 0≤ᵐ[μ] f) (M : ℝ) (hm : f≤ᵐ[μ](fun _=>M)) :
    (∫ ω,f ω ∂μ)=∫ t in Ioc 0 M,μ.real {ω | t ≤ f ω} :=
  hf.integral_eq_integral_Ioc_meas_le h hm

theorem strict_tail_cut (μ : Measure Ω) (f : Ω→ℝ) (hf : Integrable f μ) (h : 0≤ᵐ[μ] f) (q : ℚ) :
    (q:ℝ)<(∫ ω,f ω ∂μ) ↔
    ∃ r : ℚ,q<r ∧ (r:ℝ)<(∫ t in Ioi 0,μ.real {ω | t < f ω}) := by
  rw [actual_tail_integral μ f hf h]
  constructor
  · intro hq
    obtain ⟨r,h1,h2⟩ := exists_rat_btwn hq
    exact ⟨r,by exact_mod_cast h1,h2⟩
  · rintro ⟨r,hqr,hr⟩
    exact lt_trans (by exact_mod_cast hqr) hr

end MeasureEnvelope
