import MeasureEnvelope
open MeasureTheory ProbabilityTheory Set Filter
namespace MeasureExamples
open MeasureEnvelope
variable {Ω I : Type} [MeasurableSpace Ω] [MeasurableSpace I]

/-- The reverse bound is valid for a restricted admissible family only if
the chosen atoms are available (or with a separately proved approximation). -/
theorem restricted_family_reverse [MeasurableSingletonClass Ω]
    (S : Set Ω) (f : Ω→ℝ) (i₀ : I) (A : Kernel I Ω→Prop)
    (hdir : ∀ ω∈S,A (Kernel.const I (Measure.dirac ω))) (l u : ℝ) :
    (∀ ω∈S,l≤f ω∧f ω≤u) ↔
    (∀ κ : Kernel I Ω,A κ → LegalKernel S f κ → ∀ i,l≤(∫ ω,f ω ∂κ i)∧(∫ ω,f ω ∂κ i)≤u) := by
  constructor
  · intro h κ _ hk i
    exact kernel_bounds S f κ hk l u h i
  · intro h ω hw
    have hz := h (Kernel.const I (Measure.dirac ω)) (hdir ω hw) (dirac_legal (I:=I) S f ω hw) i₀
    simpa [Kernel.const_apply,integral_dirac] using hz

/-- Legal underlying worlds include 0 and 1, but the chosen probability
law may ignore 1. Its essential upper end is 0, legal point supremum is 1. -/
theorem ess_not_legal_sup :
    essSup (fun x : ℝ=>x) (Measure.dirac (0:ℝ))=0 ∧
    sSup ((fun x : ℝ=>x) '' ({0,1}:Set ℝ))=1 := by
  constructor
  · have he : (fun x : ℝ=>x) =ᵐ[Measure.dirac (0:ℝ)] (fun _=>0) := by
      change ∀ᵐ x ∂Measure.dirac (0:ℝ),x=0
      rw [ae_dirac_iff]
      exact measurableSet_singleton _
    rw [essSup_congr_ae he]
    exact essSup_const 0 (by simp)
  · have he : (fun x : ℝ=>x) '' ({0,1}:Set ℝ)={0,1} := by simp
    rw [he]
    simp

end MeasureExamples
