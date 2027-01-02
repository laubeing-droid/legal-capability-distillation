import RealMaskSoftmax366
namespace HardMaskEmbedding366
open RealMaskSoftmax366
noncomputable section
variable {α : Type*} [DecidableEq α]

def restrict (s : Finset α) (x : α → ℝ) : s → ℝ := fun i => x i

def hardP (s : Finset α) (x : α → ℝ) (i : α) : ℝ :=
  if h : i ∈ s then p (restrict s x) ⟨i,h⟩ else 0

theorem hard_active (s : Finset α) (x : α → ℝ) (i : s) :
    hardP s x i = p (restrict s x) i := by
  simp [hardP,i.property]

theorem hard_inactive (s : Finset α) (x : α → ℝ) (i : α) (h : i ∉ s) :
    hardP s x i = 0 := by simp [hardP,h]

theorem same_active_logits (s : Finset α) (x y : α → ℝ)
    (h : ∀ i ∈ s, x i=y i) : hardP s x = hardP s y := by
  have eq : restrict s x = restrict s y := by funext i; exact h i i.property
  funext i
  unfold hardP
  rw [eq]

theorem active_normalized_rank (s : Finset α) (x : α → ℝ) (hs : s.Nonempty) :
    letI : Nonempty s := ⟨hs.choose,hs.choose_spec⟩
    (∑ i : s, hardP s x i) = 1 ∧ (J (restrict s x)).rank = s.card-1 := by
  letI : Nonempty s := ⟨hs.choose,hs.choose_spec⟩
  constructor
  · simp only [hard_active]
    exact prob_sum _
  · simpa using active_rank (restrict s x)

theorem active_frechet (s : Finset α) (hs : s.Nonempty) (x : s → ℝ) :
    letI : Nonempty s := ⟨hs.choose,hs.choose_spec⟩
    HasFDerivAt (p : (s → ℝ) → s → ℝ) (D x) x := by
  letI : Nonempty s := ⟨hs.choose,hs.choose_spec⟩
  exact actual_frechet_derivative x
end
end HardMaskEmbedding366
