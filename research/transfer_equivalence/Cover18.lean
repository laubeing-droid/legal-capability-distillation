import Graph18

namespace Cover18
open Cell18 LegalAnonymizer.Spec.DistillationBound

-- A source interval on an entire continuous inverse image. It is checked
-- independently of the approximating code, not by sampling its output.
inductive Tree where
  | tile (ref : Int) (radius : Nat)
  | splitX (cut : Int) (a b : Tree)
  | splitY (cut : Int) (a b : Tree)

variable {X : Type} (m : Sem X) (g : Rule)

def Certified (src : Atom) : Tree → Box → Box → Prop
  | .tile z e, a,b => ∀ x y, a.covers (m.project x) → b.covers (m.project y) →
      iabs (m.project (m.atom src x y) - z) ≤ e
  | .splitX k p q,a,b =>
      Certified src p ⟨a.lo,k⟩ b ∧ Certified src q ⟨k+1,a.hi⟩ b
  | .splitY k p q,a,b =>
      Certified src p a ⟨b.lo,k⟩ ∧ Certified src q a ⟨k+1,b.hi⟩

def check : Tree → Box → Box → Bool
  | .tile z e, a,b => decide (
      (e:Int) + iabs (z - run a.lo b.lo g.code) +
        move a.mag b.mag (a.hi-a.lo) (b.hi-b.lo) g.code ≤ g.defect)
  | .splitX k p q,a,b => check p ⟨a.lo,k⟩ b && check q ⟨k+1,a.hi⟩ b
  | .splitY k p q,a,b => check p a ⟨b.lo,k⟩ && check q a ⟨k+1,b.hi⟩

private theorem corner (b : Box) (v : Int) (h : b.covers v) :
    iabs (b.lo-v) ≤ b.hi-b.lo ∧ iabs b.lo ≤ b.mag ∧ iabs v ≤ b.mag := by
  refine ⟨(iabs_le_iff _ _).mpr ?_, magnitude b _ ?_,magnitude _ _ h⟩
  · unfold Box.covers at h
    omega
  · unfold Box.covers at *
    omega

theorem tileBound (p : Tree) (a b : Box) (valid : Certified m g.src p a b)
    (go : check g p a b = true) (x y : X)
    (hx : a.covers (m.project x)) (hy : b.covers (m.project y)) :
    iabs (m.project (m.atom g.src x y) - run (m.project x) (m.project y) g.code) ≤
      g.defect := by
  induction p generalizing a b with
  | tile z e =>
    simp only [check,decide_eq_true_eq] at go
    simp only [Certified] at valid
    obtain ⟨x0,x1,_⟩ := corner _ _ hx
    obtain ⟨y0,_,y1⟩ := corner _ _ hy
    exact Int.le_trans (distillation_pointwise_triangle _ _ _ _ _
      (distillation_pointwise_triangle _ _ _ _ _ (valid x y hx hy) (Int.le_refl _))
      (changeBound _ _ _ _ _ _ _ _ _ x0 y0 x1 y1)) go
  | splitX k p q ih jh =>
    simp only [check,Bool.and_eq_true] at go
    rw [Certified] at valid
    by_cases h : m.project x ≤ k
    · exact ih _ _ valid.1 go.1 ⟨hx.1,h⟩ hy
    · exact jh _ _ valid.2 go.2 ⟨by dsimp; omega,hx.2⟩ hy
  | splitY k p q ih jh =>
    simp only [check,Bool.and_eq_true] at go
    rw [Certified] at valid
    by_cases h : m.project y ≤ k
    · exact ih _ _ valid.1 go.1 hx ⟨hy.1,h⟩
    · exact jh _ _ valid.2 go.2 hx ⟨by dsimp; omega,hy.2⟩

def Evidence (p : Graph18.Graph) :=
  ∀ n ∈ p, ∃ t, Certified m n.op.src t n.op.left n.op.right ∧
    check n.op t n.op.left n.op.right = true

theorem derive (p : Graph18.Graph) (h : Evidence m p) : Graph18.Valid m p := by
  intro n mem
  obtain ⟨t,valid,go⟩ := h n mem
  exact tileBound m n.op t _ _ valid go

end Cover18
