import Panel
import Pairwise
import Closure15

namespace Align
open Bridge Clocked Tickets Flow Walk EndToEnd LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {J Y K : Type} [DecidableEq J]
variable (d : Rig f J) (a : Slice f) (c : Window.Chart f)
variable {g : Panel.Registry f Y} {B E : Int} {q : Clocked.Task f Y K}
variable (qs : Points f) (init : Input f)

-- The tighter residual is checked on every projected input. Legacy
-- storage and both executed arithmetic lanes are still checked in full.
def differential (F : Int) :=
  c.rows.all fun z => Pairwise.check d z a.c.heads F

def Covered (g : Panel.Registry f Y) (q : Clocked.Task f Y K) (B E : Int) :=
  ∀ s, Reach q s → ∀ x, s x → Panel.Hit d a c g B E x

theorem liftBound (ver : Panel.verify d a c qs init B E = true)
    (good : Check d) (host : Panel.Host d a c q g) (law : OriginLaw q init)
    {F : Int} (fine : differential d a c F = true) :
    Covered d a c g q F E := by
  intro s rs x hx
  have prev := Panel.cover d a c ver good host law s rs x hx
  refine ⟨prev.stable,prev.live,prev.witness,prev.inside,prev.apart,?_⟩
  intro i
  obtain ⟨z,mem,_,eq,_⟩ := prev.witness
  obtain ⟨⟨tr,_,cost⟩,close⟩ := prev.result i
  refine ⟨⟨tr,?_,cost⟩,close⟩
  simp only [Panel.verify,Bool.and_eq_true,List.all_eq_true] at ver
  have tk := ver.1.2
  simp only [Tickets.check,Bool.and_eq_true] at tk
  have hd : full a = true := tk.1.1.2
  have valid := ver.2 z mem
  simp only [Panel.row,Bool.and_eq_true,List.all_eq_true] at valid
  have near := Pairwise.every d z a.c.heads F good.positive
    (fun j m => ((Validate.reflects d B z j).mp (valid.2 j m).1).valid)
    (List.all_eq_true.mp fine z mem) i (allHeads a hd i)
  simpa only [Bridge.score,ideal,expr,eq] using near

theorem separate (h : Covered d a c g q B E) (hd : full a = true)
    (enc : ∀ s, Reach q s → ∀ x, s x → q.encode s = x.1) :
    Shadow.Margin q (frozen a).c (Panel.index a c q) E := by
  intro s rs _
  obtain ⟨x,hx⟩ := inhabited q rs
  have pairs := (h s rs x hx).apart
  simp only [Panel.separate,List.all_eq_true,decide_eq_true_eq] at pairs
  have best := Shadow.optimal q (frozen a).c (Panel.index a c q) s
  cases e : Shadow.choose q (frozen a).c (Panel.index a c q) s with
  | none => rw [e] at best; exact Or.inl best
  | some i =>
    rw [e] at best
    refine Or.inr ⟨i,best.1,?_⟩
    intro j m ne
    have le := best.2 j m
    change Panel.value a (Panel.index a c q s) j ≤ Panel.value a (Panel.index a c q s) i at le
    change 2*E < Panel.value a (Panel.index a c q s) i - Panel.value a (Panel.index a c q s) j
    rw [Panel.index,enc s rs x hx] at le ⊢
    exact ((pairs i (allHeads a hd i) j (allHeads a hd j)).resolve_left ne).resolve_left
      (Int.not_lt.mpr le)

theorem close {A F e : Int} {cap : Nat}
    (h : Covered d a c g q F E)
    (enc : ∀ s, Reach q s → ∀ x, s x → q.encode s = x.1)
    (valid : Limits q cap e)
    (point : ∀ s, Reach q s → funds q s → ∀ x, s x → ∀ i,
      iabs (ideal d x.1 i - Flow.score q s i) ≤ A + radiusAt q s i) :
    Shadow.Close q (frozen a).c (Panel.index a c q) (a.c.noise+F+A+e) := by
  intro s rs hs i mem
  obtain ⟨x,hx⟩ := inhabited q rs
  obtain ⟨⟨_,first,_⟩,sample⟩ := (h s rs x hx).result i
  have legal := ((Flow.offered q s i).mp mem).2.2
  have bound := Int.le_trans (point s rs hs.2 x hx i)
    (Int.add_le_add (Int.le_refl A) (valid.accuracy s rs hs i legal))
  have two := distillation_pointwise_triangle _ _ _ _ _ first bound
  change iabs (Panel.value a (Panel.index a c q s) i - Flow.score q s i) ≤ _
  rw [Panel.index,enc s rs x hx]
  exact Int.le_trans (distillation_pointwise_triangle _ _ _ _ _ sample two) (by omega)

end Align
