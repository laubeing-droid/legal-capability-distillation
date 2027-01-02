import Mathlib.Analysis.Convex.KreinMilman
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
namespace PolytopeVertices73
open Set Submodule
open scoped RealInnerProductSpace
noncomputable section
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
 [FiniteDimensional ℝ E]

def feasible (a : ι→E) (b : ι→ℝ) : Set E := {x | ∀ i, ⟪a i,x⟫ ≤b i}
def normals (a : ι→E) (b : ι→ℝ) (x : E) : Set E := {u | ∃ i, ⟪a i,x⟫ =b i ∧ a i=u}
def activeSpan (a : ι→E) (b : ι→ℝ) (x : E) : Submodule ℝ E := span ℝ (normals a b x)

theorem feasible_closed (a : ι→E) (b : ι→ℝ) : IsClosed (feasible a b) := by
 have e : feasible a b = ⋂ i, {x | ⟪a i,x⟫ ≤b i} := by ext x;simp [feasible]
 rw [e];apply isClosed_iInter;intro i;exact isClosed_le (continuous_const.inner continuous_id) continuous_const

private theorem positive_common (f : ι→ℝ) (h : ∀ i,0 < f i) : ∃ t : ℝ,0 < t ∧ ∀ i,t≤f i := by
 classical
 let s : Finset ℝ := insert 1 (Finset.univ.image f)
 have sn : s.Nonempty := ⟨1,by simp [s]⟩
 let t:=s.min' sn
 have tp : 0<t := by
   have m : t∈s:=Finset.min'_mem _ _
   simp only [s,Finset.mem_insert,Finset.mem_image,Finset.mem_univ,true_and] at m
   rcases m with h1|⟨i,e⟩
   · rw [h1];norm_num
   · rw [←e];exact h i
 exact ⟨t,tp,fun i=>Finset.min'_le _ _ (by simp [s])⟩

-- A nonzero direction orthogonal to every active row permits both sufficiently small signed moves.
theorem inactive_slack (a : ι→E) (b : ι→ℝ) (x w : E) (hx : x∈feasible a b)
 (ann : ∀ i, ⟪a i,x⟫ =b i → ⟪a i,w⟫ =0) :
 ∃ t : ℝ,0 < t ∧ x-t•w∈feasible a b ∧ x+t•w∈feasible a b := by
 let d (i:ι) : ℝ := if ⟪a i,x⟫ =b i then 1 else (b i-⟪a i,x⟫ )/(abs ⟪a i,w⟫ + 1)
 have pos : ∀ i,0 < d i := by
   intro i;unfold d;split
   · norm_num
   · have h:=hx i;exact div_pos (sub_pos.mpr (lt_of_le_of_ne h ‹_›)) (by positivity)
 obtain ⟨t,ht,le⟩:=positive_common d pos
 have sides : ∀ i, ⟪a i,x⟫ -t*⟪a i,w⟫ ≤b i ∧ ⟪a i,x⟫ +t*⟪a i,w⟫ ≤b i := by
   intro i;by_cases e:⟪a i,x⟫ =b i
   · rw [ann i e,mul_zero,e];simp
   · have l:=le i;unfold d at l;rw [if_neg e] at l
     have q: t*(abs ⟪a i,w⟫ + 1)≤b i-⟪a i,x⟫ :=(le_div_iff₀ (by positivity)).mp l
     have q1:=mul_le_mul_of_nonneg_left (le_abs_self ⟪a i,w⟫ ) ht.le
     have q2:=mul_le_mul_of_nonneg_left (neg_le_abs ⟪a i,w⟫ ) ht.le
     constructor <;> linarith
 refine ⟨t,ht,?_,?_⟩
 · intro i;rw [inner_sub_right,real_inner_smul_right];exact (sides i).1
 · intro i;rw [inner_add_right,real_inner_smul_right];exact (sides i).2

theorem extreme_active_full (a : ι→E) (b : ι→ℝ) (x : E) (hx : x∈(feasible a b).extremePoints ℝ) :
 activeSpan a b x=⊤ := by
 by_contra h
 have orth : (activeSpan a b x)ᗮ≠⊥ := fun e=>h ((Submodule.orthogonal_eq_bot_iff).mp e)
 obtain ⟨w,hw,h0⟩:=(Submodule.ne_bot_iff _).mp orth
 have ann : ∀ i,⟪a i,x⟫ =b i → ⟪a i,w⟫ =0 := by
   intro i hi
   exact Submodule.inner_right_of_mem_orthogonal (subset_span (show a i∈normals a b x from ⟨i,hi,rfl⟩)) hw
 obtain ⟨t,ht,hl,hr⟩:=inactive_slack a b x w hx.1 ann
 have eq := hx.2 hl hr (mem_openSegment_sub_add (𝕜:=ℝ) x (t•w))
 have z : t•w=0:=by rw [sub_eq_self] at eq;exact eq
 exact h0 ((smul_eq_zero.mp z).resolve_left ht.ne')

-- A linear objective always has a full-active-span maximizer on a nonempty compact feasible set.
theorem maximum_full_active (a : ι→E) (b : ι→ℝ) (l : E→L[ℝ]ℝ)
 (hc : IsCompact (feasible a b)) (hn : (feasible a b).Nonempty) :
 ∃ x∈feasible a b, (∀ y∈feasible a b,l y≤l x) ∧ activeSpan a b x=⊤ := by
 obtain ⟨z,hz,hm⟩:=hc.exists_isMaxOn hn l.continuous.continuousOn
 let face : Set E := {x∈feasible a b | ∀ y∈feasible a b,l y≤l x}
 have hface : IsExposed ℝ (feasible a b) face := fun _=>⟨l,rfl⟩
 have fc : IsCompact face := hface.isCompact hc
 have fn : face.Nonempty := ⟨z,hz,hm⟩
 obtain ⟨x,hx⟩:=fc.extremePoints_nonempty fn
 have xp : x∈(feasible a b).extremePoints ℝ:=hface.isExtreme.extremePoints_subset_extremePoints hx
 exact ⟨x,hx.1.1,hx.1.2,extreme_active_full a b x xp⟩

-- Full active span determines a vertex by the equalities, even for lower-dimensional feasible sets.
theorem unique_active_solution (a : ι→E) (b : ι→ℝ) (x y : E)
 (full : activeSpan a b x=⊤) (same : ∀i,⟪a i,x⟫ =b i → ⟪a i,y⟫ =b i) : y=x := by
 have w : y-x∈(activeSpan a b x)ᗮ := by
   unfold activeSpan;rw [Submodule.mem_orthogonal]
   intro u hu
   induction hu using Submodule.span_induction with
   | mem u m=>obtain ⟨i,hi,rfl⟩:=m;rw [inner_sub_right,same i hi,hi,sub_self]
   | zero=>simp
   | add u v hu hv h1 h2=>simp [inner_add_left,h1,h2]
   | smul r u hu h=>simp [real_inner_smul_left,h]
 rw [full,Submodule.top_orthogonal_eq_bot,Submodule.mem_bot] at w
 exact sub_eq_zero.mp w

-- Consequently checking all full-active solutions suffices for every linear objective,
-- including zero-dimensional and constrained faces. No global enumeration of all points.
theorem all_vertices_control (a : ι→E) (b : ι→ℝ) (l : E→L[ℝ]ℝ) (M : ℝ)
 (hc : IsCompact (feasible a b)) (hn : (feasible a b).Nonempty)
 (checked : ∀x∈feasible a b, activeSpan a b x=⊤ → l x≤M) :
 ∀ y∈feasible a b,l y≤M := by
 obtain ⟨x,hx,max,full⟩:=maximum_full_active a b l hc hn
 intro y hy;exact (max y hy).trans (checked x hx full)

end
end PolytopeVertices73
