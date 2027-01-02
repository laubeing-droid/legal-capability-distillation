import PolytopeVertices73
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Ring
namespace RationalVertices73
open PolytopeVertices73
open Set Submodule
open scoped RealInnerProductSpace BigOperators Matrix
noncomputable section
variable {ι E : Type} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

theorem full_rows (a : ι→E) (b : ι→ℝ) (x : E) (full : activeSpan a b x=⊤) :
 ∃ pick : Fin (Module.finrank ℝ E)→ι,
 (∀i,⟪a (pick i),x⟫ = b (pick i)) ∧ span ℝ (range (a ∘ pick))=⊤ ∧ LinearIndependent ℝ (a ∘ pick) := by
 have h:=exists_fun_fin_finrank_span_eq ℝ (normals a b x)
 have hh : span ℝ (normals a b x)=⊤:=full
 rw [hh,finrank_top] at h
 obtain ⟨g,gm,gs,li⟩:=h
 let pick : Fin (Module.finrank ℝ E)→ι := fun i=>Classical.choose (gm i)
 have ps : ∀i,⟪a (pick i),x⟫ = b (pick i) ∧ a (pick i)=g i:=fun i=>Classical.choose_spec (gm i)
 have eq : a ∘ pick=g:=funext fun i=>(ps i).2
 exact ⟨pick,fun i=>(ps i).1,by rw [eq];exact gs,by rw [eq];exact li⟩

theorem selected_equal {n : ℕ} (a : ι→E) (pick : Fin n→ι) (x y : E)
 (s : span ℝ (range (a∘pick))=⊤) (same : ∀i,⟪a (pick i),x⟫ = ⟪a (pick i),y⟫ ) : x=y := by
 have w : x-y∈(span ℝ (range (a∘pick)))ᗮ := by
   rw [Submodule.mem_orthogonal]
   intro u hu
   induction hu using Submodule.span_induction with
   | mem u m=>obtain ⟨i,rfl⟩:=m;rw [inner_sub_right,show (a∘pick) i=a (pick i) from rfl,same i,sub_self]
   | zero=>simp
   | add u v hu hv h1 h2=>simp [inner_add_left,h1,h2]
   | smul r u hu h=>simp [real_inner_smul_left,h]
 rw [s,Submodule.top_orthogonal_eq_bot,Submodule.mem_bot] at w
 exact sub_eq_zero.mp w

abbrev Vec (d : ℕ) := EuclideanSpace ℝ (Fin d)
def realVec {d : ℕ} (x : Fin d→ℚ) : Vec d := WithLp.toLp 2 fun j=>(x j:ℝ)

def solve {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (b : Fin d→ℚ) : Option (Fin d→ℚ) :=
 if A.det=0 then none else some (A.det⁻¹ • Matrix.cramer A b)

theorem cramer_solution {d : ℕ} (A : Matrix (Fin d) (Fin d) ℚ) (b : Fin d→ℚ) (h : A.det≠0) :
 ∃ x,solve A b=some x ∧ A *ᵥ x=b := by
 refine ⟨A.det⁻¹ • Matrix.cramer A b,by simp [solve,h],?_⟩
 rw [Matrix.mulVec_smul,Matrix.mulVec_cramer,smul_smul,inv_mul_cancel₀ h,one_smul]

def matrix {d : ℕ} (a : ι→Fin d→ℚ) (pick : Fin d→ι) : Matrix (Fin d) (Fin d) ℚ := fun i j=>a (pick i) j

theorem det_nonzero_of_real_rows {d : ℕ} (a : ι→Fin d→ℚ) (pick : Fin d→ι)
 (li : LinearIndependent ℝ ((fun i=>realVec (a i))∘pick)) : (matrix a pick).det≠0 := by
 let mR := (matrix a pick).map (Rat.castHom ℝ)
 let e := WithLp.linearEquiv 2 ℝ (Fin d→ℝ)
 have l := li.map' e.toLinearMap (LinearMap.ker_eq_bot.mpr e.injective)
 have lr : LinearIndependent ℝ mR.row := by
   convert l using 1 <;> rfl
 have u : IsUnit mR := Matrix.linearIndependent_rows_iff_isUnit.mp lr
 have n : mR.det≠0 := ((Matrix.isUnit_iff_isUnit_det _).mp u).ne_zero
 intro h;apply n
 have castEq : ((matrix a pick).det:ℝ)=mR.det:=(Rat.castHom ℝ).map_det (matrix a pick)
 rw [←castEq,h,Rat.cast_zero]

theorem real_inner_rat {d : ℕ} (x y : Fin d→ℚ) :
 ⟪realVec x,realVec y⟫ = ((∑ j, x j*y j : ℚ):ℝ) := by
 rw [EuclideanSpace.inner_eq_star_dotProduct]
 simp [realVec,dotProduct,mul_comm]

def validRat {d : ℕ} (a : ι→Fin d→ℚ) (b : ι→ℚ) (v : Fin d→ℚ) : Prop := ∀ i, (∑ j,a i j*v j)≤b i

theorem rational_feasible_iff {d : ℕ} (a : ι→Fin d→ℚ) (b : ι→ℚ) (v : Fin d→ℚ) :
 validRat a b v ↔ realVec v ∈ feasible (fun i=>realVec (a i)) (fun i=>(b i:ℝ)) := by
 unfold validRat feasible
 simp only [mem_setOf_eq,real_inner_rat,Rat.cast_le]

def validRatB {d : ℕ} (a : ι→Fin d→ℚ) (b : ι→ℚ) (v : Fin d→ℚ) : Bool := decide (∀ i : ι, (∑ j,a i j*v j)≤b i)

theorem validRatB_exact {d : ℕ} (a : ι→Fin d→ℚ) (b : ι→ℚ) (v : Fin d→ℚ) : validRatB a b v=true ↔ validRat a b v := by simp [validRatB,validRat]

def candidate {d : ℕ} (a : ι→Fin d→ℚ) (b : ι→ℚ) (p : Fin d→ι) : Option (Fin d→ℚ) :=
 match solve (matrix a p) (fun i=>b (p i)) with
 | none=>none
 | some v=>if validRatB a b v then some v else none

def enumerate {d : ℕ} (a : ι→Fin d→ℚ) (b : ι→ℚ) : Multiset (Fin d→ℚ) :=
 Finset.univ.val.filterMap (candidate a b)

theorem actual_finite_vertices {d : ℕ} (a : ι→Fin d→ℚ) (b : ι→ℚ) (l : Vec d→L[ℝ]ℝ)
 (hc : IsCompact (feasible (fun i=>realVec (a i)) (fun i=>(b i:ℝ))))
 (hn : (feasible (fun i=>realVec (a i)) (fun i=>(b i:ℝ))).Nonempty) :
 ∃ v∈enumerate a b, validRat a b v ∧
  ∀ x∈feasible (fun i=>realVec (a i)) (fun i=>(b i:ℝ)),l x≤l (realVec v) := by
 let ar : ι→Vec d:=fun i=>realVec (a i)
 let br : ι→ℝ:=fun i=>(b i:ℝ)
 obtain ⟨x,hx,max,full⟩:=maximum_full_active ar br l hc hn
 have h:=full_rows ar br x full
 rw [finrank_euclideanSpace_fin] at h
 obtain ⟨pick,active,spanFull,li⟩:=h
 have nz:=det_nonzero_of_real_rows a pick li
 obtain ⟨v,sv,sol⟩:=cramer_solution (matrix a pick) (fun i=>b (pick i)) nz
 have same : ∀i,⟪ar (pick i),x⟫ = ⟪ar (pick i),realVec v⟫ := by
   intro i
   rw [active i]
   change (b (pick i):ℝ)=⟪realVec (a (pick i)),realVec v⟫
   rw [real_inner_rat]
   have e:=congrFun sol i
   change (∑ j,a (pick i) j*v j)=b (pick i) at e
   rw [e]
 have eq : x=realVec v:=selected_equal ar pick x (realVec v) spanFull same
 have valid : validRat a b v:=(rational_feasible_iff a b v).mpr (eq ▸ hx)
 refine ⟨v,?_,valid,?_⟩
 · apply (Multiset.mem_filterMap _ _).mpr
   exact ⟨pick,by simp [enumerate],by simp [candidate,sv,(validRatB_exact a b v).mpr valid]⟩
 · intro y hy;exact eq ▸ max y hy

end
end RationalVertices73
