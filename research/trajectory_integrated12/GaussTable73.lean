import RationalGauss73
namespace GaussTable73
open VertexTable73 RationalGauss73 RationalVertices73 AllowedCone73 DAGWitness73 QCone73
open scoped BigOperators RealInnerProductSpace
noncomputable section

-- The finite row-index equivalence records the actual enumeration order;
-- callers can supply an explicit array-order equivalence. Changing it does
-- not change the mathematical feasibility decision or certificate validity.
def rows {ι:Type} [Fintype ι] {d n m:Nat} (u:JetBound28.Vec ℚ) (ops:List (JetBound28.Op ℚ))
 (cones:Fin n→ι→Fin d→ℚ) (i:Nat) (order:Fin m≃TableIndex ι d n u ops):Fin m→Row d :=
 fun j=>⟨tableRow u ops cones (order j),tableY u ops cones i (order j)⟩

def solveTable {ι:Type} [Fintype ι] {d n m:Nat} (u:JetBound28.Vec ℚ) (ops:List (JetBound28.Op ℚ))
 (cones:Fin n→ι→Fin d→ℚ) (i:Nat) (order:Fin m≃TableIndex ι d n u ops):Result m d :=
 solve m d (rows u ops cones i order)

theorem rational_map_row {d:Nat} (L:(Fin d→ℚ)→ₗ[ℚ]ℚ) (v:Fin d→ℚ) :
 (∑ j,v j*L (Pi.single j 1))=L v := by
 have e:(∑ j:Fin d,v j • (Pi.single j 1:Fin d→ℚ))=v:=by
   ext i
   simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   rw [Finset.sum_eq_single i]
   · simp
   · intro j hj ne;simp [Ne.symm ne]
   · simp
 have p:=congrArg L e
 rw [map_sum] at p
 simpa only [map_smul,smul_eq_mul] using p

theorem solveTable_fit {ι:Type} [Fintype ι] {d n m:Nat} (R:ℝ) (u:JetBound28.Vec ℚ)
 (ops:List (JetBound28.Op ℚ)) (cones:Fin n→ι→Fin d→ℚ) (i:Nat) (hr:0<R)
 (order:Fin m≃TableIndex ι d n u ops) (x:Fin d→ℚ) (e:solveTable u ops cones i order=.fit x):
 ∀h,(∃k,allowed (cones k) h)→graphTang R u ops i (extend h)=innerSL ℝ (realVec x) h := by
 unfold solveTable at e
 have g:=solve_good m d (rows u ops cones i order)
 rw [e] at g
 have h : ∀j:TableIndex ι d n u ops,innerSL ℝ (realVec x) (realVec (tableRow u ops cones j))=(tableY u ops cones i j:ℝ):=by
   intro j
   have p:=g (order.symm j)
   unfold dot rows at p
   rw [Equiv.apply_symm_apply] at p
   rw [innerSL_apply_apply,real_inner_rat]
   have eq:(∑ k,x k*tableRow u ops cones j k)=tableY u ops cones i j:=by simpa only [mul_comm] using p
   rw [eq]
 exact (table_real_fit_iff R u ops cones i hr (innerSL ℝ (realVec x))).mpr h

theorem solveTable_conflict {ι:Type} [Fintype ι] {d n m:Nat} (R:ℝ) (u:JetBound28.Vec ℚ)
 (ops:List (JetBound28.Op ℚ)) (cones:Fin n→ι→Fin d→ℚ) (i:Nat) (hr:0<R)
 (order:Fin m≃TableIndex ι d n u ops) (l:Fin m→ℚ) (e:solveTable u ops cones i order=.conflict l):
 (∀j,∑ k,l k*tableRow u ops cones (order k) j=0) ∧
 (∑ k,l k*tableY u ops cones i (order k))≠0 ∧
 ¬∃L:RationalVertices73.Vec d→L[ℝ]ℝ,∀h,(∃k,allowed (cones k) h)→graphTang R u ops i (extend h)=L h := by
 unfold solveTable at e
 have g:=solve_good m d (rows u ops cones i order)
 rw [e] at g
 refine ⟨g.1,g.2,?_⟩
 intro fit
 obtain ⟨Lq,fitq⟩:=(actual_rational_fit_iff R u ops cones i hr).mp fit
 apply conflict_excludes_fit _ l g
 refine ⟨fun j=>Lq (Pi.single j 1),?_⟩
 intro j;unfold dot rows
 rw [rational_map_row,fitq]

-- The actual algorithm returns an admissible shared map or a finite
-- contradiction in the original rational coordinates, never an ambiguous no-result.
theorem solveTable_exact {ι:Type} [Fintype ι] {d n m:Nat} (R:ℝ) (u:JetBound28.Vec ℚ)
 (ops:List (JetBound28.Op ℚ)) (cones:Fin n→ι→Fin d→ℚ) (i:Nat) (hr:0<R)
 (order:Fin m≃TableIndex ι d n u ops):
 (∃L:RationalVertices73.Vec d→L[ℝ]ℝ,∀h,(∃k,allowed (cones k) h)→graphTang R u ops i (extend h)=L h) ↔
 ∃x,solveTable u ops cones i order=.fit x := by
 cases e:solveTable u ops cones i order with
 | fit x=>
   exact ⟨fun _=>⟨x,rfl⟩,fun _=>⟨innerSL ℝ (realVec x),solveTable_fit R u ops cones i hr order x e⟩⟩
 | conflict l=>
   have bad:=(solveTable_conflict R u ops cones i hr order l e).2.2
   constructor
   · intro h;exact False.elim (bad h)
   · rintro ⟨x,h⟩;cases h

-- A certificate from this actual ordered table gives a lower bound against
-- *any real L*, not merely against rational guessed row coefficients.
theorem conflict_real_lower {ι:Type} [Fintype ι] {d n m:Nat} (R:ℝ) (u:JetBound28.Vec ℚ)
 (ops:List (JetBound28.Op ℚ)) (cones:Fin n→ι→Fin d→ℚ) (i:Nat) (hr:0<R)
 (order:Fin m≃TableIndex ι d n u ops) (l:Fin m→ℚ) (out:solveTable u ops cones i order=.conflict l)
 (L:RationalVertices73.Vec d→L[ℝ]ℝ) (M:ℝ)
 (err:∀j, |graphTang R u ops i (extend (realVec (tableRow u ops cones (order j))))-L (realVec (tableRow u ops cones (order j)))|≤M) :
 |((∑ j,l j*tableY u ops cones i (order j):ℚ):ℝ)| ≤(∑ j,|(l j:ℝ)|)*M := by
 have h:=(solveTable_conflict R u ops cones i hr order l out).1
 have z : (∑ j,l j • tableRow u ops cones (order j))=0:=by
   funext j;simpa [Finset.sum_apply,Pi.smul_apply,smul_eq_mul] using h j
 have zR :=congrArg realVec z
 rw [realVec_sum] at zR
 have z0 : realVec (0:Fin d→ℚ)=(0:RationalVertices73.Vec d):=by ext j;simp [realVec]
 rw [z0] at zR
 have zL:=congrArg L zR
 rw [map_sum,map_zero] at zL
 simp only [map_smul,smul_eq_mul] at zL
 let g := fun j:Fin m=>graphTang R u ops i (extend (realVec (tableRow u ops cones (order j))))
 let f := fun j:Fin m=>L (realVec (tableRow u ops cones (order j)))
 have e : ((∑ j,l j*tableY u ops cones i (order j):ℚ):ℝ)=∑ j,(l j:ℝ)*(g j-f j) := by
   simp only [Rat.cast_sum,Rat.cast_mul,actual_tableY R u ops cones i]
   change (∑ j,(l j:ℝ)*g j)=∑ j,(l j:ℝ)*(g j-f j)
   simp only [mul_sub,Finset.sum_sub_distrib,f,zL,sub_zero]
 rw [e]
 calc
  _≤∑ j,|(l j:ℝ)*(g j-f j)|:=Finset.abs_sum_le_sum_abs _ _
  _≤∑ j,|(l j:ℝ)| * M:=by apply Finset.sum_le_sum;intro j hj;rw [abs_mul];exact mul_le_mul_of_nonneg_left (err j) (abs_nonneg _)
  _=_:=by rw [Finset.sum_mul]

end
end GaussTable73
