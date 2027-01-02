import RationalConsistency73
namespace VertexTable73
open QCone73 AllowedCone73 AxisCandidate73 DAGWitness73 DirectionalDAG RationalVertices73 RationalConsistency73 BoxVertices73 JetBound28
open scoped BigOperators RealInnerProductSpace
noncomputable section

def branch (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (b:Fin (qCover u ops).length):QPiece := (qCover u ops).get b

abbrev PickType (ι:Type) (d:Nat) (b:QPiece):Type:=Fin d→Sum (Sum (Fin b.signs.length) ι) (Fin d×Bool)
abbrev TableIndex (ι:Type) (d n:Nat) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)):Type:=
 Σ k:Fin n, Σ b:Fin (qCover u ops).length, PickType ι d (branch u ops b)

def tableRow {ι:Type} [Fintype ι] {d n:Nat} (u:JetBound28.Vec ℚ) (ops:List (Op ℚ))
 (cones:Fin n→ι→Fin d→ℚ) (j:TableIndex ι d n u ops):Fin d→ℚ :=
 let a:=joinedRows (branch u ops j.2.1) (cones j.1)
 (candidate (boxA a) (boxB (d:=d) (fun _=>0)) j.2.2).getD 0

def qExtend {d:Nat} (v:Fin d→ℚ):JetBound28.Vec ℚ:=fun i=>if h:i<d then v ⟨i,h⟩ else 0

def tableY {ι:Type} [Fintype ι] {d n:Nat} (u:JetBound28.Vec ℚ) (ops:List (Op ℚ))
 (cones:Fin n→ι→Fin d→ℚ) (i:Nat) (j:TableIndex ι d n u ops):ℚ :=
 qTangent u (qExtend (tableRow u ops cones j)) ops i

theorem qExtend_exact {d:Nat} (v:Fin d→ℚ):
 (fun i=>(qExtend v i:ℝ))=extend (realVec v) := by
 funext i;unfold qExtend extend;by_cases h:i<d <;> simp [h,realVec]

theorem actual_tableY {ι:Type} [Fintype ι] {d n:Nat} (R:ℝ) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ))
 (cones:Fin n→ι→Fin d→ℚ) (i:Nat) (j:TableIndex ι d n u ops):
 (tableY u ops cones i j:ℝ)=graphTang R u ops i (extend (realVec (tableRow u ops cones j))) := by
 rw [tableY,qTangent_exact,qExtend_exact]

theorem candidate_valid {ι:Type} [Fintype ι] {d:Nat} (a:ι→Fin d→ℚ) (b:ι→ℚ) (p:Fin d→ι) (v:Fin d→ℚ)
 (h:candidate a b p=some v):validRat a b v := by
 unfold candidate at h
 split at h
 · contradiction
 · split at h
   · have eq:=Option.some.inj h;subst v
     exact (validRatB_exact _ _ _).mp ‹_›
   · contradiction

theorem actual_row_allowed {ι:Type} [Fintype ι] {d n:Nat} (u:JetBound28.Vec ℚ) (ops:List (Op ℚ))
 (cones:Fin n→ι→Fin d→ℚ) (j:TableIndex ι d n u ops) :
 allowed (cones j.1) (realVec (tableRow u ops cones j)) := by
 let a:=joinedRows (branch u ops j.2.1) (cones j.1)
 change allowed (cones j.1) (realVec ((candidate (boxA a) (boxB (d:=d) (fun _=>0)) j.2.2).getD 0))
 cases e:candidate (boxA a) (boxB (d:=d) (fun _=>0)) j.2.2 with
 | none=>
   rw [Option.getD_none]
   have z:realVec (0:Fin d→ℚ)=(0:RationalVertices73.Vec d):=by ext i;simp [realVec]
   rw [z];intro i;simp
 | some v=>
   rw [Option.getD_some]
   have valid:=candidate_valid _ _ _ _ e
   have hx : realVec v∈boxFeasible (joinedRows (branch u ops j.2.1) (cones j.1)) (fun _=>0):=(rational_feasible_iff _ _ _).mp valid
   exact ((joinedBox (branch u ops j.2.1) (cones j.1) (realVec v)).mp hx).2.1

-- All actual retained vertices occur in this explicit finite product of
-- cone, common flag and row-index tuples. Invalid tuples carry the legal zero.
theorem actual_vertex_in_table {ι:Type} [Fintype ι] {d n:Nat} (u:JetBound28.Vec ℚ) (ops:List (Op ℚ))
 (cones:Fin n→ι→Fin d→ℚ) (k:Fin n) (b:QPiece) (bm:b∈qCover u ops) (v:Fin d→ℚ)
 (vm:v∈RationalVertices73.enumerate (boxA (joinedRows b (cones k))) (boxB (d:=d) (fun _=>0))) :
 ∃j:TableIndex ι d n u ops,tableRow u ops cones j=v := by
 obtain ⟨bi,e⟩:=List.mem_iff_get.mp bm
 change branch u ops bi=b at e
 subst b
 obtain ⟨pick,_,hv⟩:= (Multiset.mem_filterMap _ _).mp vm
 let j:TableIndex ι d n u ops:=⟨k,bi,pick⟩
 refine ⟨j,?_⟩
 change (candidate (boxA (joinedRows (branch u ops bi) (cones k))) (boxB (d:=d) (fun _=>0)) pick).getD 0=v
 rw [hv,Option.getD_some]

theorem table_real_fit_iff {ι:Type} [Fintype ι] {d n:Nat} (R:ℝ) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ))
 (cones:Fin n→ι→Fin d→ℚ) (i:Nat) (hr:0<R) (L:RationalVertices73.Vec d→L[ℝ]ℝ) :
 (∀x,(∃k,allowed (cones k) x)→graphTang R u ops i (extend x)=L x) ↔
 ∀j:TableIndex ι d n u ops,L (realVec (tableRow u ops cones j))=(tableY u ops cones i j:ℝ) := by
 constructor
 · intro h j
   rw [actual_tableY]
   exact (h _ ⟨j.1,actual_row_allowed u ops cones j⟩).symm
 · intro h
   apply (allowed_union_iff R u ops i cones L hr).mpr
   intro k b bm v vm valid
   obtain ⟨j,e⟩:=actual_vertex_in_table u ops cones k b bm v vm
   have he:=h j
   rw [actual_tableY,e] at he
   exact he.symm

-- Explicit embedding of rational combinations into true real Euclidean space.
theorem realVec_sum {I:Type} [Fintype I] {d:Nat} (v:I→Fin d→ℚ) (l:I→ℚ) :
 realVec (∑ i,l i • v i) = ∑ i,(l i:ℝ) • realVec (v i) := by
 let E:=WithLp.linearEquiv 2 ℝ (Fin d→ℝ)
 apply E.injective
 rw [map_sum]
 ext j
 simp only [WithLp.linearEquiv_apply,Finset.sum_apply,realVec,PiLp.toLp_apply,PiLp.smul_apply,Pi.smul_apply,smul_eq_mul]
 push_cast
 rfl

theorem qMap_fit_real {d:Nat} (L:(Fin d→ℚ)→ₗ[ℚ]ℚ) (v:Fin d→ℚ) :
 innerSL ℝ (realVec (fun j=>L (Pi.single j 1))) (realVec v)=(L v:ℝ) := by
 rw [innerSL_apply_apply,real_inner_rat]
 have e : (∑ j:Fin d, v j • (Pi.single j 1:Fin d→ℚ))=v := by
   ext i
   simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
   rw [Finset.sum_eq_single i]
   · simp
   · intro j hj ne;simp [Pi.single_apply,Ne.symm ne]
   · simp
 have g:=congrArg L e
 rw [map_sum] at g
 simp only [map_smul,smul_eq_mul] at g
 have h : (∑ j:Fin d,L (Pi.single j 1)*v j)=L v:=by simpa only [mul_comm] using g
 rw [h]

-- Exact equivalence: any real common map exists iff a rational finite linear
-- system on THIS actual table is consistent. Finite indexes are real data.
theorem actual_rational_fit_iff {ι:Type} [Fintype ι] {d n:Nat} (R:ℝ) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ))
 (cones:Fin n→ι→Fin d→ℚ) (i:Nat) (hr:0<R) :
 (∃L:RationalVertices73.Vec d→L[ℝ]ℝ,∀x,(∃k,allowed (cones k) x)→graphTang R u ops i (extend x)=L x) ↔
 (∃L:(Fin d→ℚ)→ₗ[ℚ]ℚ,∀j:TableIndex ι d n u ops,L (tableRow u ops cones j)=tableY u ops cones i j) := by
 classical
 constructor
 · rintro ⟨L,h⟩
   have hrFit:∀j:TableIndex ι d n u ops,L (realVec (tableRow u ops cones j))=(tableY u ops cones i j:ℝ):=(table_real_fit_iff R u ops cones i hr L).mp h
   apply (finite_fit_iff (tableRow u ops cones) (tableY u ops cones i)).mpr
   intro l z
   have zr:=congrArg realVec z
   rw [realVec_sum] at zr
   have zero:realVec (0:Fin d→ℚ)=(0:RationalVertices73.Vec d):=by ext j;simp [realVec]
   rw [zero] at zr
   have e:=congrArg L zr
   rw [map_sum,map_zero] at e
   simp only [map_smul,smul_eq_mul,hrFit] at e
   have eq : ((∑ j,l j*tableY u ops cones i j:ℚ):ℝ)=0:=by push_cast;exact e
   apply Rat.cast_injective (α:=ℝ)
   rw [Rat.cast_zero]
   exact eq
 · rintro ⟨L,h⟩
   let M:RationalVertices73.Vec d→L[ℝ]ℝ:=innerSL ℝ (realVec (fun j=>L (Pi.single j 1)))
   refine ⟨M,(table_real_fit_iff R u ops cones i hr M).mpr ?_⟩
   intro j
   change innerSL ℝ (realVec (fun k=>L (Pi.single k 1))) (realVec (tableRow u ops cones j))=_
   rw [qMap_fit_real,h]

theorem actual_inconsistent_certificate {ι:Type} [Fintype ι] {d n:Nat} (R:ℝ) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ))
 (cones:Fin n→ι→Fin d→ℚ) (i:Nat) (hr:0<R) :
 (¬∃L:RationalVertices73.Vec d→L[ℝ]ℝ,∀x,(∃k,allowed (cones k) x)→graphTang R u ops i (extend x)=L x) ↔
 ∃ l:TableIndex ι d n u ops→ℚ,
   (∑ j,l j • tableRow u ops cones j)=0 ∧
   (∑ j,l j*tableY u ops cones i j)≠0 := by
 rw [actual_rational_fit_iff R u ops cones i hr,finite_inconsistent_iff]

end
end VertexTable73
