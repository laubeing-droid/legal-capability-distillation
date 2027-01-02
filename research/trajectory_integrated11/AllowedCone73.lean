import AxisCandidate73
namespace AllowedCone73
open QCone73 DirectionalCone DirectionalDAG DAGWitness73 JetBound28 RationalVertices73 PolytopeVertices73 BoxVertices73
open scoped RealInnerProductSpace BigOperators
noncomputable section

def allowed {ι : Type} {d:Nat} (a:ι→Fin d→ℚ) (x:RationalVertices73.Vec d) : Prop :=
 ∀ j,⟪realVec (a j),x⟫ ≤ 0

def joinedRows {ι:Type} {d:Nat} (b:QPiece) (a:ι→Fin d→ℚ) :
 Sum (Fin b.signs.length) ι→Fin d→ℚ
 | .inl i=>signedRows b i
 | .inr i=>a i

theorem joinedBox {ι:Type} {d:Nat} (b:QPiece) (a:ι→Fin d→ℚ) (x:RationalVertices73.Vec d) :
 x∈boxFeasible (joinedRows b a) (fun _=>0) ↔
 b.cast.holds (extend x) ∧ allowed a x ∧ ∀i,|x i|≤1 := by
 rw [box_iff]
 constructor
 · rintro ⟨h,bx⟩
   have hh:x∈boxFeasible (signedRows b) (fun _=>0):=(piece_box b x).mpr ⟨by
     intro c hc
     obtain ⟨q,hq,e⟩:=List.mem_map.mp hc
     obtain ⟨i,hi⟩:=List.mem_iff_get.mp hq
     subst c;rw [←hi]
     have t:=h (.inl i)
     exact (sign_row _ x).mpr (by simpa [joinedRows,signedRows] using t),bx⟩
   exact ⟨((piece_box b x).mp hh).1,by intro i;simpa [joinedRows] using h (.inr i),bx⟩
 · rintro ⟨h,ha,bx⟩
   have hf: x∈feasible (fun i=>realVec (signedRows b i)) (fun _=>((0:ℚ):ℝ)):=
     (box_iff (signedRows b) (fun _=>0) x).mp ((piece_box b x).mpr ⟨h,bx⟩) |>.1
   refine ⟨?_,bx⟩
   intro i;cases i with
   | inl i=>exact hf i
   | inr i=>simpa [joinedRows] using ha i

theorem allowed_scale {ι:Type} {d:Nat} (a:ι→Fin d→ℚ) (x:RationalVertices73.Vec d) (t:ℝ)
 (ht:0≤t) (h:allowed a x) : allowed a (t•x) := by
 intro i;rw [real_inner_smul_right];exact mul_nonpos_of_nonneg_of_nonpos ht (h i)

-- Independently supplied allowed cone inequalities are part of every actual
-- branch's feasibility constraints. The objective map can be any real L;
-- the extremal witness therefore does not assume a rational L in advance.
theorem allowed_box_failure {ι:Type} [Fintype ι] {d:Nat} (R:ℝ) (u:JetBound28.Vec ℚ)
 (ops:List (Op ℚ)) (i:Nat) (a:ι→Fin d→ℚ) (L:RationalVertices73.Vec d→L[ℝ]ℝ) :
 (∃x:RationalVertices73.Vec d, allowed a x ∧ (∀j,|x j|≤1) ∧ graphTang R u ops i (extend x)≠L x) ↔
 ∃b∈qCover u ops, ∃v∈RationalVertices73.enumerate (boxA (joinedRows b a)) (boxB (d:=d) (fun _=>0)),
 validRat (boxA (joinedRows b a)) (boxB (d:=d) (fun _=>0)) v ∧
 graphTang R u ops i (extend (realVec v)) ≠ L (realVec v) := by
 constructor
 · rintro ⟨x,ax,bx,ne⟩
   obtain ⟨b,bm,bh⟩:=actual_piece_cover R u ops (extend x)
   let l : RationalVertices73.Vec d→L[ℝ]ℝ:=innerSL ℝ (realVec (row (b.forms i))) - L
   have he : ∀y,b.cast.holds (extend y) → (l y≠0 ↔ graphTang R u ops i (extend y)≠L y) := by
     intro y hy
     have e:=actual_piece_tangent R u ops b bm i (extend y) hy
     change ⟪realVec (row (b.forms i)),y⟫ - L y ≠0 ↔ _
     rw [←row_eval,e,sub_ne_zero]
   obtain ⟨v,vm,valid,vn⟩:=(rational_failure_iff (joinedRows b a) l).mp
     ⟨x,(joinedBox b a x).mpr ⟨bh,ax,bx⟩,(he x bh).mpr ne⟩
   have hx : realVec v∈boxFeasible (joinedRows b a) (fun _=>0):=(rational_feasible_iff _ _ _).mp valid
   have vb:=(joinedBox b a (realVec v)).mp hx |>.1
   exact ⟨b,bm,v,vm,valid,(he _ vb).mp vn⟩
 · rintro ⟨b,bm,v,vm,valid,ne⟩
   have hx : realVec v∈boxFeasible (joinedRows b a) (fun _=>0):=(rational_feasible_iff _ _ _).mp valid
   obtain ⟨_,ax,bx⟩:=(joinedBox b a (realVec v)).mp hx
   exact ⟨realVec v,ax,bx,ne⟩

-- Correct for every cone or finite union, using the SAME map L; illegal axes
-- need not be in the allowed domain and are not used to force its coefficients.
theorem allowed_global_iff {ι:Type} [Fintype ι] {d:Nat} (R:ℝ) (u:JetBound28.Vec ℚ)
 (ops:List (Op ℚ)) (i:Nat) (a:ι→Fin d→ℚ) (L:RationalVertices73.Vec d→L[ℝ]ℝ) (hr:0<R) :
 (∀x,allowed a x → graphTang R u ops i (extend x)=L x) ↔
 (∀b∈qCover u ops, ∀v∈RationalVertices73.enumerate (boxA (joinedRows b a)) (boxB (d:=d) (fun _=>0)),
 validRat (boxA (joinedRows b a)) (boxB (d:=d) (fun _=>0)) v →
 graphTang R u ops i (extend (realVec v))=L (realVec v)) := by
 constructor
 · intro h b bm v vm valid
   have hx : realVec v∈boxFeasible (joinedRows b a) (fun _=>0):=(rational_feasible_iff _ _ _).mp valid
   exact h _ ((joinedBox b a (realVec v)).mp hx).2.1
 · intro hv x ax
   let k:ℝ:=(d:ℝ)+‖x‖+1
   have kp:0<k:=by unfold k;positivity
   let y:RationalVertices73.Vec d:=k⁻¹•x
   have ay:allowed a y:=allowed_scale a x _ (inv_nonneg.mpr kp.le) ax
   have bx:∀j,|y j|≤1:=by
     intro j;have h:‖x j‖≤‖x‖:=PiLp.norm_apply_le x j
     change |k⁻¹*x j|≤1
     rw [abs_mul,abs_inv,abs_of_pos kp,inv_mul_eq_div,div_le_iff₀ kp]
     have le:‖x‖≤k:=by unfold k;linarith [show (0:ℝ)≤d by positivity]
     simpa only [Real.norm_eq_abs,one_mul] using h.trans le
   have e:graphTang R u ops i (extend y)=L y:=by
     by_contra ne
     obtain ⟨b,bm,v,vm,valid,n⟩:=(allowed_box_failure R u ops i a L).mp ⟨y,ay,bx,ne⟩
     exact n (hv b bm v vm valid)
   have hs:extend y=scale k⁻¹ (extend x):=by funext j;unfold y extend scale;by_cases h:j<d <;> simp [h]
   have hom:homogeneous (graphTang R u ops i):=by
     have g:=uniform_direction R 0 (fun j=>(u j:ℝ)) (fun _=>0) (ops.map castOp) le_rfl hr.le (by intro j;simp) i
     exact g.hom
   rw [hs,hom _ _ (inv_nonneg.mpr kp.le)] at e
   change k⁻¹*graphTang R u ops i (extend x)=L (k⁻¹•x) at e
   rw [map_smul,smul_eq_mul] at e
   exact mul_left_cancel₀ (inv_ne_zero kp.ne') e

theorem allowed_union_iff {κ ι:Type} [Fintype ι] {d:Nat} (R:ℝ) (u:JetBound28.Vec ℚ)
 (ops:List (Op ℚ)) (i:Nat) (cones:κ→ι→Fin d→ℚ) (L:RationalVertices73.Vec d→L[ℝ]ℝ) (hr:0<R) :
 (∀x,(∃k,allowed (cones k) x)→graphTang R u ops i (extend x)=L x) ↔
 (∀k,∀b∈qCover u ops, ∀v∈RationalVertices73.enumerate (boxA (joinedRows b (cones k))) (boxB (d:=d) (fun _=>0)),
 validRat (boxA (joinedRows b (cones k))) (boxB (d:=d) (fun _=>0)) v →
 graphTang R u ops i (extend (realVec v))=L (realVec v)) := by
 constructor
 · intro h k;exact (allowed_global_iff R u ops i (cones k) L hr).mp (fun x hx=>h x ⟨k,hx⟩)
 · rintro h x ⟨k,hx⟩
   exact (allowed_global_iff R u ops i (cones k) L hr).mpr (h k) x hx

end
end AllowedCone73
