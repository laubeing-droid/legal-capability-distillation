import QCone73
namespace DAGWitness73
open QCone73 DirectionalCone DirectionalDAG JetBound28
open RationalVertices73 PolytopeVertices73 BoxVertices73
open scoped RealInnerProductSpace BigOperators
noncomputable section

def graphTang (R:ℝ) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (i:Nat) (h:V) : ℝ :=
 (certificate R (fun j=>(u j:ℝ)) (ops.map castOp) i).tangent h

theorem actual_piece_member (R:ℝ) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (b:QPiece) (bm:b∈qCover u ops) :
 b.cast∈DirectionalCone.cover R (fun j=>(u j:ℝ)) (ops.map castOp) := by
 rw [←cover_cast];exact List.mem_map.mpr ⟨b,bm,rfl⟩

theorem actual_piece_tangent (R:ℝ) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (b:QPiece) (bm:b∈qCover u ops)
 (i:Nat) (h:V) (bh:b.cast.holds h) :
 (b.forms i).cast.eval h = graphTang R u ops i h :=
 closed_cover_correct R (fun j=>(u j:ℝ)) (ops.map castOp) b.cast (actual_piece_member R u ops b bm) h bh i

theorem actual_piece_cover (R:ℝ) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (h:V) :
 ∃ b∈qCover u ops,b.cast.holds h := by
 obtain ⟨p,pm,hp⟩:=closed_cover_total R (fun j=>(u j:ℝ)) (ops.map castOp) h
 rw [←cover_cast] at pm
 obtain ⟨b,bm,eq⟩:=List.mem_map.mp pm
 exact ⟨b,bm,eq ▸ hp⟩

-- Full rational common-flag algorithm, connected to the original real DAG, not a free LP.
theorem real_direction_finite_witness {d:Nat} (R:ℝ) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ))
 (i:Nat) (J:QLin) :
 (∃x : RationalVertices73.Vec d, (∀j,|x j|≤1) ∧ graphTang R u ops i (extend x) ≠ J.cast.eval (extend x)) ↔
 ∃b∈qCover u ops, ∃ v∈RationalVertices73.enumerate (boxA (signedRows b)) (boxB (d:=d) (fun _=>0)),
   validRat (boxA (signedRows b)) (boxB (d:=d) (fun _=>0)) v ∧
   graphTang R u ops i (extend (realVec v)) ≠ J.cast.eval (extend (realVec v)) := by
 constructor
 · rintro ⟨x,bx,ne⟩
   obtain ⟨b,bm,bh⟩:=actual_piece_cover R u ops (extend x)
   have e:=actual_piece_tangent R u ops b bm i (extend x) bh
   obtain ⟨v,vm,valid,hn⟩:=(branch_failure b i J).mp ⟨x,bh,bx,by simpa only [e] using ne⟩
   have fv : realVec v∈boxFeasible (signedRows b) (fun _=>0):=(rational_feasible_iff _ _ _).mp valid
   have vh:=(piece_box b (realVec v)).mp fv |>.1
   have ve:=actual_piece_tangent R u ops b bm i (extend (realVec v)) vh
   exact ⟨b,bm,v,vm,valid,by simpa only [ve] using hn⟩
 · rintro ⟨b,bm,v,vm,valid,hn⟩
   have fv : realVec v∈boxFeasible (signedRows b) (fun _=>0):=(rational_feasible_iff _ _ _).mp valid
   exact ⟨realVec v,(piece_box b (realVec v)).mp fv |>.2,hn⟩

-- Positive homogeneity transports the finite unit-box result to all finite directions.
theorem real_direction_global_valid {d:Nat} (R:ℝ) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ))
 (i:Nat) (J:QLin) (hr:0<R) :
 (∀b∈qCover u ops, ∀v∈RationalVertices73.enumerate (boxA (signedRows b)) (boxB (d:=d) (fun _=>0)),
   validRat (boxA (signedRows b)) (boxB (d:=d) (fun _=>0)) v →
   graphTang R u ops i (extend (realVec v)) = J.cast.eval (extend (realVec v))) ↔
 ∀x : RationalVertices73.Vec d, graphTang R u ops i (extend x) = J.cast.eval (extend x) := by
 constructor
 · intro hv x
   let k : ℝ := (d:ℝ)+‖x‖+1
   have kp : 0<k:=by unfold k; positivity
   let y : RationalVertices73.Vec d := k⁻¹ • x
   have bx : ∀j, |y j|≤1:=by
     intro j
     have h : ‖x j‖≤‖x‖:=PiLp.norm_apply_le x j
     change |k⁻¹*x j|≤1
     rw [abs_mul,abs_inv,abs_of_pos kp]
     rw [inv_mul_eq_div,div_le_iff₀ kp]
     have le : ‖x‖≤k:=by unfold k; linarith [show (0:ℝ)≤d by positivity]
     simpa only [Real.norm_eq_abs,one_mul] using h.trans le
   have e : graphTang R u ops i (extend y)=J.cast.eval (extend y) := by
     by_contra ne
     obtain ⟨b,bm,v,vm,valid,hn⟩:=(real_direction_finite_witness R u ops i J).mp ⟨y,bx,ne⟩
     exact hn (hv b bm v vm valid)
   have hscale : extend y=scale k⁻¹ (extend x):=by
     funext j;unfold y extend scale;by_cases h : j<d <;> simp [h]
   have hom : homogeneous (graphTang R u ops i):=by
     have g:=uniform_direction R 0 (fun j=>(u j:ℝ)) (fun _=>0) (ops.map castOp) le_rfl hr.le (by intro j;simp) i
     exact g.hom
   rw [hscale,hom _ _ (inv_nonneg.mpr kp.le),lin_scale] at e
   exact mul_left_cancel₀ (inv_ne_zero kp.ne') e
 · intro h b bm v vm valid;exact h _

end
end DAGWitness73
