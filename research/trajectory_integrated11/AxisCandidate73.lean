import DAGWitness73
namespace AxisCandidate73
open QCone73 DirectionalCone DirectionalDAG DAGWitness73 JetBound28
open RationalVertices73
open scoped RealInnerProductSpace BigOperators
noncomputable section

def qstepDir (s:JetBound28.Vec (ℚ×ℚ)) : Op ℚ→ℚ×ℚ
 | .lit a=> (a,0)
 | .plus i j=> ((s i).1+(s j).1,(s i).2+(s j).2)
 | .times i j=> ((s i).1*(s j).1,(s j).1*(s i).2+(s i).1*(s j).2)
 | .gate i=> (max (s i).1 0,if 0<(s i).1 then (s i).2 else if (s i).1<0 then 0 else max (s i).2 0)

theorem qstepDir_exact (R:ℝ) (s:JetBound28.Vec (ℚ×ℚ)) (t:JetBound28.Vec Dir) (h:V)
 (ok:∀i,((s i).1:ℝ)=(t i).center ∧ ((s i).2:ℝ)=(t i).tangent h) (o:Op ℚ) :
 ((qstepDir s o).1:ℝ)=(evalDir R t (castOp o)).center ∧
 ((qstepDir s o).2:ℝ)=(evalDir R t (castOp o)).tangent h := by
 cases o with
 | lit a=>simp [qstepDir,castOp,evalDir,DirectionalDAG.lit]
 | plus i j=>simp [qstepDir,castOp,evalDir,DirectionalDAG.add,(ok i).1,(ok j).1,(ok i).2,(ok j).2]
 | times i j=>simp [qstepDir,castOp,evalDir,DirectionalDAG.mul,(ok i).1,(ok j).1,(ok i).2,(ok j).2]
 | gate i=>
   have pos : 0<(s i).1 ↔ 0<(t i).center:=by rw [←(ok i).1];exact Rat.cast_pos.symm
   have neg : (s i).1<0 ↔ (t i).center<0:=by rw [←(ok i).1];exact Rat.cast_lt_zero.symm
   simp only [qstepDir,castOp,evalDir,DirectionalDAG.gate,Rat.cast_max,Rat.cast_zero,(ok i).1,DirectionalDAG.pos,true_and]
   by_cases hp:0<(t i).center
   · rw [if_pos (pos.mpr hp),if_pos hp];exact (ok i).2
   · by_cases hn:(t i).center<0
     · rw [if_neg (by rwa [pos]),if_neg hp,if_pos (neg.mpr hn),if_pos hn,Rat.cast_zero]
     · rw [if_neg (by rwa [pos]),if_neg hp,if_neg (by rwa [neg]),if_neg hn,Rat.cast_max,Rat.cast_zero,(ok i).2]

theorem qRun_exact (R:ℝ) (ops:List (Op ℚ)) (s:JetBound28.Vec (ℚ×ℚ)) (t:JetBound28.Vec Dir) (h:V)
 (ok:∀i,((s i).1:ℝ)=(t i).center ∧ ((s i).2:ℝ)=(t i).tangent h) :
 ∀i,((run qstepDir ops s i).1:ℝ)=(run (evalDir R) (ops.map castOp) t i).center ∧
 ((run qstepDir ops s i).2:ℝ)=(run (evalDir R) (ops.map castOp) t i).tangent h := by
 induction ops generalizing s t with
 | nil=>exact ok
 | cons o os ih=>
   apply ih
   intro i
   cases i with
   | zero=>exact qstepDir_exact R s t h ok o
   | succ i=>exact ok i

def qTangent (u h:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (i:Nat):ℚ:=
 (run qstepDir ops (fun j=>(u j,h j)) i).2

theorem qTangent_exact (R:ℝ) (u h:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (i:Nat) :
 (qTangent u h ops i:ℝ)=graphTang R u ops i (fun j=>(h j:ℝ)) :=
 (qRun_exact R ops (fun j=>(u j,h j)) (DirectionalDAG.initial (fun j=>(u j:ℝ))) (fun j=>(h j:ℝ)) (fun _=>⟨rfl,rfl⟩) i).2

def qAxis {d:Nat} (i:Fin d) : JetBound28.Vec ℚ :=fun j=>if j=i.val then 1 else 0

theorem axis_exact {d:Nat} (i:Fin d) :
 extend (EuclideanSpace.single i (1:ℝ)) = (fun j=>(qAxis i j:ℝ)) := by
 funext j
 by_cases hj:j<d
 · by_cases hi:j=i.val
   · have eq: (⟨j,hj⟩:Fin d)=i:=Fin.ext hi
     simp [extend,qAxis,hj,hi,eq]
   · have eq: (⟨j,hj⟩:Fin d)≠i:=fun a=>hi (congrArg Fin.val a)
     simp [extend,qAxis,hj,hi,eq]
 · have hi:j≠i.val:=fun eq=>hj (eq ▸ i.isLt)
   simp [extend,qAxis,hj,hi]

def formOf {d:Nat} (r:Fin d→ℚ) : List (Fin d)→QLin
 | []=>.zero
 | i::xs=>.plus (.smul (r i) (.coord i.val)) (formOf r xs)

theorem row_form {d:Nat} (r:Fin d→ℚ) (xs:List (Fin d)) (nd:xs.Nodup) (j:Fin d) :
 row (formOf r xs) j=if j∈xs then r j else 0 := by
 induction xs with
 | nil=>simp [formOf,row]
 | cons i xs ih=>
   have ⟨notin,nd'⟩:=List.nodup_cons.mp nd
   rw [formOf,row,row,row,ih nd']
   by_cases e:j=i
   · subst j
     simp [notin]
   · have ne:j.val≠i.val:=fun x=>e (Fin.ext x)
     simp [ne,e]

def axisRow {d:Nat} (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (i:Nat) : Fin d→ℚ :=
 fun j=>qTangent u (qAxis j) ops i

def axisCandidate {d:Nat} (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (i:Nat):QLin :=
 formOf (axisRow (d:=d) u ops i) (List.finRange d)

theorem candidate_row {d:Nat} (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (i:Nat) (j:Fin d) :
 row (axisCandidate (d:=d) u ops i) j=axisRow u ops i j := by
 rw [axisCandidate,row_form _ _ (List.nodup_finRange d)]
 simp

def candidateMap {d:Nat} (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (i:Nat) :
 RationalVertices73.Vec d→L[ℝ]ℝ :=
 innerSL ℝ (realVec (axisRow u ops i))

theorem candidate_value {d:Nat} (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (i:Nat) (x:RationalVertices73.Vec d) :
 (axisCandidate (d:=d) u ops i).cast.eval (extend x)=candidateMap u ops i x := by
 rw [row_eval];unfold candidateMap
 have e:row (axisCandidate (d:=d) u ops i)=axisRow u ops i:=funext (candidate_row u ops i)
 rw [e];rfl

theorem candidate_axis {d:Nat} (R:ℝ) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (i:Nat) (j:Fin d) :
 candidateMap u ops i (EuclideanSpace.single j 1)=graphTang R u ops i (extend (EuclideanSpace.single j 1)) := by
 unfold candidateMap
 rw [innerSL_apply_apply,EuclideanSpace.inner_single_right,axis_exact]
 simp only [one_mul,RCLike.conj_to_real,realVec,PiLp.toLp_apply,axisRow]
 exact qTangent_exact R u (qAxis j) ops i

theorem only_possible_map {d:Nat} (R:ℝ) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (i:Nat) (L:RationalVertices73.Vec d→L[ℝ]ℝ)
 (h:∀x,graphTang R u ops i (extend x)=L x) : L=candidateMap u ops i := by
 apply ContinuousLinearMap.coe_injective
 apply (EuclideanSpace.basisFun (Fin d) ℝ).toBasis.ext
 intro j
 change L ((EuclideanSpace.basisFun (Fin d) ℝ) j)=candidateMap u ops i ((EuclideanSpace.basisFun (Fin d) ℝ) j)
 rw [EuclideanSpace.basisFun_apply,←h,candidate_axis]

-- This finite test decides existence of any common linear directional map in
-- the full finite-dimensional direction space. It is not only a test of an arbitrary J.
theorem exists_linear_iff_finite {d:Nat} (R:ℝ) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (i:Nat) (hr:0<R) :
 (∃L:RationalVertices73.Vec d→L[ℝ]ℝ,∀x,graphTang R u ops i (extend x)=L x) ↔
 (∀b∈qCover u ops, ∀v∈RationalVertices73.enumerate (BoxVertices73.boxA (signedRows b)) (BoxVertices73.boxB (d:=d) (fun _=>0)),
 validRat (BoxVertices73.boxA (signedRows b)) (BoxVertices73.boxB (d:=d) (fun _=>0)) v →
 graphTang R u ops i (extend (realVec v))=candidateMap u ops i (realVec v)) := by
 constructor
 · rintro ⟨L,h⟩ b bm v vm valid
   rw [←only_possible_map R u ops i L h]
   exact h _
 · intro h
   refine ⟨candidateMap u ops i,?_⟩
   have e := (real_direction_global_valid R u ops i (axisCandidate (d:=d) u ops i) hr).mp
     (by intro b bm v vm valid;rw [candidate_value];exact h b bm v vm valid)
   intro x;rw [←candidate_value];exact e x

end
end AxisCandidate73
