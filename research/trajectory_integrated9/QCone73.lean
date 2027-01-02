import BoxVertices73
import DirectionalCone
namespace QCone73
open DirectionalCone DirectionalDAG JetBound28
open RationalVertices73 PolytopeVertices73 BoxVertices73
open scoped RealInnerProductSpace BigOperators
noncomputable section

inductive QLin where
 | zero
 | coord (i : Nat)
 | plus (a b : QLin)
 | smul (a : ℚ) (b : QLin)

def QLin.cast : QLin→Lin
 | .zero=>.zero
 | .coord i=>.coord i
 | .plus a b=>.plus a.cast b.cast
 | .smul a b=>.smul a b.cast

def row {d : Nat} : QLin→Fin d→ℚ
 | .zero,_=>0
 | .coord i,j=>if j.val=i then 1 else 0
 | .plus a b,j=>row a j+row b j
 | .smul a b,j=>a*row b j

def extend {d : Nat} (v : RationalVertices73.Vec d) : V := fun i=>if h:i<d then v ⟨i,h⟩ else 0

theorem row_eval {d : Nat} (q : QLin) (x : RationalVertices73.Vec d) :
 q.cast.eval (extend x) = ⟪realVec (row q),x⟫ := by
 rw [EuclideanSpace.inner_eq_star_dotProduct]
 change q.cast.eval (extend x) = ∑ j : Fin d, x j * (row q j:ℝ)
 induction q with
 | zero=>simp [QLin.cast,Lin.eval,row]
 | coord i=>
   by_cases hi:i<d
   · let k : Fin d:=⟨i,hi⟩
     rw [QLin.cast,Lin.eval,extend,dif_pos hi]
     rw [Finset.sum_eq_single k]
     · simp [row,k]
     · intro j hj hne
       have e : j.val≠i:=fun eq=>hne (Fin.ext eq)
       simp [row,e]
     · simp
   · simp only [QLin.cast,Lin.eval,extend,dif_neg hi]
     symm;apply Finset.sum_eq_zero;intro j hj
     have e : j.val≠i:=fun h=>hi (h ▸ j.isLt)
     simp [row,e]
 | plus a b ha hb=>
   simp only [QLin.cast,Lin.eval,ha,hb,row,Rat.cast_add,mul_add,Finset.sum_add_distrib]
 | smul a b hb=>
   simp only [QLin.cast,Lin.eval,hb,row,Rat.cast_mul,Finset.mul_sum]
   apply Finset.sum_congr rfl;intro j hj;ring

structure QSign where
 q : QLin
 positive : Bool

def QSign.cast (s : QSign) : Inequality := ⟨s.q.cast,s.positive⟩

structure QPiece where
 forms : JetBound28.Vec QLin
 signs : List QSign

def QPiece.cast (p : QPiece) : Piece := ⟨fun i=>(p.forms i).cast,p.signs.map QSign.cast⟩
def QPiece.add (b : QPiece) (l : QLin) : QPiece := ⟨push l b.forms,b.signs⟩
def QPiece.withSign (b : QPiece) (l : QLin) (s : QSign) : QPiece := ⟨push l b.forms,s::b.signs⟩

theorem add_cast (b : QPiece) (l : QLin) : (b.add l).cast=b.cast.add l.cast := by
 cases b with
 | mk f s =>
   unfold QPiece.add QPiece.cast Piece.add
   congr
   funext i;cases i <;> rfl

theorem sign_cast (b : QPiece) (l : QLin) (s : QSign) :
 (b.withSign l s).cast=b.cast.withSign l.cast s.cast := by
 cases b with
 | mk f ss =>
   unfold QPiece.withSign QPiece.cast Piece.withSign
   congr
   funext i;cases i <;> rfl

def castOp : Op ℚ→Op ℝ
 | .lit c=>.lit c
 | .plus i j=>.plus i j
 | .times i j=>.times i j
 | .gate i=>.gate i

def qstep (s : JetBound28.Vec ℚ) : Op ℚ→ℚ
 | .lit c=>c
 | .plus i j=>s i+s j
 | .times i j=>s i*s j
 | .gate i=>max (s i) 0

def qChoices (s : JetBound28.Vec ℚ) (b : QPiece) : Op ℚ→List QPiece
 | .lit _=>[b.add .zero]
 | .plus i j=>[b.add (.plus (b.forms i) (b.forms j))]
 | .times i j=>[b.add (.plus (.smul (s j) (b.forms i)) (.smul (s i) (b.forms j)))]
 | .gate i=>if 0<s i then [b.add (b.forms i)] else if s i<0 then [b.add .zero]
      else [b.withSign (b.forms i) ⟨b.forms i,true⟩,b.withSign .zero ⟨b.forms i,false⟩]

theorem qstep_cast (R : ℝ) (s : JetBound28.Vec ℚ) (t : JetBound28.Vec Dir)
 (ok:∀i,(s i:ℝ)=(t i).center) (o:Op ℚ) :
 (qstep s o:ℝ)=(evalDir R t (castOp o)).center := by
 cases o with
 | lit c=>rfl
 | plus i j=>simp [qstep,castOp,evalDir,DirectionalDAG.add,ok]
 | times i j=>simp [qstep,castOp,evalDir,DirectionalDAG.mul,ok]
 | gate i=>simp [qstep,castOp,evalDir,DirectionalDAG.gate,DirectionalDAG.pos,Rat.cast_max,ok]

theorem choices_cast (s : JetBound28.Vec ℚ) (t : JetBound28.Vec Dir) (b : QPiece)
 (ok : ∀i,(s i:ℝ)=(t i).center) (o : Op ℚ) :
 (qChoices s b o).map QPiece.cast = choices t b.cast (castOp o) := by
 cases o with
 | lit c=>simp [qChoices,castOp,choices,add_cast,QLin.cast]
 | plus i j=>simp only [qChoices,castOp,choices,List.map_cons,List.map_nil,add_cast,QLin.cast];rfl
 | times i j=>simp only [qChoices,castOp,choices,List.map_cons,List.map_nil,add_cast,QLin.cast,ok];rfl
 | gate i=>
   have pos : 0<s i ↔ 0<(t i).center := by rw [←ok i];exact Rat.cast_pos.symm
   have neg : s i<0 ↔ (t i).center<0 := by rw [←ok i];exact Rat.cast_lt_zero.symm
   simp only [qChoices,castOp,choices,pos,neg]
   split
   · simp only [List.map_cons,List.map_nil,add_cast];rfl
   · split
     · simp only [List.map_cons,List.map_nil,add_cast,QLin.cast]
     · simp only [List.map_cons,List.map_nil,sign_cast,QLin.cast];rfl

def qEnumerate : List (Op ℚ)→JetBound28.Vec ℚ→List QPiece→List QPiece
 | [],_,bs=>bs
 | o::os,s,bs=>qEnumerate os (push (qstep s o) s) (bs.flatMap fun b=>qChoices s b o)

theorem enumerate_cast (R : ℝ) (ops : List (Op ℚ)) (s : JetBound28.Vec ℚ) (t : JetBound28.Vec Dir) (bs : List QPiece)
 (ok : ∀i,(s i:ℝ)=(t i).center) :
 (qEnumerate ops s bs).map QPiece.cast =
 DirectionalCone.enumerate R (ops.map castOp) t (bs.map QPiece.cast) := by
 induction ops generalizing s t bs with
 | nil=>rfl
 | cons o os ih=>
   rw [qEnumerate,List.map_cons,DirectionalCone.enumerate,ih]
   · congr 1
     simp only [List.map_flatMap,List.flatMap_map,Function.comp_def,choices_cast _ _ _ ok]
   · intro i;cases i with
     | zero=>exact qstep_cast R s t ok o
     | succ i=>exact ok i

def qCover (u : JetBound28.Vec ℚ) (ops : List (Op ℚ)) : List QPiece :=
 qEnumerate ops u [⟨QLin.coord,[]⟩]

theorem cover_cast (R : ℝ) (u : JetBound28.Vec ℚ) (ops : List (Op ℚ)) :
 (qCover u ops).map QPiece.cast =
 DirectionalCone.cover R (fun i=>(u i:ℝ)) (ops.map castOp) := by
 rw [qCover,DirectionalCone.cover,enumerate_cast]
 · rfl
 · intro i;rfl

def signedRows {d : Nat} (b : QPiece) (i : Fin b.signs.length) : Fin d→ℚ :=
 fun j=>let s:=b.signs.get i; if s.positive then -row s.q j else row s.q j

theorem sign_row {d : Nat} (s : QSign) (x : RationalVertices73.Vec d) :
 s.cast.holds (extend x) ↔
 ⟪realVec (fun j=>if s.positive then -row s.q j else row s.q j),x⟫ ≤ 0 := by
 obtain ⟨q,p⟩:=s
 cases p
 · simp only [QSign.cast,Inequality.holds,Bool.false_eq_true,if_false]
   rw [row_eval]
 · simp only [QSign.cast,Inequality.holds,if_true]
   rw [row_eval]
   have e : realVec (fun j : Fin d=> -row q j) = -realVec (row q) := by ext j;simp [realVec]
   rw [e,inner_neg_left,neg_nonpos]

theorem piece_box {d : Nat} (b : QPiece) (x : RationalVertices73.Vec d) :
 x∈boxFeasible (signedRows b) (fun _=>0) ↔
 b.cast.holds (extend x) ∧ ∀i, |x i|≤1 := by
 rw [box_iff]
 constructor
 · rintro ⟨h,bx⟩
   refine ⟨?_,bx⟩
   intro c hc
   obtain ⟨q,hq,eq⟩:=List.mem_map.mp hc
   obtain ⟨i,hi⟩:=List.mem_iff_get.mp hq
   subst c
   rw [←hi]
   exact (sign_row _ x).mpr (by simpa [signedRows] using h i)
 · rintro ⟨h,bx⟩
   refine ⟨?_,bx⟩
   intro i
   have e:=h (b.signs.get i).cast (List.mem_map.mpr ⟨_,List.get_mem _ _,rfl⟩)
   exact by simpa [signedRows] using (sign_row _ x).mp e

-- For every actual rational branch, a single rational output-difference row suffices.
-- A supplied rational linear row is tested by actual finite vertex enumeration.
theorem branch_failure {d : Nat} (b : QPiece) (i : Nat) (J : QLin) :
 (∃x : RationalVertices73.Vec d,b.cast.holds (extend x) ∧ (∀j,|x j|≤1) ∧
   (b.forms i).cast.eval (extend x) ≠ J.cast.eval (extend x)) ↔
 (∃v∈RationalVertices73.enumerate (boxA (signedRows b)) (boxB (d:=d) (fun _=>0)),
   validRat (boxA (signedRows b)) (boxB (d:=d) (fun _=>0)) v ∧
   (b.forms i).cast.eval (extend (realVec v)) ≠ J.cast.eval (extend (realVec v))) := by
 let l : RationalVertices73.Vec d→L[ℝ]ℝ := innerSL ℝ (realVec (row (b.forms i))) - innerSL ℝ (realVec (row J))
 have he : ∀x, l x ≠ 0 ↔ (b.forms i).cast.eval (extend x) ≠ J.cast.eval (extend x) := by
   intro x;change ⟪realVec (row (b.forms i)),x⟫ - ⟪realVec (row J),x⟫ ≠ 0 ↔ _
   rw [←row_eval,←row_eval,sub_ne_zero]
 constructor
 · rintro ⟨x,h,hb,ne⟩
   obtain ⟨v,hv,valid,hn⟩:=(rational_failure_iff (signedRows b) l).mp ⟨x,(piece_box b x).mpr ⟨h,hb⟩,(he x).mpr ne⟩
   exact ⟨v,hv,valid,(he _).mp hn⟩
 · rintro ⟨v,hv,valid,ne⟩
   obtain ⟨x,hx,hn⟩:=(rational_failure_iff (signedRows b) l).mpr ⟨v,hv,valid,(he _).mpr ne⟩
   obtain ⟨h,hb⟩:=(piece_box b x).mp hx
   exact ⟨x,h,hb,(he _).mp hn⟩

end
end QCone73
