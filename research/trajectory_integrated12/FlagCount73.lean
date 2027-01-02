import CombinationVertices73
namespace FlagCount73
open QCone73 JetBound28
open scoped BigOperators
noncomputable section

def mark (s:JetBound28.Vec ℚ):Op ℚ→Nat
 | .gate i=>if s i=0 then 1 else 0
 | _=>0
def zeroGates : List (Op ℚ)→JetBound28.Vec ℚ→Nat
 | [],_=>0
 | o::os,s=>mark s o+zeroGates os (push (qstep s o) s)

theorem choices_count (s:JetBound28.Vec ℚ) (b:QPiece) (o:Op ℚ) :
 (qChoices s b o).length=2^mark s o := by
 cases o with
 | lit c=>rfl
 | plus i j=>rfl
 | times i j=>rfl
 | gate i=>
   obtain h|h|h:=lt_trichotomy (s i) 0
   · simp [qChoices,mark,h,not_lt.mpr h.le,ne_of_lt h]
   · simp [qChoices,mark,h]
   · simp [qChoices,mark,h,ne_of_gt h]

theorem choice_sign_count (s:JetBound28.Vec ℚ) (b:QPiece) (o:Op ℚ) (p:QPiece) (hm:p∈qChoices s b o):
 p.signs.length=b.signs.length+mark s o := by
 cases o with
 | lit c=>simp [qChoices] at hm;subst p;rfl
 | plus i j=>simp [qChoices] at hm;subst p;rfl
 | times i j=>simp [qChoices] at hm;subst p;rfl
 | gate i=>
   obtain h|h|h:=lt_trichotomy (s i) 0
   · simp [qChoices,h,not_lt.mpr h.le] at hm;subst p;simp [mark,ne_of_lt h,QPiece.add]
   · simp [qChoices,h] at hm;rcases hm with rfl|rfl <;> simp [mark,h,QPiece.withSign]
   · simp [qChoices,h] at hm;subst p;simp [mark,ne_of_gt h,QPiece.add]

theorem iteration_count (ops:List (Op ℚ)) (s:JetBound28.Vec ℚ) (bs:List QPiece) :
 (qEnumerate ops s bs).length=bs.length*2^zeroGates ops s := by
 induction ops generalizing s bs with
 | nil=>simp [qEnumerate,zeroGates]
 | cons o os ih=>
   have eq : (bs.flatMap fun b=>qChoices s b o).length=bs.length*2^mark s o:=by
     induction bs with
     | nil=>simp
     | cons b bs ihb=>simp [List.flatMap_cons,choices_count,ihb,Nat.succ_mul,Nat.add_comm]
   rw [qEnumerate,ih,eq,zeroGates,pow_add,Nat.mul_assoc]

theorem iteration_signs (ops:List (Op ℚ)) (s:JetBound28.Vec ℚ) (bs:List QPiece) (k:Nat)
 (hs:∀b∈bs,b.signs.length=k):
 ∀b∈qEnumerate ops s bs,b.signs.length=k+zeroGates ops s := by
 induction ops generalizing s bs k with
 | nil=>simpa [qEnumerate,zeroGates] using hs
 | cons o os ih=>
   intro b bm
   have e : ∀p∈bs.flatMap (fun b=>qChoices s b o),p.signs.length=k+mark s o:=by
     intro p pm;obtain ⟨q,qm,h⟩:=List.mem_flatMap.mp pm;rw [choice_sign_count s q o p h,hs q qm]
   have t:=ih (push (qstep s o) s) (bs.flatMap (fun b=>qChoices s b o)) (k+mark s o) e b bm
   simpa [zeroGates,Nat.add_assoc] using t

theorem actual_flags (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)):
 (qCover u ops).length=2^zeroGates ops u := by simp [qCover,iteration_count]

theorem actual_sign_rows (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) (b:QPiece) (hm:b∈qCover u ops):
 b.signs.length=zeroGates ops u := by
 have e : ∀b∈([⟨QLin.coord,[]⟩]:List QPiece),b.signs.length=0:=by intro c hc;simp at hc;subst c;rfl
 simpa using iteration_signs ops u [⟨QLin.coord,[]⟩] 0 e b hm

theorem cardinal_rows {ι:Type} [Fintype ι] (d:Nat) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ))
 (b:QPiece) (hm:b∈qCover u ops):
 Fintype.card (Sum (Sum (Fin b.signs.length) ι) (Fin d×Bool))=zeroGates ops u+Fintype.card ι+2*d := by
 simp [Fintype.card_sum,Fintype.card_prod,actual_sign_rows u ops b hm,Nat.mul_comm]

-- Number of candidate solves when taking actual d-subsets of each row type.
-- The row type is the same size in every actual flag, even for empty/low-dimensional faces.
theorem per_flag_solve_count {ι:Type} [Fintype ι] (d:Nat) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ))
 (b:QPiece) (hm:b∈qCover u ops):
 (Finset.univ.powersetCard d : Finset (Finset (Sum (Sum (Fin b.signs.length) ι) (Fin d×Bool)))).card =
 (zeroGates ops u+Fintype.card ι+2*d).choose d := by
 rw [Finset.card_powersetCard,Finset.card_univ,cardinal_rows d u ops b hm]

theorem actual_total_solve_count {ι:Type} [Fintype ι] (d n:Nat) (u:JetBound28.Vec ℚ) (ops:List (Op ℚ)) :
 n*((qCover u ops).map (fun b=>(Finset.univ.powersetCard d : Finset (Finset (Sum (Sum (Fin b.signs.length) ι) (Fin d×Bool)))).card)).sum =
 n*2^zeroGates ops u*(zeroGates ops u+Fintype.card ι+2*d).choose d := by
 let c:=(zeroGates ops u+Fintype.card ι+2*d).choose d
 have e : ∀b∈qCover u ops,(Finset.univ.powersetCard d : Finset (Finset (Sum (Sum (Fin b.signs.length) ι) (Fin d×Bool)))).card=c:=by
   intro b bm;exact per_flag_solve_count d u ops b bm
 have g : ((qCover u ops).map (fun b=>(Finset.univ.powersetCard d : Finset (Finset (Sum (Sum (Fin b.signs.length) ι) (Fin d×Bool)))).card)).sum = (qCover u ops).length*c := by
   generalize qCover u ops=bs at e ⊢
   induction bs with
   | nil=>simp
   | cons b bs ih=>
     rw [List.map_cons,List.sum_cons,List.length_cons,e b (by simp),ih (fun p h=>e p (List.mem_cons_of_mem _ h)),Nat.succ_mul]
     omega
 rw [g,actual_flags,Nat.mul_assoc]

end
end FlagCount73
