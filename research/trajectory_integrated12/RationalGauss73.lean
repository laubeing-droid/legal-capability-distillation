import VertexTable73
namespace RationalGauss73
open scoped BigOperators

structure Row (d:Nat) where
 coeff : Fin d→ℚ
 rhs : ℚ

def dot {d:Nat} (r:Row d) (x:Fin d→ℚ):ℚ:=∑ j,r.coeff j*x j
def tail {d:Nat} (r:Row (d+1)):Row d:=⟨fun j=>r.coeff j.succ,r.rhs⟩
def ratio {d:Nat} (p r:Row (d+1)):ℚ:=r.coeff 0/p.coeff 0
def reduce {d:Nat} (p r:Row (d+1)):Row d:=
 ⟨fun j=>r.coeff j.succ-ratio p r*p.coeff j.succ,r.rhs-ratio p r*p.rhs⟩

def badRow {m:Nat} (rows:Fin m→Row 0):Option (Fin m):=
 (List.finRange m).find? (fun i=>decide ((rows i).rhs≠0))
def pivotRow {m d:Nat} (rows:Fin m→Row (d+1)):Option (Fin m):=
 (List.finRange m).find? (fun i=>decide ((rows i).coeff 0≠0))

def xHead {d:Nat} (p:Row (d+1)) (x:Fin d→ℚ):ℚ:=(p.rhs-dot (tail p) x)/p.coeff 0

def expand {m d:Nat} (rows:Fin m→Row (d+1)) (p:Fin m) (l:Fin m→ℚ):Fin m→ℚ:=
 fun i=>l i-(if i=p then ∑ j,l j*ratio (rows p) (rows j) else 0)

inductive Result (m d:Nat) where
 | fit (x:Fin d→ℚ)
 | conflict (l:Fin m→ℚ)

-- The dimensional recursion performs actual pivot search and exact rational
-- elimination; conflict weights are transported back to the original rows.
def solve (m:Nat): (d:Nat)→(Fin m→Row d)→Result m d
 | 0,rows=>match badRow rows with
   | none=>.fit (fun i=>Fin.elim0 i)
   | some i=>.conflict (Pi.single i 1)
 | d+1,rows=>match pivotRow rows with
   | none=>match solve m d (fun i=>tail (rows i)) with
      | .fit x=>.fit (Fin.cons 0 x)
      | .conflict l=>.conflict l
   | some p=>match solve m d (fun i=>reduce (rows p) (rows i)) with
      | .fit x=>.fit (Fin.cons (xHead (rows p) x) x)
      | .conflict l=>.conflict (expand rows p l)

def good {m d:Nat} (rows:Fin m→Row d):Result m d→Prop
 | .fit x=>∀ i,dot (rows i) x=(rows i).rhs
 | .conflict l=>(∀j,∑ i,l i*(rows i).coeff j=0) ∧ (∑ i,l i*(rows i).rhs)≠0

theorem pivot_positive_index {m d:Nat} (rows:Fin m→Row (d+1)) (p:Fin m) (e:pivotRow rows=some p):
 (rows p).coeff 0≠0 := by
 unfold pivotRow at e; simpa using List.find?_some e

theorem no_pivot_zero {m d:Nat} (rows:Fin m→Row (d+1)) (e:pivotRow rows=none):
 ∀i,(rows i).coeff 0=0 := by
 intro i
 unfold pivotRow at e
 have h:=(List.find?_eq_none.mp e) i (List.mem_finRange i)
 simpa using h

theorem dot_cons {d:Nat} (r:Row (d+1)) (a:ℚ) (x:Fin d→ℚ):
 dot r (Fin.cons a x)=r.coeff 0*a+dot (tail r) x := by
 rw [dot,Fin.sum_univ_succ]
 simp [tail,dot]

theorem dot_reduce {d:Nat} (p r:Row (d+1)) (x:Fin d→ℚ):
 dot (reduce p r) x=dot (tail r) x-ratio p r*dot (tail p) x := by
 unfold dot reduce tail
 simp only [sub_mul,mul_assoc,Finset.sum_sub_distrib,Finset.mul_sum]

theorem ratio_exact {d:Nat} (p r:Row (d+1)) (hp:p.coeff 0≠0):
 ratio p r*p.coeff 0=r.coeff 0 := by unfold ratio;exact div_mul_cancel₀ _ hp

theorem head_exact {d:Nat} (p:Row (d+1)) (x:Fin d→ℚ) (hp:p.coeff 0≠0):
 p.coeff 0*xHead p x+dot (tail p) x=p.rhs := by
 unfold xHead
 field_simp
 ring

theorem lift_fit {d:Nat} (p r:Row (d+1)) (x:Fin d→ℚ) (hp:p.coeff 0≠0)
 (h:dot (reduce p r) x=(reduce p r).rhs):
 dot r (Fin.cons (xHead p x) x)=r.rhs := by
 rw [dot_cons,←ratio_exact p r hp]
 rw [dot_reduce] at h
 change dot (tail r) x-ratio p r*dot (tail p) x=r.rhs-ratio p r*p.rhs at h
 have e:=head_exact p x hp
 linear_combination h+ratio p r*e

theorem expand_sum {m d:Nat} (rows:Fin m→Row (d+1)) (p:Fin m) (l f:Fin m→ℚ):
 (∑ i,expand rows p l i*f i) = ∑ i,l i*(f i-ratio (rows p) (rows i)*f p) := by
 unfold expand
 simp_rw [sub_mul,mul_sub,Finset.sum_sub_distrib]
 congr 1
 simp only [ite_mul,zero_mul,Finset.sum_ite_eq',Finset.mem_univ,if_true]
 rw [Finset.sum_mul]
 apply Finset.sum_congr rfl;intro i hi;ring

theorem lift_conflict {m d:Nat} (rows:Fin m→Row (d+1)) (p:Fin m) (l:Fin m→ℚ)
 (hp:(rows p).coeff 0≠0)
 (h:good (fun i=>reduce (rows p) (rows i)) (.conflict l)):
 good rows (.conflict (expand rows p l)) := by
 change (∀ j,∑ i,l i*(reduce (rows p) (rows i)).coeff j=0) ∧ (∑ i,l i*(reduce (rows p) (rows i)).rhs)≠0 at h
 change (∀ j,∑ i,expand rows p l i*(rows i).coeff j=0) ∧ (∑ i,expand rows p l i*(rows i).rhs)≠0
 constructor
 · intro j
   rw [expand_sum]
   refine Fin.cases ?_ (fun i=>?_) j
   · apply Finset.sum_eq_zero;intro i hi;rw [ratio_exact _ _ hp,sub_self,mul_zero]
   · exact h.1 i
 · rw [expand_sum];exact h.2

theorem solve_good (m d:Nat) (rows:Fin m→Row d):good rows (solve m d rows) := by
 induction d with
 | zero=>
   rw [solve]
   cases e:badRow rows with
   | none=>
     intro i
     unfold badRow at e
     have h:=(List.find?_eq_none.mp e) i (List.mem_finRange i)
     unfold dot
     simpa using (show (rows i).rhs=0 by simpa using h).symm
   | some i=>
     change (∀ j:Fin 0, _) ∧ _
     refine ⟨fun j=>Fin.elim0 j,?_⟩
     unfold badRow at e
     have h: (rows i).rhs≠0:=by simpa using List.find?_some e
     rw [Finset.sum_eq_single i]
     · simpa using h
     · intro j hj ne;simp [Pi.single_apply,ne]
     · simp
 | succ d ih=>
   rw [solve]
   cases e:pivotRow rows with
   | none=>
     have old:=ih (fun i=>tail (rows i))
     have hz:=no_pivot_zero rows e
     cases er:solve m d (fun i=>tail (rows i)) with
     | fit x=>
       rw [er] at old
       intro i;rw [dot_cons,hz i,zero_mul,zero_add];exact old i
     | conflict l=>
       rw [er] at old
       change (∀j,∑ i,l i*(rows i).coeff j=0) ∧ (∑ i,l i*(rows i).rhs)≠0
       refine ⟨fun j=>Fin.cases ?_ (fun j=>old.1 j) j,old.2⟩
       simp [hz]
   | some p=>
     have old:=ih (fun i=>reduce (rows p) (rows i))
     have hp:=pivot_positive_index rows p e
     cases er:solve m d (fun i=>reduce (rows p) (rows i)) with
     | fit x=>
       rw [er] at old
       simp only [er]
       intro i;exact lift_fit (rows p) (rows i) x hp (old i)
     | conflict l=>
       rw [er] at old
       simp only [er]
       exact lift_conflict rows p l hp old

theorem conflict_excludes_fit {m d:Nat} (rows:Fin m→Row d) (l:Fin m→ℚ)
 (h:good rows (.conflict l)) :
 ¬∃ x:Fin d→ℚ,∀i,dot (rows i) x=(rows i).rhs := by
 rintro ⟨x,hx⟩
 apply h.2
 have z : (∑ i,l i*(rows i).rhs)=∑ j,(∑ i,l i*(rows i).coeff j)*x j := by
   simp_rw [←hx,dot,Finset.mul_sum,Finset.sum_mul,mul_assoc]
   rw [Finset.sum_comm]
 rw [z]
 simp [h.1]

theorem solve_exact {m d:Nat} (rows:Fin m→Row d):
 (∃ x:Fin d→ℚ,∀i,dot (rows i) x=(rows i).rhs) ↔
 ∃ x,solve m d rows=.fit x := by
 have h:=solve_good m d rows
 cases e:solve m d rows with
 | fit x=>
   rw [e] at h
   exact ⟨fun _=>⟨x,rfl⟩,fun _=>⟨x,h⟩⟩
 | conflict l=>
   rw [e] at h
   simp [conflict_excludes_fit rows l h]

end RationalGauss73
