import TemporalCatalog101
namespace CostedCatalog101
open TwoClockIndexCore (Row active)
open TemporalCatalog101

-- Stable insertion sort: actual comparisons charged. Quadratic worst-case construction is explicit.
def ins (x : Row) : List Row→List Row×Nat
 | []=>([x],0)
 | y::ys=>if x.w1.1≤y.w1.1 then (x::y::ys,1) else let r:=ins x ys;(y::r.1,r.2+1)

def sort : List Row→List Row×Nat
 | []=>([],0)
 | x::xs=>let r:=sort xs;let a:=ins x r.1;(a.1,r.2+a.2)

theorem insert_perm (x : Row) (xs : List Row) : (ins x xs).1.Perm (x::xs) := by
 induction xs with
 | nil=>exact List.Perm.refl _
 | cons y ys ih=>
   by_cases e:x.w1.1≤y.w1.1
   · simp [ins,e]
   · simp only [ins,e,if_false];exact (ih.cons y).trans (List.Perm.swap x y ys)

theorem sort_perm (xs : List Row) : (sort xs).1.Perm xs := by
 induction xs with
 | nil=>exact List.Perm.refl _
 | cons x xs ih=>exact (insert_perm x (sort xs).1).trans (ih.cons x)

theorem ins_cost (x : Row) (xs : List Row) : (ins x xs).2≤xs.length := by
 induction xs with
 | nil=>exact Nat.le_refl _
 | cons y ys ih=>by_cases e:x.w1.1≤y.w1.1 <;> simp [ins,e] <;> omega

theorem sort_cost (xs : List Row) : (sort xs).2≤xs.length*xs.length := by
 induction xs with
 | nil=>exact Nat.zero_le _
 | cons x xs ih=>
   have h:=ins_cost x (sort xs).1
   rw [(sort_perm xs).length_eq] at h
   simp only [sort,List.length_cons,Nat.mul_succ,Nat.succ_mul]
   omega

private theorem inserted_sorted (x : Row) (xs : List Row)
 (h : xs.Pairwise fun a b=>a.w1.1≤b.w1.1) : (ins x xs).1.Pairwise fun a b=>a.w1.1≤b.w1.1 := by
 induction xs with
 | nil=>simp [ins]
 | cons y ys ih=>
   obtain ⟨head,tail⟩:=List.pairwise_cons.mp h
   by_cases e:x.w1.1≤y.w1.1
   · simp only [ins,e,if_true,List.pairwise_cons];exact ⟨fun z hz=>by rcases List.mem_cons.mp hz with rfl|hz;exact e;exact Int.le_trans e (head _ hz),head,tail⟩
   · simp only [ins,e,if_false,List.pairwise_cons];refine ⟨?_,ih tail⟩
     intro z hz;have hz':=(insert_perm x ys).mem_iff.mp hz
     rcases List.mem_cons.mp hz' with rfl|hz'
     · omega
     · exact head _ hz'

theorem sort_order (xs : List Row) : (sort xs).1.Pairwise fun a b=>a.w1.1≤b.w1.1 := by
 induction xs with
 | nil=>simp [sort]
 | cons x xs ih=>exact inserted_sorted x (sort xs).1 ih

-- Linear adjacent validation: not quadratic all-pairs at lookup time.
def validate : List Row→Bool×Nat
 | []=>(true,0)
 | [x]=>(decide (x.w1.1<x.w1.2),1)
 | x::y::ys=>
   if x.w1.1<x.w1.2 ∧ x.w1.2≤y.w1.1 then
     let r:=validate (y::ys);(r.1,r.2+2)
   else (false,2)

theorem validate_exact (xs : List Row) : (validate xs).1=true ↔ separated xs := by
 induction xs with
 | nil=>simp [validate,separated]
 | cons x xs ih=>
   cases xs with
   | nil=>simp [validate,separated]
   | cons y ys=>
     change (if x.w1.1<x.w1.2 ∧ x.w1.2≤y.w1.1 then ((validate (y::ys)).1,(validate (y::ys)).2+2) else (false,2)).1=true ↔ separated (x::y::ys)
     by_cases b:x.w1.1<x.w1.2 ∧ x.w1.2≤y.w1.1
     · rw [if_pos b];change (validate (y::ys)).1=true ↔ separated (x::y::ys)
       rw [ih];unfold separated
       constructor
       · rintro ⟨p,q⟩
         obtain ⟨r,s⟩:=List.pairwise_cons.mp p
         refine ⟨List.pairwise_cons.mpr ⟨?_,p⟩,?_⟩
         · intro a ha;rcases List.mem_cons.mp ha with rfl|ha
           · exact b.2
           · have t:=r a ha;have yv:=q y (by simp);omega
         · intro a ha;rcases List.mem_cons.mp ha with rfl|ha;exact b.1;exact q a ha
       · rintro ⟨p,q⟩
         exact ⟨(List.pairwise_cons.mp p).2,fun a ha=>q a (List.mem_cons_of_mem _ ha)⟩
     · rw [if_neg b];simp only [Bool.false_eq_true,false_iff];intro p
       obtain ⟨p,q⟩:=p
       exact b ⟨q x (by simp),(List.pairwise_cons.mp p).1 y (by simp)⟩

theorem validate_cost (xs : List Row) : (validate xs).2≤2*xs.length := by
 induction xs with
 | nil=>exact Nat.zero_le _
 | cons x xs ih=>cases xs with
   | nil=>simp [validate]
   | cons y ys=>by_cases b:x.w1.1<x.w1.2 ∧ x.w1.2≤y.w1.1 <;> simp [validate,b] at ih ⊢ <;> omega

def make (xs : List Row) : Catalog×Nat :=
 let a:=sort xs
 let c:=validate a.1
 if c.1 then let b:=build (a.1.length.log2+1) a.1;(.indexed b.1,a.2+c.2+b.2)
 else (.overlap xs,a.2+c.2)

theorem build_full_bound (xs : List Row) : (make xs).2≤xs.length*xs.length+2*xs.length+4*xs.length*(xs.length.log2+1) := by
 have c:=sort_cost xs
 have v:=validate_cost (sort xs).1
 have b:=construction_bound ((sort xs).1.length.log2+1) (sort xs).1
 have e:=(sort_perm xs).length_eq
 rw [e] at v b
 unfold make;dsimp only;rw [e];split <;> omega

theorem tree_at_most_one (t : IndexTree) (x : Int) : (query t x).1.length≤1 := by
 induction t with
 | empty=>simp [query]
 | node l a r lh rh=>
   simp only [query]
   split
   · exact lh
   · split
     · exact rh
     · simp

private theorem perm_small_equal {α : Type} {a b : List α} (p : a.Perm b) (small : a.length≤1) : a=b := by
 cases a with
 | nil=>exact (List.Perm.eq_nil p.symm).symm
 | cons x xs=>
   have e:xs=[]:=List.length_eq_zero_iff.mp (by simp only [List.length_cons] at small;omega)
   subst xs
   cases b with
   | nil=>have t:=p.length_eq;simp at t
   | cons y ys=>
     have t:=p.length_eq;have e':ys=[]:=List.length_eq_zero_iff.mp (by simp only [List.length_cons,List.length_nil] at t;omega);subst ys
     have h:=p.mem_iff.mp (show x∈[x] from by simp);simpa using h

theorem sorted_retrieve_exact (xs : List Row) (t : Int) : (retrieve (make xs).1 t).1=xs.filter (fun r=>active r.w1 t) := by
 unfold make;dsimp only
 by_cases h:(validate (sort xs).1).1=true
 · simp only [h,if_true,retrieve]
   have f:=complete_build ((sort xs).1.length.log2+1) (sort xs).1 Nat.lt_log2_self
   have v:=(validate_exact _).mp h
   have a:=query_exact _ t (f.symm ▸ v)
   rw [f] at a
   have perm : ((query (build ((sort xs).1.length.log2+1) (sort xs).1).1 t).1).Perm (xs.filter (fun r=>active r.w1 t)) := by
     rw [a];exact (sort_perm xs).filter _
   exact perm_small_equal perm (tree_at_most_one _ _)
 · simp [h,retrieve]

theorem query_after_build_cost (xs : List Row) (t : Int) (good : (validate (sort xs).1).1=true) :
 (retrieve (make xs).1 t).2≤xs.length.log2+1 := by
 simp [make,good,retrieve]
 have b:=build_height ((sort xs).1.length.log2+1) (sort xs).1
 rw [(sort_perm xs).length_eq] at b
 rw [(sort_perm xs).length_eq]
 exact Nat.le_trans (query_height _ _) b

theorem overlap_scan_cost (xs : List Row) (t : Int) (bad : (validate (sort xs).1).1=false) :
 retrieve (make xs).1 t=(xs.filter (fun r=>active r.w1 t),xs.length) := by simp [make,bad,retrieve]

-- Build per exact law/clause family only once. Other families do not mix at the query input.
def family (xs : List Row) (law clause : Nat) := xs.filter fun r=>r.cat==[law,clause]

theorem family_lookup (xs : List Row) (law clause : Nat) (t : Int) :
 (retrieve (make (family xs law clause)).1 t).1=xs.filter (fun r=>r.cat==[law,clause] && active r.w1 t) := by
 rw [sorted_retrieve_exact];simp [family,List.filter_filter,Bool.and_comm]

end CostedCatalog101
