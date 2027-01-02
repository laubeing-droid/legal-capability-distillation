import TwoClockIndexCore
namespace TemporalCatalog101
open TwoClockIndexCore

def separated (xs : List Row) : Prop := xs.Pairwise (fun a b=>a.w1.2≤b.w1.1) ∧ ∀ a∈xs,a.w1.1<a.w1.2

def sepB (xs : List Row) : Bool := decide (xs.Pairwise (fun a b=>a.w1.2≤b.w1.1)) && xs.all (fun a=>decide (a.w1.1<a.w1.2))

theorem sepB_exact (xs : List Row) : sepB xs=true ↔ separated xs := by simp [sepB,separated]

inductive IndexTree where
 | empty
 | node (left : IndexTree) (row : Row) (right : IndexTree)

def flatten : IndexTree→List Row
 | .empty=>[]
 | .node l r t=>flatten l++r::flatten t

def height : IndexTree→Nat
 | .empty=>0
 | .node l _ r=>1+max (height l) (height r)

-- Build with explicit bounded midpoint split. Lists are construction only, never queried through linear indexing.
def build : Nat→List Row→IndexTree×Nat
 | 0,_ => (.empty,0)
 | k+1,xs=>
   let m:=xs.length/2
   match xs.drop m with
   | []=>(.empty,0)
   | r::rs=>
     let l:=build k (xs.take m)
     let t:=build k rs
     (.node l.1 r t.1,4*xs.length+l.2+t.2)

theorem complete_build (f : Nat) (xs : List Row) (hf : xs.length<2^f) : flatten (build f xs).1=xs := by
 induction f generalizing xs with
 | zero=>have e:xs=[]:=List.length_eq_zero_iff.mp (by simpa using hf);simp [e,build,flatten]
 | succ k ih=>
   rw [Nat.pow_succ] at hf
   let m:=xs.length/2
   have htake : (xs.take m).length<2^k := by simp [m,List.length_take];omega
   have fix:=List.take_append_drop m xs
   cases h:xs.drop m with
   | nil=>
     have e : xs=[] := by
       have z:=congrArg List.length h
       simp [List.length_drop,m] at z;apply List.length_eq_zero_iff.mp;omega
     simp [e,build,flatten]
   | cons r rs=>
     have x:=congrArg List.length h
     simp [List.length_drop,m] at x
     have hr : rs.length<2^k:=by omega
     change flatten (match xs.drop m with | []=>(IndexTree.empty,0) | a::as=> let l:=build k (xs.take m);let t:=build k as;(.node l.1 a t.1,4*xs.length+l.2+t.2)).1=xs
     rw [h];simp only [flatten,ih _ htake,ih _ hr]
     rw [h] at fix;exact fix

theorem build_height (f : Nat) (xs : List Row) : height (build f xs).1≤f := by
 induction f generalizing xs with
 | zero=>simp [build,height]
 | succ k ih=>
   simp only [build]
   cases h:xs.drop (xs.length/2) with
   | nil=>simp [height]
   | cons r rs=>
     simp only [height]
     have h1:=ih (xs.take (xs.length/2));have h2:=ih rs
     exact Nat.le_trans (Nat.add_le_add_left (Nat.max_le.mpr ⟨h1,h2⟩) 1) (by omega)

theorem construction_bound (f : Nat) (xs : List Row) : (build f xs).2≤4*xs.length*f := by
 induction f generalizing xs with
 | zero=>simp [build]
 | succ k ih=>
   simp only [build]
   cases h:xs.drop (xs.length/2) with
   | nil=>exact Nat.zero_le _
   | cons r rs=>
     have hl:=ih (xs.take (xs.length/2));have hr:=ih rs
     have ht:=congrArg List.length h
     simp [List.length_drop] at ht
     have len : (xs.take (xs.length/2)).length+rs.length≤xs.length:=by simp [List.length_take];omega
     have e:=Nat.mul_le_mul_right k (Nat.mul_le_mul_left 4 len)
     rw [Nat.mul_add,Nat.add_mul] at e
     simp only [Nat.mul_succ];omega

def query : IndexTree→Int→List Row×Nat
 | .empty,_=>([],0)
 | .node l r rr,t=>
   if t<r.w1.1 then let a:=query l t;(a.1,a.2+1)
   else if r.w1.2≤t then let a:=query rr t;(a.1,a.2+1)
   else ([r],1)

theorem query_height (tree : IndexTree) (t : Int) : (query tree t).2≤height tree := by
 induction tree with
 | empty=>exact Nat.le_refl _
 | node l r rr ih1 ih2=>
   simp only [query,height]
   have a:=Nat.le_trans ih1 (Nat.le_max_left (height l) (height rr))
   have b:=Nat.le_trans ih2 (Nat.le_max_right (height l) (height rr))
   split <;> try omega
   split <;> omega

private theorem active_none_before (xs : List Row) (t a : Int) (h : t<a) (ord : ∀x∈xs,a≤x.w1.1) : xs.filter (fun x=>active x.w1 t)=[] := by
 apply List.filter_eq_nil_iff.mpr
 intro x hx;have q:=ord x hx; simp [active];omega

private theorem active_none_after (xs : List Row) (t a : Int) (h : a≤t) (ord : ∀x∈xs,x.w1.2≤a) : xs.filter (fun x=>active x.w1 t)=[] := by
 apply List.filter_eq_nil_iff.mpr
 intro x hx;have q:=ord x hx;simp [active];omega

theorem query_exact (tree : IndexTree) (t : Int) (good : separated (flatten tree)) :
 (query tree t).1=(flatten tree).filter (fun x=>active x.w1 t) := by
 induction tree with
 | empty=>rfl
 | node l r rr ihl ihr=>
   simp only [flatten] at good ⊢
   obtain ⟨ord,nonempty⟩:=good
   have a:=List.pairwise_append.mp ord
   have right:=List.pairwise_cons.mp a.2.1
   have leftEnd : ∀x∈flatten l,x.w1.2≤r.w1.1:=fun x hx=>a.2.2 x hx r (by simp)
   have rightStart : ∀x∈flatten rr,r.w1.2≤x.w1.1:=right.1
   have rwf : r.w1.1<r.w1.2:=nonempty r (by simp)
   have gl : separated (flatten l):=⟨a.1,fun x hx=>nonempty x (List.mem_append_left _ hx)⟩
   have gr : separated (flatten rr):=⟨right.2,fun x hx=>nonempty x (List.mem_append_right _ (by simp [hx]))⟩
   by_cases h:t<r.w1.1
   · have hr:=active_none_before (flatten rr) t r.w1.2 (by omega) rightStart
     have ri : active r.w1 t=false:=by simp [active,show ¬r.w1.1≤t by omega]
     simp only [query,h,if_true,ihl gl,List.filter_append,List.filter_cons,hr,ri,Bool.false_eq_true,if_false,List.append_nil]
   · by_cases e:r.w1.2≤t
     · have hl:=active_none_after (flatten l) t r.w1.1 (by omega) leftEnd
       have ri : active r.w1 t=false:=by simp [active,show ¬t<r.w1.2 by omega]
       simp only [query,h,e,if_false,if_true,ihr gr,List.filter_append,List.filter_cons,hl,ri,Bool.false_eq_true,List.nil_append]
     · have hl:=active_none_after (flatten l) t r.w1.1 (by omega) leftEnd
       have hr:=active_none_before (flatten rr) t r.w1.2 (by omega) rightStart
       have ri : active r.w1 t=true:=by simp [active,show r.w1.1≤t by omega,show t<r.w1.2 by omega]
       simp only [query,h,e,if_false,List.filter_append,List.filter_cons,hl,hr,ri,if_true,List.nil_append]

inductive Catalog where
 | indexed (tree : IndexTree)
 | overlap (rows : List Row)

def prepare (rows : List Row) : Catalog×Nat :=
 if sepB rows then let a:=build (rows.length.log2+1) rows;(.indexed a.1,a.2)
 else (.overlap rows,0)

def retrieve (c : Catalog) (t : Int) : List Row×Nat :=
 match c with | .indexed tree=>query tree t | .overlap xs=>(xs.filter (fun x=>active x.w1 t),xs.length)

theorem retrieve_exact (xs : List Row) (t : Int) : (retrieve (prepare xs).1 t).1=xs.filter (fun x=>active x.w1 t) := by
 unfold prepare; dsimp only
 by_cases h:sepB xs=true
 · simp only [h,if_true,retrieve]
   have e:=complete_build (xs.length.log2+1) xs Nat.lt_log2_self
   have good:= (sepB_exact xs).mp h
   rw [query_exact _ t (e.symm ▸ good),e]
 · simp [h,retrieve]

theorem indexed_logarithmic (xs : List Row) (t : Int) (good : separated xs) :
 (retrieve (prepare xs).1 t).2≤xs.length.log2+1 := by
 simp [prepare,(sepB_exact xs).mpr good,retrieve]
 exact Nat.le_trans (query_height _ _) (build_height _ _)

theorem overlap_keeps_all (xs : List Row) (t : Int) (h : sepB xs=false) :
 retrieve (prepare xs).1 t=(xs.filter (fun x=>active x.w1 t),xs.length) := by simp [prepare,h,retrieve]

-- Exact old two-clock and category/deny semantics: the new first-axis index does not remove the second-axis filter.
def indexedBaselineFrom (c : Catalog) (q : Query) : List Nat :=
 (((retrieve c q.t1).1.filter fun r=>r.cat.isPrefixOf q.cat && active r.w2 q.t2 && exactOK r.req q.deny).map Row.id).eraseDups

def indexedBaseline (xs : List Row) (q : Query) : List Nat := indexedBaselineFrom (prepare xs).1 q

theorem indexed_two_clock (xs : List Row) (q : Query) : indexedBaseline xs q=baseline xs q := by
 unfold indexedBaseline indexedBaselineFrom baseline
 rw [retrieve_exact,List.filter_filter]
 congr 2
 apply List.filter_congr
 intro a _; cases h1:active a.w1 q.t1 <;> cases h2:a.cat.isPrefixOf q.cat <;> simp [h1,h2]

end TemporalCatalog101
