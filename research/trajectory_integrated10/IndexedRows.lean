import DirectAddresses

namespace IndexedRows
open RuleGate28 DirectAddresses

abbrev Bins (n : Nat) (α : Type) := Vector (List α) n

def put (a : Bins n β) (i : Fin n) (v : β) : Bins n β :=
  a.set i.val (v::a[i.val]) i.isLt

theorem put_exact (a : Bins n β) (i j : Fin n) (v : β) :
    (put a i v)[j.val] = if i=j then v::a[j.val] else a[j.val] := by
  unfold put
  rw [Vector.getElem_set]
  by_cases h : i=j
  · subst i; simp
  · have hv : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [h,hv]

-- Reverse traversal with O(1) indexed cons preserves supplied input order.
-- Charge one actual input visit plus one insertion if the key is present.
def group (key : α → Option (Fin n)) (value : α → β) : List α → Bins n β × Nat
  | [] => (Vector.replicate n [],0)
  | x::xs =>
      let tail := group key value xs
      match key x with
      | none => (tail.1,tail.2+1)
      | some i => (put tail.1 i (value x),tail.2+2)

def bucket (key : α → Option (Fin n)) (value : α → β) (xs : List α) (i : Fin n) : List β :=
  ((group key value xs).1)[i.val]

theorem bucket_exact (key : α → Option (Fin n)) (value : α → β) (xs : List α) (i : Fin n) :
    bucket key value xs i = (xs.filter (fun x => decide (key x = some i))).map value := by
  induction xs with
  | nil => simp [bucket,group]
  | cons x xs ih =>
      cases hk : key x with
      | none => simpa [bucket,group,hk] using ih
      | some j =>
          by_cases h : j=i <;> simp [bucket,group,hk,put_exact,h] at * <;> simp_all

theorem group_bill_exact (key : α → Option (Fin n)) (value : α → β) (xs : List α) :
    (group key value xs).2 = xs.length + (xs.filter (fun x => (key x).isSome)).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => cases hk : key x <;> simp [group,hk,ih] <;> omega

theorem group_bill_upper (key : α → Option (Fin n)) (value : α → β) (xs : List α) :
    (group key value xs).2 ≤ 2*xs.length := by
  rw [group_bill_exact]
  have h := List.length_filter_le (fun x => (key x).isSome) xs
  omega

variable {p r : Nat}
abbrev Priority (r : Nat) := List (Fin r × Fin r)

-- Fully explicit frozen relation, not cover edges or an inferred transitive
-- closure. List order is pre-canonical by source within a target. The premise
-- states what must have been provided/validated independently.
def Complete (b : Book p r) (H : Priority r) : Prop :=
  ∀ i : Fin r, ((H.filter (fun e => e.2 == i)).map Prod.fst) =
    (List.finRange r).filter (fun j => b.above j i)

theorem complete_relation_exact (b : Book p r) (H : Priority r)
    (h : Complete b H) (j i : Fin r) :
    (j,i) ∈ H ↔ b.above j i = true := by
  constructor
  · intro he
    have hm : j ∈ ((H.filter (fun e => e.2 == i)).map Prod.fst) :=
      List.mem_map.mpr ⟨(j,i),List.mem_filter.mpr ⟨he,by simp⟩,rfl⟩
    rw [h i] at hm
    exact (List.mem_filter.mp hm).2
  · intro he
    have hm : j ∈ ((H.filter (fun e => e.2 == i)).map Prod.fst) := by
      rw [h i]
      exact List.mem_filter.mpr ⟨List.mem_finRange j,he⟩
    obtain ⟨e,hm,hj⟩ := List.mem_map.mp hm
    obtain ⟨hh,hi⟩ := List.mem_filter.mp hm
    have hi' := beq_iff_eq.mp hi
    have hp : e = (j,i) := Prod.ext hj hi'
    simpa [hp] using hh

def allKey (b : Book p r) (i : Fin r) := some (b.head i)
def strictKey (b : Book p r) (i : Fin r) : Option (Fin p) :=
  if b.kind i = .strict then some (b.head i) else none
def supportKey (b : Book p r) (i : Fin r) : Option (Fin p) :=
  if b.kind i ≠ .blocker then some (b.head i) else none

def eligible (b : Book p r) (e : Fin r × Fin r) : Bool :=
  decide (b.kind e.1 ≠ .blocker ∧ b.head e.1 = b.opp (b.head e.2))

def priorityKey (b : Book p r) (e : Fin r × Fin r) : Option (Fin r) :=
  if eligible b e then some e.2 else none

structure Index (p r : Nat) where
  all : Bins p (Fin r)
  strict : Bins p (Fin r)
  support : Bins p (Fin r)
  higher : Bins r (Fin r)
  bill : Nat

def createIndex (b : Book p r) (H : Priority r) : Index p r :=
  let rs := List.finRange r
  let a := group (allKey b) id rs
  let s := group (strictKey b) id rs
  let u := group (supportKey b) id rs
  let h := group (priorityKey b) Prod.fst H
  ⟨a.1,s.1,u.1,h.1,3*p+2*r+a.2+s.2+u.2+h.2⟩

theorem index_all_exact (b : Book p r) (H : Priority r) (q : Fin p) :
    (createIndex b H).all[q.val] = rules b q := by
  change bucket (allKey b) id (List.finRange r) q = rules b q
  simp [bucket_exact,allKey,rules]
  apply congrArg (fun f => (List.finRange r).filter f)
  funext i
  by_cases he : b.head i = q <;> simp [he]

theorem index_strict_exact (b : Book p r) (H : Priority r) (q : Fin p) :
    (createIndex b H).strict[q.val] = stricts b q := by
  change bucket (strictKey b) id (List.finRange r) q = stricts b q
  rw [bucket_exact]
  simp [strictKey,stricts,rules,List.filter_filter]
  apply congrArg (fun f => (List.finRange r).filter f)
  funext i
  by_cases h : b.kind i = .strict <;> by_cases he : b.head i = q <;> simp [h,he]

theorem index_support_exact (b : Book p r) (H : Priority r) (q : Fin p) :
    (createIndex b H).support[q.val] = support b q := by
  change bucket (supportKey b) id (List.finRange r) q = support b q
  rw [bucket_exact]
  simp [supportKey,support,rules,List.filter_filter]
  apply congrArg (fun f => (List.finRange r).filter f)
  funext i
  by_cases h : b.kind i = .blocker <;> by_cases he : b.head i = q <;> simp [h,he]

def applicableSource (b : Book p r) (i j : Fin r) : Bool :=
  decide (b.kind j ≠ .blocker ∧ b.head j = b.opp (b.head i))

theorem priority_projection (b : Book p r) (H : Priority r) (i : Fin r) :
    ((H.filter fun e => decide (priorityKey b e = some i)).map Prod.fst) =
     (((H.filter fun e => e.2 == i).map Prod.fst).filter (applicableSource b i)) := by
  induction H with
  | nil => rfl
  | cons e es ih =>
      by_cases hi : e.2 = i
      · have he : eligible b e = applicableSource b i e.1 := by simp [eligible,applicableSource,hi]
        cases h : applicableSource b i e.1 <;> simp [priorityKey,hi,he,h] at * <;> exact ih
      · by_cases h : eligible b e = true <;> simp [priorityKey,hi,h] at * <;> exact ih

theorem index_priority_exact (b : Book p r) (H : Priority r) (i : Fin r)
    (h : Complete b H) : (createIndex b H).higher[i.val] = stronger b i := by
  change bucket (priorityKey b) Prod.fst H i = stronger b i
  rw [bucket_exact,priority_projection,h i]
  simp only [stronger,support,rules,List.filter_filter]
  apply congrArg (fun f => (List.finRange r).filter f)
  funext j
  by_cases hk : b.kind j = .blocker <;>
    by_cases hh : b.head j = b.opp (b.head i) <;> simp [applicableSource,hk,hh]

theorem index_bill_upper (b : Book p r) (H : Priority r) :
    (createIndex b H).bill ≤ 3*p+8*r+2*H.length := by
  have ha := group_bill_upper (allKey b) id (List.finRange r)
  have hs := group_bill_upper (strictKey b) id (List.finRange r)
  have hu := group_bill_upper (supportKey b) id (List.finRange r)
  have hh := group_bill_upper (priorityKey b) Prod.fst H
  simp only [List.length_finRange] at ha hs hu
  simp only [createIndex]
  omega

def indexedBase (b : Book p r) (ix : Index p r) : Node p r → Bool × List (Pin p r)
  | .hard q => (false,ix.strict[q.val].map fun i => (.strictBody i,true))
  | .soft q => (false,[(.hard q,true),(.pass q,true)])
  | .backed q => (false,ix.support[q.val].map fun i => (.body i,true))
  | .pass q => (true,(.backed q,true) :: (.hard (b.opp q),false) ::
      ix.all[(b.opp q).val].map fun i => (.shield i,true))
  | .strictBody i => (true,(b.pre i).map fun q => (.hard q,true))
  | .body i => (true,(b.pre i).map fun q => (.soft q,true))
  | .shield i => (false,(.body i,false) :: ix.higher[i.val].map fun j => (.body j,true))

theorem indexed_base_exact (b : Book p r) (H : Priority r) (h : Complete b H) (u : Node p r) :
    indexedBase b (createIndex b H) u = base b u := by
  cases u <;> simp [indexedBase,base,index_strict_exact,index_support_exact,index_all_exact,index_priority_exact _ _ _ h]

def indexedRow (b : Book p r) (ix : Index p r) (z : Pin p r) : Bool × List (Addr p r) :=
  let a := indexedBase b ix z.1
  (if z.2 then a.1 else !a.1,
   (if z.2 then a.2 else a.2.map flip).map direct)

theorem indexed_row_exact (b : Book p r) (H : Priority r) (h : Complete b H) (z : Pin p r) :
    indexedRow b (createIndex b H) z = ((row b z).1,(row b z).2.map addr) := by
  have ha : @direct p r = @addr p r := funext direct_reference
  rcases z with ⟨u,d⟩
  cases d <;> simp [indexedRow,row,indexed_base_exact _ _ h,ha]

-- Materialized pins and rows; all accesses use actual arrays or vectors.
def pinArray (p r : Nat) : Array (Pin p r) := (pins p r).toArray

def pinAt (i : Addr p r) : Pin p r :=
  (pinArray p r)[i.val]'(by simpa [pinArray] using i.isLt)

theorem pinAt_exact (i : Addr p r) : pinAt i = readPin i := by
  simp [pinAt,pinArray,readPin]

def materialize (b : Book p r) (H : Priority r) :
    Vector (Bool × List (Addr p r)) (pins p r).length :=
  let ix := createIndex b H
  let ps := pinArray p r
  Vector.ofFn fun i => indexedRow b ix (ps[i.val]'(by simpa [ps,pinArray] using i.isLt))

theorem materialized_exact (b : Book p r) (H : Priority r) (h : Complete b H) (j : Addr p r) :
    (materialize b H)[j.val] = ((row b (readPin j)).1,inputs b j) := by
  rw [materialize,Vector.getElem_ofFn]
  change indexedRow b (createIndex b H) (pinAt j) = _
  rw [indexed_row_exact _ _ h,pinAt_exact]
  rfl

def rows (b : Book p r) (H : Priority r) : RuleEdges29.Rows (pins p r).length :=
  let tbl := materialize b H
  ⟨fun j => if tbl[j.val].1 then tbl[j.val].2.length else 1, fun j => tbl[j.val].2⟩

theorem rows_reference_exact (b : Book p r) (H : Priority r) (h : Complete b H) :
    rows b H = RuleQueueJoin.compiledRows b := by
  change RuleEdges29.Rows.mk
      (fun j => if (materialize b H)[j.val].1 then (materialize b H)[j.val].2.length else 1)
      (fun j => (materialize b H)[j.val].2) = _
  have hneed : (fun j : Addr p r => if (materialize b H)[j.val].1 then
      (materialize b H)[j.val].2.length else 1) = (graph b).need := by
    funext j
    rw [materialized_exact _ _ h]
    rfl
  have hins : (fun j : Addr p r => (materialize b H)[j.val].2) = inputs b := by
    funext j
    rw [materialized_exact _ _ h]
  rw [hneed,hins]
  rfl

theorem direct_book_tags (b : Book p r) (H : Priority r) (h : Complete b H) (z : Pin p r) :
    SignedQueue26.solve (RuleEdges29.net (rows b H)) (direct z) = 0 ↔ Proof b z := by
  rw [rows_reference_exact _ _ h,direct_reference]
  exact RuleQueueJoin.book_tag_equivalence b z

end IndexedRows
