import IndexedRows
import Mathlib.Algebra.BigOperators.Fin

open scoped BigOperators
namespace CompiledCost
open RuleGate28 IndexedRows DirectAddresses
set_option maxHeartbeats 600000

def stored (a : Bins n α) : Nat := ∑ i : Fin n, a[i.val].length

theorem put_stored (a : Bins n α) (i : Fin n) (v : α) :
    stored (put a i v) = stored a+1 := by
  have he (j : Fin n) :
      (put a i v)[j.val].length = a[j.val].length + (if i=j then 1 else 0) := by
    rw [put_exact]
    split <;> simp
  unfold stored
  simp_rw [he]
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq]
  simp

theorem group_stored_exact (key : α → Option (Fin n)) (value : α → β) (xs : List α) :
    stored (group key value xs).1 = (xs.filter (fun x => (key x).isSome)).length := by
  induction xs with
  | nil => simp [stored,group]
  | cons x xs ih =>
      cases hk : key x with
      | none => simp [group,hk,ih]
      | some i => simp [group,hk,put_stored,ih]

variable {p r : Nat}
def strictCount (b : Book p r) := ((List.finRange r).filter (fun x => (strictKey b x).isSome)).length
def supportCount (b : Book p r) := ((List.finRange r).filter (fun x => (supportKey b x).isSome)).length
def priorityCount (b : Book p r) (H : Priority r) := (H.filter fun x => (priorityKey b x).isSome).length
def premiseCount (b : Book p r) := (∑ i : Fin r, (b.pre i).length)

theorem index_storage_exact (b : Book p r) (H : Priority r) :
    stored (createIndex b H).all = r ∧
      stored (createIndex b H).strict = strictCount b ∧
      stored (createIndex b H).support = supportCount b ∧
      stored (createIndex b H).higher = priorityCount b H := by
  simp [createIndex,group_stored_exact,allKey,strictCount,supportCount,priorityCount]

theorem count_bounds (b : Book p r) (H : Priority r) :
    strictCount b ≤ r ∧ supportCount b ≤ r ∧ priorityCount b H ≤ H.length := by
  refine ⟨?_,?_,?_⟩
  · simpa [strictCount] using List.length_filter_le (fun x => (strictKey b x).isSome) (List.finRange r)
  · simpa [supportCount] using List.length_filter_le (fun x => (supportKey b x).isSome) (List.finRange r)
  · exact List.length_filter_le _ _

theorem all_opp_sum (b : Book p r) (H : Priority r) (h : Ordered b) :
    (∑ q : Fin p, (createIndex b H).all[(b.opp q).val].length) = r := by
  let e : Fin p ≃ Fin p := ⟨b.opp,b.opp,fun q => (h.1 q).1,fun q => (h.1 q).1⟩
  have he := Equiv.sum_comp e (fun q => (createIndex b H).all[q.val].length)
  have hi := (index_storage_exact b H).1
  exact he.trans hi

theorem positive_row_volume (b : Book p r) (H : Priority r) (h : Ordered b) :
    ((nodes p r).map (fun u => (indexedBase b (createIndex b H) u).2.length)).sum =
      strictCount b + supportCount b + 4*p+2*r+2*premiseCount b+priorityCount b H := by
  simp only [nodes,List.map_append,List.sum_append,List.map_map,Function.comp_def,indexedBase,List.length_map,
    List.length_cons,List.length_nil]
  simp_rw [← List.ofFn_eq_map,List.sum_ofFn]
  simp only [Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hA := all_opp_sum b H h
  obtain ⟨_,hS,hU,hK⟩ := index_storage_exact b H
  unfold stored at hS hU hK
  unfold premiseCount
  rw [hA,hS,hU,hK]
  simp
  omega

theorem pins_enumeration (p r : Nat) :
    (List.finRange (pins p r).length).map readPin = pins p r := by
  rw [← List.ofFn_eq_map]
  exact List.ofFn_getElem

theorem actual_edge_volume (b : Book p r) (H : Priority r) (hc : Complete b H) (ho : Ordered b) :
    RuleEdges29.total (rows b H) =
      2*(strictCount b+supportCount b+4*p+2*r+2*premiseCount b+priorityCount b H) := by
  unfold RuleEdges29.total RuleEdges29.volume SignedQueue26.sum
  have he (j : Addr p r) :
      ((rows b H).ins j).length = (indexedBase b (createIndex b H) (readPin j).1).2.length := by
    change ((materialize b H)[j.val].2).length = _
    rw [materialized_exact _ _ hc]
    change ((row b (readPin j)).2.map addr).length = _
    rw [List.length_map]
    rw [indexed_base_exact _ _ hc]
    unfold row
    cases (readPin j).2 <;> simp
  simp_rw [he]
  change ((List.finRange (pins p r).length).map
    ((fun z : Pin p r => (indexedBase b (createIndex b H) z.1).2.length) ∘ readPin)).sum = _
  rw [← List.map_map,pins_enumeration]
  simp only [pins,List.map_append,List.sum_append,List.map_map,Function.comp_def]
  rw [positive_row_volume _ _ ho]
  omega

-- The table stores exact threshold and incoming list, with its length
-- computed once and shared. No repeated list scan through a lazy need function.
structure RowData (p r : Nat) where
  need : Nat
  ins : List (Addr p r)
  size : Nat

def data (b : Book p r) (ix : Index p r) (ps : Array (Pin p r))
    (hps : ps.size = (pins p r).length) :
    Vector (RowData p r) (pins p r).length :=
  Vector.ofFn fun j =>
    let row := indexedRow b ix (ps[j.val]'(by rw [hps]; exact j.isLt))
    let n := row.2.length
    ⟨if row.1 then n else 1,row.2,n⟩

def table (b : Book p r) (H : Priority r) : Vector (RowData p r) (pins p r).length :=
  let ix := createIndex b H
  let ps := pinArray p r
  data b ix ps (by simp [ps,pinArray])

def rowView (tbl : Vector (RowData p r) (pins p r).length) : RuleEdges29.Rows (pins p r).length :=
  ⟨fun j => tbl[j.val].need, fun j => tbl[j.val].ins⟩

theorem table_row_exact (b : Book p r) (H : Priority r) (hc : Complete b H) (j : Addr p r) :
    (table b H)[j.val] =
      ⟨if (row b (readPin j)).1 then (inputs b j).length else 1,
        inputs b j,(inputs b j).length⟩ := by
  unfold table data
  rw [Vector.getElem_ofFn]
  change (let row := indexedRow b (createIndex b H) (pinAt j)
          let n := row.2.length
          RowData.mk (if row.1 then n else 1) row.2 n) = _
  rw [indexed_row_exact _ _ hc,pinAt_exact]
  rfl

theorem materialized_threshold_and_inputs (b : Book p r) (H : Priority r) (hc : Complete b H) :
    rowView (table b H) = rows b H := by
  rw [rows_reference_exact _ _ hc]
  have hn : (fun j : Addr p r => ((table b H)[j.val]).need) = (graph b).need := by
    funext j
    rw [table_row_exact _ _ hc]
    rfl
  have hi : (fun j : Addr p r => ((table b H)[j.val]).ins) = inputs b := by
    funext j
    rw [table_row_exact _ _ hc]
  unfold rowView RuleQueueJoin.compiledRows
  rw [hn,hi]

structure Bill where
  groupReadsAndInserts : Nat
  pinWrites : Nat
  emittedRowsAndEdges : Nat
  lengthVisits : Nat
  transposeReadsAndInserts : Nat
  auxiliaryConstructionBound : Nat

def Bill.total (b : Bill) : Nat := b.groupReadsAndInserts+b.pinWrites+
  b.emittedRowsAndEdges+b.lengthVisits+b.transposeReadsAndInserts+b.auxiliaryConstructionBound

-- Reuse actual grouped arrays once; one materialized threshold table and
-- one actual transpose. Counts are logical visits/inserts under exclusive
-- direct-address array operations (word-width and physical costs separate).
def compile (b : Book p r) (H : Priority r) : SignedQueue26.Net (pins p r).length × Bill :=
  let ix := createIndex b H
  let ps := pinArray p r
  let tbl := data b ix ps (by simp [ps,pinArray])
  let vw := rowView tbl
  let e := SignedQueue26.sum (fun j => tbl[j.val].size) (List.finRange (pins p r).length)
  let n := (pins p r).length
  let t := RuleEdges29.assemble vw
  -- Account also for fixed-group pin-list construction/append copies,
  -- per-row intermediate signed lists and width aggregation visits.
  -- These terms are conservative logical structural allowances, not CPU timing.
  (t.1,⟨ix.bill,n,n+e,e,t.2,16*n+2*e⟩)

theorem counted_compiler_tags (b : Book p r) (H : Priority r) (h : Complete b H) (z : Pin p r) :
    SignedQueue26.solve (compile b H).1 (direct z) = 0 ↔ Proof b z := by
  change SignedQueue26.solve (RuleEdges29.net (rowView (table b H))) (direct z) = 0 ↔ _
  rw [materialized_threshold_and_inputs _ _ h]
  exact direct_book_tags b H h z

theorem stored_sizes_exact (b : Book p r) (H : Priority r) (h : Complete b H) :
    SignedQueue26.sum (fun j => ((table b H)[j.val]).size) (List.finRange (pins p r).length) =
      RuleEdges29.total (rowView (table b H)) := by
  unfold SignedQueue26.sum RuleEdges29.total RuleEdges29.volume rowView
  simp_rw [table_row_exact _ _ h]
  rfl

theorem compiler_bill_exact (b : Book p r) (H : Priority r) (hc : Complete b H) (ho : Ordered b) :
    (compile b H).2.total = (createIndex b H).bill + 19*(8*p+6*r) +
      10*(strictCount b+supportCount b+4*p+2*r+2*premiseCount b+priorityCount b H) := by
  have ht := (RuleEdges29.bill (rowView (table b H))).1
  have hs := stored_sizes_exact b H hc
  have he := actual_edge_volume b H hc ho
  rw [materialized_threshold_and_inputs _ _ hc] at ht hs
  change (createIndex b H).bill + (pins p r).length +
    ((pins p r).length + SignedQueue26.sum (fun j => (table b H)[j.val].size) (List.finRange (pins p r).length)) +
     SignedQueue26.sum (fun j => (table b H)[j.val].size) (List.finRange (pins p r).length) +
     (RuleEdges29.assemble (rowView (table b H))).2 +
      (16*(pins p r).length + 2*SignedQueue26.sum (fun j => (table b H)[j.val].size) (List.finRange (pins p r).length)) = _
  rw [materialized_threshold_and_inputs _ _ hc,ht,hs,he,size]
  omega

theorem compiler_linear_word_visits (b : Book p r) (H : Priority r) (hc : Complete b H) (ho : Ordered b) :
    (compile b H).2.total ≤ 195*p+162*r+20*premiseCount b+12*H.length := by
  rw [compiler_bill_exact _ _ hc ho]
  have hb := index_bill_upper b H
  have hh := count_bounds b H
  omega

end CompiledCost
