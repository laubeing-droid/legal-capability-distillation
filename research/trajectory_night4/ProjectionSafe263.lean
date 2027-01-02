import ProjectionExecution263
namespace ProjectionSafe263
open ProjectionRebuildBill ProjectionGuard263 ProjectionExecution263

def independentFull : List Candidate → Query → List Nat
  | [],_ => []
  | c::cs,q =>
    if c.src=q.src ∧ extract q.proj c.bits=q.key ∧ independentCheck c.bits c.allow q.want
    then c.cid::independentFull cs q else independentFull cs q

theorem valid_full_independent (tbl : List Candidate) (q : Query)
    (h : ∀ c ∈ tbl, rowValid q c = true) :
    evalQueryFull tbl q = independentFull tbl q := by
  induction tbl with
  | nil => rfl
  | cons c cs ih =>
    have hc := h c (by simp)
    have ht := ih (fun c hm => h c (by simp [hm]))
    by_cases s : c.src=q.src
    · have eq := (guarded_check q c s hc).1
      by_cases k : extract q.proj c.bits=q.key
      · simp [evalQueryFull,independentFull,s,k,eq,ht]
      · simp [evalQueryFull,independentFull,s,k,ht]
    · simp [evalQueryFull,independentFull,s,ht]

theorem admitted_row_valid (v : Nat) (tbl : List ScopedRow) (qs : List ScopedQuery)
    (h : inputValid v tbl qs = true) (q : Query) (hq : q ∈ qs.map ScopedQuery.query) :
    ∀ c ∈ tbl.map ScopedRow.row, rowValid q c = true := by
  obtain ⟨sq,hsq,rfl⟩ := List.mem_map.mp hq
  have hv : queryValid v tbl sq = true := by
    simp [inputValid,Bool.and_eq_true,List.all_eq_true,and_assoc] at h
    exact h.2.2.2 sq hsq
  intro c hc
  obtain ⟨sc,hsc,rfl⟩ := List.mem_map.mp hc
  simp [queryValid,Bool.and_eq_true,List.all_eq_true,and_assoc] at hv
  exact (hv.2.2.2 sc hsc).2

theorem actual_group_equivalent_independent (v : Nat) (tbl : List ScopedRow) (qs : List ScopedQuery)
    (h : inputValid v tbl qs = true) (g : QueryGroup) (hg : g ∈ groups (qs.map ScopedQuery.query)) :
    (runGroup (tbl.map ScopedRow.row) g).answer =
      g.queries.map (fun q => (q.qid,independentFull (tbl.map ScopedRow.row) q)) := by
  rw [actual_group_output,group_reference_actual _ _ _ hg]
  unfold evalGroupReference
  apply List.map_congr_left
  intro q hq
  have qm := ((query_exact_multiset_in_group _ _ _ hg).mp hq).1
  rw [valid_full_independent _ _ (admitted_row_valid v tbl qs h q qm)]

theorem each_admitted_query_exact_group (v : Nat) (tbl : List ScopedRow) (qs : List ScopedQuery)
    (h : inputValid v tbl qs = true) (q : Query) (hq : q ∈ qs.map ScopedQuery.query) :
    let asks := qs.map ScopedQuery.query
    (groups asks |>.map groupKey).count (keyOf q) = 1 ∧
    (groupOne asks (keyOf q)).queries = asks.filter (fun x => decide (keyOf x = keyOf q)) ∧
    (qs.map fun x => x.query.qid).Nodup := by
  have hm : keyOf q ∈ (qs.map ScopedQuery.query).map keyOf := List.mem_map.mpr ⟨q,hq,rfl⟩
  have hs := (groups_for_key _ _ hm).2
  simp [inputValid,Bool.and_eq_true] at h
  exact ⟨hs,rfl,h.1.1.2⟩
end ProjectionSafe263
