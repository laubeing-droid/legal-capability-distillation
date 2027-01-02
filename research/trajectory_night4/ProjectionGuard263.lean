import ProjectionRebuildBill
namespace ProjectionGuard263
open ProjectionRebuildBill

abbrev Key := List Nat × Nat
def keyOf (q : Query) : Key := (q.proj,q.src)
def groupKey (g : QueryGroup) : Key := (g.proj,g.src)

def uniq : List Key → List Key
  | [] => []
  | k::ks => let rest := uniq ks; if k ∈ rest then rest else k::rest

theorem uniq_mem (k : Key) (ks : List Key) : k ∈ uniq ks ↔ k ∈ ks := by
  induction ks generalizing k with
  | nil => simp [uniq]
  | cons x xs ih =>
    unfold uniq
    by_cases h : x ∈ uniq xs
    · have m := (ih x).mp h
      simp only [h,if_true,ih,List.mem_cons]
      exact ⟨Or.inr,fun e => by rcases e with rfl | e; exact m; exact e⟩
    · simp [h,ih]

theorem uniq_unique (ks : List Key) : (uniq ks).Nodup := by
  induction ks with
  | nil => simp [uniq]
  | cons x xs ih =>
    unfold uniq
    by_cases h : x ∈ uniq xs <;> simp [h,ih]

def groupOne (qs : List Query) (k : Key) : QueryGroup :=
  ⟨k.1,k.2,qs.filter fun q => decide (keyOf q = k)⟩

def groups (qs : List Query) : List QueryGroup :=
  (uniq (qs.map keyOf)).map (groupOne qs)

theorem keys_exact (qs : List Query) :
    (groups qs).map groupKey = uniq (qs.map keyOf) := by
  simp [groups,groupOne,groupKey,List.map_map,Function.comp_def]

theorem groups_unique (qs : List Query) : ((groups qs).map groupKey).Nodup := by
  rw [keys_exact]; exact uniq_unique _

theorem groups_for_key (qs : List Query) (k : Key) (hk : k ∈ qs.map keyOf) :
    groupOne qs k ∈ groups qs ∧ (groups qs |>.map groupKey).count k = 1 := by
  have hm := (uniq_mem k (qs.map keyOf)).mpr hk
  refine ⟨List.mem_map.mpr ⟨k,hm,rfl⟩,?_⟩
  have n := groups_unique qs
  rw [n.count,keys_exact]
  simp [hm]

theorem group_rows_exact (qs : List Query) (g : QueryGroup) (h : g ∈ groups qs) :
    g.queries = qs.filter (fun q => decide (keyOf q = groupKey g)) := by
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp h
  rfl

theorem query_exact_multiset_in_group (qs : List Query) (g : QueryGroup) (q : Query)
    (h : g ∈ groups qs) : q ∈ g.queries ↔ q ∈ qs ∧ keyOf q = groupKey g := by
  rw [group_rows_exact qs g h]; simp

structure ScopedRow where
  ver : Nat
  row : Candidate

structure ScopedQuery where
  ver : Nat
  query : Query

def rowValid (q : Query) (c : Candidate) : Bool :=
  if c.src = q.src then
    decide (c.bits.length = c.allow.length ∧ c.bits.length = q.want.length ∧
      q.want.length = q.cost.length ∧ q.proj.length = q.key.length) &&
    q.proj.all (fun p => decide (p < c.bits.length))
  else true

def queryValid (version : Nat) (tbl : List ScopedRow) (q : ScopedQuery) : Bool :=
  decide (q.ver = version ∧ q.query.proj.length = q.query.key.length ∧
    q.query.want.length = q.query.cost.length) &&
    tbl.all (fun c => decide (c.ver = version) && rowValid q.query c.row)

def inputValid (version : Nat) (tbl : List ScopedRow) (qs : List ScopedQuery) : Bool :=
  decide ((tbl.map fun c => c.row.cid).Nodup ∧ (qs.map fun q => q.query.qid).Nodup) &&
    tbl.all (fun c => decide (c.ver = version)) && qs.all (queryValid version tbl)

def independentCheck : List Bool → List Bool → List Bool → Bool
  | b::bs,a::as,w::ws => (if a then decide (b=w) else true) && independentCheck bs as ws
  | [],[],[] => true
  | _,_,_ => false

theorem check_same_when_valid (b a w : List Bool) (c : List Nat)
    (ha : b.length = a.length) (hw : b.length = w.length) (hc : w.length = c.length) :
    checkRemainingAux b a w c = independentCheck b a w := by
  induction b generalizing a w c with
  | nil =>
    cases a <;> cases w <;> cases c <;> simp_all [checkRemainingAux,independentCheck]
  | cons x xs ih =>
    cases a <;> cases w <;> cases c <;> simp_all [checkRemainingAux,independentCheck]

theorem guarded_check (q : Query) (c : Candidate) (hsrc : c.src = q.src)
    (hv : rowValid q c = true) :
    checkRemaining q c = independentCheck c.bits c.allow q.want ∧
      (∀ p ∈ q.proj, p < c.bits.length) := by
  simp [rowValid,hsrc,Bool.and_eq_true,List.all_eq_true,and_assoc] at hv
  exact ⟨check_same_when_valid _ _ _ _ hv.1 hv.2.1 hv.2.2.1,hv.2.2.2.2⟩

def execute (version : Nat) (tbl : List ScopedRow) (qs : List ScopedQuery) :
    Option (List (QueryGroup × List (Nat × List Nat))) :=
  if inputValid version tbl qs then
    let rows := tbl.map ScopedRow.row
    some ((groups (qs.map ScopedQuery.query)).map fun g => (g,evalGroupOptimized rows g))
  else none

theorem admitted_version_rows (v : Nat) (tbl : List ScopedRow) (qs : List ScopedQuery)
    (h : inputValid v tbl qs = true) :
    (∀ c ∈ tbl, c.ver = v) ∧ (∀ q ∈ qs, q.ver = v) := by
  simp [inputValid,Bool.and_eq_true,List.all_eq_true,and_assoc] at h
  constructor
  · exact h.2.2.1
  · intro q hq
    have x := h.2.2.2 q hq
    simp [queryValid,Bool.and_eq_true,and_assoc] at x
    exact x.1

theorem group_reference_actual (tbl : List Candidate) (qs : List Query) (g : QueryGroup)
    (h : g ∈ groups qs) :
    evalGroupOptimized tbl g = evalGroupReference tbl g := by
  apply evalGroupOptimized_eq_reference
  intro q hq
  have k := ((query_exact_multiset_in_group qs g q h).mp hq).2
  exact Prod.mk.inj k

def candidate : Candidate := ⟨1,1,[true],[true]⟩
def query : Query := ⟨2,1,[],[],[false],[]⟩
def validQuery : Query := {query with cost := [1]}
theorem old_cost_empty_false_accept_fixed :
    checkRemaining query candidate = true ∧
    queryValid 1 [⟨1,candidate⟩] ⟨1,query⟩ = false ∧
    independentCheck candidate.bits candidate.allow query.want = false ∧
    queryValid 1 [⟨1,candidate⟩] ⟨1,validQuery⟩ = true := by decide

theorem out_of_range_version_and_duplicate_rejected :
    let q := {validQuery with proj := [1],key := [false]}
    extract q.proj candidate.bits = q.key ∧
    queryValid 1 [⟨1,candidate⟩] ⟨1,q⟩ = false ∧
    queryValid 1 [⟨2,candidate⟩] ⟨1,validQuery⟩ = false ∧
    inputValid 1 [⟨1,candidate⟩,⟨1,candidate⟩] [⟨1,validQuery⟩] = false := by decide
end ProjectionGuard263
