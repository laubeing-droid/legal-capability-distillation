import TotalDispatch

namespace TotalDispatchDirect
open TotalDispatch

private theorem atIdx_get (xs : List (Option Nat)) (i : Nat) :
    (xs[i]?).join = atIdx i xs := by
  induction xs generalizing i with
  | nil => cases i <;> rfl
  | cons x rest ih =>
    cases i with
    | zero => rfl
    | succ i => exact ih i

inductive Action where
  | single (id : Nat)
  | parallel (first second : Nat) (rest : List Nat)
  deriving DecidableEq, Repr

structure Prepared (α : Type) where
  sizes : List Nat
  table : Array (Option α)

def prepare (sp : Spec) (resolve : Nat → α) : Prepared α :=
  ⟨sp.sizes, ((buildTable sp).map (Option.map resolve)).toArray⟩

def query (p : Prepared α) (t : List Nat) : Option α :=
  if inRange p.sizes t then ((p.table)[encode p.sizes t]?).join else none

def prepareChecked (sp : Spec) (resolve : Nat → α) : Option (Prepared α) :=
  match check sp with
  | .ok => some (prepare sp resolve)
  | _ => none

theorem checked_ok (sp : Spec) (resolve : Nat → α) (h : check sp = .ok) :
    prepareChecked sp resolve = some (prepare sp resolve) := by
  simp [prepareChecked, h]

theorem prepared_size (sp : Spec) (resolve : Nat → α) :
    (prepare sp resolve).table.size = spaceSize sp.sizes := by
  simp [prepare, buildTable_length]

theorem query_eq_dispatch (sp : Spec) (resolve : Nat → α) (t : List Nat) :
    query (prepare sp resolve) t = (dispatch sp t).map resolve := by
  unfold query prepare dispatch
  dsimp
  split
  · rename_i h
    rw [List.getElem?_toArray, List.getElem?_map]
    rw [← atIdx_get]
    cases (buildTable sp)[encode sp.sizes t]? <;> rfl
  · rfl

theorem array_query_eq_rowScan (sp : Spec) (h : check sp = .ok) (t : List Nat)
    (ht : inRange sp.sizes t = true) :
    query (prepare sp id) t = rowScan sp.rows t := by
  rw [query_eq_dispatch, dispatch_eq_rowScan sp h t ht]
  cases rowScan sp.rows t <;> rfl

theorem array_query_rejects (p : Prepared α) (t : List Nat)
    (ht : inRange p.sizes t = false) : query p t = none := by
  simp [query, ht]

-- Payloads are explicit, distinct from the table's row action codes.
def groupScan (resolve : Nat → Action) : List Row → List Nat → Option Action
  | [], _ => none
  | r :: rs, t =>
    if rowMatches r t then some (resolve r.action) else groupScan resolve rs t

private theorem groupScan_map (resolve : Nat → Action) (rows : List Row) (t : List Nat) :
    groupScan resolve rows t = (rowScan rows t).map resolve := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    simp only [groupScan, rowScan_cons]
    split <;> simp_all

theorem array_query_eq_groupScan (sp : Spec) (resolve : Nat → Action)
    (h : check sp = .ok) (t : List Nat) (ht : inRange sp.sizes t = true) :
    query (prepare sp resolve) t = groupScan resolve sp.rows t := by
  rw [query_eq_dispatch, dispatch_eq_rowScan sp h t ht, groupScan_map]

private theorem hit_index (rows : List Row) (t : List Nat) (base j : Nat)
    (h : hitFrom rows t base = some j) :
    base ≤ j ∧ ∃ r, rows[j-base]? = some r ∧ rowMatches r t = true := by
  induction rows generalizing base with
  | nil => simp [hitFrom] at h
  | cons r rs ih =>
    rw [hitFrom_cons] at h
    by_cases hr : rowMatches r t = true
    · rw [if_pos hr] at h
      have e : base = j := Option.some.inj h
      subst j
      exact ⟨Nat.le_refl _, r, by simp, hr⟩
    · rw [if_neg hr] at h
      obtain ⟨hle, r', hg, hm⟩ := ih (base+1) h
      have e : j-base = (j-(base+1))+1 := by omega
      exact ⟨by omega, r', by rw [e, List.getElem?_cons_succ]; exact hg, hm⟩

private theorem lift_hit (r : Row) (rs : List Row) (t : List Nat) (base j : Nat)
    (h : base+1 ≤ j ∧ ∃ r', rs[j-(base+1)]? = some r' ∧ rowMatches r' t = true) :
    base ≤ j ∧ ∃ r', (r::rs)[j-base]? = some r' ∧ rowMatches r' t = true := by
  obtain ⟨hle, r', hg, hm⟩ := h
  have e : j-base = (j-(base+1))+1 := by omega
  exact ⟨by omega, r', by rw [e, List.getElem?_cons_succ]; exact hg, hm⟩

private theorem two_hit_indices (rows : List Row) (t : List Nat) (base i j : Nat)
    (h : twoHitFrom rows t base = some (i,j)) :
    (base ≤ i ∧ ∃ r, rows[i-base]? = some r ∧ rowMatches r t = true) ∧
    (base ≤ j ∧ ∃ r, rows[j-base]? = some r ∧ rowMatches r t = true) := by
  induction rows generalizing base with
  | nil => simp [twoHitFrom] at h
  | cons r rs ih =>
    rw [twoHitFrom_cons] at h
    by_cases hr : rowMatches r t = true
    · rw [if_pos hr] at h
      cases hh : hitFrom rs t (base+1) with
      | none =>
        rw [hh] at h
        obtain ⟨hi,hj⟩ := ih (base+1) h
        exact ⟨lift_hit r rs t base i hi, lift_hit r rs t base j hj⟩
      | some k =>
        rw [hh] at h
        have he := Option.some.inj h
        have hi : base = i := congrArg Prod.fst he
        have hj : k = j := congrArg Prod.snd he
        subst i
        subst k
        exact ⟨⟨Nat.le_refl _, r, by simp, hr⟩,
          lift_hit r rs t base j (hit_index rs t (base+1) j hh)⟩
    · rw [if_neg hr] at h
      obtain ⟨hi,hj⟩ := ih (base+1) h
      exact ⟨lift_hit r rs t base i hi, lift_hit r rs t base j hj⟩

theorem overlap_actual_rows (sp : Spec) (t : List Nat) (i j : Nat)
    (h : check sp = .overlap t i j) :
    inRange sp.sizes t = true ∧ i ≠ j ∧
    ∃ ri rj, sp.rows[i]? = some ri ∧ sp.rows[j]? = some rj ∧
      rowMatches ri t = true ∧ rowMatches rj t = true := by
  have hv := check_overlap_witness sp t i j h
  unfold check at h
  cases hm : findMiss sp.rows (allTuples sp.sizes) with
  | some u => rw [hm] at h; exact Verdict.noConfusion h
  | none =>
    rw [hm] at h
    cases ho : findOver sp.rows (allTuples sp.sizes) with
    | none => rw [ho] at h; exact Verdict.noConfusion h
    | some p =>
      rw [ho] at h
      have he := Verdict.overlap.inj h
      have hf := findOver_some sp.rows (allTuples sp.sizes) p ho
      rw [he.1, he.2.1, he.2.2] at hf
      obtain ⟨⟨_,ri,hi,hri⟩,⟨_,rj,hj,hrj⟩⟩ := two_hit_indices sp.rows t 0 i j hf.2
      exact ⟨hv.1, hv.2.2, ri,rj, by simpa using hi, by simpa using hj, hri,hrj⟩

end TotalDispatchDirect
