import Std

namespace IndependentOriginChains

/-!
Chronological input contains independently numbered custody records. A group is
conjunctive; a list of groups is disjunctive. [] as a group means an independent
origin; [] as the whole list of groups means no origin. The recursive semantics
of a complete chain only use records already in the dependency order. Ranking
never removes or substitutes records during that semantic evaluation.
-/
structure Record where
  id : Nat
  value : Nat
  grade : Nat
  custody : Bool
  groups : List (List Nat)
  deriving DecidableEq, Repr

/-- Existence of an exact parent ID among already validated records. -/
def hasId (ok : List Record) (id : Nat) : Bool :=
  ok.any (fun x => x.id == id)

def groupOK (ok : List Record) (g : List Nat) : Bool :=
  g.all (hasId ok)

def admitted (revoked : List Nat) (ok : List Record) (r : Record) : Bool :=
  r.custody && decide (r.id ∉ revoked) && r.groups.any (groupOK ok)

/-- Declarative local basis, with a separate predicate for recursively valid parents. -/
def Basis (prior : Record → Prop) (revoked : List Nat) (r : Record) : Prop :=
  r.custody = true ∧ r.id ∉ revoked ∧
    ∃ g ∈ r.groups, ∀ id ∈ g, ∃ p, prior p ∧ p.id = id

/-- Complete provenance in a finite newest-first representation of the dependency order.
    Every recursive parent has a strictly shorter prefix available; the definition
    does not call the executable selector or quantify over its results. -/
def Complete (revoked : List Nat) : List Record → Record → Prop
  | [], _ => False
  | r :: earlier, x => Complete revoked earlier x ∨
      (x = r ∧ Basis (Complete revoked earlier) revoked r)

/-- Evaluate earlier records first, then add the current record only if admitted. -/
def validatedNewest (revoked : List Nat) : List Record → List Record
  | [] => []
  | r :: earlier =>
      let ok := validatedNewest revoked earlier
      if admitted revoked ok r then r :: ok else ok

/-- Chronological external interface. -/
def validated (revoked : List Nat) (history : List Record) : List Record :=
  validatedNewest revoked history.reverse

def HasCompleteChain (revoked : List Nat) (history : List Record) (r : Record) : Prop :=
  Complete revoked history.reverse r

theorem hasId_iff (ok : List Record) (id : Nat) :
    hasId ok id = true ↔ ∃ p ∈ ok, p.id = id := by
  simp [hasId]

theorem groupOK_iff (ok : List Record) (g : List Nat) :
    groupOK ok g = true ↔ ∀ id ∈ g, ∃ p ∈ ok, p.id = id := by
  simp [groupOK, hasId_iff]

theorem admitted_iff (revoked : List Nat) (ok : List Record) (r : Record) :
    admitted revoked ok r = true ↔ Basis (fun p => p ∈ ok) revoked r := by
  simp [admitted, Basis, groupOK_iff, and_assoc]

theorem admitted_independent (revoked : List Nat) (ok : List Record) (r : Record)
    (hg : [] ∈ r.groups) :
    admitted revoked ok r = true ↔ r.custody = true ∧ r.id ∉ revoked := by
  rw [admitted_iff]
  constructor
  · intro h
    exact ⟨h.1, h.2.1⟩
  · rintro ⟨hc, hr⟩
    exact ⟨hc, hr, [], hg, by simp⟩

theorem admitted_no_origin (revoked : List Nat) (ok : List Record) (r : Record)
    (hg : r.groups = []) : admitted revoked ok r = false := by
  simp [admitted, hg]

theorem validatedNewest_iff (revoked : List Nat) (history : List Record) (r : Record) :
    r ∈ validatedNewest revoked history ↔ Complete revoked history r := by
  induction history generalizing r with
  | nil => simp [validatedNewest, Complete]
  | cons x xs ih =>
      have hb : admitted revoked (validatedNewest revoked xs) x = true ↔
          Basis (Complete revoked xs) revoked x := by
        rw [admitted_iff]
        simp only [Basis, ih]
      cases he : admitted revoked (validatedNewest revoked xs) x with
      | false =>
          have hn : ¬ Basis (Complete revoked xs) revoked x := by
            intro hp
            have ht := hb.mpr hp
            rw [he] at ht
            contradiction
          simp [validatedNewest, Complete, he, hn, ih]
      | true =>
          have hp := hb.mp he
          simp [validatedNewest, Complete, he, hp, ih, or_comm]

theorem validated_iff (revoked : List Nat) (history : List Record) (r : Record) :
    r ∈ validated revoked history ↔ HasCompleteChain revoked history r := by
  exact validatedNewest_iff revoked history.reverse r

theorem complete_mem (revoked : List Nat) (history : List Record) (r : Record)
    (h : Complete revoked history r) : r ∈ history := by
  induction history generalizing r with
  | nil => simp [Complete] at h
  | cons x xs ih =>
      rw [Complete] at h
      rcases h with old | ⟨he, _⟩
      · exact List.mem_cons_of_mem x (ih r old)
      · subst r
        simp

theorem complete_custody_revocation (revoked : List Nat) (history : List Record) (r : Record)
    (h : Complete revoked history r) : r.custody = true ∧ r.id ∉ revoked := by
  induction history generalizing r with
  | nil => simp [Complete] at h
  | cons x xs ih =>
      rw [Complete] at h
      rcases h with old | ⟨he, hb⟩
      · exact ih r old
      · subst r
        exact ⟨hb.1, hb.2.1⟩

theorem validated_from_input (revoked : List Nat) (history : List Record) (r : Record)
    (h : r ∈ validated revoked history) : r ∈ history := by
  have hm := complete_mem revoked history.reverse r ((validated_iff revoked history r).mp h)
  simpa using hm

theorem validated_unrevoked (revoked : List Nat) (history : List Record) (r : Record)
    (h : r ∈ validated revoked history) : r.custody = true ∧ r.id ∉ revoked := by
  exact complete_custody_revocation revoked history.reverse r ((validated_iff revoked history r).mp h)

/-- At the moment a record is submitted, only its already validated predecessors
    are available. The condition is independent of later ranking. -/
theorem complete_append (revoked : List Nat) (history : List Record) (r x : Record) :
    HasCompleteChain revoked (history ++ [r]) x ↔
      HasCompleteChain revoked history x ∨
      (x = r ∧ Basis (HasCompleteChain revoked history) revoked r) := by
  change Complete revoked (history ++ [r]).reverse x ↔
    Complete revoked history.reverse x ∨
      (x = r ∧ Basis (Complete revoked history.reverse) revoked r)
  simp [List.reverse_append, Complete]

/-- With independent record IDs, the new record's validity is exactly its own
    valid custody and one full group of prior complete chains. -/
theorem complete_append_fresh (revoked : List Nat) (history : List Record) (r : Record)
    (hfresh : r ∉ history) :
    HasCompleteChain revoked (history ++ [r]) r ↔
      Basis (HasCompleteChain revoked history) revoked r := by
  rw [complete_append]
  have hn : ¬ HasCompleteChain revoked history r := by
    intro hh
    apply hfresh
    have hv := (validated_iff revoked history r).mpr hh
    exact validated_from_input revoked history r hv
  simp [hn]

/-- A strictly better record must have the same value, not merely a shared chain. -/
def strictlyBetter (other r : Record) : Bool :=
  (other.value == r.value) && decide (r.grade < other.grade)

def maximalB (ok : List Record) (r : Record) : Bool :=
  !(ok.any (fun other => strictlyBetter other r))

theorem maximalB_iff (ok : List Record) (r : Record) :
    maximalB ok r = true ↔
      ∀ other ∈ ok, other.value = r.value → other.grade ≤ r.grade := by
  simp [maximalB, strictlyBetter, Nat.not_lt]

/-- Exclude and recompute all chains first; only then sort and choose the highest
    effective grade for each value. Filtering is against the whole validated
    set (not just the selected prefix), so all equal-grade ties survive. -/
def ranked (revoked : List Nat) (history : List Record) : List Record :=
  (validated revoked history).mergeSort (fun a b => decide (b.grade ≤ a.grade))

def selected (revoked : List Nat) (history : List Record) : List Record :=
  let ok := ranked revoked history
  ok.filter (maximalB ok)

/-- Sorting only changes order, not validity. -/
theorem ranked_iff (revoked : List Nat) (history : List Record) (r : Record) :
    r ∈ ranked revoked history ↔ HasCompleteChain revoked history r := by
  simp [ranked, validated_iff]

/-- Central original obligation: each admitted winner has a whole valid path
    and no higher-grade effective alternative of the same value, and conversely. -/
theorem selected_iff (revoked : List Nat) (history : List Record) (r : Record) :
    r ∈ selected revoked history ↔ HasCompleteChain revoked history r ∧
      ∀ other, HasCompleteChain revoked history other →
        other.value = r.value → other.grade ≤ r.grade := by
  simp only [selected, List.mem_filter, maximalB_iff, ranked_iff]

/-- Compare against the direct unsorted maximality filter; they are set-equivalent.
    Ranking is therefore selection over recomputed valid chains, not selecting
    the old highest grade and only afterwards discarding it. -/
theorem exclusion_before_sort_equiv (revoked : List Nat) (history : List Record) (r : Record) :
    r ∈ selected revoked history ↔
      r ∈ (validated revoked history).filter (maximalB (validated revoked history)) := by
  rw [selected_iff]
  simp only [List.mem_filter, maximalB_iff, validated_iff]

theorem selected_preserves_ties (revoked : List Nat) (history : List Record)
    (r s : Record) (hr : r ∈ selected revoked history)
    (hs : HasCompleteChain revoked history s)
    (hv : s.value = r.value) (hg : s.grade = r.grade) :
    s ∈ selected revoked history := by
  obtain ⟨_, hmax⟩ := (selected_iff revoked history r).mp hr
  refine (selected_iff revoked history s).mpr ⟨hs, ?_⟩
  intro other ho hvo
  rw [hg]
  exact hmax other ho (hvo.trans hv)

theorem selected_unrevoked (revoked : List Nat) (history : List Record) (r : Record)
    (h : r ∈ selected revoked history) : r.custody = true ∧ r.id ∉ revoked := by
  exact validated_unrevoked revoked history r
    ((validated_iff revoked history r).mpr ((selected_iff revoked history r).mp h).1)

/-- A citation is an exact ID, resolved among valid records, not a value-based
    selection from the best evidence. A lower-ranked but valid item remains
    citable, and no same-valued re-acquisition silently replaces an old ID. -/
def resolveReference (revoked : List Nat) (history : List Record) (id : Nat) : Option Record :=
  (validated revoked history).find? (fun x => x.id == id)

theorem reference_none_iff (revoked : List Nat) (history : List Record) (id : Nat) :
    resolveReference revoked history id = none ↔
      ∀ r, HasCompleteChain revoked history r → r.id ≠ id := by
  simp [resolveReference, validated_iff]

theorem reference_exact (revoked : List Nat) (history : List Record) (id : Nat) (r : Record)
    (h : resolveReference revoked history id = some r) :
    HasCompleteChain revoked history r ∧ r.id = id := by
  change (validated revoked history).find? (fun x => x.id == id) = some r at h
  constructor
  · exact (validated_iff revoked history r).mp (List.mem_of_find?_eq_some h)
  · have hx := List.find?_some h
    simpa using hx

theorem reference_exists_iff (revoked : List Nat) (history : List Record) (id : Nat) :
    (resolveReference revoked history id).isSome = true ↔
      ∃ r, HasCompleteChain revoked history r ∧ r.id = id := by
  simp [resolveReference, validated_iff]

/-- Independently numbered records make an exact reference unambiguous. -/
def IndependentIds (history : List Record) : Prop :=
  ∀ r ∈ history, ∀ s ∈ history, r.id = s.id → r = s

theorem reference_unique (revoked : List Nat) (history : List Record) (r : Record)
    (hu : IndependentIds history) (hr : HasCompleteChain revoked history r) :
    resolveReference revoked history r.id = some r := by
  cases he : resolveReference revoked history r.id with
  | none =>
      have hn := (reference_none_iff revoked history r.id).mp he
      exact False.elim (hn r hr rfl)
  | some s =>
      obtain ⟨hs, hid⟩ := reference_exact revoked history r.id s he
      have hsm := validated_from_input revoked history s ((validated_iff revoked history s).mpr hs)
      have hrm := validated_from_input revoked history r ((validated_iff revoked history r).mpr hr)
      have hsr := hu s hsm r hrm hid
      simp [hsr]

theorem revoked_reference_none (revoked : List Nat) (history : List Record) (id : Nat)
    (h : id ∈ revoked) : resolveReference revoked history id = none := by
  apply (reference_none_iff revoked history id).mpr
  intro r hr hid
  have hv := validated_unrevoked revoked history r ((validated_iff revoked history r).mpr hr)
  exact hv.2 (hid ▸ h)

theorem different_id_never_rebinds (revoked : List Nat) (history : List Record)
    (oldId : Nat) (replacement : Record) (h : replacement.id ≠ oldId) :
    resolveReference revoked history oldId ≠ some replacement := by
  intro hr
  exact h (reference_exact revoked history oldId replacement hr).2

/-! Finite witnesses: identity, custody, transfer, and citation remain distinct.
    The chronological list contains a high-grade original, an independent
    re-acquisition of equal value, a tie derived from it, a two-layer old transfer,
    an alternative transfer retaining the re-acquisition path, and an unavailable
    high-grade record. -/
def oldOriginal : Record := ⟨10, 7, 8, true, [[]]⟩
def newOrigin : Record := ⟨11, 7, 5, true, [[]]⟩
def tiedOrigin : Record := ⟨12, 7, 5, true, [[11]]⟩
def unavailable : Record := ⟨13, 7, 99, false, [[]]⟩
def oldTransfer : Record := ⟨20, 8, 9, true, [[10]]⟩
def deepTransfer : Record := ⟨21, 9, 9, true, [[20]]⟩
def alternateTransfer : Record := ⟨30, 8, 4, true, [[20], [11]]⟩
def exampleHistory : List Record :=
  [oldOriginal, newOrigin, tiedOrigin, unavailable, oldTransfer, deepTransfer, alternateTransfer]

theorem example_original_wins :
    oldOriginal ∈ selected [] exampleHistory ∧
      newOrigin ∈ validated [] exampleHistory ∧
      newOrigin ∉ selected [] exampleHistory ∧
      unavailable ∉ validated [] exampleHistory := by
  simp only [exclusion_before_sort_equiv]
  decide

theorem example_reacquisition_and_ties :
    oldOriginal.value = newOrigin.value ∧
      oldOriginal ∉ validated [10] exampleHistory ∧
      newOrigin ∈ selected [10] exampleHistory ∧
      tiedOrigin ∈ selected [10] exampleHistory := by
  simp only [exclusion_before_sort_equiv]
  decide

theorem example_multilayer_and_alternative :
    oldTransfer ∈ validated [] exampleHistory ∧
      deepTransfer ∈ validated [] exampleHistory ∧
      oldTransfer ∉ validated [10] exampleHistory ∧
      deepTransfer ∉ validated [10] exampleHistory ∧
      alternateTransfer ∈ selected [10] exampleHistory := by
  simp only [exclusion_before_sort_equiv]
  decide

theorem example_citation_without_rebinding :
    resolveReference [] exampleHistory 10 = some oldOriginal ∧
      resolveReference [10] exampleHistory 10 = none ∧
      resolveReference [10] exampleHistory 11 = some newOrigin ∧
      resolveReference [] exampleHistory 11 = some newOrigin := by decide

def noOrigin : Record := ⟨40, 7, 99, true, []⟩
def futureDependent : Record := ⟨41, 7, 99, true, [[10]]⟩

theorem example_no_basis_and_future_parent :
    noOrigin ∉ validated [] [noOrigin] ∧
      futureDependent ∉ validated [] [futureDependent, oldOriginal] ∧
      oldOriginal ∈ validated [] [futureDependent, oldOriginal] := by decide

end IndependentOriginChains
