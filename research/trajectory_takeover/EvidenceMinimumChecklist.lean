import Checklist42

namespace EvidenceMinimumChecklist
open SignedPremiseQuestions

/-!
Use the existing evidence filter, signed-rule decision semantics, exact
unseparable-pair search, and hitting-set equivalence. This module only adds
an executable finite minimum-cardinality checklist search and its composition
with the already supplied answers. No facts or legal qualification are created.
-/

/-- Enumerate subsets of queryable facts, skipping all but the last occurrence
    of each distinct key. The original queryable order determines tie order. -/
def candidates : List Fact → List (List Fact)
  | [] => [[]]
  | f :: fs =>
      let rest := candidates fs
      if f ∈ fs then rest else rest ++ rest.map (fun qs => f :: qs)

/-- Build the canonical representative of a supplied set on the candidate order. -/
def canon (target : List Fact) : List Fact → List Fact
  | [] => []
  | f :: fs =>
      if f ∈ fs then canon target fs
      else if f ∈ target then f :: canon target fs else canon target fs

theorem nodup_bridge (qs : List Fact) : NoDupList qs ↔ qs.Nodup := by
  induction qs with
  | nil => simp [NoDupList]
  | cons f fs ih => simp [NoDupList, List.nodup_cons, ih]

theorem candidate_set (queryable qs : List Fact) (h : qs ∈ candidates queryable) :
    IsQuestionSet queryable qs := by
  induction queryable generalizing qs with
  | nil =>
      have he : qs = [] := by simpa [candidates] using h
      subst qs
      simp [IsQuestionSet, NoDupList]
  | cons f fs ih =>
      by_cases hf : f ∈ fs
      · have hm : qs ∈ candidates fs := by simpa [candidates, hf] using h
        have hs := ih qs hm
        exact ⟨hs.1, fun k hk => List.mem_cons_of_mem f (hs.2 k hk)⟩
      · have hm : qs ∈ candidates fs ++ (candidates fs).map (fun s => f :: s) := by
          simpa [candidates, hf] using h
        rcases List.mem_append.mp hm with hl | hr
        · have hs := ih qs hl
          exact ⟨hs.1, fun k hk => List.mem_cons_of_mem f (hs.2 k hk)⟩
        · obtain ⟨s, hs, he⟩ := List.mem_map.mp hr
          subst qs
          have hset := ih s hs
          refine ⟨⟨fun hk => hf (hset.2 f hk), hset.1⟩, ?_⟩
          intro k hk
          rcases List.mem_cons.mp hk with he | hm
          · exact List.mem_cons.mpr (Or.inl he)
          · exact List.mem_cons_of_mem f (hset.2 k hm)

theorem canon_member (target queryable : List Fact) (k : Fact) :
    k ∈ canon target queryable ↔ k ∈ queryable ∧ k ∈ target := by
  induction queryable with
  | nil => simp [canon]
  | cons f fs ih =>
      by_cases hf : f ∈ fs
      · simp only [canon, if_pos hf, ih, List.mem_cons]
        grind
      · by_cases ht : f ∈ target
        · simp only [canon, if_neg hf, if_pos ht, List.mem_cons, ih]
          grind
        · simp only [canon, if_neg hf, if_neg ht, List.mem_cons, ih]
          grind

theorem canon_listed (target queryable : List Fact) : canon target queryable ∈ candidates queryable := by
  induction queryable with
  | nil => simp [canon, candidates]
  | cons f fs ih =>
      by_cases hf : f ∈ fs
      · simpa [canon, candidates, hf] using ih
      · by_cases ht : f ∈ target
        · simp [canon, candidates, hf, ht, ih]
        · simp [canon, candidates, hf, ht, ih]

theorem canon_same_set (queryable qs : List Fact) (h : IsQuestionSet queryable qs) (k : Fact) :
    k ∈ canon qs queryable ↔ k ∈ qs := by
  rw [canon_member]
  exact ⟨fun hr => hr.2, fun hr => ⟨h.2 k hr, hr⟩⟩

theorem canon_no_longer (queryable qs : List Fact) (h : IsQuestionSet queryable qs) :
    (canon qs queryable).length ≤ qs.length := by
  have hs := candidate_set queryable (canon qs queryable) (canon_listed qs queryable)
  apply Checklist42.count_keys _ _ ((nodup_bridge _).mp hs.1)
  intro k hk
  exact (canon_same_set queryable qs h k).mp hk

/-- Reuse the previously verified finite counterexample finder. A candidate
    separates all differing decisions if the old routine returns no witness. -/
def separatesAll (worlds : List Completion) (rules : List Rule) (qs : List Fact) : Bool :=
  match findUnseparable qs rules worlds with
  | none => true
  | some _ => false

theorem separatesAll_iff (queryable : List Fact) (worlds : List Completion)
    (rules : List Rule) (qs : List Fact) (hset : IsQuestionSet queryable qs) :
    separatesAll worlds rules qs = true ↔ Valid queryable worlds rules qs := by
  cases he : findUnseparable qs rules worlds with
  | none =>
      constructor
      · intro _
        refine ⟨hset, ?_⟩
        intro w1 h1 w2 h2 hne
        by_cases hs : SeparatesPair qs w1 w2
        · exact hs
        · exfalso
          have hempty : diff qs w1 w2 = [] := by
            apply (list_eq_nil_iff_no_mem _).mpr
            intro k hk
            have hd := (mem_diff_iff qs w1 w2 k).mp hk
            exact hs ⟨k, hd.1, hd.2⟩
          exact (no_emptyDiffWitness_of_find_none qs rules worlds he) ⟨w1, h1, w2, h2, hne, hempty⟩
      · intro _
        simp [separatesAll, he]
  | some pair =>
      obtain ⟨a, b⟩ := pair
      constructor
      · intro h
        simp [separatesAll, he] at h
      · intro hv
        have hw := findUnseparable_sound qs rules worlds a b he
        have hself : Valid qs worlds rules qs := ⟨⟨hset.1, fun _ h => h⟩, hv.2⟩
        exact False.elim ((no_valid_of_emptyDiffWitness qs worlds rules qs a b hw) hself)

theorem canonical_valid (queryable : List Fact) (worlds : List Completion) (rules : List Rule)
    (qs : List Fact) (hv : Valid queryable worlds rules qs) :
    Valid queryable worlds rules (canon qs queryable) := by
  refine ⟨candidate_set queryable _ (canon_listed qs queryable), ?_⟩
  intro w1 h1 w2 h2 hne
  obtain ⟨k, hk, hm⟩ := hv.2 w1 h1 w2 h2 hne
  exact ⟨k, (canon_same_set queryable qs hv.1 k).mpr hk, hm⟩

/-- A deterministic finite argmin, returning none precisely if no candidate
    passes. A tie selects the earlier candidate. -/
def shortest (test : List Fact → Bool) : List (List Fact) → Option (List Fact)
  | [] => none
  | q :: rest =>
      let b := shortest test rest
      if test q then
        match b with
        | none => some q
        | some s => if q.length ≤ s.length then some q else some s
      else b

def PickSpec (test : List Fact → Bool) (xs : List (List Fact)) : Option (List Fact) → Prop
  | none => ∀ q ∈ xs, test q = false
  | some s => s ∈ xs ∧ test s = true ∧ ∀ q ∈ xs, test q = true → s.length ≤ q.length

theorem shortest_spec (test : List Fact → Bool) (xs : List (List Fact)) :
    PickSpec test xs (shortest test xs) := by
  induction xs with
  | nil => simp [shortest, PickSpec]
  | cons q rest ih =>
      cases hr : shortest test rest with
      | none =>
          have hn : ∀ x ∈ rest, test x = false := by simpa [hr, PickSpec] using ih
          cases hq : test q with
          | false =>
              simp only [shortest, hr, hq, Bool.false_eq_true, if_false, PickSpec]
              intro x hx
              rcases List.mem_cons.mp hx with he | hm
              · simpa [he] using hq
              · exact hn x hm
          | true =>
              simp only [shortest, hr, hq, if_true, PickSpec]
              refine ⟨by simp, trivial, ?_⟩
              intro x hx ht
              rcases List.mem_cons.mp hx with he | hm
              · simp [he]
              · have h := hn x hm
                rw [ht] at h
                contradiction
      | some s =>
          have hs : s ∈ rest ∧ test s = true ∧ ∀ x ∈ rest, test x = true → s.length ≤ x.length := by
            simpa [hr, PickSpec] using ih
          rcases hs with ⟨hsm, hst, hmin⟩
          cases hq : test q with
          | false =>
              simp only [shortest, hr, hq, Bool.false_eq_true, if_false, PickSpec]
              refine ⟨List.mem_cons_of_mem q hsm, hst, ?_⟩
              intro x hx ht
              rcases List.mem_cons.mp hx with he | hm
              · rw [he, hq] at ht
                contradiction
              · exact hmin x hm ht
          | true =>
              by_cases hle : q.length ≤ s.length
              · simp only [shortest, hr, hq, if_true, if_pos hle, PickSpec]
                refine ⟨by simp, trivial, ?_⟩
                intro x hx ht
                rcases List.mem_cons.mp hx with he | hm
                · simp [he]
                · exact Nat.le_trans hle (hmin x hm ht)
              · simp only [shortest, hr, hq, if_true, if_neg hle, PickSpec]
                refine ⟨List.mem_cons_of_mem q hsm, hst, ?_⟩
                intro x hx ht
                rcases List.mem_cons.mp hx with he | hm
                · rw [he]
                  omega
                · exact hmin x hm ht

/-- Existing decision-check + finite search. No rewrite of the old filter or
    hitting-set criterion. -/
def minimumQuestions (queryable : List Fact) (worlds : List Completion) (rules : List Rule) :
    Option (List Fact) := shortest (separatesAll worlds rules) (candidates queryable)

theorem minimumQuestions_some (queryable : List Fact) (worlds : List Completion) (rules : List Rule)
    (qs : List Fact) (h : minimumQuestions queryable worlds rules = some qs) :
    Valid queryable worlds rules qs ∧
      ∀ s, Valid queryable worlds rules s → qs.length ≤ s.length := by
  have hs := shortest_spec (separatesAll worlds rules) (candidates queryable)
  change shortest (separatesAll worlds rules) (candidates queryable) = some qs at h
  rw [h] at hs
  rcases hs with ⟨hm, ht, hb⟩
  refine ⟨(separatesAll_iff queryable worlds rules qs (candidate_set queryable qs hm)).mp ht, ?_⟩
  intro s hv
  have hc := canonical_valid queryable worlds rules s hv
  have ht' := (separatesAll_iff queryable worlds rules _ hc.1).mpr hc
  exact Nat.le_trans (hb _ (canon_listed s queryable) ht') (canon_no_longer queryable s hv.1)

theorem minimumQuestions_none (queryable : List Fact) (worlds : List Completion) (rules : List Rule) :
    minimumQuestions queryable worlds rules = none ↔ ∀ s, ¬ Valid queryable worlds rules s := by
  constructor
  · intro h s hv
    have hs := shortest_spec (separatesAll worlds rules) (candidates queryable)
    change shortest (separatesAll worlds rules) (candidates queryable) = none at h
    rw [h] at hs
    have hc := canonical_valid queryable worlds rules s hv
    have ht := (separatesAll_iff queryable worlds rules _ hc.1).mpr hc
    have hf := hs _ (canon_listed s queryable)
    rw [ht] at hf
    contradiction
  · intro hn
    cases h : minimumQuestions queryable worlds rules with
    | none => rfl
    | some s => exact False.elim (hn s (minimumQuestions_some queryable worlds rules s h).1)

/-- The old theorem identifies the semantic minimum with the hitting-set
    minimum. The executable output attains this value, and in fact minimizes
    over all valid sets, not merely inclusion-minimal ones. -/
theorem minimumQuestions_card_hitting (queryable : List Fact) (worlds : List Completion) (rules : List Rule)
    (qs : List Fact) (h : minimumQuestions queryable worlds rules = some qs) :
    MinimumCardAmongMinimalHitting queryable worlds rules qs.length := by
  have hm := minimumQuestions_some queryable worlds rules qs h
  have hi : InclusionMinimalValid queryable worlds rules qs := by
    refine ⟨hm.1, ?_⟩
    intro s hv hstrict
    obtain ⟨hsub, f, hf, hn⟩ := hstrict
    have nd : (f :: s).Nodup := List.nodup_cons.mpr ⟨hn, (nodup_bridge s).mp hv.1.1⟩
    have hbound := Checklist42.count_keys (f :: s) qs nd (by
      intro k hk
      rcases List.mem_cons.mp hk with he | ht
      · simpa [he] using hf
      · exact hsub k ht)
    have hmin := hm.2 s hv
    simp only [List.length_cons] at hbound
    omega
  exact (minimumCard_valid_iff_hitting queryable worlds rules qs.length).mp
    ⟨qs, hi, rfl, fun s hv => hm.2 s hv.1⟩

/-- Already answered facts are redundant on the filtered worlds. This is a
    semantic property of the old evidence filter, not an assumption of truth. -/
theorem erase_answered_valid (queryable : List Fact) (allowed : List Completion) (rules : List Rule)
    (ev : Evidence) (qs : List Fact) (f : Fact) (b : Bool)
    (he : (f, b) ∈ ev) (hv : Valid queryable (compatibleWithEvidence allowed ev) rules qs) :
    Valid queryable (compatibleWithEvidence allowed ev) rules (qs.erase f) := by
  have hnd : qs.Nodup := (nodup_bridge qs).mp hv.1.1
  refine ⟨⟨(nodup_bridge _).mpr (List.Nodup.erase f hnd),
    fun k hk => hv.1.2 k (List.mem_of_mem_erase hk)⟩, ?_⟩
  intro w1 h1 w2 h2 hne
  obtain ⟨k, hk, hd⟩ := hv.2 w1 h1 w2 h2 hne
  have hneKey : k ≠ f := by
    intro heq
    have hc1 := (mem_compatibleWithEvidence_iff allowed ev w1).mp h1
    have hc2 := (mem_compatibleWithEvidence_iff allowed ev w2).mp h2
    have hb1 := (consistentBool_eq_true_iff w1 ev).mp hc1.2 (f,b) he
    have hb2 := (consistentBool_eq_true_iff w2 ev).mp hc2.2 (f,b) he
    exact hd (heq ▸ (hb1.trans hb2.symm))
  exact ⟨k, (List.mem_erase_of_ne hneKey).mpr hk, hd⟩

inductive Result where
  | conflict
  | questions (qs : List Fact)
  | impossible
  deriving DecidableEq, Repr

/-- Contradictory evidence, a (possibly empty) minimum list, and an impossible
    distinction are distinct outcomes. Filter the original finite world list
    BEFORE the choice. -/
def solve (queryable : List Fact) (allowed : List Completion) (rules : List Rule)
    (ev : Evidence) : Result :=
  match compatibleWithEvidence allowed ev with
  | [] => .conflict
  | w :: ws =>
      match minimumQuestions queryable (w :: ws) rules with
      | none => .impossible
      | some qs => .questions qs

theorem solve_conflict_iff (queryable : List Fact) (allowed : List Completion) (rules : List Rule)
    (ev : Evidence) : solve queryable allowed rules ev = .conflict ↔
      compatibleWithEvidence allowed ev = [] := by
  cases he : compatibleWithEvidence allowed ev with
  | nil => simp [solve, he]
  | cons w ws =>
      cases hm : minimumQuestions queryable (w :: ws) rules <;> simp [solve, he, hm]

theorem solve_questions_iff (queryable : List Fact) (allowed : List Completion) (rules : List Rule)
    (ev : Evidence) (qs : List Fact) : solve queryable allowed rules ev = .questions qs ↔
      compatibleWithEvidence allowed ev ≠ [] ∧
      minimumQuestions queryable (compatibleWithEvidence allowed ev) rules = some qs := by
  cases he : compatibleWithEvidence allowed ev with
  | nil => simp [solve, he]
  | cons w ws =>
      cases hm : minimumQuestions queryable (w :: ws) rules <;> simp [solve, he, hm]

theorem solve_impossible_iff (queryable : List Fact) (allowed : List Completion) (rules : List Rule)
    (ev : Evidence) : solve queryable allowed rules ev = .impossible ↔
      compatibleWithEvidence allowed ev ≠ [] ∧
      ∀ qs, ¬ Valid queryable (compatibleWithEvidence allowed ev) rules qs := by
  have hnone := minimumQuestions_none queryable (compatibleWithEvidence allowed ev) rules
  rw [← hnone]
  cases he : compatibleWithEvidence allowed ev with
  | nil => simp [solve, he]
  | cons w ws =>
      cases hm : minimumQuestions queryable (w :: ws) rules <;> simp [solve, he, hm]

theorem solve_minimum (queryable : List Fact) (allowed : List Completion) (rules : List Rule)
    (ev : Evidence) (qs : List Fact) (h : solve queryable allowed rules ev = .questions qs) :
    Valid queryable (compatibleWithEvidence allowed ev) rules qs ∧
      ∀ s, Valid queryable (compatibleWithEvidence allowed ev) rules s → qs.length ≤ s.length := by
  exact minimumQuestions_some _ _ _ _ ((solve_questions_iff _ _ _ _ _).mp h).2

theorem solve_complete (queryable : List Fact) (allowed : List Completion) (rules : List Rule)
    (ev : Evidence) (hWorld : compatibleWithEvidence allowed ev ≠ [])
    (s : List Fact) (hv : Valid queryable (compatibleWithEvidence allowed ev) rules s) :
    ∃ qs, solve queryable allowed rules ev = .questions qs := by
  cases h : minimumQuestions queryable (compatibleWithEvidence allowed ev) rules with
  | none => exact False.elim (((minimumQuestions_none _ _ _).mp h) s hv)
  | some qs => exact ⟨qs, (solve_questions_iff _ _ _ _ _).mpr ⟨hWorld, h⟩⟩

theorem solve_no_repeat_answered (queryable : List Fact) (allowed : List Completion) (rules : List Rule)
    (ev : Evidence) (qs : List Fact) (h : solve queryable allowed rules ev = .questions qs)
    (f : Fact) (b : Bool) (he : (f,b) ∈ ev) : f ∉ qs := by
  intro hf
  have hm := solve_minimum queryable allowed rules ev qs h
  have hv := erase_answered_valid queryable allowed rules ev qs f b he hm.1
  have hle := hm.2 (qs.erase f) hv
  have hl := List.length_erase_of_mem hf
  have hp : 0 < qs.length := by
    cases qs with
    | nil => cases hf
    | cons f fs => simp
  omega

/-- A zero-question checklist is chosen exactly when there is at least one
    remaining world and its decision is uniform across that finite domain. -/
theorem solve_empty_iff (queryable : List Fact) (allowed : List Completion) (rules : List Rule)
    (ev : Evidence) : solve queryable allowed rules ev = .questions [] ↔
      compatibleWithEvidence allowed ev ≠ [] ∧
      ∀ w1 ∈ compatibleWithEvidence allowed ev, ∀ w2 ∈ compatibleWithEvidence allowed ev,
        decisionOf rules w1 = decisionOf rules w2 := by
  constructor
  · intro h
    have hq := (solve_questions_iff _ _ _ _ _).mp h
    have hm := (solve_minimum _ _ _ _ _ h).1
    refine ⟨hq.1, ?_⟩
    intro w1 h1 w2 h2
    by_cases he : decisionOf rules w1 = decisionOf rules w2
    · exact he
    · obtain ⟨f, hf, _⟩ := hm.2 w1 h1 w2 h2 he
      cases hf
  · rintro ⟨hn, hu⟩
    have hv : Valid queryable (compatibleWithEvidence allowed ev) rules [] := by
      refine ⟨⟨by simp [NoDupList], by simp⟩, ?_⟩
      intro w1 h1 w2 h2 hne
      exact False.elim (hne (hu w1 h1 w2 h2))
    obtain ⟨qs, hqs⟩ := solve_complete queryable allowed rules ev hn [] hv
    have hm := (solve_minimum queryable allowed rules ev qs hqs).2 [] hv
    cases qs with
    | nil => exact hqs
    | cons f fs => simp at hm

/-- If no available question set works, the already verified witness finder
    returns a concrete pair whose decisions differ despite equal answers to
    all queryable facts. -/
theorem solve_impossible_witness (queryable : List Fact) (allowed : List Completion)
    (rules : List Rule) (ev : Evidence) (h : solve queryable allowed rules ev = .impossible) :
    ∃ a b, findUnseparable queryable rules (compatibleWithEvidence allowed ev) = some (a,b) ∧
      EmptyDiffWitness queryable (compatibleWithEvidence allowed ev) rules a b := by
  have hp := (solve_impossible_iff queryable allowed rules ev).mp h
  cases hf : findUnseparable queryable rules (compatibleWithEvidence allowed ev) with
  | some p =>
      rcases p with ⟨a,b⟩
      exact ⟨a,b,rfl,findUnseparable_sound _ _ _ _ _ hf⟩
  | none =>
      exfalso
      apply hp.2 (canon queryable queryable)
      refine ⟨candidate_set queryable _ (canon_listed queryable queryable), ?_⟩
      intro w1 h1 w2 h2 hd
      by_cases hs : SeparatesPair queryable w1 w2
      · obtain ⟨f, hm, hne⟩ := hs
        exact ⟨f, (canon_member queryable queryable f).mpr ⟨hm, hm⟩, hne⟩
      · have he : diff queryable w1 w2 = [] := by
          apply (list_eq_nil_iff_no_mem _).mpr
          intro f hm
          have hd' := (mem_diff_iff queryable w1 w2 f).mp hm
          exact hs ⟨f, hd'.1, hd'.2⟩
        exact False.elim ((no_emptyDiffWitness_of_find_none _ _ _ hf) ⟨w1, h1, w2, h2, hd, he⟩)

/-- After collecting the actual answers to the returned checklist, use the
    old answer-cell theorem: all consistent allowed completions agree. An
    empty cell is not a newly established outcome. -/
theorem solve_answer_cell_uniform (queryable : List Fact) (allowed : List Completion)
    (rules : List Rule) (ev : Evidence) (qs : List Fact) (ans : List Bool)
    (h : solve queryable allowed rules ev = .questions qs) (w1 w2 : Completion)
    (h1 : w1 ∈ compatibleByAnswers (compatibleWithEvidence allowed ev) qs ans)
    (h2 : w2 ∈ compatibleByAnswers (compatibleWithEvidence allowed ev) qs ans) :
    decisionOf rules w1 = decisionOf rules w2 := by
  exact valid_gives_uniform_decision_on_answer_cell _ _ _ _ _ (solve_minimum _ _ _ _ _ h).1 w1 w2 h1 h2

/-- The original defense example: the same positive premise does not resolve
    the disagreement, and one negative-premise question is sufficient. -/
theorem example_minimum_one :
    solve [0,1,1] exampleAllowed exampleRules [] = .questions [1] := by decide

theorem example_already_answered_zero :
    solve [0,1,1] exampleAllowed exampleRules [(1,false)] = .questions [] := by decide

theorem example_inconsistent_evidence :
    solve [0,1] exampleAllowed exampleRules [(1,false),(1,true)] = .conflict := by decide

theorem example_unqueryable_defense :
    solve [0] exampleAllowed exampleRules [] = .impossible := by decide

end EvidenceMinimumChecklist
