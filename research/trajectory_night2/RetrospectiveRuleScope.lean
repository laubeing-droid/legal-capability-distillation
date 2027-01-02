import Std

namespace RetrospectiveRuleScope

structure Window where
  lo : Nat
  hi : Nat
deriving DecidableEq

inductive RecordKind where
  | norm (version : Nat)
  | interpretation (ofVersion : Nat)
deriving DecidableEq

structure RuleRecord where
  id : Nat
  kind : RecordKind
  effective : Window
  publishedOn : Nat
  knownOn : Nat
  transitional : Option Window
deriving DecidableEq

def inWindow (d : Nat) (w : Window) : Bool :=
  decide (w.lo ≤ d) && decide (d ≤ w.hi)

def boundTo (r : RuleRecord) (version : Nat) : Bool :=
  match r.kind with
  | RecordKind.norm v => decide (v = version)
  | RecordKind.interpretation v => decide (v = version)

def behaviorAuthorized (r : RuleRecord) (behaviorDay : Nat) : Bool :=
  inWindow behaviorDay r.effective ||
    (match r.transitional with
     | none => false
     | some w => inWindow behaviorDay w)

def admitted (r : RuleRecord) (version behaviorDay cutoff : Nat) : Bool :=
  decide (r.publishedOn ≤ cutoff) &&
    decide (r.knownOn ≤ cutoff) &&
    boundTo r version &&
    behaviorAuthorized r behaviorDay

def candidates : List RuleRecord → Nat → Nat → Nat → List RuleRecord
  | [], _, _, _ => []
  | r :: rs, version, behaviorDay, cutoff =>
      if admitted r version behaviorDay cutoff then
        r :: candidates rs version behaviorDay cutoff
      else
        candidates rs version behaviorDay cutoff

theorem candidates_nil (version behaviorDay cutoff : Nat) :
    candidates [] version behaviorDay cutoff = [] := rfl

theorem candidates_cons (r : RuleRecord) (rs : List RuleRecord)
    (version behaviorDay cutoff : Nat) :
    candidates (r :: rs) version behaviorDay cutoff =
      if admitted r version behaviorDay cutoff then
        r :: candidates rs version behaviorDay cutoff
      else
        candidates rs version behaviorDay cutoff := rfl

inductive Finality where
  | pending
  | locked
deriving DecidableEq

structure CaseInput where
  behaviorDay : Nat
  originalDecisionDay : Nat
  thenDataCutoff : Nat
  presentReviewDay : Nat
  oldBoundVersion : Nat
  presentVersion : Nat
  finality : Finality
deriving DecidableEq

def oldCutoff (c : CaseInput) : Nat :=
  min c.originalDecisionDay c.thenDataCutoff

def replayCandidates (table : List RuleRecord) (c : CaseInput) : List RuleRecord :=
  candidates table c.oldBoundVersion c.behaviorDay (oldCutoff c)

def presentCandidates (table : List RuleRecord) (c : CaseInput) : List RuleRecord :=
  if c.finality = Finality.locked then
    replayCandidates table c
  else
    candidates table c.presentVersion c.behaviorDay c.presentReviewDay

theorem decide_false_of_not {p : Prop} [Decidable p] (h : ¬ p) : decide p = false := by
  cases hdec : decide p with
  | false => rfl
  | true =>
      exfalso
      exact absurd (of_decide_eq_true hdec) h

theorem not_mem_candidates_of_admitted_false
    (table : List RuleRecord) {r : RuleRecord} {version behaviorDay cutoff : Nat}
    (h : admitted r version behaviorDay cutoff = false) :
    r ∉ candidates table version behaviorDay cutoff := by
  induction table with
  | nil =>
      simp [candidates_nil]
  | cons x xs ih =>
      by_cases hx : admitted x version behaviorDay cutoff = true
      · have hcx : candidates (x :: xs) version behaviorDay cutoff =
            x :: candidates xs version behaviorDay cutoff := by
          simp [candidates_cons, hx]
        rw [hcx]
        intro hmem
        simp only [List.mem_cons] at hmem
        rcases hmem with rfl | htail
        · rw [h] at hx
          cases hx
        · exact ih htail
      · have hxf : admitted x version behaviorDay cutoff = false := by
          cases hval : admitted x version behaviorDay cutoff with
          | false => rfl
          | true =>
              exfalso
              exact absurd hval hx
        have hcx : candidates (x :: xs) version behaviorDay cutoff =
            candidates xs version behaviorDay cutoff := by
          simp [candidates_cons, hxf]
        rw [hcx]
        exact ih

theorem unadmitted_record_no_effect_on_replay
    (table : List RuleRecord) (c : CaseInput) (r : RuleRecord)
    (h : admitted r c.oldBoundVersion c.behaviorDay (oldCutoff c) = false) :
    replayCandidates (r :: table) c = replayCandidates table c := by
  simp [replayCandidates, candidates_cons, h]

theorem late_known_not_admitted
    (c : CaseInput) (r : RuleRecord)
    (h : oldCutoff c < r.knownOn) :
    admitted r c.oldBoundVersion c.behaviorDay (oldCutoff c) = false := by
  have hnot : ¬ (r.knownOn ≤ oldCutoff c) := by omega
  have hk : decide (r.knownOn ≤ oldCutoff c) = false := decide_false_of_not hnot
  simp [admitted, hk]

theorem late_known_not_in_replay
    (table : List RuleRecord) (c : CaseInput) {r : RuleRecord}
    (h : oldCutoff c < r.knownOn) :
    r ∉ replayCandidates table c := by
  have had : admitted r c.oldBoundVersion c.behaviorDay (oldCutoff c) = false :=
    late_known_not_admitted c r h
  simpa [replayCandidates] using
    (not_mem_candidates_of_admitted_false table had)

theorem late_known_no_effect_on_replay
    (table : List RuleRecord) (c : CaseInput) (r : RuleRecord)
    (h : oldCutoff c < r.knownOn) :
    replayCandidates (r :: table) c = replayCandidates table c := by
  exact unadmitted_record_no_effect_on_replay table c r
    (late_known_not_admitted c r h)

theorem later_interpretation_cannot_cross_version
    (table : List RuleRecord) {r : RuleRecord} {w version behaviorDay cutoff : Nat}
    (hkind : r.kind = RecordKind.interpretation w)
    (hne : w ≠ version) :
    r ∉ candidates table version behaviorDay cutoff := by
  have hk : decide (w = version) = false := decide_false_of_not hne
  have hb : boundTo r version = false := by
    simp [boundTo, hkind, hk]
  have had : admitted r version behaviorDay cutoff = false := by
    simp [admitted, hb]
  exact not_mem_candidates_of_admitted_false table had

theorem later_interpretation_cannot_bypass_transitional
    (table : List RuleRecord) {r : RuleRecord} {version behaviorDay cutoff : Nat}
    (hscope : behaviorAuthorized r behaviorDay = false) :
    r ∉ candidates table version behaviorDay cutoff := by
  have had : admitted r version behaviorDay cutoff = false := by
    simp [admitted, hscope]
  exact not_mem_candidates_of_admitted_false table had

theorem finality_blocks_rewrite
    (table : List RuleRecord) (c : CaseInput)
    (h : c.finality = Finality.locked) :
    presentCandidates table c = replayCandidates table c := by
  simp [presentCandidates, h]

theorem pending_present_basis_eq_current_candidates
    (table : List RuleRecord) (c : CaseInput)
    (h : c.finality = Finality.pending) :
    presentCandidates table c =
      candidates table c.presentVersion c.behaviorDay c.presentReviewDay := by
  simp [presentCandidates, h]

theorem pending_present_excludes_version_mismatch
    (table : List RuleRecord) (c : CaseInput) {r : RuleRecord} {w : Nat}
    (hpending : c.finality = Finality.pending)
    (hkind : r.kind = RecordKind.interpretation w)
    (hne : w ≠ c.presentVersion) :
    r ∉ presentCandidates table c := by
  rw [pending_present_basis_eq_current_candidates table c hpending]
  exact later_interpretation_cannot_cross_version
    (table := table) (version := c.presentVersion)
    (behaviorDay := c.behaviorDay) (cutoff := c.presentReviewDay)
    hkind hne

theorem pending_present_excludes_unauthorized_scope
    (table : List RuleRecord) (c : CaseInput) {r : RuleRecord}
    (hpending : c.finality = Finality.pending)
    (hscope : behaviorAuthorized r c.behaviorDay = false) :
    r ∉ presentCandidates table c := by
  rw [pending_present_basis_eq_current_candidates table c hpending]
  exact later_interpretation_cannot_bypass_transitional
    (table := table) (version := c.presentVersion)
    (behaviorDay := c.behaviorDay) (cutoff := c.presentReviewDay)
    hscope

theorem locked_late_known_no_effect_on_present
    (table : List RuleRecord) (c : CaseInput) (r : RuleRecord)
    (hlock : c.finality = Finality.locked)
    (hlate : oldCutoff c < r.knownOn) :
    presentCandidates (r :: table) c = presentCandidates table c := by
  rw [finality_blocks_rewrite (r :: table) c hlock]
  rw [finality_blocks_rewrite table c hlock]
  exact late_known_no_effect_on_replay table c r hlate

def earlyRecord : RuleRecord :=
  { id := 1
    kind := RecordKind.interpretation 1
    effective := { lo := 1, hi := 20 }
    publishedOn := 8
    knownOn := 9
    transitional := none }

def lateRecord : RuleRecord :=
  { id := 2
    kind := RecordKind.interpretation 1
    effective := { lo := 1, hi := 20 }
    publishedOn := 8
    knownOn := 12
    transitional := none }

def exampleCase : CaseInput :=
  { behaviorDay := 5
    originalDecisionDay := 10
    thenDataCutoff := 10
    presentReviewDay := 20
    oldBoundVersion := 1
    presentVersion := 1
    finality := Finality.pending }

theorem example_same_publication_date :
    earlyRecord.publishedOn = lateRecord.publishedOn := rfl

theorem example_old_available_sets_differ :
    replayCandidates [earlyRecord] exampleCase ≠
      replayCandidates [lateRecord] exampleCase := by
  decide

theorem example_combined_table_old_basis :
    replayCandidates [earlyRecord, lateRecord] exampleCase = [earlyRecord] := by
  decide

end RetrospectiveRuleScope
