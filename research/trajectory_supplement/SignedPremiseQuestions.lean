import Std

namespace SignedPremiseQuestions

abbrev Fact := Nat
abbrev Concl := Nat
abbrev Completion := Fact → Bool

/-! Basic Boolean/list utilities -/

def bAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && bAll p xs

theorem bAll_nil {α : Type} (p : α → Bool) : bAll p [] = true := rfl

theorem bAll_cons {α : Type} (p : α → Bool) (x : α) (xs : List α) :
    bAll p (x :: xs) = (p x && bAll p xs) := rfl

theorem bool_and_true_iff (a b : Bool) :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp

theorem bAll_eq_true_iff {α : Type} (p : α → Bool) (xs : List α) :
    bAll p xs = true ↔ ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil =>
      constructor
      · intro _ x hx
        cases hx
      · intro _
        rfl
  | cons x xs ih =>
      rw [bAll_cons]
      constructor
      · intro h y hy
        rw [bool_and_true_iff] at h
        rw [List.mem_cons] at hy
        cases hy with
        | inl hyx =>
            rw [hyx]
            exact h.1
        | inr hyxs =>
            exact (ih.mp h.2) y hyxs
      · intro h
        rw [bool_and_true_iff]
        constructor
        · exact h x (by rw [List.mem_cons]; exact Or.inl rfl)
        · apply ih.mpr
          intro y hy
          exact h y (by rw [List.mem_cons]; exact Or.inr hy)

def keepWhere {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs =>
      match p x with
      | true => x :: keepWhere p xs
      | false => keepWhere p xs

theorem mem_keepWhere_iff {α : Type} (p : α → Bool) (xs : List α) (a : α) :
    a ∈ keepWhere p xs ↔ a ∈ xs ∧ p a = true := by
  induction xs with
  | nil =>
      constructor
      · intro h
        change a ∈ ([] : List α) at h
        cases h
      · intro h
        cases h.1
  | cons x xs ih =>
      cases hx : p x with
      | false =>
          have hstep : keepWhere p (x :: xs) = keepWhere p xs := by
            simp [keepWhere, hx]
          rw [hstep, ih, List.mem_cons]
          constructor
          · intro h
            exact ⟨Or.inr h.1, h.2⟩
          · intro h
            cases h.1 with
            | inl hax =>
                rw [hax] at h
                rw [hx] at h
                cases h.2
            | inr haxs =>
                exact ⟨haxs, h.2⟩
      | true =>
          have hstep : keepWhere p (x :: xs) = x :: keepWhere p xs := by
            simp [keepWhere, hx]
          rw [hstep, List.mem_cons, ih]
          constructor
          · intro h
            cases h with
            | inl hax =>
                rw [hax]
                exact ⟨List.mem_cons.mpr (Or.inl rfl), hx⟩
            | inr hrest =>
                exact ⟨List.mem_cons.mpr (Or.inr hrest.1), hrest.2⟩
          · intro h
            cases List.mem_cons.mp h.1 with
            | inl hax =>
                exact Or.inl hax
            | inr haxs =>
                exact Or.inr ⟨haxs, h.2⟩

theorem list_eq_nil_iff_no_mem {α : Type} (xs : List α) :
    xs = [] ↔ ∀ x, x ∈ xs → False := by
  cases xs with
  | nil =>
      constructor
      · intro _ x hx
        cases hx
      · intro _
        rfl
  | cons y ys =>
      constructor
      · intro h
        cases h
      · intro h
        have hy : y ∈ y :: ys := by
          rw [List.mem_cons]
          exact Or.inl rfl
        exact False.elim (h y hy)

theorem mem_single_iff {α : Type} (a x : α) :
    x ∈ [a] ↔ x = a := by
  change x ∈ a :: ([] : List α) ↔ x = a
  rw [List.mem_cons]
  constructor
  · intro h
    cases h with
    | inl hx => exact hx
    | inr hnil => cases hnil
  · intro hx
    exact Or.inl hx

theorem mem_pair_iff {α : Type} (a b x : α) :
    x ∈ [a, b] ↔ x = a ∨ x = b := by
  change x ∈ a :: [b] ↔ x = a ∨ x = b
  rw [List.mem_cons]
  constructor
  · intro h
    cases h with
    | inl hxa => exact Or.inl hxa
    | inr hxb =>
        exact Or.inr ((mem_single_iff b x).mp hxb)
  · intro h
    cases h with
    | inl hxa => exact Or.inl hxa
    | inr hxb =>
        exact Or.inr ((mem_single_iff b x).mpr hxb)

def NoDupList {α : Type} : List α → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDupList xs

/-! Signed-premise rules and conflict-aware approval -/

structure Rule where
  pos : List Fact
  neg : List Fact
  concl : Concl

def fires (r : Rule) (w : Completion) : Bool :=
  bAll (fun f => w f) r.pos && bAll (fun f => !(w f)) r.neg

theorem fires_eq_true_iff (r : Rule) (w : Completion) :
    fires r w = true ↔
      (∀ f, f ∈ r.pos → w f = true) ∧
      (∀ f, f ∈ r.neg → w f = false) := by
  unfold fires
  rw [bool_and_true_iff]
  constructor
  · intro h
    constructor
    · exact (bAll_eq_true_iff (fun f => w f) r.pos).mp h.1
    · intro f hf
      have hnot : (!(w f)) = true :=
        (bAll_eq_true_iff (fun f => !(w f)) r.neg).mp h.2 f hf
      cases hw : w f with
      | false => rfl
      | true =>
          rw [hw] at hnot
          have hbad : false = true := hnot
          cases hbad
  · intro h
    constructor
    · exact (bAll_eq_true_iff (fun f => w f) r.pos).mpr h.1
    · apply (bAll_eq_true_iff (fun f => !(w f)) r.neg).mpr
      intro f hf
      have hw : w f = false := h.2 f hf
      rw [hw]
      rfl

inductive Verdict
  | undecided
  | concluded (c : Concl)
  | conflicted

def mergeVerdict : Verdict → Concl → Verdict
  | Verdict.undecided, c => Verdict.concluded c
  | Verdict.concluded c', c =>
      if c = c' then Verdict.concluded c' else Verdict.conflicted
  | Verdict.conflicted, _ => Verdict.conflicted

theorem mergeVerdict_undecided_eq (c : Concl) :
    mergeVerdict Verdict.undecided c = Verdict.concluded c := rfl

theorem mergeVerdict_concluded_eq (c' c : Concl) :
    mergeVerdict (Verdict.concluded c') c =
      (if c = c' then Verdict.concluded c' else Verdict.conflicted) := rfl

theorem mergeVerdict_conflicted_eq (c : Concl) :
    mergeVerdict Verdict.conflicted c = Verdict.conflicted := rfl

theorem mergeVerdict_not_undecided (v : Verdict) (c : Concl) :
    mergeVerdict v c ≠ Verdict.undecided := by
  cases v with
  | undecided =>
      intro h
      rw [mergeVerdict_undecided_eq] at h
      cases h
  | concluded c' =>
      by_cases heq : c = c'
      · intro h
        rw [mergeVerdict_concluded_eq, if_pos heq] at h
        cases h
      · intro h
        rw [mergeVerdict_concluded_eq, if_neg heq] at h
        cases h
  | conflicted =>
      intro h
      rw [mergeVerdict_conflicted_eq] at h
      cases h

theorem mergeVerdict_concluded_components
    (v : Verdict) (d c : Concl)
    (h : mergeVerdict v d = Verdict.concluded c) :
    d = c ∧ (v = Verdict.undecided ∨ v = Verdict.concluded c) := by
  cases v with
  | undecided =>
      rw [mergeVerdict_undecided_eq] at h
      injection h with hdc
      exact ⟨hdc, Or.inl rfl⟩
  | concluded c' =>
      by_cases heq : d = c'
      · rw [mergeVerdict_concluded_eq, if_pos heq] at h
        have hh : Verdict.concluded c' = Verdict.concluded c := h
        injection hh with hc'
        exact ⟨Eq.trans heq hc', Or.inr (congrArg Verdict.concluded hc')⟩
      · rw [mergeVerdict_concluded_eq, if_neg heq] at h
        cases h
  | conflicted =>
      rw [mergeVerdict_conflicted_eq] at h
      cases h

def evalRules : List Rule → Completion → Verdict
  | [], _ => Verdict.undecided
  | r :: rs, w =>
      if fires r w = true then
        mergeVerdict (evalRules rs w) r.concl
      else
        evalRules rs w

theorem evalRules_nil (w : Completion) :
    evalRules [] w = Verdict.undecided := rfl

theorem evalRules_cons (r : Rule) (rs : List Rule) (w : Completion) :
    evalRules (r :: rs) w =
      (if fires r w = true then
        mergeVerdict (evalRules rs w) r.concl
      else
        evalRules rs w) := rfl

theorem evalRules_eq_undecided_iff (rules : List Rule) (w : Completion) :
    evalRules rules w = Verdict.undecided ↔
      ∀ r, r ∈ rules → fires r w = false := by
  induction rules with
  | nil =>
      constructor
      · intro _ r hr
        cases hr
      · intro _
        rfl
  | cons r rs ih =>
      cases hf : fires r w with
      | true =>
          constructor
          · intro h
            have hmerge :
                mergeVerdict (evalRules rs w) r.concl = Verdict.undecided := by
              rw [evalRules_cons, if_pos hf] at h
              exact h
            exact False.elim
              ((mergeVerdict_not_undecided (evalRules rs w) r.concl) hmerge)
          · intro h
            have hr : fires r w = false :=
              h r (by rw [List.mem_cons]; exact Or.inl rfl)
            rw [hf] at hr
            cases hr
      | false =>
          constructor
          · intro h
            have htail : evalRules rs w = Verdict.undecided := by
              have h' := h
              rw [evalRules_cons] at h'
              have hne : ¬ (fires r w = true) := by
                intro ht
                rw [hf] at ht
                cases ht
              rw [if_neg hne] at h'
              exact h'
            intro x hx
            rw [List.mem_cons] at hx
            cases hx with
            | inl hxr =>
                rw [hxr]
                exact hf
            | inr hxrs =>
                exact (ih.mp htail) x hxrs
          · intro h
            have htail : evalRules rs w = Verdict.undecided :=
              ih.mpr (fun x hx =>
                h x (by rw [List.mem_cons]; exact Or.inr hx))
            rw [evalRules_cons]
            have hne : ¬ (fires r w = true) := by
              intro ht
              rw [hf] at ht
              cases ht
            rw [if_neg hne]
            exact htail

theorem evalRules_concluded_fired_eq
    (rules : List Rule) (w : Completion) (c : Concl) :
    evalRules rules w = Verdict.concluded c →
    ∀ r, r ∈ rules → fires r w = true → r.concl = c := by
  induction rules with
  | nil =>
      intro h r hr
      cases hr
  | cons r rs ih =>
      intro h
      cases hf : fires r w with
      | false =>
          have htail : evalRules rs w = Verdict.concluded c := by
            have h' := h
            rw [evalRules_cons] at h'
            have hne : ¬ (fires r w = true) := by
              intro ht
              rw [hf] at ht
              cases ht
            rw [if_neg hne] at h'
            exact h'
          intro x hx hfire
          rw [List.mem_cons] at hx
          cases hx with
          | inl hxr =>
              rw [hxr] at hfire
              rw [hf] at hfire
              cases hfire
          | inr hxrs =>
              exact ih htail x hxrs hfire
      | true =>
          have hmerge :
              mergeVerdict (evalRules rs w) r.concl = Verdict.concluded c := by
            have h' := h
            rw [evalRules_cons] at h'
            rw [if_pos hf] at h'
            exact h'
          have hcomp :=
            mergeVerdict_concluded_components
              (evalRules rs w) r.concl c hmerge
          have hd : r.concl = c := hcomp.1
          intro x hx hfire
          rw [List.mem_cons] at hx
          cases hx with
          | inl hxr =>
              rw [hxr]
              exact hd
          | inr hxrs =>
              rcases hcomp.2 with hvUndec | hvConcl
              · have hno := (evalRules_eq_undecided_iff rs w).mp hvUndec
                have hfalse : fires x w = false := hno x hxrs
                rw [hfire] at hfalse
                cases hfalse
              · exact ih hvConcl x hxrs hfire

theorem evalRules_conflicted_of_two_firing
    (rules : List Rule) (w : Completion) (r1 r2 : Rule)
    (h1 : r1 ∈ rules) (h2 : r2 ∈ rules)
    (hf1 : fires r1 w = true) (hf2 : fires r2 w = true)
    (hc : r1.concl ≠ r2.concl) :
    evalRules rules w = Verdict.conflicted := by
  cases hv : evalRules rules w with
  | conflicted => rfl
  | undecided =>
      have hno := (evalRules_eq_undecided_iff rules w).mp hv
      have hfalse : fires r1 w = false := hno r1 h1
      rw [hf1] at hfalse
      cases hfalse
  | concluded c =>
      have hc1 : r1.concl = c :=
        evalRules_concluded_fired_eq rules w c hv r1 h1 hf1
      have hc2 : r2.concl = c :=
        evalRules_concluded_fired_eq rules w c hv r2 h2 hf2
      exact False.elim (hc (Eq.trans hc1 hc2.symm))

def decisionOf (rules : List Rule) (w : Completion) : Option Concl :=
  match evalRules rules w with
  | Verdict.concluded c => some c
  | _ => none

theorem no_decision_of_conflicting_rules
    (rules : List Rule) (w : Completion) (r1 r2 : Rule)
    (h1 : r1 ∈ rules) (h2 : r2 ∈ rules)
    (hf1 : fires r1 w = true) (hf2 : fires r2 w = true)
    (hc : r1.concl ≠ r2.concl) :
    decisionOf rules w = none := by
  unfold decisionOf
  rw [evalRules_conflicted_of_two_firing
    rules w r1 r2 h1 h2 hf1 hf2 hc]

/-! Answers, difference sets, and separation -/

def answers : List Fact → Completion → List Bool
  | [], _ => []
  | f :: fs, w => w f :: answers fs w

theorem answers_eq_iff (qs : List Fact) (w1 w2 : Completion) :
    answers qs w1 = answers qs w2 ↔
      ∀ f, f ∈ qs → w1 f = w2 f := by
  induction qs with
  | nil =>
      constructor
      · intro _ f hf
        cases hf
      · intro _
        rfl
  | cons f fs ih =>
      constructor
      · intro h x hx
        have hcons : w1 f :: answers fs w1 = w2 f :: answers fs w2 := h
        injection hcons with hhead htail
        rw [List.mem_cons] at hx
        cases hx with
        | inl hxf =>
            rw [hxf]
            exact hhead
        | inr hxfs =>
            exact (ih.mp htail) x hxfs
      · intro h
        have hhead : w1 f = w2 f :=
          h f (by rw [List.mem_cons]; exact Or.inl rfl)
        have htail : answers fs w1 = answers fs w2 :=
          ih.mpr (fun x hx =>
            h x (by rw [List.mem_cons]; exact Or.inr hx))
        change w1 f :: answers fs w1 = w2 f :: answers fs w2
        rw [hhead, htail]

def SeparatesPair (qs : List Fact) (w1 w2 : Completion) : Prop :=
  ∃ f, f ∈ qs ∧ w1 f ≠ w2 f

theorem answers_ne_imp_separates (qs : List Fact) (w1 w2 : Completion) :
    answers qs w1 ≠ answers qs w2 → SeparatesPair qs w1 w2 := by
  induction qs with
  | nil =>
      intro hne
      have heq : answers [] w1 = answers [] w2 := rfl
      exact False.elim (hne heq)
  | cons f fs ih =>
      intro hne
      by_cases hhead : w1 f = w2 f
      · have htailne : answers fs w1 ≠ answers fs w2 := by
          intro htail
          apply hne
          change w1 f :: answers fs w1 = w2 f :: answers fs w2
          rw [hhead, htail]
        rcases ih htailne with ⟨x, hx, hxneq⟩
        refine ⟨x, ?_, hxneq⟩
        rw [List.mem_cons]
        exact Or.inr hx
      · refine ⟨f, ?_, hhead⟩
        rw [List.mem_cons]
        exact Or.inl rfl

theorem separates_iff_answers_ne (qs : List Fact) (w1 w2 : Completion) :
    SeparatesPair qs w1 w2 ↔ answers qs w1 ≠ answers qs w2 := by
  constructor
  · intro h heq
    rcases h with ⟨f, hf, hneq⟩
    have hsame := (answers_eq_iff qs w1 w2).mp heq f hf
    exact hneq hsame
  · intro hne
    exact answers_ne_imp_separates qs w1 w2 hne

def boolDiff : Bool → Bool → Bool
  | true, false => true
  | false, true => true
  | _, _ => false

theorem boolDiff_eq_true_iff (a b : Bool) :
    boolDiff a b = true ↔ a ≠ b := by
  cases a <;> cases b <;> simp [boolDiff]

def diff (queryable : List Fact) (w1 w2 : Completion) : List Fact :=
  keepWhere (fun f => boolDiff (w1 f) (w2 f)) queryable

theorem mem_diff_iff (queryable : List Fact) (w1 w2 : Completion) (f : Fact) :
    f ∈ diff queryable w1 w2 ↔ f ∈ queryable ∧ w1 f ≠ w2 f := by
  unfold diff
  rw [mem_keepWhere_iff]
  constructor
  · intro h
    exact ⟨h.1, (boolDiff_eq_true_iff (w1 f) (w2 f)).mp h.2⟩
  · intro h
    exact ⟨h.1, (boolDiff_eq_true_iff (w1 f) (w2 f)).mpr h.2⟩

def Hits (qs D : List Fact) : Prop :=
  ∃ f, f ∈ qs ∧ f ∈ D

theorem hits_diff_iff_separates
    (queryable qs : List Fact) (w1 w2 : Completion)
    (hsub : ∀ f, f ∈ qs → f ∈ queryable) :
    Hits qs (diff queryable w1 w2) ↔ SeparatesPair qs w1 w2 := by
  constructor
  · intro h
    rcases h with ⟨f, hfq, hfd⟩
    have hd := (mem_diff_iff queryable w1 w2 f).mp hfd
    exact ⟨f, hfq, hd.2⟩
  · intro h
    rcases h with ⟨f, hfq, hneq⟩
    have hdq : f ∈ queryable := hsub f hfq
    exact ⟨f, hfq, (mem_diff_iff queryable w1 w2 f).mpr ⟨hdq, hneq⟩⟩

theorem diff_empty_symm (queryable : List Fact) (w1 w2 : Completion)
    (h : diff queryable w1 w2 = []) :
    diff queryable w2 w1 = [] := by
  have hno : ∀ x, x ∈ diff queryable w1 w2 → False :=
    (list_eq_nil_iff_no_mem (diff queryable w1 w2)).mp h
  apply (list_eq_nil_iff_no_mem (diff queryable w2 w1)).mpr
  intro x hx
  have hx' := (mem_diff_iff queryable w2 w1 x).mp hx
  have hneq : w1 x ≠ w2 x := by
    intro heq
    exact hx'.2 heq.symm
  exact hno x ((mem_diff_iff queryable w1 w2 x).mpr ⟨hx'.1, hneq⟩)

def bEqBool : Bool → Bool → Bool
  | true, true => true
  | false, false => true
  | _, _ => false

theorem bEqBool_eq_true_iff (a b : Bool) :
    bEqBool a b = true ↔ a = b := by
  cases a <;> cases b <;> simp [bEqBool]

def listBoolEq : List Bool → List Bool → Bool
  | [], [] => true
  | a :: as, b :: bs => bEqBool a b && listBoolEq as bs
  | _, _ => false

theorem listBoolEq_eq_true_iff (xs ys : List Bool) :
    listBoolEq xs ys = true ↔ xs = ys := by
  revert ys
  induction xs with
  | nil =>
      intro ys
      cases ys with
      | nil =>
          constructor
          · intro _
            rfl
          · intro _
            rfl
      | cons y ys =>
          constructor
          · intro h
            cases h
          · intro h
            cases h
  | cons x xs ih =>
      intro ys
      cases ys with
      | nil =>
          constructor
          · intro h
            cases h
          · intro h
            cases h
      | cons y ys =>
          have hstep : listBoolEq (x :: xs) (y :: ys) =
              (bEqBool x y && listBoolEq xs ys) := rfl
          rw [hstep, bool_and_true_iff, bEqBool_eq_true_iff, ih ys]
          constructor
          · intro h
            rcases h with ⟨hxy, hxs⟩
            rw [hxy, hxs]
          · intro h
            injection h with hxy hxs
            exact ⟨hxy, hxs⟩

/-! Valid query sets, hitting all difference sets, and answer cells -/

def IsQuestionSet (queryable qs : List Fact) : Prop :=
  NoDupList qs ∧ ∀ f, f ∈ qs → f ∈ queryable

def Valid (queryable : List Fact) (allowed : List Completion)
    (rules : List Rule) (qs : List Fact) : Prop :=
  IsQuestionSet queryable qs ∧
  ∀ w1, w1 ∈ allowed → ∀ w2, w2 ∈ allowed →
    decisionOf rules w1 ≠ decisionOf rules w2 →
    SeparatesPair qs w1 w2

def HittingAllDiff (queryable : List Fact) (allowed : List Completion)
    (rules : List Rule) (qs : List Fact) : Prop :=
  IsQuestionSet queryable qs ∧
  ∀ w1, w1 ∈ allowed → ∀ w2, w2 ∈ allowed →
    decisionOf rules w1 ≠ decisionOf rules w2 →
    Hits qs (diff queryable w1 w2)

theorem valid_iff_hittingAllDiff
    (queryable : List Fact) (allowed : List Completion)
    (rules : List Rule) (qs : List Fact) :
    Valid queryable allowed rules qs ↔
    HittingAllDiff queryable allowed rules qs := by
  constructor
  · intro hv
    rcases hv with ⟨hset, hsep⟩
    refine ⟨hset, ?_⟩
    intro w1 h1 w2 h2 hne
    exact (hits_diff_iff_separates queryable qs w1 w2 hset.2).mpr
      (hsep w1 h1 w2 h2 hne)
  · intro hh
    rcases hh with ⟨hset, hhit⟩
    refine ⟨hset, ?_⟩
    intro w1 h1 w2 h2 hne
    exact (hits_diff_iff_separates queryable qs w1 w2 hset.2).mp
      (hhit w1 h1 w2 h2 hne)

def compatibleByAnswers
    (allowed : List Completion) (qs : List Fact) (ans : List Bool) :
    List Completion :=
  keepWhere (fun w => listBoolEq (answers qs w) ans) allowed

def ReportsConflictByAnswers
    (allowed : List Completion) (qs : List Fact) (ans : List Bool) : Prop :=
  compatibleByAnswers allowed qs ans = []

theorem mem_compatibleByAnswers_iff
    (allowed : List Completion) (qs : List Fact) (ans : List Bool)
    (w : Completion) :
    w ∈ compatibleByAnswers allowed qs ans ↔
      w ∈ allowed ∧ answers qs w = ans := by
  unfold compatibleByAnswers
  rw [mem_keepWhere_iff]
  constructor
  · intro h
    exact ⟨h.1, (listBoolEq_eq_true_iff (answers qs w) ans).mp h.2⟩
  · intro h
    exact ⟨h.1, (listBoolEq_eq_true_iff (answers qs w) ans).mpr h.2⟩

theorem reportsConflictByAnswers_iff
    (allowed : List Completion) (qs : List Fact) (ans : List Bool) :
    ReportsConflictByAnswers allowed qs ans ↔
      ∀ w, w ∈ allowed → answers qs w ≠ ans := by
  unfold ReportsConflictByAnswers
  constructor
  · intro hnil w hw heq
    have hmem : w ∈ compatibleByAnswers allowed qs ans :=
      (mem_compatibleByAnswers_iff allowed qs ans w).mpr ⟨hw, heq⟩
    rw [hnil] at hmem
    cases hmem
  · intro h
    apply (list_eq_nil_iff_no_mem (compatibleByAnswers allowed qs ans)).mpr
    intro w hw
    rcases (mem_compatibleByAnswers_iff allowed qs ans w).mp hw with
      ⟨hwAll, heq⟩
    exact h w hwAll heq

theorem valid_gives_uniform_decision_on_answer_cell
    (queryable : List Fact) (allowed : List Completion)
    (rules : List Rule) (qs : List Fact) (ans : List Bool)
    (hv : Valid queryable allowed rules qs)
    (w1 w2 : Completion)
    (h1 : w1 ∈ compatibleByAnswers allowed qs ans)
    (h2 : w2 ∈ compatibleByAnswers allowed qs ans) :
    decisionOf rules w1 = decisionOf rules w2 := by
  have hm1 := (mem_compatibleByAnswers_iff allowed qs ans w1).mp h1
  have hm2 := (mem_compatibleByAnswers_iff allowed qs ans w2).mp h2
  rcases hm1 with ⟨hw1, ha1⟩
  rcases hm2 with ⟨hw2, ha2⟩
  by_cases hdec : decisionOf rules w1 = decisionOf rules w2
  · exact hdec
  · exfalso
    have hsep : SeparatesPair qs w1 w2 := hv.2 w1 hw1 w2 hw2 hdec
    have hneAns : answers qs w1 ≠ answers qs w2 :=
      (separates_iff_answers_ne qs w1 w2).mp hsep
    apply hneAns
    rw [ha1, ha2]

/-! Empty difference witnesses and witness search -/

def EmptyDiffWitness (queryable : List Fact) (allowed : List Completion)
    (rules : List Rule) (w1 w2 : Completion) : Prop :=
  w1 ∈ allowed ∧ w2 ∈ allowed ∧
  decisionOf rules w1 ≠ decisionOf rules w2 ∧
  diff queryable w1 w2 = []

theorem no_valid_of_emptyDiffWitness
    (queryable : List Fact) (allowed : List Completion)
    (rules : List Rule) (qs : List Fact) (w1 w2 : Completion)
    (hw : EmptyDiffWitness queryable allowed rules w1 w2) :
    ¬ Valid queryable allowed rules qs := by
  intro hv
  rcases hw with ⟨h1, h2, hne, hempty⟩
  have hsep : SeparatesPair qs w1 w2 :=
    hv.2 w1 h1 w2 h2 hne
  have hhit : Hits qs (diff queryable w1 w2) :=
    (hits_diff_iff_separates queryable qs w1 w2 hv.1.2).mpr hsep
  rcases hhit with ⟨f, _hfq, hfd⟩
  rw [hempty] at hfd
  cases hfd

def findWithHead (queryable : List Fact) (rules : List Rule)
    (w1 : Completion) : List Completion → Option (Completion × Completion)
  | [] => none
  | w2 :: rest =>
      if decisionOf rules w1 ≠ decisionOf rules w2 then
        if diff queryable w1 w2 = [] then
          some (w1, w2)
        else
          findWithHead queryable rules w1 rest
      else
        findWithHead queryable rules w1 rest

theorem findWithHead_nil (queryable : List Fact) (rules : List Rule)
    (w1 : Completion) :
    findWithHead queryable rules w1 [] = none := rfl

theorem findWithHead_cons (queryable : List Fact) (rules : List Rule)
    (w1 w2 : Completion) (rest : List Completion) :
    findWithHead queryable rules w1 (w2 :: rest) =
      if decisionOf rules w1 ≠ decisionOf rules w2 then
        (if diff queryable w1 w2 = [] then
          some (w1, w2)
        else
          findWithHead queryable rules w1 rest)
      else
        findWithHead queryable rules w1 rest := rfl

def findUnseparable (queryable : List Fact) (rules : List Rule) :
    List Completion → Option (Completion × Completion)
  | [] => none
  | w1 :: rest =>
      match findWithHead queryable rules w1 rest with
      | some p => some p
      | none => findUnseparable queryable rules rest

theorem findUnseparable_nil (queryable : List Fact) (rules : List Rule) :
    findUnseparable queryable rules [] = none := rfl

theorem findUnseparable_cons (queryable : List Fact) (rules : List Rule)
    (w1 : Completion) (rest : List Completion) :
    findUnseparable queryable rules (w1 :: rest) =
      match findWithHead queryable rules w1 rest with
      | some p => some p
      | none => findUnseparable queryable rules rest := rfl

theorem findWithHead_sound
    (queryable : List Fact) (rules : List Rule) (w1 : Completion)
    (rest : List Completion) (a b : Completion) :
    findWithHead queryable rules w1 rest = some (a, b) →
    a = w1 ∧ b ∈ rest ∧
      decisionOf rules w1 ≠ decisionOf rules b ∧
      diff queryable w1 b = [] := by
  induction rest with
  | nil =>
      intro h
      rw [findWithHead_nil] at h
      cases h
  | cons x xs ih =>
      intro h
      rw [findWithHead_cons] at h
      by_cases hne : decisionOf rules w1 ≠ decisionOf rules x
      · rw [if_pos hne] at h
        by_cases hempty : diff queryable w1 x = []
        · rw [if_pos hempty] at h
          injection h with hpair
          injection hpair with ha hb
          refine ⟨ha.symm, ?_, ?_, ?_⟩
          · rw [List.mem_cons]
            exact Or.inl hb.symm
          · rw [hb] at hne
            exact hne
          · rw [hb] at hempty
            exact hempty
        · rw [if_neg hempty] at h
          rcases ih h with ⟨ha, hbmem, hne', hempty'⟩
          refine ⟨ha, ?_, hne', hempty'⟩
          rw [List.mem_cons]
          exact Or.inr hbmem
      · rw [if_neg hne] at h
        rcases ih h with ⟨ha, hbmem, hne', hempty'⟩
        refine ⟨ha, ?_, hne', hempty'⟩
        rw [List.mem_cons]
        exact Or.inr hbmem

theorem findWithHead_complete
    (queryable : List Fact) (rules : List Rule) (w1 : Completion)
    (rest : List Completion) (w2 : Completion) :
    w2 ∈ rest →
    decisionOf rules w1 ≠ decisionOf rules w2 →
    diff queryable w1 w2 = [] →
    ∃ p, findWithHead queryable rules w1 rest = some p := by
  induction rest with
  | nil =>
      intro hmem hne hempty
      cases hmem
  | cons x xs ih =>
      intro hmem hne hempty
      rw [List.mem_cons] at hmem
      cases hmem with
      | inl hx =>
          have hne' : decisionOf rules w1 ≠ decisionOf rules x := by
            rw [hx] at hne
            exact hne
          have hempty' : diff queryable w1 x = [] := by
            rw [hx] at hempty
            exact hempty
          rw [findWithHead_cons, if_pos hne', if_pos hempty']
          exact ⟨(w1, x), rfl⟩
      | inr hxs =>
          rw [findWithHead_cons]
          by_cases hxne : decisionOf rules w1 ≠ decisionOf rules x
          · by_cases hxempty : diff queryable w1 x = []
            · rw [if_pos hxne, if_pos hxempty]
              exact ⟨(w1, x), rfl⟩
            · rw [if_pos hxne, if_neg hxempty]
              exact ih hxs hne hempty
          · rw [if_neg hxne]
            exact ih hxs hne hempty

theorem findUnseparable_sound
    (queryable : List Fact) (rules : List Rule)
    (allowed : List Completion) (w1 w2 : Completion) :
    findUnseparable queryable rules allowed = some (w1, w2) →
    EmptyDiffWitness queryable allowed rules w1 w2 := by
  induction allowed with
  | nil =>
      intro h
      rw [findUnseparable_nil] at h
      cases h
  | cons head rest ih =>
      intro h
      rw [findUnseparable_cons] at h
      cases hopt : findWithHead queryable rules head rest with
      | some p =>
          simp only [hopt] at h
          rcases p with ⟨a, b⟩
          injection h with hpair
          injection hpair with ha hb
          have hs := findWithHead_sound
            queryable rules head rest a b hopt
          rcases hs with ⟨hahead, hbmem, hne, hempty⟩
          have hw1 : w1 = head := Eq.trans ha.symm hahead
          have hw2 : w2 = b := hb.symm
          refine ⟨?_, ?_, ?_, ?_⟩
          · rw [List.mem_cons]
            exact Or.inl hw1
          · rw [List.mem_cons, hw2]
            exact Or.inr hbmem
          · rw [hw1, hw2]
            exact hne
          · rw [hw1, hw2]
            exact hempty
      | none =>
          simp only [hopt] at h
          rcases ih h with ⟨h1, h2, hne, hempty⟩
          refine ⟨?_, ?_, hne, hempty⟩
          · rw [List.mem_cons]
            exact Or.inr h1
          · rw [List.mem_cons]
            exact Or.inr h2

theorem findUnseparable_complete
    (queryable : List Fact) (rules : List Rule)
    (allowed : List Completion) :
    (∃ a, a ∈ allowed ∧ ∃ b, b ∈ allowed ∧
      decisionOf rules a ≠ decisionOf rules b ∧
      diff queryable a b = []) →
    ∃ p : Completion × Completion,
      findUnseparable queryable rules allowed = some p := by
  induction allowed with
  | nil =>
      intro hex
      rcases hex with ⟨a, ha, _⟩
      cases ha
  | cons head rest ih =>
      intro hex
      rcases hex with ⟨a, ha, b, hb, hne, hempty⟩
      rw [List.mem_cons] at ha
      rw [List.mem_cons] at hb
      cases hopt : findWithHead queryable rules head rest with
      | some p =>
          exact ⟨p, by simp [findUnseparable_cons, hopt]⟩
      | none =>
          rw [findUnseparable_cons, hopt]
          change ∃ q : Completion × Completion,
            findUnseparable queryable rules rest = some q
          cases ha with
          | inl haHead =>
              cases hb with
              | inl hbHead =>
                  rw [haHead, hbHead] at hne
                  exact False.elim (hne rfl)
              | inr hbRest =>
                  have hne' : decisionOf rules head ≠ decisionOf rules b := by
                    have htmp := hne
                    rw [haHead] at htmp
                    exact htmp
                  have hempty' : diff queryable head b = [] := by
                    have htmp := hempty
                    rw [haHead] at htmp
                    exact htmp
                  rcases findWithHead_complete
                    queryable rules head rest b hbRest hne' hempty' with ⟨p, hp⟩
                  rw [hopt] at hp
                  cases hp
          | inr haRest =>
              cases hb with
              | inl hbHead =>
                  have hne_ab : decisionOf rules a ≠ decisionOf rules head := by
                    have htmp := hne
                    rw [hbHead] at htmp
                    exact htmp
                  have hne_ba : decisionOf rules head ≠ decisionOf rules a := by
                    intro hEq
                    exact hne_ab hEq.symm
                  have hempty_ahead : diff queryable a head = [] := by
                    have htmp := hempty
                    rw [hbHead] at htmp
                    exact htmp
                  have hempty_heada : diff queryable head a = [] :=
                    diff_empty_symm queryable a head hempty_ahead
                  rcases findWithHead_complete
                    queryable rules head rest a haRest hne_ba hempty_heada with ⟨p, hp⟩
                  rw [hopt] at hp
                  cases hp
              | inr hbRest =>
                  exact ih ⟨a, haRest, b, hbRest, hne, hempty⟩

theorem emptyDiffWitness_returned
    (queryable : List Fact) (rules : List Rule)
    (allowed : List Completion)
    (hex : ∃ a, a ∈ allowed ∧ ∃ b, b ∈ allowed ∧
      decisionOf rules a ≠ decisionOf rules b ∧
      diff queryable a b = []) :
    ∃ p : Completion × Completion,
      findUnseparable queryable rules allowed = some p ∧
      EmptyDiffWitness queryable allowed rules p.1 p.2 := by
  rcases findUnseparable_complete queryable rules allowed hex with ⟨p, hp⟩
  rcases p with ⟨a, b⟩
  refine ⟨(a, b), hp, ?_⟩
  exact findUnseparable_sound queryable rules allowed a b hp

theorem no_emptyDiffWitness_of_find_none
    (queryable : List Fact) (rules : List Rule)
    (allowed : List Completion)
    (hnone : findUnseparable queryable rules allowed = none) :
    ¬ ∃ a, a ∈ allowed ∧ ∃ b, b ∈ allowed ∧
      decisionOf rules a ≠ decisionOf rules b ∧
      diff queryable a b = [] := by
  intro hex
  rcases findUnseparable_complete queryable rules allowed hex with ⟨p, hp⟩
  rw [hnone] at hp
  cases hp

/-! Inclusion minimality and minimum cardinality -/

def Included (a b : List Fact) : Prop :=
  ∀ f, f ∈ a → f ∈ b

def StrictIncluded (a b : List Fact) : Prop :=
  Included a b ∧ ∃ f, f ∈ b ∧ f ∉ a

def InclusionMinimalValid
    (queryable : List Fact) (allowed : List Completion)
    (rules : List Rule) (qs : List Fact) : Prop :=
  Valid queryable allowed rules qs ∧
  ∀ qs', Valid queryable allowed rules qs' → ¬ StrictIncluded qs' qs

def InclusionMinimalHitting
    (queryable : List Fact) (allowed : List Completion)
    (rules : List Rule) (qs : List Fact) : Prop :=
  HittingAllDiff queryable allowed rules qs ∧
  ∀ qs', HittingAllDiff queryable allowed rules qs' → ¬ StrictIncluded qs' qs

theorem inclusion_minimal_valid_iff_hitting
    (queryable : List Fact) (allowed : List Completion)
    (rules : List Rule) (qs : List Fact) :
    InclusionMinimalValid queryable allowed rules qs ↔
    InclusionMinimalHitting queryable allowed rules qs := by
  constructor
  · intro h
    refine ⟨(valid_iff_hittingAllDiff queryable allowed rules qs).mp h.1, ?_⟩
    intro qs' hhit hs
    exact h.2 qs'
      ((valid_iff_hittingAllDiff queryable allowed rules qs').mpr hhit) hs
  · intro h
    refine ⟨(valid_iff_hittingAllDiff queryable allowed rules qs).mpr h.1, ?_⟩
    intro qs' hvalid hs
    exact h.2 qs'
      ((valid_iff_hittingAllDiff queryable allowed rules qs').mp hvalid) hs

def MinimumCardAmongMinimalValid
    (queryable : List Fact) (allowed : List Completion)
    (rules : List Rule) (k : Nat) : Prop :=
  ∃ qs, InclusionMinimalValid queryable allowed rules qs ∧
    qs.length = k ∧
    ∀ qs', InclusionMinimalValid queryable allowed rules qs' →
      k ≤ qs'.length

def MinimumCardAmongMinimalHitting
    (queryable : List Fact) (allowed : List Completion)
    (rules : List Rule) (k : Nat) : Prop :=
  ∃ qs, InclusionMinimalHitting queryable allowed rules qs ∧
    qs.length = k ∧
    ∀ qs', InclusionMinimalHitting queryable allowed rules qs' →
      k ≤ qs'.length

theorem minimumCard_valid_iff_hitting
    (queryable : List Fact) (allowed : List Completion)
    (rules : List Rule) (k : Nat) :
    MinimumCardAmongMinimalValid queryable allowed rules k ↔
    MinimumCardAmongMinimalHitting queryable allowed rules k := by
  constructor
  · intro h
    rcases h with ⟨qs, hmin, hlen, hleast⟩
    refine ⟨qs, (inclusion_minimal_valid_iff_hitting
      queryable allowed rules qs).mp hmin, hlen, ?_⟩
    intro qs' hmin'
    exact hleast qs' ((inclusion_minimal_valid_iff_hitting
      queryable allowed rules qs').mpr hmin')
  · intro h
    rcases h with ⟨qs, hmin, hlen, hleast⟩
    refine ⟨qs, (inclusion_minimal_valid_iff_hitting
      queryable allowed rules qs).mpr hmin, hlen, ?_⟩
    intro qs' hmin'
    exact hleast qs' ((inclusion_minimal_valid_iff_hitting
      queryable allowed rules qs').mp hmin')

/-! Concrete example: asking only positive premises omits the defense -/

def exampleRule : Rule :=
  { pos := [0], neg := [1], concl := 7 }

def exampleRules : List Rule := [exampleRule]

def noDefense : Completion :=
  fun f => if f = 1 then false else true

def withDefense : Completion :=
  fun _ => true

def exampleAllowed : List Completion := [noDefense, withDefense]
def exampleQueryable : List Fact := [0, 1]
def positiveOnly : List Fact := [0]
def withNegative : List Fact := [0, 1]

theorem mem_exampleAllowed (w : Completion) :
    w ∈ exampleAllowed ↔ w = noDefense ∨ w = withDefense := by
  change w ∈ [noDefense, withDefense] ↔
    w = noDefense ∨ w = withDefense
  exact mem_pair_iff noDefense withDefense w

theorem example_noDefense_decision :
    decisionOf exampleRules noDefense = some 7 := by
  decide

theorem example_withDefense_decision :
    decisionOf exampleRules withDefense = none := by
  decide

theorem example_decisions_differ :
    decisionOf exampleRules noDefense ≠ decisionOf exampleRules withDefense := by
  rw [example_noDefense_decision, example_withDefense_decision]
  intro h
  cases h

theorem positiveOnly_not_separates :
    ¬ SeparatesPair positiveOnly noDefense withDefense := by
  intro h
  rcases h with ⟨f, hf, hdiff⟩
  change f ∈ [0] at hf
  have hf0 : f = 0 := (mem_single_iff 0 f).mp hf
  rw [hf0] at hdiff
  have h1 : noDefense 0 = true := by decide
  have h2 : withDefense 0 = true := rfl
  rw [h1, h2] at hdiff
  exact hdiff rfl

theorem withNegative_separates :
    SeparatesPair withNegative noDefense withDefense := by
  refine ⟨1, ?_, ?_⟩
  · change 1 ∈ [0, 1]
    exact (mem_pair_iff 0 1 1).mpr (Or.inr rfl)
  · intro h
    have h1 : noDefense 1 = false := by decide
    have h2 : withDefense 1 = true := rfl
    rw [h1, h2] at h
    cases h

theorem positive_only_misses_defense :
    ¬ Valid exampleQueryable exampleAllowed exampleRules positiveOnly := by
  intro hv
  have hmem1 : noDefense ∈ exampleAllowed :=
    (mem_exampleAllowed noDefense).mpr (Or.inl rfl)
  have hmem2 : withDefense ∈ exampleAllowed :=
    (mem_exampleAllowed withDefense).mpr (Or.inr rfl)
  have hsep : SeparatesPair positiveOnly noDefense withDefense :=
    hv.2 noDefense hmem1 withDefense hmem2 example_decisions_differ
  exact positiveOnly_not_separates hsep

theorem exampleQueryable_noDup : NoDupList exampleQueryable := by
  change 0 ∉ [1] ∧ (1 ∉ [] ∧ True)
  constructor
  · intro h
    have h01 : 0 = 1 := (mem_single_iff 1 0).mp h
    cases h01
  · constructor
    · intro h
      cases h
    · trivial

theorem with_negative_separates_and_valid :
    Valid exampleQueryable exampleAllowed exampleRules withNegative := by
  constructor
  · constructor
    · change NoDupList [0, 1]
      exact exampleQueryable_noDup
    · intro f hf
      exact hf
  · intro w1 hw1 w2 hw2 hne
    rcases (mem_exampleAllowed w1).mp hw1 with h1 | h1 <;>
    rcases (mem_exampleAllowed w2).mp hw2 with h2 | h2
    · rw [h1, h2] at hne
      exact False.elim (hne rfl)
    · rw [h1, h2]
      exact withNegative_separates
    · rw [h1, h2]
      refine ⟨1, ?_, ?_⟩
      · change 1 ∈ [0, 1]
        exact (mem_pair_iff 0 1 1).mpr (Or.inr rfl)
      · intro hval
        have hd : noDefense 1 = false := by decide
        have ht : withDefense 1 = true := rfl
        rw [hd, ht] at hval
        cases hval
    · rw [h1, h2] at hne
      exact False.elim (hne rfl)

/-! Evidence filtering, withdrawal, and formal qualification -/

abbrev Evidence := List (Fact × Bool)

def consistentBool (w : Completion) (ev : Evidence) : Bool :=
  bAll (fun e => bEqBool (w e.1) e.2) ev

theorem consistentBool_eq_true_iff (w : Completion) (ev : Evidence) :
    consistentBool w ev = true ↔
      ∀ e, e ∈ ev → w e.1 = e.2 := by
  unfold consistentBool
  rw [bAll_eq_true_iff]
  constructor
  · intro h e he
    exact (bEqBool_eq_true_iff (w e.1) e.2).mp (h e he)
  · intro h e he
    exact (bEqBool_eq_true_iff (w e.1) e.2).mpr (h e he)

def compatibleWithEvidence
    (allowed : List Completion) (ev : Evidence) : List Completion :=
  keepWhere (fun w => consistentBool w ev) allowed

theorem mem_compatibleWithEvidence_iff
    (allowed : List Completion) (ev : Evidence) (w : Completion) :
    w ∈ compatibleWithEvidence allowed ev ↔
      w ∈ allowed ∧ consistentBool w ev = true := by
  unfold compatibleWithEvidence
  exact mem_keepWhere_iff (fun w => consistentBool w ev) allowed w

theorem consistentBool_cons_true
    (w : Completion) (e : Fact × Bool) (rest : Evidence)
    (h : consistentBool w (e :: rest) = true) :
    consistentBool w rest = true := by
  have h' := (consistentBool_eq_true_iff w (e :: rest)).mp h
  apply (consistentBool_eq_true_iff w rest).mpr
  intro x hx
  exact h' x (by rw [List.mem_cons]; exact Or.inr hx)

theorem compatibleWithEvidence_cons_subset
    (allowed : List Completion) (e : Fact × Bool) (rest : Evidence)
    (w : Completion)
    (h : w ∈ compatibleWithEvidence allowed (e :: rest)) :
    w ∈ compatibleWithEvidence allowed rest := by
  rcases (mem_compatibleWithEvidence_iff allowed (e :: rest) w).mp h with
    ⟨hbase, hcons⟩
  exact (mem_compatibleWithEvidence_iff allowed rest w).mpr
    ⟨hbase, consistentBool_cons_true w e rest hcons⟩

def ReportsConflict (allowed : List Completion) (ev : Evidence) : Prop :=
  compatibleWithEvidence allowed ev = []

theorem reportsConflict_iff_no_compatible
    (allowed : List Completion) (ev : Evidence) :
    ReportsConflict allowed ev ↔
      ∀ w, w ∈ allowed → consistentBool w ev = false := by
  unfold ReportsConflict
  constructor
  · intro hnil w hw
    cases hc : consistentBool w ev with
    | false => rfl
    | true =>
        have hmem : w ∈ compatibleWithEvidence allowed ev :=
          (mem_compatibleWithEvidence_iff allowed ev w).mpr ⟨hw, hc⟩
        rw [hnil] at hmem
        cases hmem
  · intro h
    apply (list_eq_nil_iff_no_mem (compatibleWithEvidence allowed ev)).mpr
    intro w hw
    rcases (mem_compatibleWithEvidence_iff allowed ev w).mp hw with
      ⟨hwAll, hc⟩
    have hf := h w hwAll
    rw [hf] at hc
    cases hc

theorem excluded_completion_reconsidered_after_withdrawal
    (allowed : List Completion) (e : Fact × Bool) (rest : Evidence)
    (w : Completion)
    (hbase : w ∈ allowed)
    (hrest : consistentBool w rest = true)
    (hnotcons : consistentBool w (e :: rest) = false) :
    w ∉ compatibleWithEvidence allowed (e :: rest) ∧
    w ∈ compatibleWithEvidence allowed rest := by
  constructor
  · intro hmem
    have hc := (mem_compatibleWithEvidence_iff allowed (e :: rest) w).mp hmem
    have htrue : consistentBool w (e :: rest) = true := hc.2
    rw [hnotcons] at htrue
    cases htrue
  · exact (mem_compatibleWithEvidence_iff allowed rest w).mpr
      ⟨hbase, hrest⟩

def FormalQualification (rules : List Rule) (allowed : List Completion)
    (ev : Evidence) (c : Concl) (w : Completion) : Prop :=
  w ∈ compatibleWithEvidence allowed ev ∧ decisionOf rules w = some c

theorem formalQualification_iff
    (rules : List Rule) (allowed : List Completion)
    (ev : Evidence) (c : Concl) (w : Completion) :
    FormalQualification rules allowed ev c w ↔
      w ∈ allowed ∧ consistentBool w ev = true ∧
      decisionOf rules w = some c := by
  constructor
  · intro h
    rcases h with ⟨hmem, hdec⟩
    rcases (mem_compatibleWithEvidence_iff allowed ev w).mp hmem with
      ⟨hw, hcons⟩
    exact ⟨hw, hcons, hdec⟩
  · intro h
    rcases h with ⟨hw, hcons, hdec⟩
    exact ⟨(mem_compatibleWithEvidence_iff allowed ev w).mpr
      ⟨hw, hcons⟩, hdec⟩

theorem formalQualification_requires_rule_and_base
    (rules : List Rule) (allowed : List Completion)
    (ev : Evidence) (c : Concl) (w : Completion)
    (h : FormalQualification rules allowed ev c w) :
    w ∈ allowed ∧ decisionOf rules w = some c := by
  rcases h with ⟨hmem, hdec⟩
  have hbase := ((mem_compatibleWithEvidence_iff allowed ev w).mp hmem).1
  exact ⟨hbase, hdec⟩

theorem answering_does_not_create_qualification
    (rules : List Rule) (allowed : List Completion)
    (ev : Evidence) (c : Concl) (w : Completion)
    (hno : decisionOf rules w = none) :
    ¬ FormalQualification rules allowed ev c w := by
  intro hq
  have hconcl : decisionOf rules w = some c :=
    (formalQualification_requires_rule_and_base
      rules allowed ev c w hq).2
  rw [hno] at hconcl
  cases hconcl

theorem answering_does_not_admit_nonallowed
    (rules : List Rule) (allowed : List Completion)
    (ev : Evidence) (c : Concl) (w : Completion)
    (hnot : w ∉ allowed) :
    ¬ FormalQualification rules allowed ev c w := by
  intro hq
  exact hnot
    (formalQualification_requires_rule_and_base
      rules allowed ev c w hq).1

end SignedPremiseQuestions
