import Std

namespace RepairJournal

inductive Category where
  | prerequisite
  | submission (prerequisiteId window : Nat)
  | supplement
  deriving DecidableEq, Repr

structure Event where
  id : Nat
  category : Category
  time : Nat
  deriving DecidableEq, Repr

structure State where
  prerequisites : List Nat
  history : List Event
  pending : List Event
  repaired : List Nat
  deriving DecidableEq, Repr

def initialState : State :=
  { prerequisites := [], history := [], pending := [], repaired := [] }

def isSubmission (e : Event) : Bool :=
  match e.category with
  | .submission _ _ => true
  | _ => false

def natMem (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else natMem x ys

def validSupplementFor (sub sup : Event) : Bool :=
  match sub.category with
  | .submission _ window =>
      match sup.category with
      | .supplement => decide (sup.id = sub.id ∧ sup.time ≤ sub.time + window)
      | _ => false
  | _ => false

def pendingAfter (sup : Event) : List Event → List Event
  | [] => []
  | p :: ps =>
      match validSupplementFor p sup with
      | true => pendingAfter sup ps
      | false => p :: pendingAfter sup ps

def hasValidPending (sup : Event) : List Event → Bool
  | [] => false
  | p :: ps =>
      match validSupplementFor p sup with
      | true => true
      | false => hasValidPending sup ps

def anyValidSupplementFor (sub : Event) : List Event → Bool
  | [] => false
  | sup :: sups =>
      match validSupplementFor sub sup with
      | true => true
      | false => anyValidSupplementFor sub sups

def step (st : State) (e : Event) : State :=
  match e.category with
  | .prerequisite =>
      { st with prerequisites := e.id :: st.prerequisites }
  | .submission need _ =>
      { st with
          history := st.history ++ [e]
          pending :=
            if natMem need st.prerequisites then st.pending
            else e :: st.pending }
  | .supplement =>
      { st with
          pending := pendingAfter e st.pending
          repaired :=
            if hasValidPending e st.pending then e.id :: st.repaired
            else st.repaired }

def runFrom (st : State) : List Event → State
  | [] => st
  | e :: es => runFrom (step st e) es

def run (es : List Event) : State := runFrom initialState es

def SubmissionIdsUnique (events : List Event) : Prop :=
  ((events.filter isSubmission).map (fun e => e.id)).Nodup

def MissingAt (before : List Event) (sub : Event) : Prop :=
  match sub.category with
  | .submission need _ =>
      ∀ q ∈ before, ¬ (q.category = Category.prerequisite ∧ q.id = need)
  | _ => False

def SupplementApplies (sub sup : Event) : Prop :=
  match sub.category with
  | .submission _ window =>
      sup.category = Category.supplement ∧
        sup.id = sub.id ∧ sup.time ≤ sub.time + window
  | _ => False

def MissingSubmissionIn (events : List Event) (sub : Event) : Prop :=
  ∃ before after,
    events = before ++ sub :: after ∧ MissingAt before sub

def ResolvedIn (events : List Event) (id : Nat) : Prop :=
  ∃ before sub mid sup after,
    events = before ++ sub :: (mid ++ sup :: after) ∧
    sub.id = id ∧ MissingAt before sub ∧ SupplementApplies sub sup

def UnresolvedIn (events : List Event) (sub : Event) : Prop :=
  ∃ before after,
    events = before ++ sub :: after ∧
    MissingAt before sub ∧
    ∀ sup ∈ after, ¬ SupplementApplies sub sup

theorem mem_cons_ne {α : Type} {a b : α} {l : List α} (h : a ≠ b) :
    a ∈ b :: l ↔ a ∈ l := by
  rw [List.mem_cons]
  constructor
  · intro hm
    rcases hm with hab | hl
    · exact absurd hab h
    · exact hl
  · intro hl
    exact Or.inr hl

theorem mem_append_singleton {α : Type} (l : List α) (x e : α) :
    x ∈ l ++ [e] ↔ x ∈ l ∨ x = e := by
  rw [List.mem_append]
  simp

theorem bool_false_iff_not_true (b : Bool) :
    (b = false) ↔ ¬ (b = true) := by
  cases b <;> simp

theorem append_singleton_factor {α : Type} (as bs cs : List α) (e x : α)
    (h : as ++ [e] = bs ++ x :: cs) :
    (∃ tail, as = bs ++ x :: tail) ∨
      (bs = as ∧ x = e ∧ cs = []) := by
  induction as generalizing bs with
  | nil =>
      cases bs with
      | nil =>
          simp only [List.nil_append] at h
          injection h with he hcs
          exact Or.inr ⟨rfl, he.symm, hcs.symm⟩
      | cons b bs' =>
          simp only [List.nil_append, List.cons_append] at h
          injection h with he hnil
          cases bs' with
          | nil =>
              simp only [List.nil_append] at hnil
              cases hnil
          | cons c cs' =>
              simp only [List.cons_append] at hnil
              cases hnil
  | cons a as' ih =>
      cases bs with
      | nil =>
          simp only [List.nil_append, List.cons_append] at h
          injection h with ha htail
          exact Or.inl ⟨as', by simp [ha]⟩
      | cons b bs' =>
          simp only [List.cons_append] at h
          injection h with hab h'
          rcases ih bs' h' with hinside | hend
          · rcases hinside with ⟨tail, htail⟩
            exact Or.inl ⟨tail, by simp [hab, htail, List.cons_append]⟩
          · rcases hend with ⟨hbs, hxe, hcs⟩
            exact Or.inr ⟨by simp [hab, hbs], hxe, hcs⟩

theorem append_cons_cancel_left {α : Type} (p : List α) {a : α}
    {r s : List α} (h : p ++ a :: r = p ++ a :: s) : r = s := by
  induction p with
  | nil =>
      simp only [List.nil_append] at h
      injection h
  | cons b bs ih =>
      simp only [List.cons_append] at h
      injection h with hb h'
      exact ih h'

theorem mem_iff_append_cons {α : Type} {a : α} {l : List α}
    (h : a ∈ l) :
    ∃ before after, l = before ++ a :: after := by
  induction l with
  | nil => exact absurd h (by simp)
  | cons b bs ih =>
      simp only [List.mem_cons] at h
      rcases h with h | h
      · cases h
        exact ⟨[], bs, rfl⟩
      · rcases ih h with ⟨before, after, hsplit⟩
        exact ⟨b :: before, after, by simp [hsplit, List.cons_append]⟩

theorem natMem_eq_true_iff (x : Nat) (xs : List Nat) :
    natMem x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [natMem]
  | cons y ys ih =>
      unfold natMem
      by_cases hxy : x = y
      · rw [if_pos hxy]
        constructor
        · intro _
          exact List.mem_cons.mpr (Or.inl hxy)
        · intro _
          rfl
      · rw [if_neg hxy, ih, List.mem_cons]
        constructor
        · intro h
          exact Or.inr h
        · intro h
          rcases h with hxy' | htail
          · exact absurd hxy' hxy
          · exact htail

theorem supplementApplies_id_eq {sub sup : Event}
    (h : SupplementApplies sub sup) : sub.id = sup.id := by
  cases hc : sub.category with
  | prerequisite =>
      simp [SupplementApplies, hc] at h
  | supplement =>
      simp [SupplementApplies, hc] at h
  | submission need window =>
      have h' : sup.category = Category.supplement ∧
          sup.id = sub.id ∧ sup.time ≤ sub.time + window := by
        simpa [SupplementApplies, hc] using h
      exact h'.2.1.symm

theorem not_supplementApplies_of_category_ne {sub e : Event}
    (h : e.category ≠ Category.supplement) : ¬ SupplementApplies sub e := by
  intro hs
  cases hc : sub.category with
  | prerequisite =>
      simp [SupplementApplies, hc] at hs
  | supplement =>
      simp [SupplementApplies, hc] at hs
  | submission need window =>
      have hs' : e.category = Category.supplement ∧
          e.id = sub.id ∧ e.time ≤ sub.time + window := by
        simpa [SupplementApplies, hc] using hs
      exact h hs'.1

theorem missingAt_false_of_prerequisite {before : List Event} {e : Event}
    (h : e.category = Category.prerequisite) : ¬ MissingAt before e := by
  intro hm
  unfold MissingAt at hm
  rw [h] at hm
  exact hm

theorem missingAt_false_of_supplement {before : List Event} {e : Event}
    (h : e.category = Category.supplement) : ¬ MissingAt before e := by
  intro hm
  unfold MissingAt at hm
  rw [h] at hm
  exact hm

theorem missingAt_false_of_prereq_witness {before : List Event} {sub : Event}
    {need window : Nat}
    (hcat : sub.category = Category.submission need window)
    {q : Event} (hqmem : q ∈ before)
    (hqc : q.category = Category.prerequisite) (hqid : q.id = need) :
    ¬ MissingAt before sub := by
  intro hm
  unfold MissingAt at hm
  rw [hcat] at hm
  exact hm q hqmem ⟨hqc, hqid⟩

theorem validSupplementFor_eq_true_iff (sub sup : Event) :
    validSupplementFor sub sup = true ↔ SupplementApplies sub sup := by
  cases hc : sub.category with
  | prerequisite =>
      simp [validSupplementFor, SupplementApplies, hc]
  | supplement =>
      simp [validSupplementFor, SupplementApplies, hc]
  | submission need window =>
      cases hs : sup.category with
      | prerequisite =>
          simp [validSupplementFor, SupplementApplies, hc, hs]
      | supplement =>
          simp [validSupplementFor, SupplementApplies, hc, hs]
      | submission need' window' =>
          simp [validSupplementFor, SupplementApplies, hc, hs]

theorem mem_pendingAfter (sup p : Event) (ps : List Event) :
    p ∈ pendingAfter sup ps ↔
      p ∈ ps ∧ validSupplementFor p sup = false := by
  induction ps with
  | nil => simp [pendingAfter]
  | cons q qs ih =>
      cases hq : validSupplementFor q sup with
      | true =>
          have hstep : pendingAfter sup (q :: qs) = pendingAfter sup qs := by
            simp [pendingAfter, hq]
          rw [hstep]
          by_cases hpq : p = q
          · rw [ih, hpq]
            simp [hq]
          · rw [ih]
            rw [mem_cons_ne (a := p) (b := q) (l := qs) hpq]
      | false =>
          have hstep : pendingAfter sup (q :: qs) =
              q :: pendingAfter sup qs := by
            simp [pendingAfter, hq]
          rw [hstep]
          by_cases hpq : p = q
          · rw [hpq]
            simp [hq]
          · rw [mem_cons_ne (a := p) (b := q)
              (l := pendingAfter sup qs) hpq]
            rw [ih]
            rw [mem_cons_ne (a := p) (b := q) (l := qs) hpq]

theorem hasValidPending_eq_true_iff (sup : Event) (ps : List Event) :
    hasValidPending sup ps = true ↔
      ∃ p ∈ ps, validSupplementFor p sup = true := by
  induction ps with
  | nil => simp [hasValidPending]
  | cons q qs ih =>
      cases hq : validSupplementFor q sup with
      | true =>
          have hstep : hasValidPending sup (q :: qs) = true := by
            simp [hasValidPending, hq]
          rw [hstep]
          constructor
          · intro _
            exact ⟨q, by simp, hq⟩
          · intro _
            trivial
      | false =>
          have hstep : hasValidPending sup (q :: qs) =
              hasValidPending sup qs := by
            simp [hasValidPending, hq]
          rw [hstep, ih]
          constructor
          · intro ⟨p, hp, hv⟩
            exact ⟨p, List.mem_cons.mpr (Or.inr hp), hv⟩
          · intro ⟨p, hp, hv⟩
            rcases List.mem_cons.mp hp with hpq | hpqs
            · rw [hpq] at hv
              rw [hq] at hv
              cases hv
            · exact ⟨p, hpqs, hv⟩

theorem anyValidSupplementFor_eq_true_iff (sub : Event)
    (sups : List Event) :
    anyValidSupplementFor sub sups = true ↔
      ∃ sup ∈ sups, SupplementApplies sub sup := by
  induction sups with
  | nil => simp [anyValidSupplementFor]
  | cons q qs ih =>
      cases hq : validSupplementFor sub q with
      | true =>
          have hstep : anyValidSupplementFor sub (q :: qs) = true := by
            simp [anyValidSupplementFor, hq]
          rw [hstep]
          constructor
          · intro _
            exact ⟨q, by simp,
              (validSupplementFor_eq_true_iff sub q).mp hq⟩
          · intro _
            trivial
      | false =>
          have hstep : anyValidSupplementFor sub (q :: qs) =
              anyValidSupplementFor sub qs := by
            simp [anyValidSupplementFor, hq]
          rw [hstep, ih]
          constructor
          · intro ⟨sup, hsup, happ⟩
            exact ⟨sup, List.mem_cons.mpr (Or.inr hsup), happ⟩
          · intro ⟨sup, hsup, happ⟩
            rcases List.mem_cons.mp hsup with hqsup | htail
            · rw [hqsup] at happ
              have htrue : validSupplementFor sub q = true :=
                (validSupplementFor_eq_true_iff sub q).mpr happ
              rw [hq] at htrue
              cases htrue
            · exact ⟨sup, htail, happ⟩

theorem missingSubmissionIn_of_unresolved {events : List Event}
    {sub : Event} (h : UnresolvedIn events sub) :
    MissingSubmissionIn events sub := by
  rcases h with ⟨before, after, hsplit, hmiss, hnone⟩
  exact ⟨before, after, hsplit, hmiss⟩

theorem missingSubmissionIn_cases {events : List Event} {sub : Event}
    (h : MissingSubmissionIn events sub) :
    ResolvedIn events sub.id ∨ UnresolvedIn events sub := by
  rcases h with ⟨before, after, hsplit, hmiss⟩
  cases hany : anyValidSupplementFor sub after with
  | true =>
      have hex : ∃ sup ∈ after, SupplementApplies sub sup :=
        (anyValidSupplementFor_eq_true_iff sub after).mp hany
      rcases hex with ⟨sup, hsup, happ⟩
      rcases mem_iff_append_cons hsup with ⟨mid, tail, hmid⟩
      left
      refine ⟨before, sub, mid, sup, tail, ?_, rfl, hmiss, happ⟩
      simpa [hmid] using hsplit
  | false =>
      right
      refine ⟨before, after, hsplit, hmiss, ?_⟩
      intro sup hsup happ
      have htrue : anyValidSupplementFor sub after = true :=
        (anyValidSupplementFor_eq_true_iff sub after).mpr
          ⟨sup, hsup, happ⟩
      rw [hany] at htrue
      cases htrue

theorem resolvedIn_append_single (es : List Event) (e : Event) (id : Nat) :
    ResolvedIn (es ++ [e]) id ↔
      ResolvedIn es id ∨
        ∃ sub : Event,
          MissingSubmissionIn es sub ∧ sub.id = id ∧
            SupplementApplies sub e := by
  constructor
  · intro h
    rcases h with ⟨before, sub, mid, sup, after, hsplit, hid, hmiss, happ⟩
    rcases append_singleton_factor es before (mid ++ sup :: after) e sub
        hsplit with hinside | hend
    · rcases hinside with ⟨tail, htail⟩
      have htailEq : tail ++ [e] = mid ++ sup :: after := by
        apply append_cons_cancel_left (a := sub) before
        calc
          before ++ sub :: (tail ++ [e])
              = (before ++ sub :: tail) ++ [e] := by
                simp [List.append_assoc, List.cons_append]
          _ = es ++ [e] := by simp [htail]
          _ = before ++ sub :: (mid ++ sup :: after) := hsplit
      rcases append_singleton_factor tail mid after e sup htailEq with
        hsupInside | hsupEnd
      · rcases hsupInside with ⟨tail2, htail2⟩
        left
        refine ⟨before, sub, mid, sup, tail2, ?_, hid, hmiss, happ⟩
        simpa [htail2] using htail
      · rcases hsupEnd with ⟨hmid, hsupE, hafter⟩
        right
        refine ⟨sub, ⟨before, tail, htail, hmiss⟩, hid, ?_⟩
        rw [← hsupE]
        exact happ
    · rcases hend with ⟨hbefore, hsubE, hnil⟩
      exfalso
      cases mid with
      | nil =>
          simp only [List.nil_append] at hnil
          cases hnil
      | cons m ms =>
          simp only [List.cons_append] at hnil
          cases hnil
  · intro h
    rcases h with hold | ⟨sub, hmissing, hid, happ⟩
    · rcases hold with
        ⟨before, sub, mid, sup, after, hsplit, hid, hmiss, happ⟩
      refine ⟨before, sub, mid, sup, after ++ [e], ?_, hid, hmiss, happ⟩
      rw [hsplit]
      simp [List.append_assoc, List.cons_append]
    · rcases hmissing with ⟨before, after, hsplit, hmiss⟩
      refine ⟨before, sub, after, e, [], ?_, hid, hmiss, happ⟩
      rw [hsplit]
      simp [List.append_assoc, List.cons_append]

theorem unresolvedIn_append_single (es : List Event) (e sub : Event) :
    UnresolvedIn (es ++ [e]) sub ↔
      (UnresolvedIn es sub ∧ ¬ SupplementApplies sub e) ∨
        (sub = e ∧ MissingAt es sub) := by
  constructor
  · intro h
    rcases h with ⟨before, after, hsplit, hmiss, hnone⟩
    rcases append_singleton_factor es before after e sub hsplit with
      hinside | hend
    · rcases hinside with ⟨tail, htail⟩
      have htailEq : tail ++ [e] = after := by
        apply append_cons_cancel_left (a := sub) before
        calc
          before ++ sub :: (tail ++ [e])
              = (before ++ sub :: tail) ++ [e] := by
                simp [List.append_assoc, List.cons_append]
          _ = es ++ [e] := by simp [htail]
          _ = before ++ sub :: after := hsplit
      have hnoneTail : ∀ sup ∈ tail, ¬ SupplementApplies sub sup := by
        intro sup hsup happ
        have hmemAfter : sup ∈ after := by
          have hmem : sup ∈ tail ++ [e] :=
            List.mem_append.mpr (Or.inl hsup)
          rw [htailEq] at hmem
          exact hmem
        exact hnone sup hmemAfter happ
      have hnotE : ¬ SupplementApplies sub e := by
        intro happ
        have hmemAfter : e ∈ after := by
          have hmem : e ∈ tail ++ [e] := by simp
          rw [htailEq] at hmem
          exact hmem
        exact hnone e hmemAfter happ
      exact Or.inl ⟨⟨before, tail, htail, hmiss, hnoneTail⟩, hnotE⟩
    · rcases hend with ⟨hbefore, hsub, hcs⟩
      exact Or.inr ⟨hsub, by rw [← hbefore]; exact hmiss⟩
  · intro h
    rcases h with hfirst | hsecond
    · rcases hfirst with ⟨hunres, hnotE⟩
      rcases hunres with ⟨before, tail, htail, hmiss, hnoneTail⟩
      refine ⟨before, tail ++ [e], ?_, hmiss, ?_⟩
      · rw [htail]
        simp [List.append_assoc, List.cons_append]
      · intro sup hsup happ
        rcases List.mem_append.mp hsup with htailmem | hsing
        · exact hnoneTail sup htailmem happ
        · have hsupE : sup = e := by simpa using hsing
          rw [hsupE] at happ
          exact hnotE happ
    · rcases hsecond with ⟨hsub, hmiss⟩
      refine ⟨es, [], ?_, hmiss, ?_⟩
      · simp [hsub]
      · intro sup hsup
        exact absurd hsup (by simp)

structure StateInvariant (pref : List Event) (st : State) : Prop where
  seen : ∀ x : Nat,
    x ∈ st.prerequisites ↔
      ∃ q ∈ pref, q.category = Category.prerequisite ∧ q.id = x
  repaired : ∀ id : Nat, id ∈ st.repaired ↔ ResolvedIn pref id
  pending : ∀ sub : Event, sub ∈ st.pending ↔ UnresolvedIn pref sub

theorem initial_invariant : StateInvariant [] initialState := by
  refine { seen := ?_, repaired := ?_, pending := ?_ }
  · intro x
    simp [initialState]
  · intro id
    constructor
    · intro h
      exact absurd h (by simp [initialState])
    · intro h
      rcases h with ⟨before, sub, mid, sup, after, hsplit, hid, hmiss, happ⟩
      cases before with
      | nil =>
          simp only [List.nil_append] at hsplit
          cases hsplit
      | cons b bs =>
          simp only [List.cons_append] at hsplit
          cases hsplit
  · intro sub
    constructor
    · intro h
      exact absurd h (by simp [initialState])
    · intro h
      rcases h with ⟨before, after, hsplit, hmiss, hnone⟩
      cases before with
      | nil =>
          simp only [List.nil_append] at hsplit
          cases hsplit
      | cons b bs =>
          simp only [List.cons_append] at hsplit
          cases hsplit

theorem step_invariant (pref : List Event) (st : State) (e : Event)
    (hinv : StateInvariant pref st) :
    StateInvariant (pref ++ [e]) (step st e) := by
  cases hcat : e.category with
  | prerequisite =>
      have hstep : step st e =
          { st with prerequisites := e.id :: st.prerequisites } := by
        simp [step, hcat]
      rw [hstep]
      have hne : e.category ≠ Category.supplement := by
        rw [hcat]
        intro h
        cases h
      have hnotApp : ∀ sub : Event, ¬ SupplementApplies sub e :=
        fun sub => not_supplementApplies_of_category_ne hne
      refine { seen := ?_, repaired := ?_, pending := ?_ }
      · intro x
        change x ∈ e.id :: st.prerequisites ↔
          ∃ q ∈ pref ++ [e], q.category = Category.prerequisite ∧ q.id = x
        rw [List.mem_cons, hinv.seen x]
        constructor
        · intro hx
          rcases hx with hxid | hxold
          · refine ⟨e, ?_, hcat, hxid.symm⟩
            exact (mem_append_singleton pref e e).mpr (Or.inr rfl)
          · rcases hxold with ⟨q, hqmem, hqc, hqid⟩
            exact ⟨q, (mem_append_singleton pref q e).mpr (Or.inl hqmem),
              hqc, hqid⟩
        · intro hex
          rcases hex with ⟨q, hqmem, hqc, hqid⟩
          rcases (mem_append_singleton pref q e).mp hqmem with hqpref | hqeq
          · exact Or.inr ⟨q, hqpref, hqc, hqid⟩
          · rw [hqeq] at hqid
            exact Or.inl hqid.symm
      · intro id
        change id ∈ st.repaired ↔ ResolvedIn (pref ++ [e]) id
        rw [resolvedIn_append_single pref e id, hinv.repaired id]
        constructor
        · intro h
          exact Or.inl h
        · intro h
          rcases h with hold | ⟨sub, hmiss, hid, happ⟩
          · exact hold
          · exact absurd happ (hnotApp sub)
      · intro sub
        change sub ∈ st.pending ↔ UnresolvedIn (pref ++ [e]) sub
        rw [unresolvedIn_append_single pref e sub, hinv.pending sub]
        constructor
        · intro h
          exact Or.inl ⟨h, hnotApp sub⟩
        · intro h
          rcases h with hfirst | hsecond
          · exact hfirst.1
          · rcases hsecond with ⟨hsub, hmiss⟩
            rw [hsub] at hmiss
            exact absurd hmiss (missingAt_false_of_prerequisite hcat)
  | submission need window =>
      have hne : e.category ≠ Category.supplement := by
        rw [hcat]
        intro h
        cases h
      have hnotApp : ∀ sub : Event, ¬ SupplementApplies sub e :=
        fun sub => not_supplementApplies_of_category_ne hne
      have hstep : step st e =
          { st with
              history := st.history ++ [e]
              pending :=
                if natMem need st.prerequisites then st.pending
                else e :: st.pending } := by
        simp [step, hcat]
      rw [hstep]
      refine { seen := ?_, repaired := ?_, pending := ?_ }
      · intro x
        change x ∈ st.prerequisites ↔
          ∃ q ∈ pref ++ [e], q.category = Category.prerequisite ∧ q.id = x
        rw [hinv.seen x]
        constructor
        · intro hx
          rcases hx with ⟨q, hqmem, hqc, hqid⟩
          exact ⟨q, (mem_append_singleton pref q e).mpr (Or.inl hqmem),
            hqc, hqid⟩
        · intro hex
          rcases hex with ⟨q, hqmem, hqc, hqid⟩
          rcases (mem_append_singleton pref q e).mp hqmem with hqpref | hqeq
          · exact ⟨q, hqpref, hqc, hqid⟩
          · rw [hqeq] at hqc
            rw [hcat] at hqc
            cases hqc
      · intro id
        change id ∈ st.repaired ↔ ResolvedIn (pref ++ [e]) id
        rw [resolvedIn_append_single pref e id, hinv.repaired id]
        constructor
        · intro h
          exact Or.inl h
        · intro h
          rcases h with hold | ⟨sub, hmiss, hid, happ⟩
          · exact hold
          · exact absurd happ (hnotApp sub)
      · intro sub
        change sub ∈
            (if natMem need st.prerequisites then st.pending
             else e :: st.pending) ↔
          UnresolvedIn (pref ++ [e]) sub
        cases hneed : natMem need st.prerequisites with
        | true =>
            simp only [if_true]
            rw [unresolvedIn_append_single pref e sub, hinv.pending sub]
            constructor
            · intro h
              exact Or.inl ⟨h, hnotApp sub⟩
            · intro h
              rcases h with hfirst | hsecond
              · exact hfirst.1
              · rcases hsecond with ⟨hsub, hmiss⟩
                rw [hsub] at hmiss
                have hneedMem : need ∈ st.prerequisites :=
                  (natMem_eq_true_iff need st.prerequisites).mp hneed
                rcases (hinv.seen need).mp hneedMem with
                  ⟨q, hqmem, hqc, hqid⟩
                exact absurd hmiss
                  (missingAt_false_of_prereq_witness hcat hqmem hqc hqid)
        | false =>
            simp only [Bool.false_eq_true, if_false]
            rw [List.mem_cons]
            rw [unresolvedIn_append_single pref e sub]
            rw [hinv.pending sub]
            have hneedNot : need ∉ st.prerequisites := by
              intro hmem
              have htrue : natMem need st.prerequisites = true :=
                (natMem_eq_true_iff need st.prerequisites).mpr hmem
              rw [hneed] at htrue
              cases htrue
            have hmissE : MissingAt pref e := by
              unfold MissingAt
              rw [hcat]
              intro q hqmem hconj
              have hqprereq : q.category = Category.prerequisite := hconj.1
              have hqid : q.id = need := hconj.2
              have hmem : need ∈ st.prerequisites :=
                (hinv.seen need).mpr ⟨q, hqmem, hqprereq, hqid⟩
              exact hneedNot hmem
            constructor
            · intro h
              rcases h with hsubEq | hunres
              · refine Or.inr ⟨hsubEq, ?_⟩
                rw [hsubEq]
                exact hmissE
              · exact Or.inl ⟨hunres, hnotApp sub⟩
            · intro h
              rcases h with hfirst | hsecond
              · exact Or.inr hfirst.1
              · exact Or.inl hsecond.1
  | supplement =>
      have hstep : step st e =
          { st with
              pending := pendingAfter e st.pending
              repaired :=
                if hasValidPending e st.pending then e.id :: st.repaired
                else st.repaired } := by
        simp [step, hcat]
      rw [hstep]
      have hnotMissE : ¬ MissingAt pref e :=
        missingAt_false_of_supplement hcat
      have hchgTrue : hasValidPending e st.pending = true ↔
          ∃ sub : Event, UnresolvedIn pref sub ∧ SupplementApplies sub e := by
        rw [hasValidPending_eq_true_iff e st.pending]
        constructor
        · intro h
          rcases h with ⟨p, hp, hvalid⟩
          exact ⟨p, (hinv.pending p).mp hp,
            (validSupplementFor_eq_true_iff p e).mp hvalid⟩
        · intro h
          rcases h with ⟨sub, hunres, happ⟩
          exact ⟨sub, (hinv.pending sub).mpr hunres,
            (validSupplementFor_eq_true_iff sub e).mpr happ⟩
      refine { seen := ?_, repaired := ?_, pending := ?_ }
      · intro x
        change x ∈ st.prerequisites ↔
          ∃ q ∈ pref ++ [e], q.category = Category.prerequisite ∧ q.id = x
        rw [hinv.seen x]
        constructor
        · intro hx
          rcases hx with ⟨q, hqmem, hqc, hqid⟩
          exact ⟨q, (mem_append_singleton pref q e).mpr (Or.inl hqmem),
            hqc, hqid⟩
        · intro hex
          rcases hex with ⟨q, hqmem, hqc, hqid⟩
          rcases (mem_append_singleton pref q e).mp hqmem with hqpref | hqeq
          · exact ⟨q, hqpref, hqc, hqid⟩
          · rw [hqeq] at hqc
            rw [hcat] at hqc
            cases hqc
      · intro id
        change id ∈
            (if hasValidPending e st.pending then e.id :: st.repaired
             else st.repaired) ↔
          ResolvedIn (pref ++ [e]) id
        rw [resolvedIn_append_single pref e id]
        cases hchg : hasValidPending e st.pending with
        | true =>
            simp [List.mem_cons]
            rw [hinv.repaired id]
            have hwit : ∃ sub : Event,
                UnresolvedIn pref sub ∧ SupplementApplies sub e :=
              hchgTrue.mp hchg
            constructor
            · intro h
              rcases h with hid | hold
              · rcases hwit with ⟨sub, hunres, happ⟩
                right
                refine ⟨sub, missingSubmissionIn_of_unresolved hunres,
                  ?_, happ⟩
                rw [hid]
                exact supplementApplies_id_eq happ
              · exact Or.inl hold
            · intro h
              rcases h with hold | ⟨sub, hmiss, hsubid, happ⟩
              · exact Or.inr hold
              · left
                exact hsubid.symm.trans (supplementApplies_id_eq happ)
        | false =>
            simp
            rw [hinv.repaired id]
            constructor
            · intro h
              exact Or.inl h
            · intro h
              rcases h with hold | ⟨sub, hmiss, hsubid, happ⟩
              · exact hold
              · rcases missingSubmissionIn_cases hmiss with hres | hunres
                · rw [hsubid] at hres
                  exact hres
                · have htrue : hasValidPending e st.pending = true :=
                    hchgTrue.mpr ⟨sub, hunres, happ⟩
                  rw [hchg] at htrue
                  cases htrue
      · intro sub
        change sub ∈ pendingAfter e st.pending ↔
          UnresolvedIn (pref ++ [e]) sub
        rw [mem_pendingAfter e sub st.pending]
        rw [hinv.pending sub]
        rw [unresolvedIn_append_single pref e sub]
        rw [bool_false_iff_not_true, validSupplementFor_eq_true_iff sub e]
        constructor
        · intro h
          exact Or.inl h
        · intro h
          rcases h with hfirst | hsecond
          · exact hfirst
          · rcases hsecond with ⟨hsub, hmiss⟩
            rw [hsub] at hmiss
            exact absurd hmiss hnotMissE

theorem runFrom_invariant (st : State) (pref rest : List Event)
    (h : StateInvariant pref st) :
    StateInvariant (pref ++ rest) (runFrom st rest) := by
  revert h
  revert st
  revert pref
  induction rest with
  | nil =>
      intro pref st h
      simpa using h
  | cons e es ih =>
      intro pref st h
      have hstep := step_invariant pref st e h
      have hrest := ih (pref ++ [e]) (step st e) hstep
      simpa [runFrom, List.append_assoc, List.cons_append,
        List.nil_append] using hrest

theorem run_invariant (es : List Event) :
    StateInvariant es (run es) := by
  have h := runFrom_invariant initialState [] es initial_invariant
  simpa [run] using h

theorem runFrom_history (st : State) (es : List Event) :
    (runFrom st es).history = st.history ++ es.filter isSubmission := by
  induction es generalizing st with
  | nil => simp [runFrom]
  | cons e es ih =>
      change (runFrom (step st e) es).history =
        st.history ++ (e :: es).filter isSubmission
      rw [ih (step st e)]
      cases hcat : e.category with
      | prerequisite =>
          simp [step, hcat, isSubmission]
      | submission need window =>
          simp [step, hcat, isSubmission, List.append_assoc,
            List.cons_append, List.nil_append]
      | supplement =>
          simp [step, hcat, isSubmission]

theorem history_eq_filter (es : List Event) :
    (run es).history = es.filter isSubmission := by
  have h := runFrom_history initialState es
  simpa [run, initialState] using h

theorem prerequisites_exact (es : List Event) (x : Nat) :
    x ∈ (run es).prerequisites ↔
      ∃ q ∈ es, q.category = Category.prerequisite ∧ q.id = x :=
  (run_invariant es).seen x

theorem pending_exact (es : List Event) (sub : Event) :
    sub ∈ (run es).pending ↔ UnresolvedIn es sub :=
  (run_invariant es).pending sub

theorem repaired_exact (es : List Event) (id : Nat) :
    id ∈ (run es).repaired ↔ ResolvedIn es id :=
  (run_invariant es).repaired id

theorem repaired_exact_with_unique (events : List Event)
    (_hunique : SubmissionIdsUnique events) (id : Nat) :
    id ∈ (run events).repaired ↔ ResolvedIn events id :=
  repaired_exact events id

theorem journal_correct (events : List Event) :
    (run events).history = events.filter isSubmission ∧
      (∀ id : Nat, id ∈ (run events).repaired ↔ ResolvedIn events id) ∧
      (∀ sub : Event, sub ∈ (run events).pending ↔ UnresolvedIn events sub) := by
  refine ⟨history_eq_filter events, ?_, ?_⟩
  · intro id
    exact repaired_exact events id
  · intro sub
    exact pending_exact events sub

def prereqEvent (id time : Nat) : Event :=
  { id := id, category := Category.prerequisite, time := time }

def submitEvent (id prerequisiteId window time : Nat) : Event :=
  { id := id
    category := Category.submission prerequisiteId window
    time := time }

def supplementEvent (id time : Nat) : Event :=
  { id := id, category := Category.supplement, time := time }

theorem same_time_submission_then_supplement_clears :
    (run [submitEvent 1 99 5 10, supplementEvent 1 10]).repaired = [1] := by
  decide

theorem same_time_supplement_then_submission_stays_pending :
    (run [supplementEvent 1 10, submitEvent 1 99 5 10]).repaired = [] ∧
      (run [supplementEvent 1 10, submitEvent 1 99 5 10]).pending =
        [submitEvent 1 99 5 10] := by
  decide

theorem prerequisite_before_submission_same_time_no_pending :
    (run [prereqEvent 7 3, submitEvent 1 7 5 3]).pending = [] := by
  decide

theorem submission_before_prerequisite_same_time_stays_pending :
    (run [submitEvent 1 7 5 3, prereqEvent 7 3]).pending =
      [submitEvent 1 7 5 3] := by
  decide

theorem closed_deadline_supplement_clears :
    (run [submitEvent 1 99 5 10, supplementEvent 1 15]).repaired = [1] := by
  decide

theorem overdue_supplement_does_not_clear :
    (run [submitEvent 1 99 5 10, supplementEvent 1 16]).repaired = [] ∧
      (run [submitEvent 1 99 5 10, supplementEvent 1 16]).pending =
        [submitEvent 1 99 5 10] := by
  decide

end RepairJournal
