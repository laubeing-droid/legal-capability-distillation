import Std

namespace JointIntent

abbrev Label := Nat
abbrev Selection := List Label
structure Problem where
  pool : List Label
  must : List Label
  conflicts : List (Label × Label)
  groups : List (List Label)

def clash (cs : List (Label × Label)) (a b : Label) : Bool :=
  cs.any (fun p => (p.1 == a && p.2 == b) || (p.1 == b && p.2 == a))

def compatible (sp : Problem) (s : Selection) : Bool :=
  sp.must.all s.contains &&
  s.all sp.pool.contains &&
  s.all (fun a => s.all (fun b => !(clash sp.conflicts a b))) &&
  sp.groups.all (fun g => s.any g.contains)

def Cond (sp : Problem) (s : Selection) : Prop :=
  (∀ a ∈ sp.must, a ∈ s) ∧
  (∀ a ∈ s, a ∈ sp.pool) ∧
  (∀ a ∈ s, ∀ b ∈ s, clash sp.conflicts a b = false) ∧
  (∀ g ∈ sp.groups, ∃ a ∈ s, a ∈ g)

theorem compatible_iff (sp : Problem) (s : Selection) :
    compatible sp s = true ↔ Cond sp s := by
  simp [compatible, Cond, Bool.and_eq_true, List.all_eq_true, List.any_eq_true,
    and_assoc]

def norm (pool s : Selection) : Selection := pool.eraseDups.filter s.contains

theorem norm_mem (pool s : Selection) (a : Label) :
    a ∈ norm pool s ↔ a ∈ pool ∧ a ∈ s := by
  simp [norm]

private theorem cond_congr (sp : Problem) (s t : Selection)
    (h : ∀ a, a ∈ s ↔ a ∈ t) : Cond sp s ↔ Cond sp t := by
  constructor
  · rintro ⟨hm,hp,hc,hg⟩
    exact ⟨fun a ha => (h a).mp (hm a ha), fun a ha => hp a ((h a).mpr ha),
      fun a ha b hb => hc a ((h a).mpr ha) b ((h b).mpr hb),
      fun g hg' => by obtain ⟨a,ha,ha'⟩ := hg g hg'; exact ⟨a,(h a).mp ha,ha'⟩⟩
  · rintro ⟨hm,hp,hc,hg⟩
    exact ⟨fun a ha => (h a).mpr (hm a ha), fun a ha => hp a ((h a).mp ha),
      fun a ha b hb => hc a ((h a).mp ha) b ((h b).mp hb),
      fun g hg' => by obtain ⟨a,ha,ha'⟩ := hg g hg'; exact ⟨a,(h a).mpr ha,ha'⟩⟩

def subsets : Selection → List Selection
  | [] => [[]]
  | a :: as => subsets as ++ (subsets as).map (a :: ·)

private theorem filter_in_subsets (pool s : Selection) : pool.filter s.contains ∈ subsets pool := by
  induction pool with
  | nil => simp [subsets]
  | cons a as ih =>
    by_cases h : a ∈ s
    · simp only [List.filter_cons_of_pos (List.contains_iff_mem.mpr h)]
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨_,ih,rfl⟩))
    · have hh : ¬s.contains a = true := fun e => h (List.contains_iff_mem.mp e)
      simp only [List.filter_cons_of_neg hh]
      exact List.mem_append.mpr (Or.inl ih)

private theorem norm_in_subsets (pool s : Selection) : norm pool s ∈ subsets pool.eraseDups :=
  filter_in_subsets _ _

private theorem norm_idem (pool s : Selection) : norm pool (norm pool s) = norm pool s := by
  unfold norm
  apply List.filter_congr
  intro a ha
  cases h : s.contains a <;> simp_all

def solutions (sp : Problem) : List Selection :=
  (((subsets sp.pool.eraseDups).map (norm sp.pool)).eraseDups).filter (compatible sp)

theorem solution_sound (sp : Problem) (s : Selection) (h : s ∈ solutions sp) :
    Cond sp s := by
  exact (compatible_iff sp s).mp (List.mem_filter.mp h).2

theorem solution_complete (sp : Problem) (s : Selection) (h : Cond sp s) :
    norm sp.pool s ∈ solutions sp := by
  have he : ∀ a, a ∈ s ↔ a ∈ norm sp.pool s := fun a => by
    rw [norm_mem]
    exact ⟨fun ha => ⟨h.2.1 a ha,ha⟩, And.right⟩
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_eraseDups.mpr
    exact List.mem_map.mpr ⟨norm sp.pool s,norm_in_subsets sp.pool s,norm_idem sp.pool s⟩
  · exact (compatible_iff sp _).mpr ((cond_congr sp _ _ he).mp h)

theorem solution_canonical (sp : Problem) (s : Selection) (h : s ∈ solutions sp) :
    norm sp.pool s = s := by
  obtain ⟨v,_,hv⟩ := List.mem_map.mp (List.mem_eraseDups.mp (List.mem_filter.mp h).1)
  rw [← hv, norm_idem]

def differs (s t : Selection) (a : Label) : Bool := s.contains a != t.contains a

def difference (pool s t : Selection) : Option Label := pool.find? (differs s t)

theorem difference_some (pool s t : Selection) (a : Label)
    (h : difference pool s t = some a) :
    a ∈ pool ∧ differs s t a = true :=
  ⟨List.mem_of_find?_eq_some h, List.find?_some h⟩

private theorem difference_none_eq (pool s t : Selection)
    (hs : norm pool s = s) (ht : norm pool t = t)
    (h : difference pool s t = none) : s = t := by
  rw [← hs, ← ht]
  unfold norm
  apply List.filter_congr
  intro a ha
  have hh := List.find?_eq_none.mp h a (List.mem_eraseDups.mp ha)
  cases hx : s.contains a <;> cases hy : t.contains a <;> simp_all [differs]

inductive Verdict where
  | contra
  | full (s : Selection)
  | clarify (a : Label) (s t : Selection)
  deriving DecidableEq

def classifyRemaining (pool : Selection) (remaining : List Selection) : Verdict :=
  match remaining with
  | [] => .contra
  | s :: rest =>
    match rest.find? (fun t => (difference pool s t).isSome) with
    | none => .full s
    | some t =>
      match difference pool s t with
      | none => .full s
      | some a => .clarify a s t

def classify (sp : Problem) : Verdict := classifyRemaining sp.pool (solutions sp)

theorem classify_contra (sp : Problem) : classify sp = .contra ↔ ¬ ∃ s, Cond sp s := by
  constructor
  · intro hc
    intro h
    obtain ⟨s,hs⟩ := h
    have hm := solution_complete sp s hs
    cases he : solutions sp with
    | nil => simp [he] at hm
    | cons w rest =>
      simp only [classify, classifyRemaining, he] at hc
      cases hf : rest.find? (fun t => (difference sp.pool w t).isSome) with
      | none => simp [hf] at hc
      | some t => cases hd : difference sp.pool w t <;> simp [hf,hd] at hc
  · intro h
    cases he : solutions sp with
    | nil => simp [classify, classifyRemaining, he]
    | cons w rest =>
      exact False.elim (h ⟨w,solution_sound sp w (by simp [he])⟩)

theorem classify_full (sp : Problem) (s : Selection)
    (h : classify sp = .full s) :
    s ∈ solutions sp ∧ ∀ t ∈ solutions sp, t = s := by
  cases he : solutions sp with
  | nil => simp [classify, classifyRemaining, he] at h
  | cons w rest =>
    simp only [classify, classifyRemaining, he] at h
    cases hf : rest.find? (fun t => (difference sp.pool w t).isSome) with
    | none =>
      rw [hf] at h
      have hw : w = s := Verdict.full.inj h
      subst s
      constructor
      · exact List.mem_cons_self
      · intro t ht
        rw [List.mem_cons] at ht
        rcases ht with rfl | ht
        · rfl
        · have hd := List.find?_eq_none.mp hf t ht
          have hnone : difference sp.pool w t = none := by
            cases hd' : difference sp.pool w t <;> simp_all
          symm
          exact difference_none_eq sp.pool w t
            (solution_canonical sp w (by simp [he]))
            (solution_canonical sp t (by rw [he]; exact List.mem_cons_of_mem w ht)) hnone
    | some t =>
      rw [hf] at h
      have hh := List.find?_some hf
      cases hd : difference sp.pool w t with
      | none => simp [hd] at hh
      | some a => simp [hd] at h

theorem classify_clarify (sp : Problem) (a : Label) (s t : Selection)
    (h : classify sp = .clarify a s t) :
    s ∈ solutions sp ∧ t ∈ solutions sp ∧ a ∈ sp.pool ∧ differs s t a = true := by
  cases he : solutions sp with
  | nil => simp [classify,classifyRemaining,he] at h
  | cons w rest =>
    simp only [classify,classifyRemaining,he] at h
    cases hf : rest.find? (fun t => (difference sp.pool w t).isSome) with
    | none => simp [hf] at h
    | some u =>
      rw [hf] at h
      cases hd : difference sp.pool w u with
      | none => simp [hd] at h
      | some b =>
        simp only [hd] at h
        have hi := Verdict.clarify.inj h
        obtain ⟨rfl,rfl,rfl⟩ := hi
        exact ⟨List.mem_cons_self, List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hf), difference_some _ _ _ _ hd⟩

theorem classify_full_iff (sp : Problem) (s : Selection) :
    classify sp = .full s ↔ s ∈ solutions sp ∧ ∀ t ∈ solutions sp, t = s := by
  constructor
  · exact classify_full sp s
  · rintro ⟨hs,hu⟩
    cases hc : classify sp with
    | contra => exact False.elim ((classify_contra sp).mp hc ⟨s, solution_sound sp s hs⟩)
    | full u =>
      have he := hu u (classify_full sp u hc).1
      rw [he]
    | clarify a u v =>
      obtain ⟨h1,h2,_,hd⟩ := classify_clarify sp a u v hc
      rw [hu u h1, hu v h2] at hd
      simp [differs] at hd

theorem classify_clarify_iff (sp : Problem) :
    (∃ a s t, classify sp = .clarify a s t) ↔
      ∃ s ∈ solutions sp, ∃ t ∈ solutions sp, s ≠ t := by
  constructor
  · rintro ⟨a,s,t,h⟩
    obtain ⟨hs,ht,_,hd⟩ := classify_clarify sp a s t h
    exact ⟨s,hs,t,ht,fun he => by subst t; simp [differs] at hd⟩
  · rintro ⟨s,hs,t,ht,hn⟩
    cases hc : classify sp with
    | contra => exact False.elim ((classify_contra sp).mp hc ⟨s, solution_sound sp s hs⟩)
    | full u =>
      have hh := (classify_full sp u hc).2
      exact False.elim (hn ((hh s hs).trans (hh t ht).symm))
    | clarify a u v => exact ⟨a,u,v,rfl⟩

def advance (sols : List Selection) (a : Label) (b : Bool) :=
  sols.filter (fun s => s.contains a == b)

theorem answer_strict (sols : List Selection) (s t : Selection) (a : Label)
    (hs : s ∈ sols) (ht : t ∈ sols) (hd : differs s t a = true) (b : Bool) :
    0 < (advance sols a b).length ∧ (advance sols a b).length < sols.length := by
  unfold advance
  rw [List.length_filter_pos_iff, List.length_filter_lt_length_iff_exists]
  cases b <;> cases hb1 : s.contains a <;> cases hb2 : t.contains a <;>
    simp only [differs,hb1,hb2] at hd <;> try contradiction
  · exact ⟨⟨s,hs,by rw [hb1] <;> decide⟩,⟨t,ht,by rw [hb2] <;> decide⟩⟩
  · exact ⟨⟨t,ht,by rw [hb2] <;> decide⟩,⟨s,hs,by rw [hb1] <;> decide⟩⟩
  · exact ⟨⟨t,ht,by rw [hb2] <;> decide⟩,⟨s,hs,by rw [hb1] <;> decide⟩⟩
  · exact ⟨⟨s,hs,by rw [hb1] <;> decide⟩,⟨t,ht,by rw [hb2] <;> decide⟩⟩

inductive Chain : List Selection → Nat → List Selection → Prop where
  | stop (s) : Chain s 0 s
  | step (s1 s2 : Selection) (a : Label) (b : Bool) (ss fin : List Selection) (n : Nat)
      (h1 : s1 ∈ ss) (h2 : s2 ∈ ss) (hd : differs s1 s2 a = true)
      (hnext : Chain (advance ss a b) n fin) : Chain ss (n+1) fin

theorem chain_bound (ss : List Selection) (n : Nat) (fin : List Selection)
    (h : Chain ss n fin) : n + fin.length ≤ ss.length := by
  induction h with
  | stop s => simp
  | step s1 s2 a b ss fin n h1 h2 hd hnext ih =>
    have hlt := (answer_strict ss s1 s2 a h1 h2 hd b).2
    omega

theorem chain_round_bound (ss : List Selection) (n : Nat) (fin : List Selection)
    (h : Chain ss n fin) (hn : fin ≠ []) : n < ss.length := by
  have hb := chain_bound ss n fin h
  have hp : 0 < fin.length := by cases fin <;> simp_all
  omega

-- Canonicalization is extensional: equal label sets are equal normalized selections.
theorem norm_eq_iff (pool s t : Selection) :
    norm pool s = norm pool t ↔ ∀ a ∈ pool, (a ∈ s ↔ a ∈ t) := by
  constructor
  · intro h a ha
    have he : a ∈ norm pool s ↔ a ∈ norm pool t := by rw [h]
    simpa [norm_mem,ha] using he
  · intro h
    unfold norm
    apply List.filter_congr
    intro a ha
    have hh := h a (List.mem_eraseDups.mp ha)
    cases hs : s.contains a <;> cases ht : t.contains a <;> simp_all

theorem solution_iff (sp : Problem) (s : Selection) :
    s ∈ solutions sp ↔ Cond sp s ∧ norm sp.pool s = s := by
  constructor
  · intro h
    exact ⟨solution_sound sp s h, solution_canonical sp s h⟩
  · rintro ⟨hc,hn⟩
    have hs := solution_complete sp s hc
    rwa [hn] at hs

theorem full_semantic_iff (sp : Problem) (s : Selection) :
    classify sp = .full s ↔
      Cond sp s ∧ norm sp.pool s = s ∧ ∀ t, Cond sp t → norm sp.pool t = s := by
  constructor
  · intro h
    obtain ⟨hs,hu⟩ := (classify_full_iff sp s).mp h
    exact ⟨solution_sound sp s hs, solution_canonical sp s hs,
      fun t ht => hu _ (solution_complete sp t ht)⟩
  · rintro ⟨hc,hn,hu⟩
    apply (classify_full_iff sp s).mpr
    refine ⟨(solution_iff sp s).mpr ⟨hc,hn⟩,?_⟩
    intro t ht
    rw [← solution_canonical sp t ht]
    exact hu t (solution_sound sp t ht)

theorem clarify_semantic_iff (sp : Problem) :
    (∃ a s t, classify sp = .clarify a s t) ↔
    ∃ s t, Cond sp s ∧ Cond sp t ∧ norm sp.pool s ≠ norm sp.pool t := by
  rw [classify_clarify_iff]
  constructor
  · rintro ⟨s,hs,t,ht,hne⟩
    exact ⟨s,t,solution_sound sp s hs,solution_sound sp t ht,
      by simpa only [solution_canonical sp s hs, solution_canonical sp t ht] using hne⟩
  · rintro ⟨s,t,hs,ht,hne⟩
    exact ⟨norm sp.pool s,solution_complete sp s hs,norm sp.pool t,solution_complete sp t ht,hne⟩

theorem answer_mem_iff (ss : List Selection) (a : Label) (b : Bool) (s : Selection) :
    s ∈ advance ss a b ↔ s ∈ ss ∧ s.contains a = b := by
  simp [advance, beq_iff_eq]

theorem answer_subset (ss : List Selection) (a : Label) (b : Bool) (s : Selection)
    (hs : s ∈ advance ss a b) : s ∈ ss :=
  ((answer_mem_iff ss a b s).mp hs).1

theorem chain_subset (ss : List Selection) (n : Nat) (fin : List Selection)
    (h : Chain ss n fin) : ∀ s ∈ fin, s ∈ ss := by
  induction h with
  | stop s => exact fun _ h => h
  | step s1 s2 a b ss fin n h1 h2 hd hnext ih =>
    exact fun s hs => answer_subset ss a b s (ih s hs)

theorem chain_nonempty (ss : List Selection) (n : Nat) (fin : List Selection)
    (h : Chain ss n fin) (hne : ss ≠ []) : fin ≠ [] := by
  induction h with
  | stop s => exact hne
  | step s1 s2 a b ss fin n h1 h2 hd hnext ih =>
    apply ih
    have hp := (answer_strict ss s1 s2 a h1 h2 hd b).1
    intro hz
    simp [hz] at hp

theorem chain_compatible (sp : Problem) (n : Nat) (fin : List Selection)
    (h : Chain (solutions sp) n fin) : ∀ s ∈ fin, Cond sp s := by
  exact fun s hs => solution_sound sp s (chain_subset _ _ _ h s hs)

theorem chain_initial_bound (sp : Problem) (n : Nat) (fin : List Selection)
    (h : Chain (solutions sp) n fin) (hsol : solutions sp ≠ []) : n < (solutions sp).length :=
  chain_round_bound _ _ _ h (chain_nonempty _ _ _ h hsol)

theorem clash_iff (cs : List (Label × Label)) (a b : Label) :
    clash cs a b = true ↔ (a,b) ∈ cs ∨ (b,a) ∈ cs := by
  unfold clash
  constructor
  · intro h
    obtain ⟨p,hp,hp'⟩ := List.any_eq_true.mp h
    rcases p with ⟨x,y⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hp'
    rcases hp' with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact Or.inl hp
    · exact Or.inr hp
  · rintro (h|h)
    · exact List.any_eq_true.mpr ⟨(a,b),h,by simp⟩
    · exact List.any_eq_true.mpr ⟨(b,a),h,by simp⟩

-- Classification for the currently surviving choices, not just the initial specification.
theorem remaining_clarify (pool : Selection) (ss : List Selection) (a : Label) (s t : Selection)
    (h : classifyRemaining pool ss = .clarify a s t) :
    s ∈ ss ∧ t ∈ ss ∧ a ∈ pool ∧ differs s t a = true := by
  cases ss with
  | nil => simp [classifyRemaining] at h
  | cons w rest =>
    simp only [classifyRemaining] at h
    cases hf : rest.find? (fun t => (difference pool w t).isSome) with
    | none => simp [hf] at h
    | some u =>
      rw [hf] at h
      cases hd : difference pool w u with
      | none => simp [hd] at h
      | some b =>
        simp only [hd] at h
        obtain ⟨rfl,rfl,rfl⟩ := Verdict.clarify.inj h
        exact ⟨List.mem_cons_self,List.mem_cons_of_mem _ (List.mem_of_find?_eq_some hf),difference_some _ _ _ _ hd⟩

theorem remaining_contra_iff (pool : Selection) (ss : List Selection) :
    classifyRemaining pool ss = .contra ↔ ss = [] := by
  cases ss with
  | nil => simp [classifyRemaining]
  | cons w rest =>
    simp only [classifyRemaining, List.cons_ne_nil, iff_false]
    cases hf : rest.find? (fun t => (difference pool w t).isSome) with
    | none => simp
    | some u => cases hd : difference pool w u <;> simp [hd]

theorem remaining_full (pool : Selection) (ss : List Selection) (s : Selection)
    (hc : ∀ t ∈ ss, norm pool t = t)
    (h : classifyRemaining pool ss = .full s) :
    s ∈ ss ∧ ∀ t ∈ ss, t = s := by
  cases ss with
  | nil => simp [classifyRemaining] at h
  | cons w rest =>
    simp only [classifyRemaining] at h
    cases hf : rest.find? (fun t => (difference pool w t).isSome) with
    | none =>
      rw [hf] at h
      have hw : w = s := Verdict.full.inj h
      subst s
      constructor
      · exact List.mem_cons_self
      · intro t ht
        rw [List.mem_cons] at ht
        rcases ht with rfl | ht
        · rfl
        · have hd := List.find?_eq_none.mp hf t ht
          have hnone : difference pool w t = none := by
            cases he : difference pool w t <;> simp_all
          symm
          exact difference_none_eq pool w t (hc w List.mem_cons_self)
            (hc t (List.mem_cons_of_mem w ht)) hnone
    | some u =>
      rw [hf] at h
      have hh := List.find?_some hf
      cases hd : difference pool w u with
      | none => simp [hd] at hh
      | some b => simp [hd] at h

theorem remaining_full_iff (pool : Selection) (ss : List Selection) (s : Selection)
    (hc : ∀ t ∈ ss, norm pool t = t) :
    classifyRemaining pool ss = .full s ↔ s ∈ ss ∧ ∀ t ∈ ss, t = s := by
  constructor
  · exact remaining_full pool ss s hc
  · rintro ⟨hs,hu⟩
    cases he : classifyRemaining pool ss with
    | contra => rw [(remaining_contra_iff pool ss).mp he] at hs; simp at hs
    | full u => rw [hu u (remaining_full pool ss u hc he).1]
    | clarify a u v =>
      obtain ⟨h1,h2,_,hd⟩ := remaining_clarify pool ss a u v he
      rw [hu u h1,hu v h2] at hd
      simp [differs] at hd

theorem remaining_clarify_iff (pool : Selection) (ss : List Selection)
    (hc : ∀ s ∈ ss, norm pool s = s) :
    (∃ a s t, classifyRemaining pool ss = .clarify a s t) ↔
      ∃ s ∈ ss, ∃ t ∈ ss, s ≠ t := by
  constructor
  · rintro ⟨a,s,t,h⟩
    obtain ⟨hs,ht,_,hd⟩ := remaining_clarify pool ss a s t h
    exact ⟨s,hs,t,ht,fun he => by subst t; simp [differs] at hd⟩
  · rintro ⟨s,hs,t,ht,hne⟩
    cases he : classifyRemaining pool ss with
    | contra => rw [(remaining_contra_iff pool ss).mp he] at hs; simp at hs
    | full u =>
      have hu := (remaining_full pool ss u hc he).2
      exact False.elim (hne ((hu s hs).trans (hu t ht).symm))
    | clarify a u v => exact ⟨a,u,v,rfl⟩

-- A reply is executable only at a genuinely ambiguous state; both values have a survivor.
def reply (pool : Selection) (ss : List Selection) (b : Bool) : Option (List Selection) :=
  match classifyRemaining pool ss with
  | .clarify a _ _ => some (advance ss a b)
  | _ => none

theorem reply_safe (pool : Selection) (ss next : List Selection) (b : Bool)
    (h : reply pool ss b = some next) :
    ∃ a s t, classifyRemaining pool ss = .clarify a s t ∧
      next = advance ss a b ∧ 0 < next.length ∧ next.length < ss.length := by
  unfold reply at h
  cases he : classifyRemaining pool ss with
  | contra => simp [he] at h
  | full u => simp [he] at h
  | clarify a s t =>
    simp only [he, Option.some.injEq] at h
    obtain ⟨h1,h2,_,hd⟩ := remaining_clarify pool ss a s t he
    have hs := answer_strict ss s t a h1 h2 hd b
    exact ⟨a,s,t,rfl,h.symm,by simpa only [← h] using hs⟩

theorem reply_chain (pool : Selection) (ss next fin : List Selection) (b : Bool) (n : Nat)
    (h : reply pool ss b = some next) (hn : Chain next n fin) : Chain ss (n+1) fin := by
  obtain ⟨a,s,t,hv,hnext,_,_⟩ := reply_safe pool ss next b h
  obtain ⟨hs,ht,_,hd⟩ := remaining_clarify pool ss a s t hv
  subst next
  exact Chain.step s t a b ss fin n hs ht hd hn

theorem chain_canonical (sp : Problem) (n : Nat) (fin : List Selection)
    (h : Chain (solutions sp) n fin) : ∀ s ∈ fin, norm sp.pool s = s := by
  exact fun s hs => solution_canonical sp s (chain_subset _ _ _ h s hs)

-- Multi-round execution stops immediately if there is no question (none at a full or contradictory state).
def runReplies (pool : Selection) (ss : List Selection) : List Bool → Option (List Selection)
  | [] => some ss
  | b :: rest =>
    match reply pool ss b with
    | none => none
    | some next => runReplies pool next rest

theorem runReplies_chain (pool : Selection) (ss fin : List Selection) (answers : List Bool)
    (h : runReplies pool ss answers = some fin) : Chain ss answers.length fin := by
  induction answers generalizing ss with
  | nil =>
    simp only [runReplies, Option.some.injEq] at h
    subst fin
    exact Chain.stop ss
  | cons b rest ih =>
    simp only [runReplies] at h
    cases he : reply pool ss b with
    | none => simp [he] at h
    | some next =>
      rw [he] at h
      exact reply_chain pool ss next fin b rest.length he (ih next h)

theorem runReplies_guarantees (sp : Problem) (answers : List Bool) (fin : List Selection)
    (h : runReplies sp.pool (solutions sp) answers = some fin)
    (hsol : solutions sp ≠ []) :
    fin ≠ [] ∧ answers.length < (solutions sp).length ∧
      ∀ s ∈ fin, Cond sp s ∧ norm sp.pool s = s := by
  have hc := runReplies_chain sp.pool (solutions sp) fin answers h
  exact ⟨chain_nonempty _ _ _ hc hsol,chain_initial_bound sp _ _ hc hsol,
    fun s hs => ⟨chain_compatible sp _ _ hc s hs,chain_canonical sp _ _ hc s hs⟩⟩

-- For callers with distinct required and optional fields, the selectable pool is their union.
def fromRequiredOptional (required optional : Selection)
    (conflicts : List (Label × Label)) (groups : List Selection) : Problem :=
  ⟨required ++ optional,required,conflicts,groups⟩

theorem example_duplicate_pool : classify (fromRequiredOptional [0] [0] [] []) = .full [0] := by decide

theorem example_conflict : classify (fromRequiredOptional [0,1] [] [(1,0)] []) = .contra := by decide

theorem example_self_conflict : classify (fromRequiredOptional [0] [] [(0,0)] []) = .contra := by decide

def exSpec : Problem := ⟨[0,1,2], [0], [], [[1,2]]⟩

theorem example_joint : compatible exSpec [0] = false ∧
    compatible exSpec [0,1] = true ∧ compatible exSpec [0,2] = true := by decide

theorem example_two_answers : runReplies exSpec.pool (solutions exSpec) [true,false] = some [[0,1]] := by decide

theorem example_over_many_answers : runReplies exSpec.pool (solutions exSpec) [false,true] = none := by decide

end JointIntent
