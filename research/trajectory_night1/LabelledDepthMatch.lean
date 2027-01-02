import Std

namespace LabelledDepthMatch

inductive Label
  | a
  | b
  | c
  deriving DecidableEq

abbrev Edge (α σ : Type) := α × σ

abbrev StateTable (α σ : Type) := σ → List (Edge α σ)

def depthMatch {α σ : Type} [DecidableEq α]
    (T₁ T₂ : StateTable α σ) : Nat → σ → σ → Bool
  | 0, _, _ => true
  | n + 1, s, t =>
      (T₁ s).all (fun e =>
        (T₂ t).any (fun f =>
          decide (e.1 = f.1) && depthMatch T₁ T₂ n e.2 f.2)) &&
      (T₂ t).all (fun f =>
        (T₁ s).any (fun e =>
          decide (e.1 = f.1) && depthMatch T₁ T₂ n e.2 f.2))

inductive Walk {α σ : Type} (T : StateTable α σ) : σ → List α → Prop
  | nil (s : σ) : Walk T s []
  | cons {s t : σ} {l : α} {w : List α}
      (hmem : (l, t) ∈ T s) (htail : Walk T t w) :
      Walk T s (l :: w)

theorem walk_cons_iff {α σ : Type} {T : StateTable α σ}
    {s : σ} {l : α} {w : List α} :
    Walk T s (l :: w) ↔ ∃ t : σ, (l, t) ∈ T s ∧ Walk T t w := by
  constructor
  · intro hwalk
    cases hwalk with
    | cons hmem htail => exact ⟨_, hmem, htail⟩
  · rintro ⟨t, hmem, htail⟩
    exact Walk.cons hmem htail

theorem depthMatch_succ_iff {α σ : Type} [DecidableEq α]
    (T₁ T₂ : StateTable α σ) (n : Nat) (s₁ s₂ : σ) :
    depthMatch T₁ T₂ (n + 1) s₁ s₂ = true ↔
      (∀ e ∈ T₁ s₁, ∃ f ∈ T₂ s₂,
        e.1 = f.1 ∧ depthMatch T₁ T₂ n e.2 f.2 = true) ∧
      (∀ f ∈ T₂ s₂, ∃ e ∈ T₁ s₁,
        e.1 = f.1 ∧ depthMatch T₁ T₂ n e.2 f.2 = true) := by
  simp [depthMatch, List.all_eq_true, List.any_eq_true]

theorem depthMatch_sound {α σ : Type} [DecidableEq α]
    (T₁ T₂ : StateTable α σ) :
    ∀ (n : Nat) (s₁ s₂ : σ) (w : List α),
      depthMatch T₁ T₂ n s₁ s₂ = true →
      w.length ≤ n →
      (Walk T₁ s₁ w ↔ Walk T₂ s₂ w) := by
  intro n
  induction n with
  | zero =>
      intro s₁ s₂ w _ hlen
      cases w with
      | nil =>
          exact ⟨fun _ => Walk.nil s₂, fun _ => Walk.nil s₁⟩
      | cons _ ws =>
          simp at hlen
  | succ n ih =>
      intro s₁ s₂ w h hlen
      cases w with
      | nil =>
          exact ⟨fun _ => Walk.nil s₂, fun _ => Walk.nil s₁⟩
      | cons l ws =>
          have hws : ws.length ≤ n := by
            have h' : ws.length + 1 ≤ n + 1 := by simpa using hlen
            omega
          have hm := (depthMatch_succ_iff T₁ T₂ n s₁ s₂).mp h
          constructor
          · intro hwalk
            rcases (walk_cons_iff.mp hwalk) with ⟨u, he, htail⟩
            rcases (hm.1 (l, u) he) with ⟨⟨l₂, v⟩, hfmem, hlabel, hd⟩
            change l = l₂ at hlabel
            subst l₂
            have htail₂ : Walk T₂ v ws :=
              (ih u v ws hd hws).mp htail
            exact walk_cons_iff.mpr ⟨v, hfmem, htail₂⟩
          · intro hwalk
            rcases (walk_cons_iff.mp hwalk) with ⟨v, hfmem, htail⟩
            rcases (hm.2 (l, v) hfmem) with ⟨⟨l₁, u⟩, hemem, hlabel, hd⟩
            change l₁ = l at hlabel
            subst l₁
            have htail₁ : Walk T₁ u ws :=
              (ih u v ws hd hws).mpr htail
            exact walk_cons_iff.mpr ⟨u, hemem, htail₁⟩

inductive ExState
  | start
  | loop
  | viaB
  | viaC
  deriving DecidableEq

def loopEdges : List (Edge Label ExState) :=
  [(Label.b, ExState.loop), (Label.c, ExState.loop)]

def leftTable : StateTable Label ExState
  | ExState.start => [(Label.a, ExState.loop)]
  | ExState.loop => loopEdges
  | ExState.viaB => []
  | ExState.viaC => []

def rightTable : StateTable Label ExState
  | ExState.start =>
      [(Label.a, ExState.viaB), (Label.a, ExState.viaC)]
  | ExState.loop => loopEdges
  | ExState.viaB => [(Label.b, ExState.loop)]
  | ExState.viaC => [(Label.c, ExState.loop)]

theorem mem_pair_singleton {α σ : Type}
    (x : α) (y : σ) (l : α) (t : σ) :
    (l, t) ∈ [(x, y)] ↔ l = x ∧ t = y := by
  rw [List.mem_cons]
  constructor
  · intro h
    rcases h with h | h
    · injection h with hl ht
      exact ⟨hl, ht⟩
    · cases h
  · rintro ⟨hl, ht⟩
    subst l
    subst t
    exact Or.inl rfl

theorem mem_pair_double {α σ : Type}
    (x₁ x₂ : α) (y₁ y₂ : σ) (l : α) (t : σ) :
    (l, t) ∈ [(x₁, y₁), (x₂, y₂)] ↔
      (l = x₁ ∧ t = y₁) ∨ (l = x₂ ∧ t = y₂) := by
  rw [List.mem_cons, List.mem_cons]
  constructor
  · intro h
    rcases h with h | h
    · injection h with hl ht
      exact Or.inl ⟨hl, ht⟩
    · rcases h with h | h
      · injection h with hl ht
        exact Or.inr ⟨hl, ht⟩
      · cases h
  · rintro (⟨hl, ht⟩ | ⟨hl, ht⟩)
    · subst l
      subst t
      exact Or.inl rfl
    · subst l
      subst t
      exact Or.inr (Or.inl rfl)

theorem mem_loopEdges (l : Label) (t : ExState) :
    (l, t) ∈ loopEdges ↔
      (l = Label.b ∨ l = Label.c) ∧ t = ExState.loop := by
  change (l, t) ∈
      [(Label.b, ExState.loop), (Label.c, ExState.loop)] ↔
    (l = Label.b ∨ l = Label.c) ∧ t = ExState.loop
  rw [mem_pair_double]
  constructor
  · rintro (⟨hl, ht⟩ | ⟨hl, ht⟩)
    · exact ⟨Or.inl hl, ht⟩
    · exact ⟨Or.inr hl, ht⟩
  · rintro ⟨hl, ht⟩
    rcases hl with hl | hl
    · exact Or.inl ⟨hl, ht⟩
    · exact Or.inr ⟨hl, ht⟩

theorem mem_left_start (l : Label) (t : ExState) :
    (l, t) ∈ leftTable ExState.start ↔
      l = Label.a ∧ t = ExState.loop := by
  change (l, t) ∈ [(Label.a, ExState.loop)] ↔ _
  exact mem_pair_singleton Label.a ExState.loop l t

theorem mem_right_start (l : Label) (t : ExState) :
    (l, t) ∈ rightTable ExState.start ↔
      (l = Label.a ∧ t = ExState.viaB) ∨
      (l = Label.a ∧ t = ExState.viaC) := by
  change (l, t) ∈
      [(Label.a, ExState.viaB), (Label.a, ExState.viaC)] ↔ _
  exact mem_pair_double Label.a Label.a ExState.viaB ExState.viaC l t

theorem mem_left_loop (l : Label) (t : ExState) :
    (l, t) ∈ leftTable ExState.loop ↔
      (l = Label.b ∨ l = Label.c) ∧ t = ExState.loop := by
  change (l, t) ∈ loopEdges ↔ _
  exact mem_loopEdges l t

theorem mem_right_loop (l : Label) (t : ExState) :
    (l, t) ∈ rightTable ExState.loop ↔
      (l = Label.b ∨ l = Label.c) ∧ t = ExState.loop := by
  change (l, t) ∈ loopEdges ↔ _
  exact mem_loopEdges l t

theorem mem_right_viaB (l : Label) (t : ExState) :
    (l, t) ∈ rightTable ExState.viaB ↔
      l = Label.b ∧ t = ExState.loop := by
  change (l, t) ∈ [(Label.b, ExState.loop)] ↔ _
  exact mem_pair_singleton Label.b ExState.loop l t

theorem mem_right_viaC (l : Label) (t : ExState) :
    (l, t) ∈ rightTable ExState.viaC ↔
      l = Label.c ∧ t = ExState.loop := by
  change (l, t) ∈ [(Label.c, ExState.loop)] ↔ _
  exact mem_pair_singleton Label.c ExState.loop l t

theorem walk_loop_iff {α σ : Type} {T : StateTable α σ} {s : σ}
    {allowed : α → Prop}
    (h : ∀ (l : α) (t : σ), (l, t) ∈ T s ↔ allowed l ∧ t = s) :
    ∀ w : List α, Walk T s w ↔ ∀ x ∈ w, allowed x := by
  intro w
  induction w with
  | nil =>
      constructor
      · intro _ x hx
        cases hx
      · intro _
        exact Walk.nil s
  | cons l ws ih =>
      constructor
      · intro hwalk
        rcases (walk_cons_iff.mp hwalk) with ⟨t, hmem, htail⟩
        rcases (h l t).mp hmem with ⟨hl, ht⟩
        subst t
        intro x hx
        rcases (List.mem_cons.mp hx) with rfl | hxTail
        · exact hl
        · exact (ih.mp htail) x hxTail
      · intro hall
        have hl : allowed l :=
          hall l (List.mem_cons.mpr (Or.inl rfl))
        have htailAll : ∀ x ∈ ws, allowed x := by
          intro x hx
          exact hall x (List.mem_cons.mpr (Or.inr hx))
        have hmem : (l, s) ∈ T s := (h l s).mpr ⟨hl, rfl⟩
        have htail : Walk T s ws := ih.mpr htailAll
        exact walk_cons_iff.mpr ⟨s, hmem, htail⟩

theorem walk_left_loop_iff (w : List Label) :
    Walk leftTable ExState.loop w ↔
      ∀ x ∈ w, x = Label.b ∨ x = Label.c := by
  exact walk_loop_iff (T := leftTable) (s := ExState.loop)
    (allowed := fun x => x = Label.b ∨ x = Label.c)
    (fun l t => mem_left_loop l t) w

theorem walk_right_loop_iff (w : List Label) :
    Walk rightTable ExState.loop w ↔
      ∀ x ∈ w, x = Label.b ∨ x = Label.c := by
  exact walk_loop_iff (T := rightTable) (s := ExState.loop)
    (allowed := fun x => x = Label.b ∨ x = Label.c)
    (fun l t => mem_right_loop l t) w

theorem loop_agree (w : List Label) :
    Walk leftTable ExState.loop w ↔
      Walk rightTable ExState.loop w := by
  constructor
  · intro h
    exact (walk_right_loop_iff w).mpr ((walk_left_loop_iff w).mp h)
  · intro h
    exact (walk_left_loop_iff w).mpr ((walk_right_loop_iff w).mp h)

theorem walk_left_start_cons (l : Label) (ws : List Label) :
    Walk leftTable ExState.start (l :: ws) ↔
      l = Label.a ∧ Walk leftTable ExState.loop ws := by
  rw [walk_cons_iff]
  constructor
  · rintro ⟨t, hmem, htail⟩
    rcases (mem_left_start l t).mp hmem with ⟨hl, ht⟩
    subst t
    exact ⟨hl, htail⟩
  · rintro ⟨hl, htail⟩
    exact ⟨ExState.loop,
      (mem_left_start l ExState.loop).mpr ⟨hl, rfl⟩, htail⟩

theorem walk_right_start_cons (l : Label) (ws : List Label) :
    Walk rightTable ExState.start (l :: ws) ↔
      l = Label.a ∧
        (Walk rightTable ExState.viaB ws ∨
          Walk rightTable ExState.viaC ws) := by
  rw [walk_cons_iff]
  constructor
  · rintro ⟨t, hmem, htail⟩
    rcases (mem_right_start l t).mp hmem with ⟨hl, ht⟩ | ⟨hl, ht⟩
    · subst t
      exact ⟨hl, Or.inl htail⟩
    · subst t
      exact ⟨hl, Or.inr htail⟩
  · rintro ⟨hl, htail⟩
    rcases htail with htail | htail
    · exact ⟨ExState.viaB,
        (mem_right_start l ExState.viaB).mpr (Or.inl ⟨hl, rfl⟩), htail⟩
    · exact ⟨ExState.viaC,
        (mem_right_start l ExState.viaC).mpr (Or.inr ⟨hl, rfl⟩), htail⟩

theorem walk_left_loop_cons (l : Label) (ws : List Label) :
    Walk leftTable ExState.loop (l :: ws) ↔
      (l = Label.b ∨ l = Label.c) ∧
        Walk leftTable ExState.loop ws := by
  rw [walk_cons_iff]
  constructor
  · rintro ⟨t, hmem, htail⟩
    rcases (mem_left_loop l t).mp hmem with ⟨hl, ht⟩
    subst t
    exact ⟨hl, htail⟩
  · rintro ⟨hl, htail⟩
    exact ⟨ExState.loop,
      (mem_left_loop l ExState.loop).mpr ⟨hl, rfl⟩, htail⟩

theorem walk_right_loop_cons (l : Label) (ws : List Label) :
    Walk rightTable ExState.loop (l :: ws) ↔
      (l = Label.b ∨ l = Label.c) ∧
        Walk rightTable ExState.loop ws := by
  rw [walk_cons_iff]
  constructor
  · rintro ⟨t, hmem, htail⟩
    rcases (mem_right_loop l t).mp hmem with ⟨hl, ht⟩
    subst t
    exact ⟨hl, htail⟩
  · rintro ⟨hl, htail⟩
    exact ⟨ExState.loop,
      (mem_right_loop l ExState.loop).mpr ⟨hl, rfl⟩, htail⟩

theorem walk_right_viaB_cons (l : Label) (ws : List Label) :
    Walk rightTable ExState.viaB (l :: ws) ↔
      l = Label.b ∧ Walk rightTable ExState.loop ws := by
  rw [walk_cons_iff]
  constructor
  · rintro ⟨t, hmem, htail⟩
    rcases (mem_right_viaB l t).mp hmem with ⟨hl, ht⟩
    subst t
    exact ⟨hl, htail⟩
  · rintro ⟨hl, htail⟩
    exact ⟨ExState.loop,
      (mem_right_viaB l ExState.loop).mpr ⟨hl, rfl⟩, htail⟩

theorem walk_right_viaC_cons (l : Label) (ws : List Label) :
    Walk rightTable ExState.viaC (l :: ws) ↔
      l = Label.c ∧ Walk rightTable ExState.loop ws := by
  rw [walk_cons_iff]
  constructor
  · rintro ⟨t, hmem, htail⟩
    rcases (mem_right_viaC l t).mp hmem with ⟨hl, ht⟩
    subst t
    exact ⟨hl, htail⟩
  · rintro ⟨hl, htail⟩
    exact ⟨ExState.loop,
      (mem_right_viaC l ExState.loop).mpr ⟨hl, rfl⟩, htail⟩

theorem right_branch_iff_left_loop (w : List Label) :
    (Walk rightTable ExState.viaB w ∨
        Walk rightTable ExState.viaC w) ↔
      Walk leftTable ExState.loop w := by
  cases w with
  | nil =>
      constructor
      · intro _
        exact Walk.nil ExState.loop
      · intro _
        exact Or.inl (Walk.nil ExState.viaB)
  | cons l rest =>
      rw [walk_right_viaB_cons l rest, walk_right_viaC_cons l rest,
          walk_left_loop_cons l rest, loop_agree rest]
      constructor
      · rintro (⟨hl, htail⟩ | ⟨hl, htail⟩)
        · exact ⟨Or.inl hl, htail⟩
        · exact ⟨Or.inr hl, htail⟩
      · rintro ⟨hl, htail⟩
        rcases hl with hl | hl
        · exact Or.inl ⟨hl, htail⟩
        · exact Or.inr ⟨hl, htail⟩

theorem example_all_walks_equal :
    ∀ w : List Label,
      Walk leftTable ExState.start w ↔
        Walk rightTable ExState.start w := by
  intro w
  cases w with
  | nil =>
      exact ⟨fun _ => Walk.nil ExState.start,
        fun _ => Walk.nil ExState.start⟩
  | cons l rest =>
      rw [walk_left_start_cons l rest, walk_right_start_cons l rest,
          right_branch_iff_left_loop rest]

theorem example_depth_one_true :
    depthMatch leftTable rightTable 1 ExState.start ExState.start = true := by
  decide

theorem example_depth_two_false :
    depthMatch leftTable rightTable 2 ExState.start ExState.start = false := by
  decide

end LabelledDepthMatch
