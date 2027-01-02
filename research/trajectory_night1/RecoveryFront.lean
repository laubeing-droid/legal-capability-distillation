import Std

namespace RecoveryFront

structure SourceOrder where
  lt : Nat → Nat → Bool
  irrefl : ∀ a : Nat, lt a a = false
  trans : ∀ {a b c : Nat}, lt a b = true → lt b c = true → lt a c = true

structure Binding where
  number : Nat
  version : Nat
  scope : Nat

structure Entry where
  source : Nat
  time : Nat
  approved : Bool
  result : Nat
  binding : Binding
  succeeded : Bool

structure Action where
  binding : Binding

inductive Verdict where
  | empty
  | agree (value : Nat)
  | conflict

def natEq (a b : Nat) : Bool :=
  if a = b then true else false

theorem natEq_true_iff (a b : Nat) : natEq a b = true ↔ a = b := by
  unfold natEq
  by_cases h : a = b
  · rw [if_pos h]
    simp [h]
  · rw [if_neg h]
    simp [h]

theorem bool_and_eq_true_iff (a b : Bool) :
    (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> simp

theorem bool_or_eq_true_iff (a b : Bool) :
    (a || b) = true ↔ a = true ∨ b = true := by
  cases a <;> cases b <;> simp

theorem bool_or_eq_false_iff (a b : Bool) :
    (a || b) = false ↔ a = false ∧ b = false := by
  cases a <;> cases b <;> simp

def bAny {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | x :: xs => p x || bAny p xs

def bAll {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && bAll p xs

def bKeep {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | x :: xs => if p x then x :: bKeep p xs else bKeep p xs

theorem bAny_eq_true_iff {α : Type} (p : α → Bool) (xs : List α) :
    bAny p xs = true ↔ ∃ x, x ∈ xs ∧ p x = true := by
  induction xs with
  | nil => simp [bAny]
  | cons x xs ih =>
      simp only [bAny]
      rw [bool_or_eq_true_iff]
      constructor
      · intro h
        cases h with
        | inl hpx =>
            have hxmem : x ∈ x :: xs := by simp
            exact ⟨x, hxmem, hpx⟩
        | inr hrest =>
            obtain ⟨y, hy, hpy⟩ := ih.mp hrest
            have hy' : y ∈ x :: xs := by
              rw [List.mem_cons]
              exact Or.inr hy
            exact ⟨y, hy', hpy⟩
      · intro h
        obtain ⟨y, hy, hpy⟩ := h
        rw [List.mem_cons] at hy
        cases hy with
        | inl hyx =>
            left
            rw [hyx] at hpy
            exact hpy
        | inr hytail =>
            right
            exact ih.mpr ⟨y, hytail, hpy⟩

theorem bAny_eq_false_iff {α : Type} (p : α → Bool) (xs : List α) :
    bAny p xs = false ↔ ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp [bAny]
  | cons x xs ih =>
      simp only [bAny]
      rw [bool_or_eq_false_iff]
      constructor
      · intro h y hy
        obtain ⟨hpx, hrest⟩ := h
        rw [List.mem_cons] at hy
        cases hy with
        | inl hyx =>
            rw [hyx]
            exact hpx
        | inr hytail => exact (ih.mp hrest) y hytail
      · intro h
        refine ⟨?_, ?_⟩
        · exact h x (by simp)
        · exact ih.mpr (by
            intro y hy
            exact h y (by
              rw [List.mem_cons]
              exact Or.inr hy))

theorem bAll_eq_true_iff {α : Type} (p : α → Bool) (xs : List α) :
    bAll p xs = true ↔ ∀ x ∈ xs, p x = true := by
  induction xs with
  | nil => simp [bAll]
  | cons x xs ih =>
      simp only [bAll]
      rw [bool_and_eq_true_iff]
      constructor
      · intro h y hy
        obtain ⟨hpx, hrest⟩ := h
        rw [List.mem_cons] at hy
        cases hy with
        | inl hyx =>
            rw [hyx]
            exact hpx
        | inr hytail => exact (ih.mp hrest) y hytail
      · intro h
        refine ⟨h x (by simp), ?_⟩
        exact ih.mpr (by
          intro y hy
          exact h y (by
            rw [List.mem_cons]
            exact Or.inr hy))

theorem bKeep_append {α : Type} (p : α → Bool) (xs ys : List α) :
    bKeep p (xs ++ ys) = bKeep p xs ++ bKeep p ys := by
  induction xs with
  | nil => simp [bKeep]
  | cons x xs ih =>
      cases hx : p x <;> simp [bKeep, hx, ih]

theorem bKeep_congr {α : Type} (p q : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, p x = q x) : bKeep p xs = bKeep q xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : p x = q x := h x (by simp)
      have htail : ∀ y ∈ xs, p y = q y := by
        intro y hy
        exact h y (by
          rw [List.mem_cons]
          exact Or.inr hy)
      simp [bKeep, hx, ih htail]

theorem bKeep_cons_false {α : Type} (p : α → Bool) (x : α) (xs : List α)
    (hx : p x = false) : bKeep p (x :: xs) = bKeep p xs := by
  simp [bKeep, hx]

theorem mem_bKeep_of_mem {α : Type} (p : α → Bool) (xs : List α) (x : α)
    (hx : x ∈ xs) (hp : p x = true) : x ∈ bKeep p xs := by
  induction xs with
  | nil =>
      simp at hx
  | cons y ys ih =>
      rw [List.mem_cons] at hx
      cases hx with
      | inl hxy =>
          rw [hxy] at hp
          rw [hxy]
          simp [bKeep, hp]
      | inr htail =>
          cases hpy : p y with
          | false =>
              have hb : bKeep p (y :: ys) = bKeep p ys := by simp [bKeep, hpy]
              rw [hb]
              exact ih htail
          | true =>
              have hb : bKeep p (y :: ys) = y :: bKeep p ys := by simp [bKeep, hpy]
              rw [hb]
              rw [List.mem_cons]
              exact Or.inr (ih htail)

theorem mem_insert_of_mem {α : Type} (pre post : List α) (x a : α)
    (h : a ∈ pre ++ post) : a ∈ pre ++ x :: post := by
  rw [List.mem_append] at h
  rw [List.mem_append]
  cases h with
  | inl hp => exact Or.inl hp
  | inr ht =>
      exact Or.inr (by
        rw [List.mem_cons]
        exact Or.inr ht)

def eligible (cutoff : Nat) (e : Entry) : Bool :=
  e.approved && decide (e.time ≤ cutoff)

def front (cutoff : Nat) (es : List Entry) : List Entry :=
  bKeep (eligible cutoff) es

theorem front_append (cutoff : Nat) (xs ys : List Entry) :
    front cutoff (xs ++ ys) = front cutoff xs ++ front cutoff ys := by
  exact bKeep_append (eligible cutoff) xs ys

def maximalIn (O : SourceOrder) (fs : List Entry) (e : Entry) : Bool :=
  !(bAny (fun f : Entry => O.lt e.source f.source) fs)

def maximals (O : SourceOrder) (cutoff : Nat) (es : List Entry) : List Entry :=
  bKeep (fun e : Entry => maximalIn O (front cutoff es) e) (front cutoff es)

theorem bAny_insert_dominated_eq_false
    (O : SourceOrder) (pre post : List Entry) (x r e : Entry)
    (hr : r ∈ pre ++ post)
    (hx : O.lt x.source r.source = true)
    (hno : bAny (fun f : Entry => O.lt e.source f.source) (pre ++ post) = false) :
    bAny (fun f : Entry => O.lt e.source f.source) (pre ++ x :: post) = false := by
  rw [bAny_eq_false_iff] at hno
  rw [bAny_eq_false_iff]
  intro f hf
  rw [List.mem_append] at hf
  cases hf with
  | inl hpre =>
      exact hno f (by
        rw [List.mem_append]
        exact Or.inl hpre)
  | inr hrest =>
      rw [List.mem_cons] at hrest
      cases hrest with
      | inl hfx =>
          rw [hfx]
          cases hlt : O.lt e.source x.source with
          | false => rfl
          | true =>
              have her : O.lt e.source r.source = true := O.trans hlt hx
              have hnr : O.lt e.source r.source = false := hno r hr
              rw [hnr] at her
              cases her
      | inr hpost =>
          exact hno f (by
            rw [List.mem_append]
            exact Or.inr hpost)

theorem bAny_insert_true {α : Type} (p : α → Bool) (pre post : List α) (x : α)
    (h : bAny p (pre ++ post) = true) :
    bAny p (pre ++ x :: post) = true := by
  rw [bAny_eq_true_iff] at h
  rw [bAny_eq_true_iff]
  obtain ⟨a, ha, hpa⟩ := h
  refine ⟨a, ?_, hpa⟩
  rw [List.mem_append] at ha
  rw [List.mem_append]
  cases ha with
  | inl hpre => exact Or.inl hpre
  | inr hpost =>
      exact Or.inr (by
        rw [List.mem_cons]
        exact Or.inr hpost)

theorem maximalIn_insert_eq
    (O : SourceOrder) (pre post : List Entry) (x r e : Entry)
    (hr : r ∈ pre ++ post)
    (hx : O.lt x.source r.source = true) :
    maximalIn O (pre ++ x :: post) e = maximalIn O (pre ++ post) e := by
  unfold maximalIn
  cases hb : bAny (fun f : Entry => O.lt e.source f.source) (pre ++ post) with
  | false =>
      have hnew := bAny_insert_dominated_eq_false O pre post x r e hr hx hb
      simp [hnew]
  | true =>
      have hnew := bAny_insert_true (fun f : Entry => O.lt e.source f.source) pre post x hb
      simp [hnew]

theorem maximal_front_insert
    (O : SourceOrder) (pre post : List Entry) (x r : Entry)
    (hr : r ∈ pre ++ post) (hx : O.lt x.source r.source = true) :
    bKeep (fun e : Entry => maximalIn O (pre ++ x :: post) e) (pre ++ x :: post)
      = bKeep (fun e : Entry => maximalIn O (pre ++ post) e) (pre ++ post) := by
  have hflag : ∀ e : Entry,
      maximalIn O (pre ++ x :: post) e = maximalIn O (pre ++ post) e := by
    intro e
    exact maximalIn_insert_eq O pre post x r e hr hx
  have hxfalse : maximalIn O (pre ++ x :: post) x = false := by
    have hmemr : r ∈ pre ++ x :: post := mem_insert_of_mem pre post x r hr
    have hany :
        bAny (fun f : Entry => O.lt x.source f.source) (pre ++ x :: post) = true :=
      (bAny_eq_true_iff (fun f : Entry => O.lt x.source f.source) (pre ++ x :: post)).mpr
        ⟨r, hmemr, hx⟩
    unfold maximalIn
    rw [hany]
    rfl
  have hpreEq :
      bKeep (fun e : Entry => maximalIn O (pre ++ x :: post) e) pre
        = bKeep (fun e : Entry => maximalIn O (pre ++ post) e) pre := by
    apply bKeep_congr
    intro e he
    exact hflag e
  have hpostEq :
      bKeep (fun e : Entry => maximalIn O (pre ++ x :: post) e) post
        = bKeep (fun e : Entry => maximalIn O (pre ++ post) e) post := by
    apply bKeep_congr
    intro e he
    exact hflag e
  have hxEq :
      bKeep (fun e : Entry => maximalIn O (pre ++ x :: post) e) (x :: post)
        = bKeep (fun e : Entry => maximalIn O (pre ++ x :: post) e) post :=
    bKeep_cons_false (fun e : Entry => maximalIn O (pre ++ x :: post) e) x post hxfalse
  simp only [bKeep_append]
  simp [hpreEq, hxEq, hpostEq]

theorem maximals_insert_dominated (O : SourceOrder) (cutoff : Nat)
    (pre post : List Entry) (x r : Entry)
    (hr : r ∈ pre ++ post) (helig : eligible cutoff r = true)
    (hdom : O.lt x.source r.source = true) :
    maximals O cutoff (pre ++ x :: post) = maximals O cutoff (pre ++ post) := by
  by_cases hx : eligible cutoff x = true
  · have hrfront : r ∈ front cutoff pre ++ front cutoff post := by
      have hmem : r ∈ front cutoff (pre ++ post) :=
        mem_bKeep_of_mem (eligible cutoff) (pre ++ post) r hr helig
      rw [front_append] at hmem
      exact hmem
    have hnewfront : front cutoff (pre ++ x :: post) =
        front cutoff pre ++ x :: front cutoff post := by
      simp only [front_append]
      simp [front, bKeep, hx]
    have holdfront : front cutoff (pre ++ post) =
        front cutoff pre ++ front cutoff post := by
      exact front_append cutoff pre post
    unfold maximals
    rw [hnewfront, holdfront]
    exact maximal_front_insert O (front cutoff pre) (front cutoff post) x r hrfront hdom
  · have hxfalse : eligible cutoff x = false := by
      cases h : eligible cutoff x with
      | false => rfl
      | true => exact absurd h hx
    have hfront : front cutoff (pre ++ x :: post) = front cutoff (pre ++ post) := by
      simp only [front_append]
      simp [front, bKeep, hxfalse]
    unfold maximals
    exact congrArg (fun fs : List Entry => bKeep (fun e : Entry => maximalIn O fs e) fs) hfront

theorem maximals_remove_dominated (O : SourceOrder) (cutoff : Nat)
    (pre post : List Entry) (x r : Entry)
    (hr : r ∈ pre ++ post) (helig : eligible cutoff r = true)
    (hdom : O.lt x.source r.source = true) :
    maximals O cutoff (pre ++ x :: post) = maximals O cutoff (pre ++ post) := by
  exact maximals_insert_dominated O cutoff pre post x r hr helig hdom

def allResultEq (value : Nat) (es : List Entry) : Bool :=
  bAll (fun e : Entry => natEq e.result value) es

def verdictOf : List Entry → Verdict
  | [] => Verdict.empty
  | e :: rest =>
      if allResultEq e.result rest then Verdict.agree e.result else Verdict.conflict

def verdict (O : SourceOrder) (cutoff : Nat) (es : List Entry) : Verdict :=
  verdictOf (maximals O cutoff es)

def verdictTag : Verdict → Nat
  | Verdict.empty => 0
  | Verdict.agree _ => 1
  | Verdict.conflict => 2

def sameBinding (a b : Binding) : Bool :=
  natEq a.number b.number &&
    (natEq a.version b.version && natEq a.scope b.scope)

theorem sameBinding_true_iff (a b : Binding) :
    sameBinding a b = true ↔
      a.number = b.number ∧ a.version = b.version ∧ a.scope = b.scope := by
  constructor
  · intro h
    unfold sameBinding at h
    rw [bool_and_eq_true_iff] at h
    obtain ⟨hnum, hrest⟩ := h
    rw [bool_and_eq_true_iff] at hrest
    obtain ⟨hver, hscope⟩ := hrest
    exact ⟨(natEq_true_iff a.number b.number).mp hnum,
           (natEq_true_iff a.version b.version).mp hver,
           (natEq_true_iff a.scope b.scope).mp hscope⟩
  · intro h
    obtain ⟨hnum, hver, hscope⟩ := h
    unfold sameBinding
    rw [bool_and_eq_true_iff]
    rw [bool_and_eq_true_iff]
    simp only [natEq_true_iff]
    exact ⟨hnum, hver, hscope⟩

def bindingOK (a : Action) (e : Entry) : Bool :=
  sameBinding e.binding a.binding && e.succeeded

def reuseCheck (a : Action) : List Entry → Bool
  | [] => false
  | e :: rest =>
      bindingOK a e &&
        bAll (fun x : Entry => bindingOK a x && natEq x.result e.result) rest

theorem reuseCheck_nil (a : Action) : reuseCheck a [] = false := rfl

theorem reuseCheck_cons (a : Action) (e : Entry) (rest : List Entry) :
    reuseCheck a (e :: rest) =
      (bindingOK a e &&
        bAll (fun x : Entry => bindingOK a x && natEq x.result e.result) rest) := rfl

def canReuse (O : SourceOrder) (cutoff : Nat) (a : Action) (es : List Entry) : Bool :=
  reuseCheck a (maximals O cutoff es)

theorem reuseCheck_sound (a : Action) (ms : List Entry)
    (h : reuseCheck a ms = true) :
    ms ≠ [] ∧
    (∀ e ∈ ms, bindingOK a e = true) ∧
    (∃ v : Nat, ∀ e ∈ ms, e.result = v) := by
  cases ms with
  | nil =>
      simp [reuseCheck_nil] at h
  | cons e rest =>
      rw [reuseCheck_cons] at h
      rw [bool_and_eq_true_iff] at h
      obtain ⟨hhead, hrest⟩ := h
      rw [bAll_eq_true_iff] at hrest
      refine ⟨?_, ?_, ?_⟩
      · simp
      · intro x hx
        rw [List.mem_cons] at hx
        cases hx with
        | inl hxe =>
            rw [hxe]
            exact hhead
        | inr hxr =>
            have hxb := hrest x hxr
            rw [bool_and_eq_true_iff] at hxb
            exact hxb.1
      · refine ⟨e.result, ?_⟩
        intro x hx
        rw [List.mem_cons] at hx
        cases hx with
        | inl hxe =>
            exact congrArg Entry.result hxe
        | inr hxr =>
            have hxb := hrest x hxr
            rw [bool_and_eq_true_iff] at hxb
            exact (natEq_true_iff x.result e.result).mp hxb.2

theorem canReuse_sound (O : SourceOrder) (cutoff : Nat) (a : Action) (es : List Entry)
    (h : canReuse O cutoff a es = true) :
    maximals O cutoff es ≠ [] ∧
    (∀ e ∈ maximals O cutoff es,
      e.binding.number = a.binding.number ∧
      e.binding.version = a.binding.version ∧
      e.binding.scope = a.binding.scope ∧
      e.succeeded = true) ∧
    (∃ v : Nat, ∀ e ∈ maximals O cutoff es, e.result = v) := by
  unfold canReuse at h
  have hs := reuseCheck_sound a (maximals O cutoff es) h
  rcases hs with ⟨hne, hb, hres⟩
  refine ⟨hne, ?_, hres⟩
  intro e he
  have hbe : bindingOK a e = true := hb e he
  unfold bindingOK at hbe
  rw [bool_and_eq_true_iff] at hbe
  obtain ⟨hbind, hsuc⟩ := hbe
  have hfields := (sameBinding_true_iff e.binding a.binding).mp hbind
  obtain ⟨hnum, hver, hscope⟩ := hfields
  exact ⟨hnum, hver, hscope, hsuc⟩

inductive EditStep (O : SourceOrder) (cutoff : Nat) (r : Entry) :
    List Entry → List Entry → Prop where
  | addDominated (pre post : List Entry) (x : Entry)
      (hr : r ∈ pre ++ post)
      (helig : eligible cutoff r = true)
      (hdom : O.lt x.source r.source = true) :
      EditStep O cutoff r (pre ++ post) (pre ++ x :: post)
  | removeDominated (pre post : List Entry) (x : Entry)
      (hr : r ∈ pre ++ post)
      (helig : eligible cutoff r = true)
      (hdom : O.lt x.source r.source = true) :
      EditStep O cutoff r (pre ++ x :: post) (pre ++ post)

theorem editStep_maximals {O : SourceOrder} {cutoff : Nat} {r : Entry}
    {xs ys : List Entry} (h : EditStep O cutoff r xs ys) :
    maximals O cutoff xs = maximals O cutoff ys := by
  cases h with
  | addDominated pre post x hr helig hdom =>
      exact (maximals_insert_dominated O cutoff pre post x r hr helig hdom).symm
  | removeDominated pre post x hr helig hdom =>
      exact maximals_remove_dominated O cutoff pre post x r hr helig hdom

theorem editStep_verdict {O : SourceOrder} {cutoff : Nat} {r : Entry}
    {xs ys : List Entry} (h : EditStep O cutoff r xs ys) :
    verdict O cutoff xs = verdict O cutoff ys := by
  unfold verdict
  exact congrArg verdictOf (editStep_maximals h)

theorem editStep_canReuse {O : SourceOrder} {cutoff : Nat} {r : Entry}
    {xs ys : List Entry} (a : Action) (h : EditStep O cutoff r xs ys) :
    canReuse O cutoff a xs = canReuse O cutoff a ys := by
  unfold canReuse
  exact congrArg (reuseCheck a) (editStep_maximals h)

theorem editStep_r_mem_left {O : SourceOrder} {cutoff : Nat} {r : Entry}
    {xs ys : List Entry} (h : EditStep O cutoff r xs ys) : r ∈ xs := by
  cases h with
  | addDominated pre post x hr helig hdom => exact hr
  | removeDominated pre post x hr helig hdom =>
      exact mem_insert_of_mem pre post x r hr

theorem editStep_r_mem_right {O : SourceOrder} {cutoff : Nat} {r : Entry}
    {xs ys : List Entry} (h : EditStep O cutoff r xs ys) : r ∈ ys := by
  cases h with
  | addDominated pre post x hr helig hdom =>
      exact mem_insert_of_mem pre post x r hr
  | removeDominated pre post x hr helig hdom => exact hr

inductive EditSeq (O : SourceOrder) (cutoff : Nat) (r : Entry) :
    List Entry → List Entry → Prop where
  | nil (xs : List Entry) : EditSeq O cutoff r xs xs
  | snoc {xs ys zs : List Entry} :
      EditSeq O cutoff r xs ys →
      EditStep O cutoff r ys zs →
      EditSeq O cutoff r xs zs

theorem editSeq_maximals {O : SourceOrder} {cutoff : Nat} {r : Entry}
    {xs ys : List Entry} (h : EditSeq O cutoff r xs ys) :
    maximals O cutoff xs = maximals O cutoff ys := by
  induction h with
  | nil => rfl
  | snoc hseq hstep ih =>
      exact ih.trans (editStep_maximals hstep)

theorem editSeq_verdict {O : SourceOrder} {cutoff : Nat} {r : Entry}
    {xs ys : List Entry} (h : EditSeq O cutoff r xs ys) :
    verdict O cutoff xs = verdict O cutoff ys := by
  unfold verdict
  exact congrArg verdictOf (editSeq_maximals h)

theorem editSeq_canReuse {O : SourceOrder} {cutoff : Nat} {r : Entry}
    {xs ys : List Entry} (a : Action) (h : EditSeq O cutoff r xs ys) :
    canReuse O cutoff a xs = canReuse O cutoff a ys := by
  unfold canReuse
  exact congrArg (reuseCheck a) (editSeq_maximals h)

theorem editSeq_r_mem {O : SourceOrder} {cutoff : Nat} {r : Entry}
    {xs ys : List Entry} (h : EditSeq O cutoff r xs ys) (hr : r ∈ xs) : r ∈ ys := by
  revert hr
  induction h with
  | nil =>
      intro hr
      exact hr
  | snoc hseq hstep _ =>
      intro hr
      exact editStep_r_mem_right hstep

theorem dominated_edits_invariance {O : SourceOrder} {cutoff : Nat} {r : Entry}
    {xs ys : List Entry} (a : Action) (h : EditSeq O cutoff r xs ys) :
    verdict O cutoff xs = verdict O cutoff ys ∧
    canReuse O cutoff a xs = canReuse O cutoff a ys := by
  exact ⟨editSeq_verdict h, editSeq_canReuse a h⟩

def noDomination : SourceOrder where
  lt := fun _ _ => false
  irrefl := by
    intro a
    rfl
  trans := by
    intro a b c hab hbc
    cases hab

def sampleBinding : Binding :=
  { number := 7, version := 3, scope := 9 }

def sameLevelEntries : List Entry :=
  [ { source := 1, time := 0, approved := true, result := 1,
      binding := sampleBinding, succeeded := true },
    { source := 1, time := 0, approved := true, result := 2,
      binding := sampleBinding, succeeded := true } ]

theorem same_level_opposite_results_conflict :
    verdictTag (verdict noDomination 0 sameLevelEntries) = 2 := by
  decide

def numberOnlyOK (a : Action) (e : Entry) : Bool :=
  natEq e.binding.number a.binding.number && e.succeeded

def reuseCheckNumberOnly (a : Action) : List Entry → Bool
  | [] => false
  | e :: rest =>
      numberOnlyOK a e &&
        bAll (fun x : Entry => numberOnlyOK a x && natEq x.result e.result) rest

def canReuseNumberOnly (O : SourceOrder) (cutoff : Nat) (a : Action)
    (es : List Entry) : Bool :=
  reuseCheckNumberOnly a (maximals O cutoff es)

def numberOnlyAction : Action :=
  { binding := { number := 7, version := 4, scope := 9 } }

def numberOnlyEntries : List Entry :=
  [ { source := 1, time := 0, approved := true, result := 42,
      binding := { number := 7, version := 3, scope := 9 }, succeeded := true } ]

theorem number_only_comparison_counterexample :
    canReuse noDomination 0 numberOnlyAction numberOnlyEntries = false ∧
    canReuseNumberOnly noDomination 0 numberOnlyAction numberOnlyEntries = true := by
  decide

end RecoveryFront
