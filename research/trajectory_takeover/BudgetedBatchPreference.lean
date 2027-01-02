import Std

namespace BudgetedBatchPreference

abbrev Facts := List Nat

structure Action where
  pre : Facts
  out : Facts
  locks : List Nat
  writes : List Nat
  cost : Nat
  deriving DecidableEq, Repr

abbrev Batch := List Action
abbrev Plan := List Batch

-- A batch is canonically ordered as a sublist of the finite action table;
-- a transition never uses facts produced by the same round as prerequisites.
def subsets {α : Type} : List α → List (List α)
  | [] => [[]]
  | x :: xs => subsets xs ++ (subsets xs).map (List.cons x)

def disjoint (xs ys : List Nat) : Bool := xs.all fun x => !ys.contains x

def pairOK (a b : Action) : Bool :=
  disjoint a.locks b.locks && disjoint a.writes b.writes

def compat : Batch → Bool
  | [] => true
  | a :: as => as.all (pairOK a) && compat as

def enabled (f : Facts) (a : Action) : Bool :=
  (decide (0 < a.cost) && a.pre.all f.contains) && a.out.any (fun x => !f.contains x)

def batchOK (f : Facts) (b : Batch) : Bool :=
  (!b.isEmpty && b.all (enabled f)) && compat b

def cost : Batch → Nat
  | [] => 0
  | a :: as => a.cost + cost as

def applyBatch (f : Facts) (b : Batch) : Facts := f ++ b.flatMap Action.out

def reached (goal f : Facts) : Bool := goal.all f.contains

def candidates (acts : List Action) (f : Facts) (budget : Nat) : List Batch :=
  (subsets acts).filter (fun b => batchOK f b && decide (cost b ≤ budget))

theorem cand_iff (acts : List Action) (f : Facts) (budget : Nat) (b : Batch) :
    b ∈ candidates acts f budget ↔
      b ∈ subsets acts ∧ batchOK f b = true ∧ cost b ≤ budget := by
  simp [candidates, Bool.and_eq_true]

theorem cand_pos (acts : List Action) (f : Facts) (budget : Nat) (b : Batch)
    (h : b ∈ candidates acts f budget) : 0 < cost b := by
  have hb := (cand_iff acts f budget b).mp h
  cases b with
  | nil => simp [batchOK] at hb
  | cons a as =>
    have ha : enabled f a = true := by
      have h1 := hb.2.1
      simp [batchOK, Bool.and_eq_true] at h1
      exact h1.1.1
    have hp : 0 < a.cost := by
      simp [enabled, Bool.and_eq_true] at ha
      exact ha.1.1
    simp [cost]
    omega

-- Valid plans stop on the first achieved goal. Extra post-goal rounds
-- cannot improve the round-first objective.
inductive Valid (acts : List Action) (goal : Facts) : Facts → Nat → Plan → Prop where
  | done {f budget} (h : reached goal f = true) : Valid acts goal f budget []
  | next {f budget b ps} (h : reached goal f = false)
      (hb : b ∈ candidates acts f budget)
      (ht : Valid acts goal (applyBatch f b) (budget - cost b) ps) :
      Valid acts goal f budget (b :: ps)

def search (acts : List Action) (goal : Facts) : Nat → Facts → Nat → List Plan
  | 0, f, _ => if reached goal f then [[]] else []
  | n + 1, f, budget =>
      if reached goal f then [[]] else
        (candidates acts f budget).flatMap fun b =>
          (search acts goal n (applyBatch f b) (budget - cost b)).map (List.cons b)

theorem valid_length (acts : List Action) (goal f : Facts) (budget : Nat) (p : Plan)
    (h : Valid acts goal f budget p) : p.length ≤ budget := by
  induction h with
  | done h => simp
  | @next f budget b ps h hb ht ih =>
    have hpos := cand_pos acts f budget b hb
    have hcap := (cand_iff acts f budget b).mp hb |>.2.2
    simp only [List.length_cons]
    omega

theorem search_sound (acts : List Action) (goal : Facts) :
    ∀ (n : Nat) (f : Facts) (budget : Nat) (p : Plan),
      p ∈ search acts goal n f budget → Valid acts goal f budget p := by
  intro n
  induction n with
  | zero =>
    intro f budget p hp
    cases hg : reached goal f <;> simp [search, hg] at hp
    subst p
    exact Valid.done hg
  | succ n ih =>
    intro f budget p hp
    cases hg : reached goal f with
    | true =>
      simp [search, hg] at hp
      subst p
      exact Valid.done hg
    | false =>
      simp only [search, hg, Bool.false_eq_true, if_false] at hp
      obtain ⟨b, hb, hp⟩ := List.mem_flatMap.mp hp
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact Valid.next hg hb (ih _ _ _ hq)

theorem search_complete (acts : List Action) (goal f : Facts) (budget : Nat) (p : Plan)
    (h : Valid acts goal f budget p) : ∀ n, p.length ≤ n → p ∈ search acts goal n f budget := by
  induction h with
  | @done f budget hg =>
    intro n hn
    cases n <;> simp [search, hg]
  | @next f budget b ps hg hb ht ih =>
    intro n hn
    cases n with
    | zero => simp at hn
    | succ n =>
      simp only [List.length_cons] at hn
      have hp : ps.length ≤ n := by omega
      simp only [search, hg, Bool.false_eq_true, if_false]
      exact List.mem_flatMap.mpr ⟨b, hb, List.mem_map.mpr ⟨ps, ih n hp, rfl⟩⟩

theorem search_budget_iff (acts : List Action) (goal f : Facts) (budget : Nat) (p : Plan) :
    p ∈ search acts goal budget f budget ↔ Valid acts goal f budget p :=
  ⟨search_sound acts goal budget f budget p,
   fun h => search_complete acts goal f budget p h budget (valid_length acts goal f budget p h)⟩

def firstAllowed (acts : List Action) (f : Facts) (budget : Nat)
    (reject : Batch → Bool) : List Batch :=
  (candidates acts f budget).filter (fun b => !reject b)

def firstPlans (acts : List Action) (goal f : Facts) (budget : Nat)
    (reject : Batch → Bool) : List Plan :=
  if reached goal f then [] else
    (firstAllowed acts f budget reject).flatMap fun b =>
      (search acts goal (budget - cost b) (applyBatch f b) (budget - cost b)).map (List.cons b)

theorem firstAllowed_iff (acts : List Action) (f : Facts) (budget : Nat)
    (reject : Batch → Bool) (b : Batch) :
    b ∈ firstAllowed acts f budget reject ↔
      b ∈ candidates acts f budget ∧ reject b = false := by
  simp [firstAllowed]

def Permitted (acts : List Action) (goal f : Facts) (budget : Nat)
    (reject : Batch → Bool) (p : Plan) : Prop :=
  reached goal f = false ∧ ∃ b q, p = b :: q ∧
    b ∈ candidates acts f budget ∧ reject b = false ∧
    Valid acts goal (applyBatch f b) (budget - cost b) q

theorem firstPlans_iff (acts : List Action) (goal f : Facts) (budget : Nat)
    (reject : Batch → Bool) (p : Plan) :
    p ∈ firstPlans acts goal f budget reject ↔ Permitted acts goal f budget reject p := by
  cases hg : reached goal f with
  | true => simp [firstPlans, Permitted, hg]
  | false =>
    simp only [firstPlans, hg, Bool.false_eq_true, if_false, Permitted, true_and]
    constructor
    · intro h
      obtain ⟨b, hb, hp⟩ := List.mem_flatMap.mp h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      obtain ⟨hb', hr⟩ := (firstAllowed_iff acts f budget reject b).mp hb
      exact ⟨b, q, rfl, hb', hr, (search_budget_iff acts goal _ _ _).mp hq⟩
    · rintro ⟨b, q, rfl, hb, hr, hq⟩
      exact List.mem_flatMap.mpr ⟨b, (firstAllowed_iff acts f budget reject b).mpr ⟨hb, hr⟩,
        List.mem_map.mpr ⟨q, (search_budget_iff acts goal _ _ _).mpr hq, rfl⟩⟩

def calls : Plan → Nat
  | [] => 0
  | b :: ps => b.length + calls ps

def Better (p q : Plan) : Prop :=
  p.length < q.length ∨ (p.length = q.length ∧ calls p < calls q)

def better (p q : Plan) : Bool :=
  decide (p.length < q.length ∨ (p.length = q.length ∧ calls p < calls q))

theorem better_iff (p q : Plan) : better p q = true ↔ Better p q := by
  simp [better, Better]

theorem better_cons (b : Batch) (p q : Plan) : Better (b :: p) (b :: q) ↔ Better p q := by
  simp [Better, calls]

theorem better_irrefl (p : Plan) : ¬ Better p p := by
  simp [Better]

theorem better_trans (p q r : Plan) (h1 : Better p q) (h2 : Better q r) : Better p r := by
  unfold Better at *
  omega

def optimal (ps : List Plan) : List Plan :=
  ps.filter (fun p => !ps.any (fun q => better q p))

theorem optimal_iff (ps : List Plan) (p : Plan) :
    p ∈ optimal ps ↔ p ∈ ps ∧ ∀ q ∈ ps, ¬ Better q p := by
  simp [optimal, List.any_eq_false, better, Better]

theorem optimal_plans_iff (acts : List Action) (goal f : Facts) (budget : Nat)
    (reject : Batch → Bool) (p : Plan) :
    p ∈ optimal (firstPlans acts goal f budget reject) ↔
      Permitted acts goal f budget reject p ∧
      ∀ q, Permitted acts goal f budget reject q → ¬ Better q p := by
  rw [optimal_iff]
  simp only [firstPlans_iff]

theorem optimal_suffix (acts : List Action) (goal f : Facts) (budget : Nat)
    (reject : Batch → Bool) (b : Batch) (p : Plan)
    (h : b :: p ∈ optimal (firstPlans acts goal f budget reject)) :
    p ∈ optimal (search acts goal (budget - cost b) (applyBatch f b) (budget - cost b)) := by
  obtain ⟨hperm, hmin⟩ := (optimal_plans_iff acts goal f budget reject (b :: p)).mp h
  obtain ⟨hg, a, q, heq, hb, hr, ht⟩ := hperm
  cases List.cons.inj heq with
  | intro hba hpq =>
    subst a
    subst q
    apply (optimal_iff _ _).mpr
    refine ⟨(search_budget_iff acts goal _ _ _).mpr ht, ?_⟩
    intro s hs hbetter
    exact hmin (b :: s) ⟨hg, b, s, rfl, hb, hr, (search_budget_iff acts goal _ _ _).mp hs⟩
      ((better_cons b s p).mpr hbetter)

-- Canonical sublists enumerate all finite subsets of table positions.
theorem subsets_iff {α : Type} (xs ys : List α) : ys ∈ subsets xs ↔ List.Sublist ys xs := by
  induction xs generalizing ys with
  | nil => simp [subsets]
  | cons x xs ih =>
    simp only [subsets, List.mem_append, List.mem_map, ih, List.sublist_cons_iff]
    constructor
    · rintro (h | ⟨z, hz, rfl⟩)
      · exact Or.inl h
      · exact Or.inr ⟨z, rfl, hz⟩
    · rintro (h | ⟨z, rfl, hz⟩)
      · exact Or.inl h
      · exact Or.inr ⟨z, hz, rfl⟩

-- The proof of optimality depends only on suffix scores, not on the preference.
-- We can discard nonoptimal suffixes before comparing plans with other firsts.
theorem notBetter_trans (a b c : Plan) (h1 : ¬Better a b) (h2 : ¬Better b c) : ¬Better a c := by
  unfold Better at *
  omega

theorem better_of_notBetter (a b c : Plan) (h1 : ¬Better b a) (h2 : Better b c) : Better a c := by
  unfold Better at *
  omega

theorem exists_optimal (ps : List Plan) (hn : ps ≠ []) : ∃ q, q ∈ optimal ps := by
  induction ps with
  | nil => exact False.elim (hn rfl)
  | cons p ps ih =>
    by_cases he : ps = []
    · subst ps
      exact ⟨p, (optimal_iff _ _).mpr ⟨by simp, by intro q hq; simp at hq; subst q; exact better_irrefl p⟩⟩
    · obtain ⟨q, hq⟩ := ih he
      obtain ⟨hqmem, hqopt⟩ := (optimal_iff _ _).mp hq
      by_cases hb : Better q p
      · refine ⟨q, (optimal_iff _ _).mpr ⟨List.mem_cons_of_mem _ hqmem, ?_⟩⟩
        intro r hr hbr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact better_irrefl q (better_trans q _ q hb hbr)
        · exact hqopt r hr hbr
      · refine ⟨p, (optimal_iff _ _).mpr ⟨by simp, ?_⟩⟩
        intro r hr
        rcases List.mem_cons.mp hr with rfl | hr
        · exact better_irrefl _
        · exact notBetter_trans r q p (hqopt r hr) hb

def prunedFirstPlans (acts : List Action) (goal f : Facts) (budget : Nat)
    (reject : Batch → Bool) : List Plan :=
  if reached goal f then [] else
    (firstAllowed acts f budget reject).flatMap fun b =>
      (optimal (search acts goal (budget - cost b) (applyBatch f b) (budget - cost b))).map (List.cons b)

theorem pruned_iff (acts : List Action) (goal f : Facts) (budget : Nat)
    (reject : Batch → Bool) (p : Plan) : p ∈ prunedFirstPlans acts goal f budget reject ↔
      reached goal f = false ∧ ∃ b q, p = b :: q ∧ b ∈ firstAllowed acts f budget reject ∧
        q ∈ optimal (search acts goal (budget - cost b) (applyBatch f b) (budget - cost b)) := by
  cases hg : reached goal f with
  | true => simp [prunedFirstPlans, hg]
  | false =>
    simp only [prunedFirstPlans, hg, Bool.false_eq_true, if_false, true_and]
    constructor
    · intro h
      obtain ⟨b, hb, hp⟩ := List.mem_flatMap.mp h
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
      exact ⟨b,q,rfl,hb,hq⟩
    · rintro ⟨b,q,rfl,hb,hq⟩
      exact List.mem_flatMap.mpr ⟨b,hb,List.mem_map.mpr ⟨q,hq,rfl⟩⟩

theorem pruned_subset (acts : List Action) (goal f : Facts) (budget : Nat)
    (reject : Batch → Bool) (p : Plan) (h : p ∈ prunedFirstPlans acts goal f budget reject) :
    p ∈ firstPlans acts goal f budget reject := by
  obtain ⟨hg,b,q,rfl,hb,hq⟩ := (pruned_iff _ _ _ _ _ _).mp h
  obtain ⟨hb',hr⟩ := (firstAllowed_iff _ _ _ _ _).mp hb
  exact (firstPlans_iff _ _ _ _ _ _).mpr ⟨hg,b,q,rfl,hb',hr,
    (search_budget_iff _ _ _ _ _).mp ((optimal_iff _ _).mp hq).1⟩

theorem optimal_pruned_iff (acts : List Action) (goal f : Facts) (budget : Nat)
    (reject : Batch → Bool) (p : Plan) :
    p ∈ optimal (prunedFirstPlans acts goal f budget reject) ↔
    p ∈ optimal (firstPlans acts goal f budget reject) := by
  constructor
  · intro h
    obtain ⟨hp, hopt⟩ := (optimal_iff _ _).mp h
    apply (optimal_iff _ _).mpr
    refine ⟨pruned_subset _ _ _ _ _ _ hp, ?_⟩
    intro q hq hbetter
    obtain ⟨hg,b,s,rfl,hb,hr,hs⟩ := (firstPlans_iff _ _ _ _ _ _).mp hq
    have hm := (search_budget_iff _ _ _ _ _).mpr hs
    have hn : search acts goal (budget - cost b) (applyBatch f b) (budget - cost b) ≠ [] := by
      intro he
      rw [he] at hm
      exact List.not_mem_nil hm
    obtain ⟨t, ht⟩ := exists_optimal _ hn
    have hnew := (pruned_iff _ _ _ _ _ _).mpr ⟨hg,b,t,rfl,(firstAllowed_iff _ _ _ _ _).mpr ⟨hb,hr⟩,ht⟩
    have hnot : ¬Better (b :: s) (b :: t) := fun hbs =>
      ((optimal_iff _ _).mp ht).2 s hm ((better_cons b s t).mp hbs)
    exact hopt (b :: t) hnew (better_of_notBetter (b :: t) (b :: s) p hnot hbetter)
  · intro h
    obtain ⟨hp,hopt⟩ := (optimal_iff _ _).mp h
    obtain ⟨hg,b,q,rfl,hb,hr,ht⟩ := (firstPlans_iff _ _ _ _ _ _).mp hp
    apply (optimal_iff _ _).mpr
    refine ⟨(pruned_iff _ _ _ _ _ _).mpr ⟨hg,b,q,rfl,
      (firstAllowed_iff _ _ _ _ _).mpr ⟨hb,hr⟩, optimal_suffix _ _ _ _ _ _ _ h⟩, ?_⟩
    intro r hpr
    exact hopt r (pruned_subset _ _ _ _ _ _ hpr)

-- Closure of the original feasible-first preference graph, including paths
-- through subsequently refused vertices. Orientation: r a b means a before b.
abbrev Pref := Batch → Batch → Bool

def pivot (r : Pref) (v : Batch) : Pref := fun a b => r a b || (r a v && r v b)

def closure : List Batch → Pref → Pref
  | [], r => r
  | v :: vs, r => closure vs (pivot r v)

def TransAt (r : Pref) (v : Batch) : Prop :=
  ∀ a b, r a v = true → r v b = true → r a b = true

theorem pivot_contains (r : Pref) (v a b : Batch) (h : r a b = true) : pivot r v a b = true := by
  simp [pivot, h]

theorem pivot_at (r : Pref) (v : Batch) : TransAt (pivot r v) v := by
  intro a b ha hb
  simp only [pivot, Bool.or_eq_true, Bool.and_eq_true] at ha hb ⊢
  exact Or.inr ⟨ha.elim id And.left, hb.elim id And.right⟩

theorem pivot_preserve (r : Pref) (v w : Batch) (h : TransAt r w) : TransAt (pivot r v) w := by
  intro a b ha hb
  simp only [pivot, Bool.or_eq_true, Bool.and_eq_true] at ha hb ⊢
  rcases ha with ha | ⟨ha,hv⟩ <;> rcases hb with hb | ⟨hw,hb⟩
  · exact Or.inl (h a b ha hb)
  · exact Or.inr ⟨h a v ha hw, hb⟩
  · exact Or.inr ⟨ha,h v b hv hb⟩
  · exact Or.inr ⟨ha,hb⟩

theorem closure_contains (xs : List Batch) (r : Pref) (a b : Batch)
    (h : r a b = true) : closure xs r a b = true := by
  induction xs generalizing r with
  | nil => exact h
  | cons v vs ih => exact ih (pivot r v) (pivot_contains r v a b h)

theorem closure_preserve (xs : List Batch) (r : Pref) (w : Batch)
    (h : TransAt r w) : TransAt (closure xs r) w := by
  induction xs generalizing r with
  | nil => exact h
  | cons v vs ih => exact ih (pivot r v) (pivot_preserve r v w h)

theorem closure_transAt (xs : List Batch) (r : Pref) (w : Batch) (hw : w ∈ xs) :
    TransAt (closure xs r) w := by
  induction xs generalizing r with
  | nil => simp at hw
  | cons v vs ih =>
    rcases List.mem_cons.mp hw with rfl | h
    · exact closure_preserve vs (pivot r w) w (pivot_at r w)
    · exact ih (pivot r v) h

inductive Reach (xs : List Batch) (r : Pref) : Batch → Batch → Prop where
  | edge {a b} : r a b = true → Reach xs r a b
  | join {a v b} : v ∈ xs → Reach xs r a v → Reach xs r v b → Reach xs r a b

theorem closure_sound_aux (xs pivots : List Batch) (r s : Pref)
    (hsub : ∀ v ∈ pivots, v ∈ xs) (hseed : ∀ a b, s a b = true → Reach xs r a b) :
    ∀ a b, closure pivots s a b = true → Reach xs r a b := by
  induction pivots generalizing s with
  | nil => exact hseed
  | cons v vs ih =>
    apply ih (pivot s v)
    · intro w hw
      exact hsub w (List.mem_cons_of_mem _ hw)
    · intro a b h
      simp only [pivot, Bool.or_eq_true, Bool.and_eq_true] at h
      rcases h with h | ⟨h1,h2⟩
      · exact hseed a b h
      · exact Reach.join (hsub v (by simp)) (hseed a v h1) (hseed v b h2)

theorem closure_iff (xs : List Batch) (r : Pref) (a b : Batch) :
    closure xs r a b = true ↔ Reach xs r a b := by
  constructor
  · exact closure_sound_aux xs xs r r (fun _ h => h) (fun _ _ h => Reach.edge h) a b
  · intro h
    induction h with
    | edge h => exact closure_contains xs r _ _ h
    | join hv h1 h2 ih1 ih2 => exact closure_transAt xs r _ hv _ _ ih1 ih2

def acyclic (xs : List Batch) (r : Pref) : Bool := xs.all fun a => !(closure xs r a a)

theorem acyclic_iff (xs : List Batch) (r : Pref) :
    acyclic xs r = true ↔ ∀ a ∈ xs, closure xs r a a = false := by
  simp [acyclic]

-- A concrete path through a refused intermediary still yields preference.
theorem refused_bridge (xs : List Batch) (r : Pref) (a v b : Batch)
    (hv : v ∈ xs) (h1 : r a v = true) (h2 : r v b = true) :
    closure xs r a b = true :=
  (closure_iff xs r a b).mpr (Reach.join hv (Reach.edge h1) (Reach.edge h2))

-- A linear extension witness without re-enumerating all permutations:
-- count how many vertices precede a vertex, then use a canonical tie-break.
def bit (b : Bool) : Nat := if b then 1 else 0

def count (p : Batch → Bool) : List Batch → Nat
  | [] => 0
  | a :: as => bit (p a) + count p as

theorem bit_le (a b : Bool) (h : a = true → b = true) : bit a ≤ bit b := by
  cases a <;> cases b <;> simp [bit] at *

theorem count_le (p q : Batch → Bool) (xs : List Batch)
    (h : ∀ x ∈ xs, p x = true → q x = true) : count p xs ≤ count q xs := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    have hh := bit_le (p x) (q x) (h x (by simp))
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp only [count]
    omega

theorem count_lt (p q : Batch → Bool) (xs : List Batch)
    (h : ∀ x ∈ xs, p x = true → q x = true) (w : Batch)
    (hw : w ∈ xs) (hp : p w = false) (hq : q w = true) : count p xs < count q xs := by
  induction xs with
  | nil => simp at hw
  | cons x xs ih =>
    have ht := fun y hy => h y (List.mem_cons_of_mem x hy)
    rcases List.mem_cons.mp hw with rfl | hw
    · have hl := count_le p q xs ht
      simp [count, hp, hq, bit]
      omega
    · have hh := bit_le (p x) (q x) (h x (by simp))
      have hl := ih ht hw
      simp only [count]
      omega

theorem count_zero (p : Batch → Bool) (xs : List Batch)
    (h : ∀ x ∈ xs, p x = false) : count p xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have ht := ih (fun y hy => h y (List.mem_cons_of_mem _ hy))
    simp [count, h x (by simp), bit, ht]

def incoming (xs : List Batch) (r : Pref) (a : Batch) : Nat := count (fun b => r b a) xs

def pos (a : Batch) : List Batch → Nat
  | [] => 0
  | x :: xs => if a = x then 0 else pos a xs + 1

theorem pos_inj (xs : List Batch) (a b : Batch) (ha : a ∈ xs) (hb : b ∈ xs)
    (he : pos a xs = pos b xs) : a = b := by
  induction xs with
  | nil => simp at ha
  | cons x xs ih =>
    by_cases hax : a = x <;> by_cases hbx : b = x
    · exact hax.trans hbx.symm
    · simp [pos, hax, hbx] at he
    · simp [pos, hax, hbx] at he
    · have ha' : a ∈ xs := (List.mem_cons.mp ha).resolve_left hax
      have hb' : b ∈ xs := (List.mem_cons.mp hb).resolve_left hbx
      simp [pos, hax, hbx] at he
      exact ih ha' hb' he

def bias (c a : Batch) : Nat := if a = c then 0 else 1

def Before (xs : List Batch) (r : Pref) (c a b : Batch) : Prop :=
  incoming xs r a < incoming xs r b ∨
  (incoming xs r a = incoming xs r b ∧
    (bias c a < bias c b ∨ (bias c a = bias c b ∧ pos a xs < pos b xs)))

def maximal (xs : List Batch) (r : Pref) (b : Batch) : Bool := !(xs.any fun a => r a b)

theorem maximal_iff (xs : List Batch) (r : Pref) (b : Batch) :
    maximal xs r b = true ↔ ∀ a ∈ xs, r a b = false := by
  simp [maximal]

theorem before_irrefl (xs : List Batch) (r : Pref) (c a : Batch) : ¬Before xs r c a a := by
  simp [Before]

theorem before_trans (xs : List Batch) (r : Pref) (c a b d : Batch)
    (h1 : Before xs r c a b) (h2 : Before xs r c b d) : Before xs r c a d := by
  unfold Before at *
  omega

theorem before_total (xs : List Batch) (r : Pref) (c a b : Batch)
    (ha : a ∈ xs) (hb : b ∈ xs) (hne : a ≠ b) : Before xs r c a b ∨ Before xs r c b a := by
  have hp : pos a xs ≠ pos b xs := fun h => hne (pos_inj xs a b ha hb h)
  unfold Before
  omega

theorem before_compatible (xs : List Batch) (r : Pref) (c : Batch)
    (ht : ∀ a ∈ xs, ∀ b ∈ xs, ∀ d ∈ xs, r a b = true → r b d = true → r a d = true)
    (hi : ∀ a ∈ xs, r a a = false) (a b : Batch) (ha : a ∈ xs) (hb : b ∈ xs)
    (hab : r a b = true) : Before xs r c a b := by
  left
  exact count_lt (fun x => r x a) (fun x => r x b) xs
    (fun x hx hxa => ht x hx a ha b hb hxa hab) a ha (hi a ha) hab

theorem before_first (xs : List Batch) (r : Pref) (c : Batch)
    (hm : maximal xs r c = true) (a : Batch) (hne : a ≠ c) : Before xs r c c a := by
  have hz : incoming xs r c = 0 := count_zero (fun x => r x c) xs ((maximal_iff _ _ _).mp hm)
  unfold Before
  simp [hz, bias, hne]
  omega

-- A strict total order on the finite optimal-first universe.
def CompatibleFirst (xs : List Batch) (r : Pref) (c : Batch) : Prop :=
  ∃ before : Batch → Batch → Prop,
    (∀ a ∈ xs, ¬ before a a) ∧
    (∀ a ∈ xs, ∀ b ∈ xs, ∀ d ∈ xs, before a b → before b d → before a d) ∧
    (∀ a ∈ xs, ∀ b ∈ xs, a ≠ b → before a b ∨ before b a) ∧
    (∀ a ∈ xs, ∀ b ∈ xs, r a b = true → before a b) ∧
    (∀ a ∈ xs, a ≠ c → before c a)

theorem maximal_first_iff (xs : List Batch) (r : Pref) (c : Batch) (hc : c ∈ xs)
    (ht : ∀ a ∈ xs, ∀ b ∈ xs, ∀ d ∈ xs, r a b = true → r b d = true → r a d = true)
    (hi : ∀ a ∈ xs, r a a = false) :
    maximal xs r c = true ↔ CompatibleFirst xs r c := by
  constructor
  · intro hm
    exact ⟨Before xs r c,
      fun a _ => before_irrefl xs r c a,
      fun a _ b _ d _ => before_trans xs r c a b d,
      fun a ha b hb => before_total xs r c a b ha hb,
      fun a ha b hb => before_compatible xs r c ht hi a b ha hb,
      fun a _ hne => before_first xs r c hm a hne⟩
  · rintro ⟨o, hir, htr, _, hcomp, hfirst⟩
    apply (maximal_iff _ _ _).mpr
    intro a ha
    cases he : r a c with
    | false => rfl
    | true =>
      have hh := hcomp a ha c hc he
      by_cases e : a = c
      · subst a
        exact False.elim (hir c hc hh)
      · exact False.elim (hir c hc (htr c hc a ha c hc (hfirst a ha e) hh))

def firsts (ps : List Plan) : List Batch := ps.filterMap List.head?

theorem firsts_iff (ps : List Plan) (b : Batch) : b ∈ firsts ps ↔ ∃ q, b :: q ∈ ps := by
  simp only [firsts, List.mem_filterMap]
  constructor
  · rintro ⟨p,hp,hb⟩
    cases p with
    | nil => simp at hb
    | cons a q =>
      simp at hb
      subst a
      exact ⟨q,hp⟩
  · rintro ⟨q,hq⟩
    exact ⟨b :: q,hq,rfl⟩

def prefer (r : Pref) (ps : List Plan) : List Plan :=
  ps.filter fun p => match p with
    | [] => false
    | b :: _ => maximal (firsts ps) r b

theorem prefer_iff (r : Pref) (ps : List Plan) (b : Batch) (q : Plan) :
    b :: q ∈ prefer r ps ↔ b :: q ∈ ps ∧ maximal (firsts ps) r b = true := by
  simp [prefer]

def optPlans (acts : List Action) (goal f : Facts) (budget : Nat) (reject : Batch → Bool) : List Plan :=
  optimal (prunedFirstPlans acts goal f budget reject)

theorem optPlans_iff (acts : List Action) (goal f : Facts) (budget : Nat)
    (reject : Batch → Bool) (p : Plan) :
    p ∈ optPlans acts goal f budget reject ↔
      Permitted acts goal f budget reject p ∧
      ∀ q, Permitted acts goal f budget reject q → ¬Better q p := by
  rw [optPlans, optimal_pruned_iff, optimal_plans_iff]

theorem optimal_first_feasible (acts : List Action) (goal f : Facts) (budget : Nat)
    (reject : Batch → Bool) (b : Batch) (h : b ∈ firsts (optPlans acts goal f budget reject)) :
    b ∈ candidates acts f budget ∧ reject b = false := by
  obtain ⟨q,hq⟩ := (firsts_iff _ _).mp h
  obtain ⟨_,a,p,he,hb,hr,_⟩ := ((optPlans_iff _ _ _ _ _ _).mp hq).1
  obtain ⟨he1,_⟩ := List.cons.inj he
  subst a
  exact ⟨hb,hr⟩

-- Build closure over all feasible firsts before using the refusal predicate.
-- None denotes invalid cyclic preference; some [] denotes no admitted plan.
def chosen (acts : List Action) (goal f : Facts) (budget : Nat) (reject : Batch → Bool)
    (r : Pref) : List Plan :=
  prefer (closure (candidates acts f budget) r) (optPlans acts goal f budget reject)

def choose (acts : List Action) (goal f : Facts) (budget : Nat) (reject : Batch → Bool)
    (r : Pref) : Option (List Plan) :=
  if acyclic (candidates acts f budget) r then some (chosen acts goal f budget reject r) else none

theorem choose_reject_cycle (acts : List Action) (goal f : Facts) (budget : Nat)
    (reject : Batch → Bool) (r : Pref) (h : acyclic (candidates acts f budget) r = false) :
    choose acts goal f budget reject r = none := by simp [choose,h]

theorem choose_accept_dag (acts : List Action) (goal f : Facts) (budget : Nat)
    (reject : Batch → Bool) (r : Pref) (h : acyclic (candidates acts f budget) r = true) :
    choose acts goal f budget reject r = some (chosen acts goal f budget reject r) := by simp [choose,h]

theorem chosen_iff (acts : List Action) (goal f : Facts) (budget : Nat) (reject : Batch → Bool)
    (r : Pref) (hacyc : acyclic (candidates acts f budget) r = true) (b : Batch) (q : Plan) :
    b :: q ∈ chosen acts goal f budget reject r ↔
      (Permitted acts goal f budget reject (b :: q) ∧
        ∀ p, Permitted acts goal f budget reject p → ¬Better p (b :: q)) ∧
      CompatibleFirst (firsts (optPlans acts goal f budget reject))
        (closure (candidates acts f budget) r) b := by
  let xs := candidates acts f budget
  let ps := optPlans acts goal f budget reject
  let fs := firsts ps
  let cr := closure xs r
  have hs : ∀ a ∈ fs, a ∈ xs := fun a ha => (optimal_first_feasible _ _ _ _ _ _ ha).1
  have htr : ∀ a ∈ fs, ∀ v ∈ fs, ∀ d ∈ fs, cr a v = true → cr v d = true → cr a d = true := by
    intro a ha v hv d hd
    exact closure_transAt xs r v (hs v hv) a d
  have hir : ∀ a ∈ fs, cr a a = false := fun a ha => (acyclic_iff _ _).mp hacyc a (hs a ha)
  change (b :: q ∈ prefer cr ps) ↔ ((Permitted acts goal f budget reject (b :: q) ∧
      ∀ p, Permitted acts goal f budget reject p → ¬Better p (b :: q)) ∧ CompatibleFirst fs cr b)
  rw [prefer_iff]
  constructor
  · rintro ⟨hp,hm⟩
    have hc : b ∈ fs := (firsts_iff _ _).mpr ⟨q,hp⟩
    exact ⟨(optPlans_iff _ _ _ _ _ _).mp hp,(maximal_first_iff fs cr b hc htr hir).mp hm⟩
  · rintro ⟨hp,ho⟩
    have hp' : b :: q ∈ ps := (optPlans_iff _ _ _ _ _ _).mpr hp
    have hc : b ∈ fs := (firsts_iff _ _).mpr ⟨q,hp'⟩
    exact ⟨hp',(maximal_first_iff fs cr b hc htr hir).mpr ho⟩

def waste : Action := ⟨[],[9],[],[9],2⟩
def unlock : Action := ⟨[],[1],[],[1],1⟩
def finish : Action := ⟨[1],[2],[],[2],1⟩
def exActs : List Action := [waste,unlock,finish]
def exPref : Pref := fun a b => decide (a = [waste] ∧ b = [unlock])
def noReject : Batch → Bool := fun _ => false

theorem greedy_dag : acyclic (candidates exActs [] 2) exPref = true := by decide

theorem greedy_waste_is_maximal :
    maximal (candidates exActs [] 2) (closure (candidates exActs [] 2) exPref) [waste] = true := by decide

theorem greedy_dead_end : search exActs [2] 0 (applyBatch [] [waste]) 0 = [] := by decide

theorem greedy_repair_example : choose exActs [2] [] 2 noReject exPref = some [[[unlock],[finish]]] := by decide

end BudgetedBatchPreference
