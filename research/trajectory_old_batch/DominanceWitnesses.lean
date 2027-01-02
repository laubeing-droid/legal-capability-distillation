import Std

namespace DominanceWitnesses

theorem mem_cons_self_nat (x : Nat) (xs : List Nat) : x ∈ x :: xs := by
  rw [List.mem_cons]
  exact Or.inl rfl

theorem mem_cons_of_mem_nat (head : Nat) {a : Nat} {xs : List Nat}
    (h : a ∈ xs) : a ∈ head :: xs := by
  rw [List.mem_cons]
  exact Or.inr h

theorem mem_cons_cases_nat {a b : Nat} {xs : List Nat} (h : a ∈ b :: xs) :
    a = b ∨ a ∈ xs := by
  rw [List.mem_cons] at h
  exact h

def anyB (p : Nat → Bool) : List Nat → Bool
  | [] => false
  | x :: xs => p x || anyB p xs

def allB (p : Nat → Bool) : List Nat → Bool
  | [] => true
  | x :: xs => p x && allB p xs

theorem anyB_eq_true_iff (p : Nat → Bool) (xs : List Nat) :
    anyB p xs = true ↔ ∃ x, x ∈ xs ∧ p x = true := by
  induction xs with
  | nil =>
      constructor
      · intro h
        have h' : false = true := h
        cases h'
      · intro hx
        rcases hx with ⟨x, hxmem, _⟩
        cases hxmem
  | cons x xs ih =>
      cases h : p x with
      | false =>
          have hcons : anyB p (x :: xs) = anyB p xs := by
            simp [anyB, h]
          rw [hcons]
          rw [ih]
          constructor
          · intro hx
            rcases hx with ⟨y, hy, hp⟩
            exact ⟨y, mem_cons_of_mem_nat x hy, hp⟩
          · intro hx
            rcases hx with ⟨y, hy, hp⟩
            rcases mem_cons_cases_nat hy with hyx | hyxs
            · rw [hyx] at hp
              rw [h] at hp
              cases hp
            · exact ⟨y, hyxs, hp⟩
      | true =>
          constructor
          · intro _
            exact ⟨x, mem_cons_self_nat x xs, h⟩
          · intro _
            simp [anyB, h]

theorem allB_eq_true_iff (p : Nat → Bool) (xs : List Nat) :
    allB p xs = true ↔ ∀ x, x ∈ xs → p x = true := by
  induction xs with
  | nil =>
      constructor
      · intro _ x hx
        cases hx
      · intro _
        rfl
  | cons x xs ih =>
      cases h : p x with
      | false =>
          constructor
          · intro htrue
            have hfalse : allB p (x :: xs) = false := by
              simp [allB, h]
            rw [hfalse] at htrue
            cases htrue
          · intro hall
            have hx : p x = true := hall x (mem_cons_self_nat x xs)
            rw [h] at hx
            cases hx
      | true =>
          constructor
          · intro htrue y hy
            rcases mem_cons_cases_nat hy with hyx | hyxs
            · rw [hyx]
              exact h
            · have hrest : allB p xs = true := by
                simpa [allB, h] using htrue
              exact (ih.mp hrest) y hyxs
          · intro hall
            have hrest : allB p xs = true := by
              exact ih.mpr (fun y hy => hall y (mem_cons_of_mem_nat x hy))
            simp [allB, h, hrest]

def DominatesAll (r : Nat → Nat → Bool) (supports opposes : List Nat) : Prop :=
  ∃ s, s ∈ supports ∧ ∀ o, o ∈ opposes → r s o = true

def EveryOpposedHasDominator (r : Nat → Nat → Bool)
    (supports opposes : List Nat) : Prop :=
  ∀ o, o ∈ opposes → ∃ s, s ∈ supports ∧ r s o = true

def criterionOne (r : Nat → Nat → Bool)
    (supports opposes : List Nat) : Bool :=
  anyB (fun s => allB (fun o => r s o) opposes) supports

def criterionTwo (r : Nat → Nat → Bool)
    (supports opposes : List Nat) : Bool :=
  allB (fun o => anyB (fun s => r s o) supports) opposes

theorem criterionOne_eq_true_iff
    (r : Nat → Nat → Bool) (supports opposes : List Nat) :
    criterionOne r supports opposes = true ↔
      DominatesAll r supports opposes := by
  unfold criterionOne DominatesAll
  rw [anyB_eq_true_iff]
  constructor
  · rintro ⟨s, hs, hall⟩
    have hall' : allB (fun o => r s o) opposes = true := hall
    exact ⟨s, hs, (allB_eq_true_iff (fun o => r s o) opposes).mp hall'⟩
  · rintro ⟨s, hs, hall⟩
    exact ⟨s, hs, (allB_eq_true_iff (fun o => r s o) opposes).mpr hall⟩

theorem criterionTwo_eq_true_iff
    (r : Nat → Nat → Bool) (supports opposes : List Nat) :
    criterionTwo r supports opposes = true ↔
      EveryOpposedHasDominator r supports opposes := by
  unfold criterionTwo EveryOpposedHasDominator
  rw [allB_eq_true_iff]
  constructor
  · intro hall o ho
    have ho' : anyB (fun s => r s o) supports = true := hall o ho
    exact (anyB_eq_true_iff (fun s => r s o) supports).mp ho'
  · intro h o ho
    exact (anyB_eq_true_iff (fun s => r s o) supports).mpr (h o ho)

theorem dominatesAll_imp_everyOpposedHasDominator
    (r : Nat → Nat → Bool) (supports opposes : List Nat) :
    DominatesAll r supports opposes →
      EveryOpposedHasDominator r supports opposes := by
  rintro ⟨s, hs, hall⟩ o ho
  exact ⟨s, hs, hall o ho⟩

theorem criterionOne_imp_criterionTwo
    (r : Nat → Nat → Bool) (supports opposes : List Nat) :
    criterionOne r supports opposes = true →
      criterionTwo r supports opposes = true := by
  intro h
  have h1 : DominatesAll r supports opposes :=
    (criterionOne_eq_true_iff r supports opposes).mp h
  have h2 : EveryOpposedHasDominator r supports opposes :=
    dominatesAll_imp_everyOpposedHasDominator r supports opposes h1
  exact (criterionTwo_eq_true_iff r supports opposes).mpr h2

def IrreflexiveOn (r : Nat → Nat → Bool)
    (supports opposes : List Nat) : Prop :=
  ∀ x, x ∈ supports ∨ x ∈ opposes → r x x = false

def TransitiveOn (r : Nat → Nat → Bool)
    (supports opposes : List Nat) : Prop :=
  ∀ x, x ∈ supports ∨ x ∈ opposes →
  ∀ y, y ∈ supports ∨ y ∈ opposes →
  ∀ z, z ∈ supports ∨ z ∈ opposes →
    r x y = true → r y z = true → r x z = true

def PairwiseComparable (r : Nat → Nat → Bool)
    (supports : List Nat) : Prop :=
  ∀ x, x ∈ supports → ∀ y, y ∈ supports → x ≠ y →
    r x y = true ∨ r y x = true

def TransitiveOnList (r : Nat → Nat → Bool) (xs : List Nat) : Prop :=
  ∀ x, x ∈ xs → ∀ y, y ∈ xs → ∀ z, z ∈ xs →
    r x y = true → r y z = true → r x z = true

theorem exists_dominating_other_supports
    (r : Nat → Nat → Bool) :
    ∀ xs : List Nat, xs ≠ [] → PairwiseComparable r xs →
      TransitiveOnList r xs →
      ∃ m, m ∈ xs ∧ ∀ x, x ∈ xs → x ≠ m → r m x = true := by
  intro xs
  induction xs with
  | nil =>
      intro hne
      exact absurd rfl hne
  | cons a as ih =>
      intro _ hcomp htrans
      by_cases has : as = []
      · refine ⟨a, mem_cons_self_nat a as, ?_⟩
        intro x hx hxa
        rcases mem_cons_cases_nat hx with hx_eq | hx_tail
        · exact absurd hx_eq hxa
        · rw [has] at hx_tail
          cases hx_tail
      · have hcomp_tail : PairwiseComparable r as := by
          intro x hx y hy hxy
          exact hcomp x (mem_cons_of_mem_nat a hx) y
            (mem_cons_of_mem_nat a hy) hxy
        have htrans_tail : TransitiveOnList r as := by
          intro x hx y hy z hz hxy hyz
          exact htrans x (mem_cons_of_mem_nat a hx) y
            (mem_cons_of_mem_nat a hy) z
            (mem_cons_of_mem_nat a hz) hxy hyz
        rcases ih has hcomp_tail htrans_tail with ⟨m, hm_mem, hm_dom⟩
        have hm_full : m ∈ a :: as := mem_cons_of_mem_nat a hm_mem
        by_cases ham : a = m
        · refine ⟨m, hm_full, ?_⟩
          intro x hx hxm
          rcases mem_cons_cases_nat hx with hx_eq | hx_tail
          · rw [hx_eq] at hxm
            exact absurd ham hxm
          · exact hm_dom x hx_tail hxm
        · have hcomp_am : r a m = true ∨ r m a = true :=
            hcomp a (mem_cons_self_nat a as) m hm_full ham
          rcases hcomp_am with ham_edge | hma_edge
          · refine ⟨a, mem_cons_self_nat a as, ?_⟩
            intro x hx hxa
            rcases mem_cons_cases_nat hx with hx_eq | hx_tail
            · exact absurd hx_eq hxa
            · by_cases hxm : x = m
              · rw [hxm]
                exact ham_edge
              · have hmx : r m x = true := hm_dom x hx_tail hxm
                exact htrans a (mem_cons_self_nat a as) m hm_full x
                  (mem_cons_of_mem_nat a hx_tail) ham_edge hmx
          · refine ⟨m, hm_full, ?_⟩
            intro x hx hxm
            rcases mem_cons_cases_nat hx with hx_eq | hx_tail
            · rw [hx_eq]
              exact hma_edge
            · exact hm_dom x hx_tail hxm

theorem everyOpposedHasDominator_imp_dominatesAll_of_nonempty_comparable
    (r : Nat → Nat → Bool) (supports opposes : List Nat)
    (_hirr : IrreflexiveOn r supports opposes)
    (htrans : TransitiveOn r supports opposes)
    (hne : supports ≠ [])
    (hcomp : PairwiseComparable r supports)
    (hcover : EveryOpposedHasDominator r supports opposes) :
    DominatesAll r supports opposes := by
  have htrans_list : TransitiveOnList r supports := by
    intro x hx y hy z hz hxy hyz
    exact htrans x (Or.inl hx) y (Or.inl hy) z (Or.inl hz) hxy hyz
  rcases exists_dominating_other_supports r supports hne hcomp htrans_list with
    ⟨m, hmS, hm_dom⟩
  refine ⟨m, hmS, ?_⟩
  intro o ho
  rcases hcover o ho with ⟨s, hsS, hso⟩
  by_cases hsm : s = m
  · rw [← hsm]
    exact hso
  · have hms : r m s = true := hm_dom s hsS hsm
    exact htrans m (Or.inl hmS) s (Or.inl hsS) o (Or.inr ho) hms hso

theorem criterionTwo_imp_criterionOne_of_nonempty_comparable
    (r : Nat → Nat → Bool) (supports opposes : List Nat)
    (hirr : IrreflexiveOn r supports opposes)
    (htrans : TransitiveOn r supports opposes)
    (hne : supports ≠ [])
    (hcomp : PairwiseComparable r supports) :
    criterionTwo r supports opposes = true →
      criterionOne r supports opposes = true := by
  intro h2
  have hcover : EveryOpposedHasDominator r supports opposes :=
    (criterionTwo_eq_true_iff r supports opposes).mp h2
  have hdom : DominatesAll r supports opposes :=
    everyOpposedHasDominator_imp_dominatesAll_of_nonempty_comparable
      r supports opposes hirr htrans hne hcomp hcover
  exact (criterionOne_eq_true_iff r supports opposes).mpr hdom

theorem empty_supports_criterionOne_false
    (r : Nat → Nat → Bool) (opposes : List Nat) :
    criterionOne r [] opposes = false := rfl

theorem empty_opposes_criterionTwo_true
    (r : Nat → Nat → Bool) (supports : List Nat) :
    criterionTwo r supports [] = true := rfl

theorem empty_supports_criterionTwo_eq_true_iff_empty_opposes
    (r : Nat → Nat → Bool) (opposes : List Nat) :
    criterionTwo r [] opposes = true ↔ opposes = [] := by
  cases opposes with
  | nil =>
      simp [criterionTwo, allB]
  | cons o os =>
      have hleft : criterionTwo r [] (o :: os) = false := by
        simp [criterionTwo, allB, anyB]
      rw [hleft]
      constructor
      · intro h
        cases h
      · intro h
        cases h

theorem empty_opposes_criterionOne_eq_true_iff_nonempty
    (r : Nat → Nat → Bool) (supports : List Nat) :
    criterionOne r supports [] = true ↔ supports ≠ [] := by
  cases supports with
  | nil =>
      have hleft : criterionOne r [] [] = false := rfl
      rw [hleft]
      constructor
      · intro h
        cases h
      · intro h
        exact absurd rfl h
  | cons s ss =>
      have hleft : criterionOne r (s :: ss) [] = true := by
        simp [criterionOne, anyB, allB]
      rw [hleft]
      constructor
      · intro _
        intro h
        cases h
      · intro _
        rfl

theorem empty_both_boundary (r : Nat → Nat → Bool) :
    criterionOne r [] [] = false ∧ criterionTwo r [] [] = true := by
  constructor
  · rfl
  · rfl

def exampleRelation (x y : Nat) : Bool :=
  if x = 0 ∧ y = 2 then
    true
  else if x = 1 ∧ y = 3 then
    true
  else
    false

def exampleSupports : List Nat := [0, 1]

def exampleOpposes : List Nat := [2, 3]

theorem exampleRelation_eq_true_iff (x y : Nat) :
    exampleRelation x y = true ↔
      (x = 0 ∧ y = 2) ∨ (x = 1 ∧ y = 3) := by
  unfold exampleRelation
  by_cases h1 : x = 0 ∧ y = 2
  · simp [h1]
  · by_cases h2 : x = 1 ∧ y = 3
    · simp [h2]
    · simp [h1, h2]

theorem exampleRelation_irrefl (x : Nat) : exampleRelation x x = false := by
  by_cases hA : x = 0 ∧ x = 2
  · rcases hA with ⟨h0, h2⟩
    exfalso
    omega
  · by_cases hB : x = 1 ∧ x = 3
    · rcases hB with ⟨h1, h3⟩
      exfalso
      omega
    · simp [exampleRelation, hA, hB]

theorem exampleRelation_trans (x y z : Nat) :
    exampleRelation x y = true →
    exampleRelation y z = true →
    exampleRelation x z = true := by
  intro hxy hyz
  rw [exampleRelation_eq_true_iff] at hxy hyz
  rw [exampleRelation_eq_true_iff]
  rcases hxy with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
  rcases hyz with ⟨hy0, hz2⟩ | ⟨hy1, hz3⟩ <;>
  exfalso <;> omega

theorem example_irreflexiveOn :
    IrreflexiveOn exampleRelation exampleSupports exampleOpposes := by
  intro x _
  exact exampleRelation_irrefl x

theorem example_transitiveOn :
    TransitiveOn exampleRelation exampleSupports exampleOpposes := by
  intro x _ y _ z _ hxy hyz
  exact exampleRelation_trans x y z hxy hyz

theorem example_supports_distinct : (0 : Nat) ≠ 1 := by
  decide

theorem example_supports_incomparable :
    exampleRelation 0 1 = false ∧ exampleRelation 1 0 = false := by
  constructor
  · decide
  · decide

theorem example_criterionTwo_holds :
    criterionTwo exampleRelation exampleSupports exampleOpposes = true := by
  decide

theorem example_criterionOne_fails :
    criterionOne exampleRelation exampleSupports exampleOpposes = false := by
  decide

theorem example_each_opposition_has_dominator :
    EveryOpposedHasDominator exampleRelation exampleSupports exampleOpposes :=
  (criterionTwo_eq_true_iff exampleRelation exampleSupports exampleOpposes).mp
    example_criterionTwo_holds

theorem example_no_common_dominator :
    ¬ DominatesAll exampleRelation exampleSupports exampleOpposes := by
  intro h
  have htrue : criterionOne exampleRelation exampleSupports exampleOpposes = true :=
    (criterionOne_eq_true_iff exampleRelation exampleSupports exampleOpposes).mpr h
  rw [example_criterionOne_fails] at htrue
  cases htrue

theorem example_not_pairwiseComparable :
    ¬ PairwiseComparable exampleRelation exampleSupports := by
  intro h
  have h0 : (0 : Nat) ∈ exampleSupports := by simp [exampleSupports]
  have h1 : (1 : Nat) ∈ exampleSupports := by simp [exampleSupports]
  have hcomp := h 0 h0 1 h1 example_supports_distinct
  have h01 : exampleRelation 0 1 = false := example_supports_incomparable.1
  have h10 : exampleRelation 1 0 = false := example_supports_incomparable.2
  rw [h01, h10] at hcomp
  rcases hcomp with hleft | hright
  · cases hleft
  · cases hright

end DominanceWitnesses
