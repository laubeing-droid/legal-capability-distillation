import Std

namespace AuditReplacementGain

/-! ### Finite rational sums and powers -/

def ratSum : List Rat → Rat
  | [] => 0
  | x :: xs => x + ratSum xs

@[simp] theorem ratSum_nil : ratSum [] = (0 : Rat) := rfl

@[simp] theorem ratSum_cons (x : Rat) (xs : List Rat) :
    ratSum (x :: xs) = x + ratSum xs := rfl

theorem ratSum_nonneg : ∀ (xs : List Rat),
    (∀ x ∈ xs, 0 ≤ x) → 0 ≤ ratSum xs
  | [], _ => by simp
  | x :: xs, h => by
      have hx : 0 ≤ x := h x (by simp)
      have hxs : ∀ y ∈ xs, 0 ≤ y := by
        intro y hy
        exact h y (by simp [hy])
      have ih := ratSum_nonneg xs hxs
      rw [ratSum_cons]
      exact Rat.add_nonneg hx ih

theorem ratSum_map_nonneg {α : Type} (f : α → Rat) :
    ∀ (xs : List α), (∀ x ∈ xs, 0 ≤ f x) → 0 ≤ ratSum (xs.map f)
  | [], _ => by simp
  | x :: xs, h => by
      have hx : 0 ≤ f x := h x (by simp)
      have hxs : ∀ y ∈ xs, 0 ≤ f y := by
        intro y hy
        exact h y (by simp [hy])
      have ih := ratSum_map_nonneg f xs hxs
      rw [List.map_cons, ratSum_cons]
      exact Rat.add_nonneg hx ih

theorem ratSum_map_eq_zero {α : Type} (f : α → Rat) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = 0) → ratSum (xs.map f) = 0
  | [], _ => by simp
  | x :: xs, h => by
      have hx : f x = 0 := h x (by simp)
      have hxs : ∀ y ∈ xs, f y = 0 := by
        intro y hy
        exact h y (by simp [hy])
      have ih := ratSum_map_eq_zero f xs hxs
      rw [List.map_cons, ratSum_cons, hx, ih]
      exact Rat.add_zero _

theorem ratSum_map_zero {α : Type} (xs : List α) :
    ratSum (xs.map (fun _ : α => (0 : Rat))) = 0 :=
  ratSum_map_eq_zero (fun _ : α => (0 : Rat)) xs (by intro x _; rfl)

theorem ratSum_map_le {α : Type} (f g : α → Rat) :
    ∀ (xs : List α),
      (∀ x ∈ xs, f x ≤ g x) → ratSum (xs.map f) ≤ ratSum (xs.map g)
  | [], _ => by simp
  | x :: xs, h => by
      have hx : f x ≤ g x := h x (by simp)
      have hxs : ∀ y ∈ xs, f y ≤ g y := by
        intro y hy
        exact h y (by simp [hy])
      have ih := ratSum_map_le f g xs hxs
      simp only [List.map_cons, ratSum_cons]
      grind

theorem ratSum_map_add {α : Type} (xs : List α) (f g : α → Rat) :
    ratSum (xs.map (fun x => f x + g x)) =
      ratSum (xs.map f) + ratSum (xs.map g) := by
  induction xs with
  | nil => simp [Rat.add_zero]
  | cons x xs ih =>
      simp only [List.map_cons, ratSum_cons]
      rw [ih]
      grind

theorem ratSum_map_le_const {α : Type} (f : α → Rat) (p : Rat) :
    ∀ (xs : List α),
      (∀ x ∈ xs, f x ≤ p) → ratSum (xs.map f) ≤ (xs.length : Rat) * p
  | [], _ => by simp
  | x :: xs, h => by
      have hx : f x ≤ p := h x (by simp)
      have hxs : ∀ y ∈ xs, f y ≤ p := by
        intro y hy
        exact h y (by simp [hy])
      have ih := ratSum_map_le_const f p xs hxs
      have hadd : f x + ratSum (xs.map f) ≤ p + (xs.length : Rat) * p :=
        by grind
      rw [List.map_cons, ratSum_cons, List.length_cons]
      have hcast : ((xs.length + 1 : Nat) : Rat) * p =
          ((xs.length : Rat) + 1) * p := by
        rw [Rat.natCast_add, Rat.natCast_ofNat]
      have hright : ((xs.length : Rat) + 1) * p =
          p + (xs.length : Rat) * p := by
        rw [Rat.add_mul, Rat.one_mul]
        exact Rat.add_comm ((xs.length : Rat) * p) p
      rw [hcast, hright]
      exact hadd

/-! ### Rational arithmetic helpers -/

theorem rat_mul_le_mul_of_nonneg_left {a b c : Rat} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  exact Rat.mul_le_mul_of_nonneg_left hab hc

theorem rat_mul_le_mul_of_nonneg_right {a b c : Rat} (hab : a ≤ b) (hc : 0 ≤ c) :
    a * c ≤ b * c := by
  exact Rat.mul_le_mul_of_nonneg_right hab hc

theorem rat_le_of_mul_le_mul_pos_right {a b c : Rat} (hc : 0 < c)
    (h : a * c ≤ b * c) : a ≤ b := by
  exact Rat.le_of_mul_le_mul_right h hc

theorem rat_natCast_nonneg : ∀ n : Nat, (0 : Rat) ≤ (n : Rat) :=
  fun _ => Rat.natCast_nonneg

theorem rat_natCast_pos_of_pos {n : Nat} (hn : 0 < n) : (0 : Rat) < (n : Rat) := by
  exact Rat.natCast_pos.mpr hn

theorem rat_natCast_one_le_of_pos {n : Nat} (hn : 0 < n) : (1 : Rat) ≤ (n : Rat) := by
  exact Rat.natCast_le_natCast.mpr hn

def ratPow (x : Rat) : Nat → Rat
  | 0 => 1
  | k + 1 => ratPow x k * x

@[simp] theorem ratPow_zero (x : Rat) : ratPow x 0 = 1 := rfl

@[simp] theorem ratPow_succ (x : Rat) (k : Nat) :
    ratPow x (k + 1) = ratPow x k * x := rfl

theorem ratPow_nonneg {x : Rat} (hx : 0 ≤ x) :
    ∀ n : Nat, 0 ≤ ratPow x n
  | 0 => by
      rw [ratPow_zero]
      decide
  | k + 1 => by
      rw [ratPow_succ]
      exact Rat.mul_nonneg (ratPow_nonneg hx k) hx

theorem ratPow_le_ratPow {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a ≤ b) :
    ∀ n : Nat, ratPow a n ≤ ratPow b n
  | 0 => by
      simp only [ratPow_zero]
      decide
  | k + 1 => by
      rw [ratPow_succ, ratPow_succ]
      have hb_k := ratPow_nonneg hb k
      have ih := ratPow_le_ratPow ha hb hab k
      have h1 : ratPow a k * a ≤ ratPow b k * a :=
        rat_mul_le_mul_of_nonneg_right ih ha
      have h2 : ratPow b k * a ≤ ratPow b k * b :=
        rat_mul_le_mul_of_nonneg_left hb_k hab
      exact Rat.le_trans h1 h2

theorem geometric_times_linear_le_one {γ : Rat} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) :
    ∀ m : Nat, ratPow (1 - γ) m * (1 + (m : Rat) * γ) ≤ 1
  | 0 => by
      rw [ratPow_zero]
      simp only [Rat.one_mul, Rat.natCast_ofNat, Rat.zero_mul, Rat.add_zero]
      exact Rat.le_refl
  | k + 1 => by
      have ih := geometric_times_linear_le_one hγ0 hγ1 k
      have hbase : 0 ≤ 1 - γ := (Rat.le_iff_sub_nonneg _ _).mp hγ1
      have hA := ratPow_nonneg hbase k
      have hbracket :
          (1 - γ) * (1 + ((k + 1 : Nat) : Rat) * γ) ≤ 1 + (k : Rat) * γ := by
        have hsq : 0 ≤ ((k : Rat) + 1) * (γ * γ) := by
          have hk1 : 0 ≤ (k : Rat) + 1 := by
            have hk0 := rat_natCast_nonneg k
            grind
          exact Rat.mul_nonneg hk1 (Rat.mul_nonneg hγ0 hγ0)
        simp only [Rat.natCast_add]
        grind
      have hmul := rat_mul_le_mul_of_nonneg_left hA hbracket
      have heq : ratPow (1 - γ) (k + 1) * (1 + ((k + 1 : Nat) : Rat) * γ) =
          ratPow (1 - γ) k * ((1 - γ) * (1 + ((k + 1 : Nat) : Rat) * γ)) := by
        rw [ratPow_succ, Rat.mul_assoc]
      rw [heq]
      exact Rat.le_trans hmul ih

/-! ### Finite rational probability laws and union bounds -/

structure RatLaw (N : Nat) where
  weight : Fin N → Rat
  nonneg : ∀ i, 0 ≤ weight i
  total : ratSum ((List.finRange N).map weight) = 1

def RatLaw.eventProb {N : Nat} (law : RatLaw N) (E : Fin N → Bool) : Rat :=
  ratSum ((List.finRange N).map (fun i => if E i then law.weight i else 0))

theorem eventProb_false {N : Nat} (law : RatLaw N) :
    law.eventProb (fun _ : Fin N => false) = 0 := by
  unfold RatLaw.eventProb
  change ratSum ((List.finRange N).map (fun _ : Fin N => (0 : Rat))) = 0
  exact ratSum_map_zero (List.finRange N)

theorem eventProb_mono {N : Nat} (law : RatLaw N) {E F : Fin N → Bool}
    (h : ∀ ω : Fin N, E ω = true → F ω = true) :
    law.eventProb E ≤ law.eventProb F := by
  unfold RatLaw.eventProb
  refine ratSum_map_le
      (fun i : Fin N => if E i then law.weight i else 0)
      (fun i : Fin N => if F i then law.weight i else 0)
      (List.finRange N) ?_
  intro i _
  cases hEi : E i with
  | false =>
      cases hFi : F i with
      | false => simp [hEi, hFi]
      | true => simpa [hEi, hFi] using law.nonneg i
  | true =>
      have hFtrue : F i = true := h i hEi
      simp [hEi, hFtrue]

theorem eventProb_or_le {N : Nat} (law : RatLaw N) (E F : Fin N → Bool) :
    law.eventProb (fun i => E i || F i) ≤ law.eventProb E + law.eventProb F := by
  unfold RatLaw.eventProb
  have hpoint : ∀ i ∈ List.finRange N,
      (if (E i || F i) then law.weight i else 0) ≤
        (if E i then law.weight i else 0) +
          (if F i then law.weight i else 0) := by
    intro i _
    cases hE : E i <;> cases hF : F i <;> simp <;> grind [law.nonneg i]
  have hle := ratSum_map_le
      (fun i : Fin N => if (E i || F i) then law.weight i else 0)
      (fun i : Fin N =>
        (if E i then law.weight i else 0) + (if F i then law.weight i else 0))
      (List.finRange N) hpoint
  have hadd := ratSum_map_add (List.finRange N)
      (fun i : Fin N => if E i then law.weight i else 0)
      (fun i : Fin N => if F i then law.weight i else 0)
  rw [hadd] at hle
  exact hle

def anyEvents {N : Nat} : List (Fin N → Bool) → Fin N → Bool
  | [], _ => false
  | E :: Es, i => E i || anyEvents Es i

theorem anyEvents_eq_true {N : Nat} :
    ∀ (events : List (Fin N → Bool)) (ω : Fin N),
      anyEvents events ω = true ↔ ∃ E ∈ events, E ω = true
  | [], ω => by
      simp [anyEvents]
  | E :: Es, ω => by
      have ih := anyEvents_eq_true Es ω
      change (E ω || anyEvents Es ω) = true ↔ ∃ F ∈ E :: Es, F ω = true
      rw [Bool.or_eq_true]
      constructor
      · intro h
        cases h with
        | inl hE => exact ⟨E, by simp, hE⟩
        | inr hEs =>
            rcases ih.mp hEs with ⟨F, hFmem, hFtrue⟩
            exact ⟨F, by simp [hFmem], hFtrue⟩
      · intro h
        rcases h with ⟨F, hFmem, hFtrue⟩
        simp at hFmem
        rcases hFmem with rfl | hFtail
        · exact Or.inl hFtrue
        · exact Or.inr (ih.mpr ⟨F, hFtail, hFtrue⟩)

theorem eventProb_union_le_sum {N : Nat} (law : RatLaw N) :
    ∀ (events : List (Fin N → Bool)),
      law.eventProb (anyEvents events) ≤
        ratSum (events.map (fun E => law.eventProb E))
  | [] => by
      change law.eventProb (fun _ : Fin N => false) ≤ ratSum []
      rw [eventProb_false]
      simp [ratSum]
  | E :: Es => by
      have h1 : law.eventProb (anyEvents (E :: Es)) ≤
          law.eventProb E + law.eventProb (anyEvents Es) := by
        change law.eventProb (fun i : Fin N => E i || anyEvents Es i) ≤
          law.eventProb E + law.eventProb (anyEvents Es)
        exact eventProb_or_le law E (anyEvents Es)
      have ih := eventProb_union_le_sum law Es
      have h2 : law.eventProb E + law.eventProb (anyEvents Es) ≤
          law.eventProb E + ratSum (Es.map (fun F => law.eventProb F)) :=
        (Rat.add_le_add_left).mpr ih
      have h12 := Rat.le_trans h1 h2
      simpa [ratSum] using h12

theorem eventProb_anyEvents_le {N : Nat} (law : RatLaw N)
    (events : List (Fin N → Bool)) (p : Rat)
    (hp : ∀ E ∈ events, law.eventProb E ≤ p) :
    law.eventProb (anyEvents events) ≤ (events.length : Rat) * p := by
  have h1 := eventProb_union_le_sum law events
  have h2 := ratSum_map_le_const (fun E => law.eventProb E) p events hp
  exact Rat.le_trans h1 h2

/-! ### Fixed follow-up queries -/

def passesQueries {n : Nat} : List (Fin n → Bool) → Fin n → Fin n → Bool
  | [], _, _ => true
  | q :: qs, target, r => decide (q r = q target) && passesQueries qs target r

def eliminatedByQueries {n : Nat} (queries : List (Fin n → Bool))
    (target r : Fin n) : Bool :=
  !passesQueries queries target r

def awaitingAudit {n : Nat} (queries : List (Fin n → Bool))
    (target r : Fin n) : Bool :=
  passesQueries queries target r

theorem target_passesQueries {n : Nat} (queries : List (Fin n → Bool))
    (target : Fin n) : passesQueries queries target target = true := by
  induction queries with
  | nil => rfl
  | cons q qs ih =>
      simp [passesQueries, ih]

theorem followUp_partition {n : Nat} (queries : List (Fin n → Bool))
    (target r : Fin n) :
    (eliminatedByQueries queries target r = true ∧
        awaitingAudit queries target r = false) ∨
    (eliminatedByQueries queries target r = false ∧
        awaitingAudit queries target r = true) := by
  unfold eliminatedByQueries awaitingAudit
  cases passesQueries queries target r <;> simp

/-! ### Audit inputs and mismatch masses -/

def mismatchMass {n m : Nat} (mass : Fin m → Rat)
    (wrongOn : Fin n → Fin m → Bool) (r : Fin n) : Rat :=
  ratSum ((List.finRange m).map
    (fun i => if wrongOn r i then mass i else 0))

theorem mismatchMass_nonneg {n m : Nat} (mass : Fin m → Rat)
    (massNonneg : ∀ i, 0 ≤ mass i)
    (wrongOn : Fin n → Fin m → Bool) (r : Fin n) :
    0 ≤ mismatchMass mass wrongOn r := by
  unfold mismatchMass
  exact ratSum_map_nonneg
    (fun i => if wrongOn r i then mass i else 0)
    (List.finRange m)
    (by
      intro i _
      cases h : wrongOn r i with
      | false => simp [h]
      | true => simpa [h] using massNonneg i)

theorem mismatchMass_le_total {n m : Nat} (mass : Fin m → Rat)
    (massNonneg : ∀ i, 0 ≤ mass i)
    (wrongOn : Fin n → Fin m → Bool) (r : Fin n) :
    mismatchMass mass wrongOn r ≤ ratSum ((List.finRange m).map mass) := by
  unfold mismatchMass
  exact ratSum_map_le
    (fun i => if wrongOn r i then mass i else 0)
    mass
    (List.finRange m)
    (by
      intro i _
      cases h : wrongOn r i with
      | false => simpa [h] using massNonneg i
      | true => simp [h])

theorem mismatchMass_le_one {n m : Nat} (mass : Fin m → Rat)
    (massNonneg : ∀ i, 0 ≤ mass i)
    (massTotal : ratSum ((List.finRange m).map mass) = 1)
    (wrongOn : Fin n → Fin m → Bool) (r : Fin n) :
    mismatchMass mass wrongOn r ≤ 1 := by
  have h := mismatchMass_le_total mass massNonneg wrongOn r
  rwa [massTotal] at h

theorem target_mismatchMass_zero {n m : Nat} (mass : Fin m → Rat)
    (wrongOn : Fin n → Fin m → Bool) (target : Fin n)
    (hTarget : ∀ i, wrongOn target i = false) :
    mismatchMass mass wrongOn target = 0 := by
  unfold mismatchMass
  exact ratSum_map_eq_zero
    (fun i => if wrongOn target i then mass i else 0)
    (List.finRange m)
    (by
      intro i _
      simp [hTarget i])

def survivesAudits {n m : Nat} (wrongOn : Fin n → Fin m → Bool) :
    Fin n → List (Fin m) → Bool
  | _, [] => true
  | r, i :: rest => (!wrongOn r i) && survivesAudits wrongOn r rest

theorem target_survivesAudits {n m : Nat} (wrongOn : Fin n → Fin m → Bool)
    (target : Fin n) (hTarget : ∀ i, wrongOn target i = false) :
    ∀ history : List (Fin m), survivesAudits wrongOn target history = true := by
  intro history
  induction history with
  | nil => rfl
  | cons i rest ih =>
      simp [survivesAudits, hTarget i, ih]

theorem singleRetentionRisk_le_geometric
    {n m : Nat} (mass : Fin m → Rat)
    (massNonneg : ∀ i, 0 ≤ mass i)
    (massTotal : ratSum ((List.finRange m).map mass) = 1)
    (wrongOn : Fin n → Fin m → Bool) (r : Fin n)
    (γ : Rat) (hγ1 : γ ≤ 1) (hγ : γ ≤ mismatchMass mass wrongOn r) (t : Nat) :
    ratPow (1 - mismatchMass mass wrongOn r) t ≤ ratPow (1 - γ) t := by
  have hle1 : mismatchMass mass wrongOn r ≤ 1 :=
    mismatchMass_le_one mass massNonneg massTotal wrongOn r
  have hnonneg : 0 ≤ 1 - mismatchMass mass wrongOn r := (Rat.le_iff_sub_nonneg _ _).mp hle1
  have hnonnegγ : 0 ≤ 1 - γ := (Rat.le_iff_sub_nonneg _ _).mp hγ1
  have hle : 1 - mismatchMass mass wrongOn r ≤ 1 - γ := by
    grind
  exact ratPow_le_ratPow hnonneg hnonnegγ hle t

/-! ### Selection among passers and union-bound risk -/

structure AuditLaw (n N : Nat) where
  law : RatLaw N
  survives : Fin n → Fin N → Bool

def suspectEvent {n N : Nat} (queries : List (Fin n → Bool)) (target : Fin n)
    (auditLaw : AuditLaw n N) (r : Fin n) : Fin N → Bool :=
  fun ω =>
    (passesQueries queries target r && decide (r ≠ target)) &&
      auditLaw.survives r ω

def suspectEvents {n N : Nat} (queries : List (Fin n → Bool)) (target : Fin n)
    (auditLaw : AuditLaw n N) : List (Fin N → Bool) :=
  (List.finRange n).map (fun r => suspectEvent queries target auditLaw r)

theorem selected_passer_wrong_prob_le
    {n m N t : Nat}
    (mass : Fin m → Rat)
    (massNonneg : ∀ i, 0 ≤ mass i)
    (massTotal : ratSum ((List.finRange m).map mass) = 1)
    (wrongOn : Fin n → Fin m → Bool)
    (queries : List (Fin n → Bool)) (target : Fin n)
    (γ : Rat) (_hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (auditLaw : AuditLaw n N)
    (hSurvRisk : ∀ r : Fin n,
      auditLaw.law.eventProb (auditLaw.survives r) ≤
        ratPow (1 - mismatchMass mass wrongOn r) t)
    (hγ : ∀ r : Fin n,
      passesQueries queries target r = true → r ≠ target →
        γ ≤ mismatchMass mass wrongOn r)
    (sel : Fin N → Fin n)
    (hselPass : ∀ ω : Fin N, passesQueries queries target (sel ω) = true)
    (hselSurv : ∀ ω : Fin N, auditLaw.survives (sel ω) ω = true) :
    auditLaw.law.eventProb (fun ω => decide (sel ω ≠ target)) ≤
      (n : Rat) * ratPow (1 - γ) t := by
  have hpoint : ∀ ω : Fin N,
      decide (sel ω ≠ target) = true →
      anyEvents (suspectEvents queries target auditLaw) ω = true := by
    intro ω hwrong
    have hne : sel ω ≠ target := decide_eq_true_iff.mp hwrong
    have hmem : suspectEvent queries target auditLaw (sel ω) ∈
        suspectEvents queries target auditLaw := by
      unfold suspectEvents
      exact List.mem_map.mpr ⟨sel ω, List.mem_finRange (sel ω), rfl⟩
    have hevent : suspectEvent queries target auditLaw (sel ω) ω = true := by
      have hdec : decide (sel ω ≠ target) = true := decide_eq_true_iff.mpr hne
      simp [suspectEvent, hselPass ω, hdec, hselSurv ω]
    exact (anyEvents_eq_true (suspectEvents queries target auditLaw) ω).mpr
      ⟨suspectEvent queries target auditLaw (sel ω), hmem, hevent⟩
  have h1 : auditLaw.law.eventProb (fun ω => decide (sel ω ≠ target)) ≤
      auditLaw.law.eventProb (anyEvents (suspectEvents queries target auditLaw)) :=
    eventProb_mono auditLaw.law hpoint
  have hEventBound : ∀ E ∈ suspectEvents queries target auditLaw,
      auditLaw.law.eventProb E ≤ ratPow (1 - γ) t := by
    intro E hE
    unfold suspectEvents at hE
    rcases List.mem_map.mp hE with ⟨r, _hrfin, rfl⟩
    by_cases hpass : passesQueries queries target r = true
    · by_cases hne : r ≠ target
      · have hdec : decide (r ≠ target) = true := decide_eq_true_iff.mpr hne
        have hEq : suspectEvent queries target auditLaw r = auditLaw.survives r := by
          funext ω
          unfold suspectEvent
          simp [hpass, hdec]
        rw [hEq]
        have hsurv := hSurvRisk r
        have hsingle := singleRetentionRisk_le_geometric mass massNonneg massTotal
          wrongOn r γ hγ1 (hγ r hpass hne) t
        exact Rat.le_trans hsurv hsingle
      · have hEqTarget : r = target := Decidable.byContradiction hne
        have hdec : decide (r ≠ target) = false := by
          rw [hEqTarget]
          simp
        have hEq : suspectEvent queries target auditLaw r =
            (fun _ : Fin N => false) := by
          funext ω
          unfold suspectEvent
          simp [hdec]
        rw [hEq, eventProb_false]
        exact ratPow_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hγ1) t
    · have hpassFalse : passesQueries queries target r = false := by
        cases h : passesQueries queries target r with
        | false => rfl
        | true => exact absurd h hpass
      have hEq : suspectEvent queries target auditLaw r =
          (fun _ : Fin N => false) := by
        funext ω
        unfold suspectEvent
        simp [hpassFalse]
      rw [hEq, eventProb_false]
      exact ratPow_nonneg ((Rat.le_iff_sub_nonneg _ _).mp hγ1) t
  have hunion := eventProb_anyEvents_le auditLaw.law
    (suspectEvents queries target auditLaw) (ratPow (1 - γ) t) hEventBound
  have hlen : (suspectEvents queries target auditLaw).length = n := by
    unfold suspectEvents
    rw [List.length_map]
    exact List.length_finRange
  rw [hlen] at hunion
  exact Rat.le_trans h1 hunion

/-! ### Computable audit count for a rational risk tolerance -/

def auditGamma (p q : Nat) : Rat :=
  (p : Rat) / (q : Rat)

def auditTolerance (a b : Nat) : Rat :=
  (a : Rat) / (b : Rat)

def auditCountBound (k b q : Nat) : Nat :=
  k * b * q

theorem auditCountBound_spec
    (k p q a b : Nat)
    (hp : 0 < p) (hq : 0 < q) (hpq : p ≤ q)
    (ha : 0 < a) (hb : 0 < b) :
    (k : Rat) * ratPow (1 - auditGamma p q) (auditCountBound k b q) ≤
      auditTolerance a b := by
  have hpR : (0 : Rat) < (p : Rat) := rat_natCast_pos_of_pos hp
  have hqR : (0 : Rat) < (q : Rat) := rat_natCast_pos_of_pos hq
  have haR : (0 : Rat) < (a : Rat) := rat_natCast_pos_of_pos ha
  have hbR : (0 : Rat) < (b : Rat) := rat_natCast_pos_of_pos hb
  have hpqR : (p : Rat) ≤ (q : Rat) := Rat.natCast_le_natCast.mpr hpq
  have hk0 : (0 : Rat) ≤ (k : Rat) := rat_natCast_nonneg k
  have hγpos : 0 < auditGamma p q := by
    unfold auditGamma
    rw [Rat.div_def]
    exact Rat.mul_pos hpR (Rat.inv_pos.mpr hqR)
  have hγ0 : 0 ≤ auditGamma p q := Rat.le_of_lt hγpos
  have hγ1 : auditGamma p q ≤ 1 := by
    unfold auditGamma
    apply Rat.le_of_mul_le_mul_right _ hqR
    rw [Rat.div_mul_cancel (Rat.ne_of_gt hqR), Rat.one_mul]
    exact hpqR
  have hgeo := geometric_times_linear_le_one hγ0 hγ1 (auditCountBound k b q)
  have hcpos : 0 < 1 + (auditCountBound k b q : Rat) * auditGamma p q := by
    have hm0 : 0 ≤ (auditCountBound k b q : Rat) * auditGamma p q :=
      Rat.mul_nonneg (rat_natCast_nonneg (auditCountBound k b q)) hγ0
    grind
  have hkδ : (k : Rat) ≤ auditTolerance a b *
      (1 + (auditCountBound k b q : Rat) * auditGamma p q) := by
    simp only [auditTolerance, auditGamma, auditCountBound]
    simp only [Rat.natCast_mul]
    have hQne : (q : Rat) ≠ 0 := Rat.ne_of_gt hqR
    have hBne : (b : Rat) ≠ 0 := Rat.ne_of_gt hbR
    have hscale : ((k : Rat) * (b : Rat) * (q : Rat)) * ((p : Rat) / (q : Rat)) =
        (k : Rat) * (b : Rat) * (p : Rat) := by
      rw [Rat.div_def]
      calc
        _ = ((k : Rat) * (b : Rat) * (p : Rat)) * ((q : Rat) * (q : Rat)⁻¹) := by
          rw [Rat.mul_assoc ((k : Rat) * (b : Rat)) (q : Rat) ((p : Rat) * (q : Rat)⁻¹),
            ← Rat.mul_assoc (q : Rat) (p : Rat) (q : Rat)⁻¹,
            Rat.mul_comm (q : Rat) (p : Rat),
            Rat.mul_assoc (p : Rat) (q : Rat) (q : Rat)⁻¹,
            ← Rat.mul_assoc ((k : Rat) * (b : Rat)) (p : Rat) ((q : Rat) * (q : Rat)⁻¹)]
        _ = _ := by rw [Rat.mul_inv_cancel _ hQne, Rat.mul_one]
    rw [hscale]
    apply Rat.le_of_mul_le_mul_right _ hbR
    have hcancel : ((a : Rat) / (b : Rat) * (1 + (k : Rat) * (b : Rat) * (p : Rat))) *
        (b : Rat) = (a : Rat) * (1 + (k : Rat) * (b : Rat) * (p : Rat)) := by
      calc
        _ = ((a : Rat) / (b : Rat) * (b : Rat)) * (1 + (k : Rat) * (b : Rat) * (p : Rat)) := by
          rw [Rat.mul_assoc, Rat.mul_comm (1 + (k : Rat) * (b : Rat) * (p : Rat)) (b : Rat),
            ← Rat.mul_assoc]
        _ = _ := by rw [Rat.div_mul_cancel hBne]
    rw [hcancel]
    have hap : 1 ≤ a * p := Nat.mul_pos ha hp
    have hnat : k * b ≤ a * (1 + k * b * p) := by
      calc
        k * b ≤ (k * b) * (a * p) := by simpa using Nat.mul_le_mul_left (k * b) hap
        _ = a * (k * b * p) := by ac_rfl
        _ ≤ a * (1 + k * b * p) := Nat.mul_le_mul_left a (by omega)
    have hnatR := Rat.natCast_le_natCast.mpr hnat
    simpa only [Rat.natCast_mul, Rat.natCast_add, Rat.natCast_ofNat] using hnatR
  have hstep : (k : Rat) * ratPow (1 - auditGamma p q) (auditCountBound k b q) *
        (1 + (auditCountBound k b q : Rat) * auditGamma p q) ≤ (k : Rat) := by
    have h0 : (k : Rat) *
        (ratPow (1 - auditGamma p q) (auditCountBound k b q) *
          (1 + (auditCountBound k b q : Rat) * auditGamma p q)) ≤ (k : Rat) := by
      calc
        (k : Rat) * (ratPow (1 - auditGamma p q) (auditCountBound k b q) *
            (1 + (auditCountBound k b q : Rat) * auditGamma p q))
            ≤ (k : Rat) * 1 :=
              rat_mul_le_mul_of_nonneg_left hk0 hgeo
        _ = (k : Rat) := by rw [Rat.mul_one]
    simpa [Rat.mul_assoc] using h0
  have hstep2 := Rat.le_trans hstep hkδ
  exact rat_le_of_mul_le_mul_pos_right hcpos hstep2

/-! ### Expected gain on fresh samples -/

def gainAtWrongProb (g h p : Rat) : Rat :=
  (1 - p) * g - p * h

theorem gainAtWrongProb_antitone {g h p δ : Rat}
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hp : p ≤ δ) :
    gainAtWrongProb g h δ ≤ gainAtWrongProb g h p := by
  unfold gainAtWrongProb
  have h1 : (1 - δ) * g ≤ (1 - p) * g := by
    apply rat_mul_le_mul_of_nonneg_right
    · grind
    · exact hg
  have h2 : p * h ≤ δ * h := rat_mul_le_mul_of_nonneg_right hp hh
  grind

def freshGainLower (samples : Nat) (g h p : Rat) : Rat :=
  (samples : Rat) * gainAtWrongProb g h p

theorem freshGainLower_le_of_risk_le
    (samples : Nat) {g h p δ : Rat}
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hp : p ≤ δ) :
    freshGainLower samples g h δ ≤ freshGainLower samples g h p := by
  unfold freshGainLower
  exact rat_mul_le_mul_of_nonneg_left (rat_natCast_nonneg samples)
    (gainAtWrongProb_antitone hg hh hp)

theorem fresh_gain_lower_from_selected_passer
    {n m N t samples : Nat}
    (mass : Fin m → Rat)
    (massNonneg : ∀ i, 0 ≤ mass i)
    (massTotal : ratSum ((List.finRange m).map mass) = 1)
    (wrongOn : Fin n → Fin m → Bool)
    (queries : List (Fin n → Bool)) (target : Fin n)
    (γ : Rat) (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (auditLaw : AuditLaw n N)
    (hSurvRisk : ∀ r : Fin n,
      auditLaw.law.eventProb (auditLaw.survives r) ≤
        ratPow (1 - mismatchMass mass wrongOn r) t)
    (hγ : ∀ r : Fin n,
      passesQueries queries target r = true → r ≠ target →
        γ ≤ mismatchMass mass wrongOn r)
    (sel : Fin N → Fin n)
    (hselPass : ∀ ω : Fin N, passesQueries queries target (sel ω) = true)
    (hselSurv : ∀ ω : Fin N, auditLaw.survives (sel ω) ω = true)
    (g h : Rat) (hg : 0 ≤ g) (hh : 0 ≤ h) :
    freshGainLower samples g h ((n : Rat) * ratPow (1 - γ) t) ≤
      freshGainLower samples g h
        (auditLaw.law.eventProb (fun ω => decide (sel ω ≠ target))) := by
  exact freshGainLower_le_of_risk_le samples hg hh
    (selected_passer_wrong_prob_le mass massNonneg massTotal wrongOn queries target
      γ hγ0 hγ1 auditLaw hSurvRisk hγ sel hselPass hselSurv)

theorem guaranteed_positive_gain {g h p δ : Rat}
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hp : p ≤ δ)
    (hpos : 0 < gainAtWrongProb g h δ) :
    0 < gainAtWrongProb g h p := by
  have h := gainAtWrongProb_antitone hg hh hp
  grind

theorem guaranteed_positive_fresh_gain
    (samples : Nat) {g h p δ : Rat} (hsamples : 0 < samples)
    (hg : 0 ≤ g) (hh : 0 ≤ h) (hp : p ≤ δ)
    (hpos : 0 < gainAtWrongProb g h δ) :
    0 < freshGainLower samples g h p := by
  unfold freshGainLower
  exact Rat.mul_pos (rat_natCast_pos_of_pos hsamples)
    (guaranteed_positive_gain hg hh hp hpos)

/-! ### Counterexample: positive gain after correct identification is not enough -/

theorem positive_correct_gain_not_enough :
    (0 : Rat) < 1 ∧
    (0 : Rat) ≤ 3 ∧
    ((1 : Rat) * ratPow (1 - (1 / 2 : Rat)) 1 = (1 / 2 : Rat)) ∧
    gainAtWrongProb 1 3 (1 / 2 : Rat) < 0 := by
  simp only [ratPow_succ, ratPow_zero, Rat.one_mul, gainAtWrongProb]
  grind

end AuditReplacementGain
