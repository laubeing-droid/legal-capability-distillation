import Std

namespace ResidualExposureOrder

inductive Check where
  | covered
  | uncovered (severity : Nat)
  | pending

structure Sample where
  id : Nat
  checks : List Check

def UniqueIds (samples : List Sample) : Prop :=
  List.Nodup (samples.map (fun s => s.id))

def incBool : Bool → Nat
  | true => 1
  | false => 0

theorem incBool_true : incBool true = 1 := rfl

theorem incBool_false : incBool false = 0 := rfl

theorem bool_true_or (a : Bool) : (true || a) = true := by
  cases a <;> rfl

theorem bool_or_true (a : Bool) : (a || true) = true := by
  cases a <;> rfl

theorem bool_false_or (a : Bool) : (false || a) = a := by
  cases a <;> rfl

theorem bool_or_false (a : Bool) : (a || false) = a := by
  cases a <;> rfl

theorem or_eq_true_cases {a b : Bool} (h : (a || b) = true) :
    a = true ∨ b = true := by
  cases a with
  | true => exact Or.inl rfl
  | false =>
      cases b with
      | true => exact Or.inr rfl
      | false =>
          simp only [bool_false_or] at h
          cases h

theorem or_eq_false_cases {a b : Bool} (h : (a || b) = false) :
    a = false ∧ b = false := by
  cases a with
  | true =>
      simp only [bool_true_or] at h
      cases h
  | false =>
      have hb : b = false := by
        simpa only [bool_false_or] using h
      exact ⟨rfl, hb⟩

theorem inc_le_of_imp {a b : Bool} (h : a = true → b = true) :
    incBool a ≤ incBool b := by
  cases a with
  | true =>
      have hb : b = true := h rfl
      rw [hb]
      exact Nat.le_refl 1
  | false =>
      cases b with
      | true => exact Nat.zero_le 1
      | false => exact Nat.le_refl 0

def Check.isUncovered : Check → Bool
  | covered => false
  | uncovered _ => true
  | pending => false

def Check.isPending : Check → Bool
  | covered => false
  | uncovered _ => false
  | pending => true

def Check.isChecked : Check → Bool
  | covered => true
  | uncovered _ => true
  | pending => false

def hasUncovered : List Check → Bool
  | [] => false
  | c :: cs => Check.isUncovered c || hasUncovered cs

theorem hasUncovered_nil : hasUncovered [] = false := rfl

theorem hasUncovered_cons (c : Check) (cs : List Check) :
    hasUncovered (c :: cs) = (Check.isUncovered c || hasUncovered cs) := rfl

def hasPending : List Check → Bool
  | [] => false
  | c :: cs => Check.isPending c || hasPending cs

theorem hasPending_nil : hasPending [] = false := rfl

theorem hasPending_cons (c : Check) (cs : List Check) :
    hasPending (c :: cs) = (Check.isPending c || hasPending cs) := rfl

def possibleChecks (cs : List Check) : Bool :=
  hasUncovered cs || hasPending cs

theorem possibleChecks_eq (cs : List Check) :
    possibleChecks cs = (hasUncovered cs || hasPending cs) := rfl

def completeCheck (pick : Bool) : Check → Check
  | .covered => .covered
  | .uncovered s => .uncovered s
  | .pending =>
      match pick with
      | true => .uncovered 0
      | false => .covered

def completeChecks (pick : Nat → Bool) : List Check → Nat → List Check
  | [], _ => []
  | c :: cs, ci =>
      completeCheck (pick ci) c :: completeChecks pick cs (ci + 1)

theorem completeChecks_nil (pick : Nat → Bool) (ci : Nat) :
    completeChecks pick [] ci = [] := rfl

theorem completeChecks_cons (pick : Nat → Bool) (c : Check) (cs : List Check)
    (ci : Nat) :
    completeChecks pick (c :: cs) ci =
      completeCheck (pick ci) c :: completeChecks pick cs (ci + 1) := rfl

def completeSamples (choice : Nat → Nat → Bool) (si : Nat) :
    List Sample → List Sample
  | [] => []
  | s :: ss =>
      { id := s.id, checks := completeChecks (choice si) s.checks 0 } ::
        completeSamples choice (si + 1) ss

theorem completeSamples_nil (choice : Nat → Nat → Bool) (si : Nat) :
    completeSamples choice si [] = [] := rfl

theorem completeSamples_cons (choice : Nat → Nat → Bool) (si : Nat)
    (s : Sample) (ss : List Sample) :
    completeSamples choice si (s :: ss) =
      { id := s.id, checks := completeChecks (choice si) s.checks 0 } ::
        completeSamples choice (si + 1) ss := rfl

def completeTable (choice : Nat → Nat → Bool) (samples : List Sample) :
    List Sample :=
  completeSamples choice 0 samples

def allCoveredChoice : Nat → Nat → Bool := fun _ _ => false

def allUncoveredChoice : Nat → Nat → Bool := fun _ _ => true

theorem completeCheck_isUncovered_of_known (pick : Bool) (c : Check)
    (h : Check.isUncovered c = true) :
    Check.isUncovered (completeCheck pick c) = true := by
  cases c <;> simp_all [Check.isUncovered, completeCheck]

theorem completeCheck_isUncovered_imp_possible (pick : Bool) (c : Check)
    (h : Check.isUncovered (completeCheck pick c) = true) :
    Check.isUncovered c = true ∨ Check.isPending c = true := by
  cases c <;> cases pick <;> simp_all [Check.isUncovered, Check.isPending, completeCheck]

theorem completeCheck_isUncovered_false (pick : Bool) (c : Check)
    (hu : Check.isUncovered c = false) (hp : Check.isPending c = false) :
    Check.isUncovered (completeCheck pick c) = false := by
  cases c <;> cases pick <;> simp_all [Check.isUncovered, Check.isPending, completeCheck]

theorem completeCheck_false_isUncovered (c : Check) :
    Check.isUncovered (completeCheck false c) = Check.isUncovered c := by
  cases c <;> rfl

theorem completeCheck_true_isUncovered (c : Check) :
    Check.isUncovered (completeCheck true c) =
      (Check.isUncovered c || Check.isPending c) := by
  cases c <;> rfl

theorem completeChecks_hasUncovered_of_known (pick : Nat → Bool)
    (cs : List Check) (ci : Nat) (h : hasUncovered cs = true) :
    hasUncovered (completeChecks pick cs ci) = true := by
  revert h
  induction cs generalizing ci with
  | nil =>
      intro h
      rw [hasUncovered_nil] at h
      cases h
  | cons c cs ih =>
      intro h
      rw [hasUncovered_cons] at h
      rcases or_eq_true_cases h with hc | htail
      · have hhead := completeCheck_isUncovered_of_known (pick ci) c hc
        simp only [completeChecks_cons, hasUncovered_cons, hhead, bool_true_or]
      · have ht := ih (ci + 1) htail
        simp only [completeChecks_cons, hasUncovered_cons, ht, bool_or_true]

theorem completeChecks_hasUncovered_false (pick : Nat → Bool)
    (cs : List Check) (ci : Nat) (hu : hasUncovered cs = false)
    (hp : hasPending cs = false) :
    hasUncovered (completeChecks pick cs ci) = false := by
  revert hu
  revert hp
  induction cs generalizing ci with
  | nil =>
      intro hp hu
      rfl
  | cons c cs ih =>
      intro hp hu
      rw [hasUncovered_cons] at hu
      rw [hasPending_cons] at hp
      rcases or_eq_false_cases hu with ⟨hcu, hcs⟩
      rcases or_eq_false_cases hp with ⟨hcp, hps⟩
      have hhead := completeCheck_isUncovered_false (pick ci) c hcu hcp
      have htail := ih (ci + 1) hps hcs
      simp only [completeChecks_cons, hasUncovered_cons, hhead, htail, bool_false_or]

theorem completeChecks_hasUncovered_imp_possible (pick : Nat → Bool)
    (cs : List Check) (ci : Nat)
    (h : hasUncovered (completeChecks pick cs ci) = true) :
    possibleChecks cs = true := by
  revert h
  induction cs generalizing ci with
  | nil =>
      intro h
      simp only [completeChecks_nil, hasUncovered_nil] at h
      cases h
  | cons c cs ih =>
      intro h
      rw [completeChecks_cons, hasUncovered_cons] at h
      rcases or_eq_true_cases h with hhead | htail
      · rcases completeCheck_isUncovered_imp_possible (pick ci) c hhead with hcu | hcp
        · simp only [possibleChecks_eq, hasUncovered_cons, hasPending_cons, hcu,
            bool_true_or]
        · simp only [possibleChecks_eq, hasUncovered_cons, hasPending_cons, hcp,
            bool_true_or, bool_or_true]
      · have htailPos := ih (ci + 1) htail
        rw [possibleChecks_eq] at htailPos
        rcases or_eq_true_cases htailPos with htu | htp
        · simp only [possibleChecks_eq, hasUncovered_cons, hasPending_cons, htu,
            bool_or_true, bool_true_or]
        · simp only [possibleChecks_eq, hasUncovered_cons, hasPending_cons, htp,
            bool_or_true]

theorem completeChecks_allCovered (cs : List Check) (ci : Nat) :
    hasUncovered (completeChecks (fun _ => false) cs ci) = hasUncovered cs := by
  induction cs generalizing ci with
  | nil => rfl
  | cons c cs ih =>
      rw [completeChecks_cons, hasUncovered_cons, ih (ci + 1)]
      simp only [completeCheck_false_isUncovered, hasUncovered_cons]

theorem completeChecks_allUncovered (cs : List Check) (ci : Nat) :
    hasUncovered (completeChecks (fun _ => true) cs ci) = possibleChecks cs := by
  induction cs generalizing ci with
  | nil => rfl
  | cons c cs ih =>
      rw [completeChecks_cons, hasUncovered_cons, possibleChecks_eq,
          hasUncovered_cons, hasPending_cons]
      cases c with
      | covered =>
          simp only [completeCheck, Check.isUncovered, Check.isPending,
            bool_false_or]
          have htail := ih (ci + 1)
          simp only [htail, possibleChecks_eq]
      | uncovered s =>
          simp only [completeCheck, Check.isUncovered, Check.isPending,
            bool_true_or, bool_false_or]
      | pending =>
          simp only [completeCheck, Check.isUncovered, Check.isPending,
            bool_true_or, bool_or_true, bool_false_or]

def countSamples (p : Sample → Bool) : List Sample → Nat
  | [] => 0
  | s :: ss => incBool (p s) + countSamples p ss

theorem countSamples_nil (p : Sample → Bool) : countSamples p [] = 0 := rfl

theorem countSamples_cons (p : Sample → Bool) (s : Sample) (ss : List Sample) :
    countSamples p (s :: ss) = incBool (p s) + countSamples p ss := rfl

def affectedCount (samples : List Sample) : Nat :=
  countSamples (fun s => hasUncovered s.checks) samples

def knownCount (samples : List Sample) : Nat :=
  countSamples (fun s => hasUncovered s.checks) samples

def possibleCount (samples : List Sample) : Nat :=
  countSamples (fun s => possibleChecks s.checks) samples

theorem countSamples_mono (p q : Sample → Bool) (samples : List Sample)
    (h : ∀ x, p x = true → q x = true) :
    countSamples p samples ≤ countSamples q samples := by
  induction samples with
  | nil =>
      exact Nat.le_refl 0
  | cons s ss ih =>
      have hhead : incBool (p s) ≤ incBool (q s) := inc_le_of_imp (h s)
      have htail : countSamples p ss ≤ countSamples q ss := ih
      have hsum := Nat.add_le_add hhead htail
      simpa only [countSamples_cons] using hsum

theorem countSamples_congr_mem (p q : Sample → Bool) (samples : List Sample)
    (h : ∀ x ∈ samples, p x = q x) :
    countSamples p samples = countSamples q samples := by
  revert h
  induction samples with
  | nil => intro _; rfl
  | cons s ss ih =>
      intro h
      have hs : p s = q s := by
        apply h s
        rw [List.mem_cons]
        exact Or.inl rfl
      have htail : ∀ x ∈ ss, p x = q x := by
        intro x hx
        apply h x
        rw [List.mem_cons]
        exact Or.inr hx
      have hi := ih htail
      simp only [countSamples_cons, hs, hi]

theorem exists_true_not_of_count_lt (samples : List Sample)
    (p q : Sample → Bool)
    (himp : ∀ x, p x = true → q x = true)
    (hlt : countSamples p samples < countSamples q samples) :
    ∃ s ∈ samples, q s = true ∧ p s = false := by
  revert hlt
  induction samples with
  | nil =>
      intro hlt
      simp only [countSamples_nil] at hlt
      exfalso
      omega
  | cons s ss ih =>
      intro hlt
      simp only [countSamples_cons] at hlt
      cases hp : p s with
      | true =>
          have hq : q s = true := himp s hp
          rw [hp, incBool_true, hq, incBool_true] at hlt
          have htail_lt : countSamples p ss < countSamples q ss := by
            omega
          rcases ih htail_lt with ⟨x, hx, hqx, hpx⟩
          exact ⟨x, by rw [List.mem_cons]; exact Or.inr hx, hqx, hpx⟩
      | false =>
          cases hq : q s with
          | true =>
              refine ⟨s, ?_, hq, hp⟩
              rw [List.mem_cons]
              exact Or.inl rfl
          | false =>
              rw [hp, incBool_false, hq, incBool_false] at hlt
              have htail_lt : countSamples p ss < countSamples q ss := by
                omega
              rcases ih htail_lt with ⟨x, hx, hqx, hpx⟩
              exact ⟨x, by rw [List.mem_cons]; exact Or.inr hx, hqx, hpx⟩

theorem knownCount_le_affectedCount_complete (choice : Nat → Nat → Bool)
    (si : Nat) (samples : List Sample) :
    knownCount samples ≤ affectedCount (completeSamples choice si samples) := by
  induction samples generalizing si with
  | nil =>
      exact Nat.le_refl 0
  | cons s ss ih =>
      unfold knownCount affectedCount
      simp only [completeSamples_cons, countSamples_cons]
      have hhead : incBool (hasUncovered s.checks) ≤
          incBool (hasUncovered (completeChecks (choice si) s.checks 0)) := by
        apply inc_le_of_imp
        intro h
        exact completeChecks_hasUncovered_of_known (choice si) s.checks 0 h
      have htail := ih (si + 1)
      exact Nat.add_le_add hhead htail

theorem affectedCount_complete_le_possibleCount (choice : Nat → Nat → Bool)
    (si : Nat) (samples : List Sample) :
    affectedCount (completeSamples choice si samples) ≤ possibleCount samples := by
  induction samples generalizing si with
  | nil =>
      exact Nat.le_refl 0
  | cons s ss ih =>
      unfold affectedCount possibleCount
      simp only [completeSamples_cons, countSamples_cons]
      have hhead : incBool (hasUncovered (completeChecks (choice si) s.checks 0)) ≤
          incBool (possibleChecks s.checks) := by
        apply inc_le_of_imp
        intro h
        exact completeChecks_hasUncovered_imp_possible (choice si) s.checks 0 h
      have htail := ih (si + 1)
      exact Nat.add_le_add hhead htail

theorem residualExposure_count_bounds (samples : List Sample)
    (choice : Nat → Nat → Bool) :
    knownCount samples ≤ affectedCount (completeTable choice samples) ∧
      affectedCount (completeTable choice samples) ≤ possibleCount samples := by
  constructor
  · exact knownCount_le_affectedCount_complete choice 0 samples
  · exact affectedCount_complete_le_possibleCount choice 0 samples

theorem affectedCount_complete_allCovered (si : Nat) (samples : List Sample) :
    affectedCount (completeSamples allCoveredChoice si samples) =
      knownCount samples := by
  induction samples generalizing si with
  | nil => rfl
  | cons s ss ih =>
      unfold affectedCount knownCount
      simp only [completeSamples_cons, countSamples_cons]
      have hhead : hasUncovered (completeChecks (allCoveredChoice si) s.checks 0) =
          hasUncovered s.checks := by
        simpa only [allCoveredChoice] using completeChecks_allCovered s.checks 0
      have htail := ih (si + 1)
      unfold affectedCount knownCount at htail
      simp only [hhead, htail]

theorem affectedCount_complete_allUncovered (si : Nat) (samples : List Sample) :
    affectedCount (completeSamples allUncoveredChoice si samples) =
      possibleCount samples := by
  induction samples generalizing si with
  | nil => rfl
  | cons s ss ih =>
      unfold affectedCount possibleCount
      simp only [completeSamples_cons, countSamples_cons]
      have hhead : hasUncovered (completeChecks (allUncoveredChoice si) s.checks 0) =
          possibleChecks s.checks := by
        simpa only [allUncoveredChoice] using completeChecks_allUncovered s.checks 0
      have htail := ih (si + 1)
      unfold affectedCount possibleCount at htail
      simp only [hhead, htail]

theorem residualExposure_lower_attained (samples : List Sample) :
    affectedCount (completeTable allCoveredChoice samples) = knownCount samples := by
  exact affectedCount_complete_allCovered 0 samples

theorem residualExposure_upper_attained (samples : List Sample) :
    affectedCount (completeTable allUncoveredChoice samples) = possibleCount samples := by
  exact affectedCount_complete_allUncovered 0 samples

def RatioLe (p q : Nat × Nat) : Prop :=
  p.1 * q.2 ≤ q.1 * p.2

theorem nat_mul_le_mul_right (a b n : Nat) (h : a ≤ b) : a * n ≤ b * n := by
  induction n with
  | zero => simp
  | succ n ih =>
      simp only [Nat.mul_succ]
      omega

theorem residualExposure_ratio_bounds (samples : List Sample)
    (choice : Nat → Nat → Bool) :
    RatioLe (knownCount samples, samples.length)
        (affectedCount (completeTable choice samples), samples.length) ∧
      RatioLe (affectedCount (completeTable choice samples), samples.length)
        (possibleCount samples, samples.length) := by
  rcases residualExposure_count_bounds samples choice with ⟨hlo, hhi⟩
  constructor
  · unfold RatioLe
    exact nat_mul_le_mul_right (knownCount samples)
      (affectedCount (completeTable choice samples)) samples.length hlo
  · unfold RatioLe
    exact nat_mul_le_mul_right (affectedCount (completeTable choice samples))
      (possibleCount samples) samples.length hhi

theorem residualExposure_exact_bounds
    (samples : List Sample) (hne : samples ≠ []) (huniq : UniqueIds samples) :
    0 < samples.length ∧
      (∀ choice : Nat → Nat → Bool,
        RatioLe (knownCount samples, samples.length)
            (affectedCount (completeTable choice samples), samples.length) ∧
          RatioLe (affectedCount (completeTable choice samples), samples.length)
            (possibleCount samples, samples.length)) ∧
      (affectedCount (completeTable allCoveredChoice samples), samples.length) =
        (knownCount samples, samples.length) ∧
      (affectedCount (completeTable allUncoveredChoice samples), samples.length) =
        (possibleCount samples, samples.length) := by
  have hpos : 0 < samples.length := by
    cases samples with
    | nil => contradiction
    | cons s ss => simp
  refine ⟨hpos, ?_, ?_, ?_⟩
  · intro choice
    exact residualExposure_ratio_bounds samples choice
  · exact congrArg (fun c : Nat => (c, samples.length))
      (residualExposure_lower_attained samples)
  · exact congrArg (fun c : Nat => (c, samples.length))
      (residualExposure_upper_attained samples)

def maxNat (a b : Nat) : Nat :=
  if a ≤ b then b else a

theorem maxNat_choice (a b : Nat) : maxNat a b = a ∨ maxNat a b = b := by
  unfold maxNat
  by_cases h : a ≤ b
  · rw [if_pos h]
    exact Or.inr rfl
  · rw [if_neg h]
    exact Or.inl rfl

theorem le_maxNat_left (a b : Nat) : a ≤ maxNat a b := by
  unfold maxNat
  by_cases h : a ≤ b
  · rw [if_pos h]
    exact h
  · rw [if_neg h]
    exact Nat.le_refl a

theorem le_maxNat_right (a b : Nat) : b ≤ maxNat a b := by
  unfold maxNat
  by_cases h : a ≤ b
  · rw [if_pos h]
    exact Nat.le_refl b
  · rw [if_neg h]
    omega

theorem maxNat_le (a b c : Nat) (ha : a ≤ c) (hb : b ≤ c) :
    maxNat a b ≤ c := by
  unfold maxNat
  by_cases h : a ≤ b
  · rw [if_pos h]
    exact hb
  · rw [if_neg h]
    exact ha

def maxList : List Nat → Option Nat
  | [] => none
  | x :: xs =>
      match maxList xs with
      | none => some x
      | some m => some (maxNat x m)

theorem maxList_nil : maxList [] = none := rfl

theorem maxList_cons (x : Nat) (xs : List Nat) :
    maxList (x :: xs) =
      match maxList xs with
      | none => some x
      | some m => some (maxNat x m) := rfl

theorem maxList_eq_none_imp_nil (xs : List Nat) (h : maxList xs = none) :
    xs = [] := by
  revert h
  induction xs with
  | nil =>
      intro h
      rfl
  | cons x xs ih =>
      intro h
      rw [maxList_cons] at h
      cases htail : maxList xs with
      | none =>
          simp only [htail] at h
          cases h
      | some m =>
          simp only [htail] at h
          cases h

theorem maxList_some_spec (xs : List Nat) (m : Nat) (h : maxList xs = some m) :
    m ∈ xs ∧ ∀ x ∈ xs, x ≤ m := by
  revert h
  revert m
  induction xs with
  | nil =>
      intro m h
      rw [maxList_nil] at h
      cases h
  | cons x xs ih =>
      intro m h
      rw [maxList_cons] at h
      cases htail : maxList xs with
      | none =>
          simp only [htail] at h
          injection h with hxm
          have hnil : xs = [] := maxList_eq_none_imp_nil xs htail
          rw [← hxm]
          rw [hnil]
          constructor
          · rw [List.mem_cons]
            exact Or.inl rfl
          · intro y hy
            rw [List.mem_cons] at hy
            rcases hy with rfl | hy
            · omega
            · simp at hy
      | some r =>
          simp only [htail] at h
          injection h with hmax
          rcases ih r htail with ⟨hr, hmaxr⟩
          rw [← hmax]
          constructor
          · rcases maxNat_choice x r with hx | hrr
            · rw [hx, List.mem_cons]
              exact Or.inl rfl
            · rw [hrr, List.mem_cons]
              exact Or.inr hr
          · intro y hy
            rw [List.mem_cons] at hy
            rcases hy with rfl | hy
            · exact le_maxNat_left _ r
            · have hyr := hmaxr y hy
              exact Nat.le_trans hyr (le_maxNat_right x r)

theorem maxList_isSome_of_mem (xs : List Nat) (x : Nat) (hx : x ∈ xs) :
    ∃ m, maxList xs = some m := by
  cases hm : maxList xs with
  | none =>
      have hnil : xs = [] := maxList_eq_none_imp_nil xs hm
      rw [hnil] at hx
      simp at hx
  | some m =>
      exact ⟨m, rfl⟩

theorem mem_uncovered_cons_covered (v : Nat) (cs : List Check) :
    Check.uncovered v ∈ Check.covered :: cs ↔ Check.uncovered v ∈ cs := by
  rw [List.mem_cons]
  constructor
  · intro h
    rcases h with h | h
    · cases h
    · exact h
  · intro h
    exact Or.inr h

theorem mem_uncovered_cons_pending (v : Nat) (cs : List Check) :
    Check.uncovered v ∈ Check.pending :: cs ↔ Check.uncovered v ∈ cs := by
  rw [List.mem_cons]
  constructor
  · intro h
    rcases h with h | h
    · cases h
    · exact h
  · intro h
    exact Or.inr h

theorem mem_uncovered_cons_uncovered (v s : Nat) (cs : List Check) :
    Check.uncovered v ∈ Check.uncovered s :: cs ↔
      v = s ∨ Check.uncovered v ∈ cs := by
  rw [List.mem_cons]
  constructor
  · intro h
    rcases h with h | h
    · left
      injection h with hv
    · exact Or.inr h
  · intro h
    rcases h with h | h
    · left
      exact congrArg Check.uncovered h
    · exact Or.inr h

def bestKnown : List Check → Option Nat
  | [] => none
  | c :: cs =>
      match c with
      | Check.uncovered s =>
          match bestKnown cs with
          | none => some s
          | some m => some (maxNat s m)
      | Check.covered => bestKnown cs
      | Check.pending => bestKnown cs

theorem bestKnown_nil : bestKnown [] = none := rfl

theorem bestKnown_cons_covered (cs : List Check) :
    bestKnown (Check.covered :: cs) = bestKnown cs := rfl

theorem bestKnown_cons_pending (cs : List Check) :
    bestKnown (Check.pending :: cs) = bestKnown cs := rfl

theorem bestKnown_cons_uncovered (s : Nat) (cs : List Check) :
    bestKnown (Check.uncovered s :: cs) =
      match bestKnown cs with
      | none => some s
      | some m => some (maxNat s m) := rfl

theorem bestKnown_uncovered_none (s : Nat) (cs : List Check)
    (h : bestKnown cs = none) :
    bestKnown (Check.uncovered s :: cs) = some s := by
  simp only [bestKnown_cons_uncovered, h]

theorem bestKnown_uncovered_some (s : Nat) (cs : List Check) (m : Nat)
    (h : bestKnown cs = some m) :
    bestKnown (Check.uncovered s :: cs) = some (maxNat s m) := by
  simp only [bestKnown_cons_uncovered, h]

theorem hasUncovered_eq_true_iff_exists (cs : List Check) :
    hasUncovered cs = true ↔ ∃ v, Check.uncovered v ∈ cs := by
  induction cs with
  | nil =>
      simp [hasUncovered_nil]
  | cons c cs ih =>
      cases c with
      | covered =>
          simpa [hasUncovered_cons, Check.isUncovered, List.mem_cons] using ih
      | pending =>
          simpa [hasUncovered_cons, Check.isUncovered, List.mem_cons] using ih
      | uncovered s =>
          constructor
          · intro _
            exact ⟨s, by rw [List.mem_cons]; exact Or.inl rfl⟩
          · intro _
            simp [hasUncovered_cons, Check.isUncovered]

theorem bestKnown_spec (cs : List Check) :
    (match bestKnown cs with
     | none => ∀ v, Check.uncovered v ∉ cs
     | some m => Check.uncovered m ∈ cs ∧
         ∀ v, Check.uncovered v ∈ cs → v ≤ m) := by
  induction cs with
  | nil =>
      rw [bestKnown_nil]
      change ∀ v, Check.uncovered v ∉ []
      intro v hv
      simp at hv
  | cons c cs ih =>
      cases c with
      | covered =>
          simpa [bestKnown_cons_covered, mem_uncovered_cons_covered] using ih
      | pending =>
          simpa [bestKnown_cons_pending, mem_uncovered_cons_pending] using ih
      | uncovered s =>
          cases hb : bestKnown cs with
          | none =>
              have hnone : ∀ v, Check.uncovered v ∉ cs := by
                have hi := ih
                rw [hb] at hi
                exact hi
              rw [bestKnown_uncovered_none s cs hb]
              change Check.uncovered s ∈ Check.uncovered s :: cs ∧
                ∀ v, Check.uncovered v ∈ Check.uncovered s :: cs → v ≤ s
              constructor
              · rw [List.mem_cons]
                exact Or.inl rfl
              · intro v hv
                rw [mem_uncovered_cons_uncovered] at hv
                rcases hv with hvs | hvc
                · rw [hvs]
                  exact Nat.le_refl s
                · exact False.elim (hnone v hvc)
          | some m =>
              have hspec : Check.uncovered m ∈ cs ∧
                  ∀ v, Check.uncovered v ∈ cs → v ≤ m := by
                have hi := ih
                rw [hb] at hi
                exact hi
              rcases hspec with ⟨hmem, hmax⟩
              rw [bestKnown_uncovered_some s cs m hb]
              change Check.uncovered (maxNat s m) ∈ Check.uncovered s :: cs ∧
                ∀ v, Check.uncovered v ∈ Check.uncovered s :: cs →
                  v ≤ maxNat s m
              constructor
              · rw [mem_uncovered_cons_uncovered]
                rcases maxNat_choice s m with hchoice | hchoice
                · exact Or.inl hchoice
                · exact Or.inr (by
                    rw [hchoice]
                    exact hmem)
              · intro v hv
                rw [mem_uncovered_cons_uncovered] at hv
                rcases hv with hvs | hvc
                · rw [hvs]
                  exact le_maxNat_left s m
                · have hle := hmax v hvc
                  exact Nat.le_trans hle (le_maxNat_right s m)

theorem bestKnown_none_iff_no_known (cs : List Check) :
    bestKnown cs = none ↔ hasUncovered cs = false := by
  constructor
  · intro hb
    cases hu : hasUncovered cs with
    | false => rfl
    | true =>
        have hex := (hasUncovered_eq_true_iff_exists cs).mp hu
        rcases hex with ⟨v, hv⟩
        have hnone : ∀ x, Check.uncovered x ∉ cs := by
          simpa [hb] using bestKnown_spec cs
        exact False.elim (hnone v hv)
  · intro hu
    cases hb : bestKnown cs with
    | none => rfl
    | some m =>
        have hspec := bestKnown_spec cs
        rw [hb] at hspec
        have hmem : Check.uncovered m ∈ cs := hspec.1
        have ht := (hasUncovered_eq_true_iff_exists cs).mpr ⟨m, hmem⟩
        rw [hu] at ht
        cases ht

theorem bestKnown_some_imp_known (cs : List Check) (m : Nat)
    (h : bestKnown cs = some m) :
    hasUncovered cs = true := by
  cases hu : hasUncovered cs with
  | true => rfl
  | false =>
      have hn := (bestKnown_none_iff_no_known cs).mpr hu
      rw [hn] at h
      cases h

theorem known_imp_bestKnown_some (cs : List Check)
    (h : hasUncovered cs = true) :
    ∃ m, bestKnown cs = some m := by
  cases hb : bestKnown cs with
  | none =>
      have hu := (bestKnown_none_iff_no_known cs).mp hb
      rw [hu] at h
      cases h
  | some m =>
      exact ⟨m, rfl⟩

theorem pending_not_zero :
    bestKnown [Check.pending] = none ∧
      bestKnown [Check.uncovered 0] = some 0 := by
  constructor <;> rfl

def natLtBool : Nat → Nat → Bool
  | 0, 0 => false
  | 0, Nat.succ _ => true
  | Nat.succ _, 0 => false
  | Nat.succ a, Nat.succ b => natLtBool a b

theorem natLtBool_zero_zero : natLtBool 0 0 = false := rfl

theorem natLtBool_zero_succ (b : Nat) : natLtBool 0 (Nat.succ b) = true := rfl

theorem natLtBool_succ_zero (a : Nat) : natLtBool (Nat.succ a) 0 = false := rfl

theorem natLtBool_succ_succ (a b : Nat) :
    natLtBool (Nat.succ a) (Nat.succ b) = natLtBool a b := rfl

theorem natLtBool_true_iff (a b : Nat) :
    natLtBool a b = true ↔ a < b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero =>
          simp [natLtBool_zero_zero]
      | succ b =>
          simp [natLtBool_zero_succ]
  | succ a ih =>
      cases b with
      | zero =>
          simp [natLtBool_succ_zero]
      | succ b =>
          simp only [natLtBool_succ_succ, ih b]
          constructor <;> intro h <;> omega

def severityGreater (m : Nat) (s : Sample) : Bool :=
  match bestKnown s.checks with
  | none => false
  | some v => natLtBool m v

def countGreater (m : Nat) (samples : List Sample) : Nat :=
  countSamples (severityGreater m) samples

def inTop (k : Nat) (samples : List Sample) (s : Sample) : Bool :=
  match bestKnown s.checks with
  | none => false
  | some m => natLtBool (countGreater m samples) k

theorem severityGreater_none (m : Nat) (s : Sample)
    (hb : bestKnown s.checks = none) :
    severityGreater m s = false := by
  simp only [severityGreater, hb]

theorem inTop_eq_natLt (k : Nat) (samples : List Sample) (s : Sample)
    (m : Nat) (hb : bestKnown s.checks = some m) :
    inTop k samples s = natLtBool (countGreater m samples) k := by
  simp only [inTop, hb]

theorem inTop_eq_true_iff_of_some (k : Nat) (samples : List Sample)
    (s : Sample) (m : Nat) (hb : bestKnown s.checks = some m) :
    inTop k samples s = true ↔ countGreater m samples < k := by
  rw [inTop_eq_natLt k samples s m hb]
  exact natLtBool_true_iff (countGreater m samples) k

theorem inTop_imp_known (k : Nat) (samples : List Sample) (s : Sample)
    (h : inTop k samples s = true) :
    hasUncovered s.checks = true := by
  cases hb : bestKnown s.checks with
  | none =>
      simp only [inTop, hb] at h
      cases h
  | some m =>
      exact bestKnown_some_imp_known s.checks m hb

theorem inTop_exists (k : Nat) (samples : List Sample) (s : Sample)
    (h : inTop k samples s = true) :
    ∃ m, bestKnown s.checks = some m ∧ countGreater m samples < k := by
  cases hb : bestKnown s.checks with
  | none =>
      simp only [inTop, hb] at h
      cases h
  | some m =>
      refine ⟨m, rfl, ?_⟩
      exact (inTop_eq_true_iff_of_some k samples s m hb).mp h

theorem severityGreater_mono (m v : Nat) (hmv : m ≤ v) (s : Sample) :
    severityGreater v s = true → severityGreater m s = true := by
  intro h
  cases hb : bestKnown s.checks with
  | none =>
      simp only [severityGreater, hb] at h
      cases h
  | some w =>
      have hltV : natLtBool v w = true := by
        simpa only [severityGreater, hb] using h
      have hvw : v < w := (natLtBool_true_iff v w).mp hltV
      have hmw : m < w := by omega
      have hltM : natLtBool m w = true := (natLtBool_true_iff m w).mpr hmw
      simp only [severityGreater, hb, hltM]

theorem countGreater_antitone (samples : List Sample) (m v : Nat)
    (hmv : m ≤ v) :
    countGreater v samples ≤ countGreater m samples := by
  unfold countGreater
  apply countSamples_mono
  intro x hx
  exact severityGreater_mono m v hmv x hx

theorem inTop_upward_closed (k : Nat) (samples : List Sample)
    (s t : Sample) (m v : Nat)
    (hs : inTop k samples s = true)
    (hsm : bestKnown s.checks = some m)
    (htm : bestKnown t.checks = some v)
    (hmv : m ≤ v) :
    inTop k samples t = true := by
  have hsCount : countGreater m samples < k :=
    (inTop_eq_true_iff_of_some k samples s m hsm).mp hs
  have hmono : countGreater v samples ≤ countGreater m samples :=
    countGreater_antitone samples m v hmv
  have htCount : countGreater v samples < k := by omega
  exact (inTop_eq_true_iff_of_some k samples t v htm).mpr htCount

def filterSamples (p : Sample → Bool) : List Sample → List Sample
  | [] => []
  | s :: ss =>
      match p s with
      | true => s :: filterSamples p ss
      | false => filterSamples p ss

theorem filterSamples_nil (p : Sample → Bool) :
    filterSamples p [] = [] := rfl

theorem filterSamples_cons (p : Sample → Bool) (s : Sample) (ss : List Sample) :
    filterSamples p (s :: ss) =
      match p s with
      | true => s :: filterSamples p ss
      | false => filterSamples p ss := rfl

theorem filterSamples_cons_true (p : Sample → Bool) (s : Sample)
    (ss : List Sample) (h : p s = true) :
    filterSamples p (s :: ss) = s :: filterSamples p ss := by
  simp only [filterSamples_cons, h]

theorem filterSamples_cons_false (p : Sample → Bool) (s : Sample)
    (ss : List Sample) (h : p s = false) :
    filterSamples p (s :: ss) = filterSamples p ss := by
  simp only [filterSamples_cons, h]

theorem mem_filterSamples_iff (p : Sample → Bool) (samples : List Sample)
    (x : Sample) :
    x ∈ filterSamples p samples ↔ x ∈ samples ∧ p x = true := by
  induction samples with
  | nil =>
      simp [filterSamples_nil]
  | cons s ss ih =>
      cases hp : p s with
      | true =>
          have hf : filterSamples p (s :: ss) = s :: filterSamples p ss :=
            filterSamples_cons_true p s ss hp
          rw [hf]
          constructor
          · intro hx
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact ⟨by rw [List.mem_cons]; exact Or.inl rfl, hp⟩
            · have htail := ih.mp hx
              exact ⟨by rw [List.mem_cons]; exact Or.inr htail.1, htail.2⟩
          · intro h
            rcases h with ⟨hx, hpx⟩
            rw [List.mem_cons]
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact Or.inl rfl
            · exact Or.inr (ih.mpr ⟨hx, hpx⟩)
      | false =>
          have hf : filterSamples p (s :: ss) = filterSamples p ss :=
            filterSamples_cons_false p s ss hp
          rw [hf]
          constructor
          · intro hx
            have htail := ih.mp hx
            exact ⟨by rw [List.mem_cons]; exact Or.inr htail.1, htail.2⟩
          · intro h
            rcases h with ⟨hx, hpx⟩
            rw [List.mem_cons] at hx
            rcases hx with rfl | hx
            · rw [hp] at hpx
              cases hpx
            · exact ih.mpr ⟨hx, hpx⟩

theorem length_filterSamples (p : Sample → Bool) (samples : List Sample) :
    (filterSamples p samples).length = countSamples p samples := by
  induction samples with
  | nil => rfl
  | cons s ss ih =>
      cases hp : p s with
      | true =>
          rw [filterSamples_cons_true p s ss hp]
          simp only [List.length_cons, countSamples_cons, hp, incBool_true, ih]
          omega
      | false =>
          rw [filterSamples_cons_false p s ss hp]
          simp only [countSamples_cons, hp, incBool_false, ih]
          omega

def idsOf : List Sample → List Nat
  | [] => []
  | s :: ss => s.id :: idsOf ss

theorem idsOf_nil : idsOf [] = [] := rfl

theorem idsOf_cons (s : Sample) (ss : List Sample) :
    idsOf (s :: ss) = s.id :: idsOf ss := rfl

theorem length_idsOf (samples : List Sample) :
    (idsOf samples).length = samples.length := by
  induction samples with
  | nil => rfl
  | cons s ss ih =>
      simp only [idsOf_cons, List.length_cons, ih]

theorem mem_idsOf_iff (samples : List Sample) (id : Nat) :
    id ∈ idsOf samples ↔ ∃ s ∈ samples, s.id = id := by
  induction samples with
  | nil =>
      simp [idsOf_nil]
  | cons s ss ih =>
      rw [idsOf_cons]
      constructor
      · intro h
        rw [List.mem_cons] at h
        rcases h with h | h
        · exact ⟨s, by rw [List.mem_cons]; exact Or.inl rfl, h.symm⟩
        · rcases ih.mp h with ⟨t, ht, htid⟩
          exact ⟨t, by rw [List.mem_cons]; exact Or.inr ht, htid⟩
      · intro h
        rcases h with ⟨t, ht, htid⟩
        rw [List.mem_cons]
        rw [List.mem_cons] at ht
        rcases ht with rfl | ht
        · left
          exact htid.symm
        · right
          exact ih.mpr ⟨t, ht, htid⟩

def topRanked (k : Nat) (samples : List Sample) : List Sample :=
  filterSamples (fun s => inTop k samples s) samples

def topIds (k : Nat) (samples : List Sample) : List Nat :=
  idsOf (topRanked k samples)

theorem topRanked_length_eq_count (k : Nat) (samples : List Sample) :
    (topRanked k samples).length =
      countSamples (fun s => inTop k samples s) samples := by
  unfold topRanked
  exact length_filterSamples (fun s => inTop k samples s) samples

theorem mem_topRanked_iff (k : Nat) (samples : List Sample) (s : Sample) :
    s ∈ topRanked k samples ↔ s ∈ samples ∧ inTop k samples s = true := by
  unfold topRanked
  exact mem_filterSamples_iff (fun x => inTop k samples x) samples s

theorem mem_topIds_iff (k : Nat) (samples : List Sample) (id : Nat) :
    id ∈ topIds k samples ↔
      ∃ s ∈ samples, inTop k samples s = true ∧ s.id = id := by
  unfold topIds
  rw [mem_idsOf_iff]
  constructor
  · intro h
    rcases h with ⟨s, hsTop, hsid⟩
    rw [mem_topRanked_iff] at hsTop
    exact ⟨s, hsTop.1, hsTop.2, hsid⟩
  · intro h
    rcases h with ⟨s, hsMem, hsTop, hsid⟩
    exact ⟨s, (mem_topRanked_iff k samples s).mpr ⟨hsMem, hsTop⟩, hsid⟩

theorem topRanked_only_known (k : Nat) (samples : List Sample) (s : Sample)
    (hs : s ∈ topRanked k samples) :
    s ∈ samples ∧ hasUncovered s.checks = true := by
  rcases (mem_topRanked_iff k samples s).mp hs with ⟨hsMem, hsTop⟩
  exact ⟨hsMem, inTop_imp_known k samples s hsTop⟩

theorem topRanked_upward_closed (k : Nat) (samples : List Sample)
    (s t : Sample) (m v : Nat)
    (hs : s ∈ topRanked k samples)
    (ht : t ∈ samples)
    (hsm : bestKnown s.checks = some m)
    (htm : bestKnown t.checks = some v)
    (hmv : m ≤ v) :
    t ∈ topRanked k samples := by
  rcases (mem_topRanked_iff k samples s).mp hs with ⟨_, hsTop⟩
  have htTop := inTop_upward_closed k samples s t m v hsTop hsm htm hmv
  exact (mem_topRanked_iff k samples t).mpr ⟨ht, htTop⟩

theorem topRanked_tie_included (k : Nat) (samples : List Sample)
    (s t : Sample) (m : Nat)
    (hs : s ∈ topRanked k samples)
    (ht : t ∈ samples)
    (hsm : bestKnown s.checks = some m)
    (htm : bestKnown t.checks = some m) :
    t ∈ topRanked k samples :=
  topRanked_upward_closed k samples s t m m hs ht hsm htm (Nat.le_refl m)

theorem pending_only_not_ranked (k : Nat) (samples : List Sample) (s : Sample)
    (hs : s ∈ samples) (hnone : bestKnown s.checks = none) :
    s ∉ topRanked k samples := by
  have _ := hs
  intro hmem
  rcases (mem_topRanked_iff k samples s).mp hmem with ⟨_, htop⟩
  have hfalse : inTop k samples s = false := by
    simp only [inTop, hnone]
  rw [hfalse] at htop
  cases htop

theorem topIds_only_known (k : Nat) (samples : List Sample) (id : Nat)
    (hid : id ∈ topIds k samples) :
    ∃ s ∈ samples, s.id = id ∧ hasUncovered s.checks = true := by
  rcases (mem_topIds_iff k samples id).mp hid with ⟨s, hsMem, hsTop, hsid⟩
  exact ⟨s, hsMem, hsid, inTop_imp_known k samples s hsTop⟩

def unselectedSeverities (k : Nat) (all : List Sample) :
    List Sample → List Nat
  | [] => []
  | s :: ss =>
      match bestKnown s.checks with
      | none => unselectedSeverities k all ss
      | some m =>
          match inTop k all s with
          | true => unselectedSeverities k all ss
          | false => m :: unselectedSeverities k all ss

theorem unselectedSeverities_nil (k : Nat) (all : List Sample) :
    unselectedSeverities k all [] = [] := rfl

theorem unselectedSeverities_cons (k : Nat) (all : List Sample)
    (s : Sample) (ss : List Sample) :
    unselectedSeverities k all (s :: ss) =
      match bestKnown s.checks with
      | none => unselectedSeverities k all ss
      | some m =>
          match inTop k all s with
          | true => unselectedSeverities k all ss
          | false => m :: unselectedSeverities k all ss := rfl

theorem mem_unselectedSeverities_iff (k : Nat) (all traversal : List Sample)
    (x : Nat) :
    x ∈ unselectedSeverities k all traversal ↔
      ∃ s ∈ traversal, bestKnown s.checks = some x ∧
        inTop k all s = false := by
  induction traversal with
  | nil =>
      rw [unselectedSeverities_nil]
      simp
  | cons s ss ih =>
      cases hb : bestKnown s.checks with
      | none =>
          have hfun : unselectedSeverities k all (s :: ss) =
              unselectedSeverities k all ss := by
            simp only [unselectedSeverities_cons, hb]
          rw [hfun]
          constructor
          · intro hx
            rcases ih.mp hx with ⟨t, ht, hbt, hit⟩
            exact ⟨t, by rw [List.mem_cons]; exact Or.inr ht, hbt, hit⟩
          · intro h
            rcases h with ⟨t, ht, hbt, hit⟩
            rw [List.mem_cons] at ht
            rcases ht with rfl | ht
            · rw [hb] at hbt
              cases hbt
            · exact ih.mpr ⟨t, ht, hbt, hit⟩
      | some m =>
          cases hit : inTop k all s with
          | true =>
              have hfun : unselectedSeverities k all (s :: ss) =
                  unselectedSeverities k all ss := by
                simp only [unselectedSeverities_cons, hb, hit]
              rw [hfun]
              constructor
              · intro hx
                rcases ih.mp hx with ⟨t, ht, hbt, hit_t⟩
                exact ⟨t, by rw [List.mem_cons]; exact Or.inr ht, hbt, hit_t⟩
              · intro h
                rcases h with ⟨t, ht, hbt, hit_t⟩
                rw [List.mem_cons] at ht
                rcases ht with rfl | ht
                · rw [hit] at hit_t
                  cases hit_t
                · exact ih.mpr ⟨t, ht, hbt, hit_t⟩
          | false =>
              have hfun : unselectedSeverities k all (s :: ss) =
                  m :: unselectedSeverities k all ss := by
                simp only [unselectedSeverities_cons, hb, hit]
              rw [hfun]
              constructor
              · intro hx
                rw [List.mem_cons] at hx
                rcases hx with hxm | htail
                · refine ⟨s, ?_, ?_, hit⟩
                  · rw [List.mem_cons]
                    exact Or.inl rfl
                  · simp only [hb, hxm]
                · rcases ih.mp htail with ⟨t, ht, hbt, hit_t⟩
                  exact ⟨t, by rw [List.mem_cons]; exact Or.inr ht, hbt, hit_t⟩
              · intro h
                rcases h with ⟨t, ht, hbt, hit_t⟩
                rw [List.mem_cons] at ht
                rcases ht with rfl | ht
                · rw [List.mem_cons]
                  left
                  rw [hb] at hbt
                  injection hbt with hxm
                  exact hxm.symm
                · rw [List.mem_cons]
                  right
                  exact ih.mpr ⟨t, ht, hbt, hit_t⟩

theorem topRanked_length_le_knownCount (k : Nat) (samples : List Sample) :
    (topRanked k samples).length ≤ knownCount samples := by
  rw [topRanked_length_eq_count]
  unfold knownCount
  apply countSamples_mono
  intro x hx
  exact inTop_imp_known k samples x hx

theorem topRanked_length_ge_of_le_knownCount (k : Nat)
    (samples : List Sample) (hk : k ≤ knownCount samples) :
    k ≤ (topRanked k samples).length := by
  by_cases hlt : (topRanked k samples).length < knownCount samples
  · have hltCount :
        countSamples (fun s => inTop k samples s) samples <
          countSamples (fun s => hasUncovered s.checks) samples := by
      simpa only [topRanked_length_eq_count, knownCount] using hlt
    have hex : ∃ s ∈ samples,
        hasUncovered s.checks = true ∧ inTop k samples s = false := by
      apply exists_true_not_of_count_lt (samples := samples)
        (p := fun s => inTop k samples s)
        (q := fun s => hasUncovered s.checks)
      · intro x hx
        exact inTop_imp_known k samples x hx
      · exact hltCount
    rcases hex with ⟨s0, hs0mem, hs0known, hs0unsel⟩
    rcases known_imp_bestKnown_some s0.checks hs0known with ⟨m0, hm0⟩
    have hm0L : m0 ∈ unselectedSeverities k samples samples := by
      rw [mem_unselectedSeverities_iff]
      exact ⟨s0, hs0mem, hm0, hs0unsel⟩
    rcases maxList_isSome_of_mem (unselectedSeverities k samples samples)
        m0 hm0L with ⟨m, hmMax⟩
    have hmaxSpec : m ∈ unselectedSeverities k samples samples ∧
        ∀ x ∈ unselectedSeverities k samples samples, x ≤ m :=
      maxList_some_spec (unselectedSeverities k samples samples) m hmMax
    rcases hmaxSpec with ⟨hmL, hmaxL⟩
    rcases (mem_unselectedSeverities_iff k samples samples m).mp hmL with
      ⟨u, humem, hubm, huunsel⟩
    have hunsel_le : ∀ t ∈ samples, ∀ v, bestKnown t.checks = some v →
        inTop k samples t = false → v ≤ m := by
      intro t ht v hbv hnot
      have hvL : v ∈ unselectedSeverities k samples samples := by
        rw [mem_unselectedSeverities_iff]
        exact ⟨t, ht, hbv, hnot⟩
      exact hmaxL v hvL
    have hgreater_selected : ∀ t ∈ samples, severityGreater m t = true →
        inTop k samples t = true := by
      intro t ht hgt
      cases hb : bestKnown t.checks with
      | none =>
          have hfalse : severityGreater m t = false := severityGreater_none m t hb
          rw [hfalse] at hgt
          cases hgt
      | some v =>
          have hlt : m < v := by
            have h' : natLtBool m v = true := by
              simpa only [severityGreater, hb] using hgt
            exact (natLtBool_true_iff m v).mp h'
          cases hit : inTop k samples t with
          | true => rfl
          | false =>
              have hvle : v ≤ m := hunsel_le t ht v hb hit
              exfalso
              omega
    have hselected_greater : ∀ t ∈ samples, inTop k samples t = true →
        severityGreater m t = true := by
      intro t ht hsel
      rcases inTop_exists k samples t hsel with ⟨v, hbv, _⟩
      have hnotle : ¬ v ≤ m := by
        intro hvm
        have huSel : inTop k samples u = true :=
          inTop_upward_closed k samples t u v m hsel hbv hubm hvm
        rw [huunsel] at huSel
        cases huSel
      have hmv : m < v := by omega
      have hltB : natLtBool m v = true := (natLtBool_true_iff m v).mpr hmv
      simp only [severityGreater, hbv, hltB]
    have hpredEq : ∀ t ∈ samples, severityGreater m t = inTop k samples t := by
      intro t ht
      cases hgt : severityGreater m t with
      | true =>
          have hsel := hgreater_selected t ht hgt
          exact hsel.symm
      | false =>
          cases hit : inTop k samples t with
          | true =>
              have hgr := hselected_greater t ht hit
              rw [hgt] at hgr
              exact hgr
          | false =>
              rfl
    have hcountEq : countGreater m samples =
        countSamples (fun s => inTop k samples s) samples := by
      unfold countGreater
      exact countSamples_congr_mem (severityGreater m)
        (fun s => inTop k samples s) samples hpredEq
    have htopEq : (topRanked k samples).length = countGreater m samples := by
      rw [topRanked_length_eq_count]
      exact hcountEq.symm
    have hnotlt : ¬ countGreater m samples < k := by
      intro hltk
      have huSel : inTop k samples u = true :=
        (inTop_eq_true_iff_of_some k samples u m hubm).mpr hltk
      rw [huunsel] at huSel
      cases huSel
    have hkge : k ≤ countGreater m samples := by omega
    rw [htopEq]
    exact hkge
  · omega

theorem topIds_length (k : Nat) (samples : List Sample) :
    (topIds k samples).length = (topRanked k samples).length := by
  unfold topIds
  exact length_idsOf (topRanked k samples)

theorem topIds_length_bounds (k : Nat) (samples : List Sample)
    (hk : k ≤ knownCount samples) :
    k ≤ (topIds k samples).length ∧ (topIds k samples).length ≤ knownCount samples := by
  constructor
  · rw [topIds_length]
    exact topRanked_length_ge_of_le_knownCount k samples hk
  · rw [topIds_length]
    exact topRanked_length_le_knownCount k samples

def checkCount : List Check → Nat
  | [] => 0
  | _ :: cs => 1 + checkCount cs

def checkedCount : List Check → Nat
  | [] => 0
  | c :: cs => incBool (Check.isChecked c) + checkedCount cs

def tableCheckCount : List Sample → Nat
  | [] => 0
  | s :: ss => checkCount s.checks + tableCheckCount ss

def tableCheckedCount : List Sample → Nat
  | [] => 0
  | s :: ss => checkedCount s.checks + tableCheckedCount ss

def exampleA : List Sample :=
  [ { id := 1, checks := [Check.covered, Check.pending] },
    { id := 2, checks := [Check.covered, Check.pending] } ]

def exampleB : List Sample :=
  [ { id := 1, checks := [Check.uncovered 1, Check.pending] },
    { id := 2, checks := [Check.uncovered 1, Check.pending] } ]

theorem example_same_checked_item_ratio :
    tableCheckedCount exampleA = tableCheckedCount exampleB ∧
      tableCheckCount exampleA = tableCheckCount exampleB := by
  decide

theorem example_zero_one_under_allCovered :
    affectedCount (completeTable allCoveredChoice exampleA) = 0 ∧
      affectedCount (completeTable allCoveredChoice exampleB) = 2 ∧
      exampleA.length = 2 ∧ exampleB.length = 2 := by
  have hA : affectedCount (completeTable allCoveredChoice exampleA) = 0 := by
    rw [residualExposure_lower_attained exampleA]
    decide
  have hB : affectedCount (completeTable allCoveredChoice exampleB) = 2 := by
    rw [residualExposure_lower_attained exampleB]
    decide
  have hLA : exampleA.length = 2 := by decide
  have hLB : exampleB.length = 2 := by decide
  exact ⟨hA, hB, hLA, hLB⟩

theorem example_topIds_only_known :
    topIds 1 exampleA = [] ∧ topIds 1 exampleB = [1, 2] := by
  decide

end ResidualExposureOrder
