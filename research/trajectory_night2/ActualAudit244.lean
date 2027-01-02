import NineTraining
import AuditedPairedGain244

namespace ActualAudit244
open Lean.Grind Std
open ProperFibres ConditionalBits NineSampling NineBand NineTraining
open AuditReplacementGain AuditedPairedGain244
open scoped Classical
attribute [local instance] Semiring.natCast

def actualPass {n m : Nat} (queries : List (Fin n → Bool)) (target : Fin n)
    (wrongOn : Fin n → Fin m → Bool) (history : List (Fin m)) (r : Fin n) : Bool :=
  passesQueries queries target r && survivesAudits wrongOn r history

def candidates {n m : Nat} (queries : List (Fin n → Bool)) (target : Fin n)
    (wrongOn : Fin n → Fin m → Bool) (history : List (Fin m)) :=
  (List.finRange n).filter (actualPass queries target wrongOn history)

def certifiedChoice {n m : Nat} (queries : List (Fin n → Bool)) (target : Fin n)
    (wrongOn : Fin n → Fin m → Bool) (history : List (Fin m)) : Option (Fin n) :=
  match candidates queries target wrongOn history with
  | [r] => some r
  | _ => none

theorem survives_history_iff {n m : Nat} (wrongOn : Fin n → Fin m → Bool)
    (r : Fin n) (history : List (Fin m)) :
    survivesAudits wrongOn r history = true ↔ ∀ x ∈ history, wrongOn r x = false := by
  induction history with
  | nil => simp [survivesAudits]
  | cons x xs ih => simp [survivesAudits,ih]

theorem candidate_iff {n m : Nat} (queries : List (Fin n → Bool)) (target : Fin n)
    (wrongOn : Fin n → Fin m → Bool) (history : List (Fin m)) (r : Fin n) :
    r ∈ candidates queries target wrongOn history ↔
      passesQueries queries target r = true ∧ ∀ x ∈ history, wrongOn r x = false := by
  simp [candidates,actualPass,survives_history_iff]

theorem target_retained {n m : Nat} (queries : List (Fin n → Bool)) (target : Fin n)
    (wrongOn : Fin n → Fin m → Bool) (history : List (Fin m)) (h : ∀ x, wrongOn target x = false) :
    target ∈ candidates queries target wrongOn history := by
  exact (candidate_iff queries target wrongOn history target).mpr
    ⟨target_passesQueries queries target,fun x _ => h x⟩

theorem unique_choice_sound {n m : Nat} (queries : List (Fin n → Bool)) (target : Fin n)
    (wrongOn : Fin n → Fin m → Bool) (history : List (Fin m)) (h : ∀ x, wrongOn target x = false)
    (r : Fin n) (hc : certifiedChoice queries target wrongOn history = some r) : r = target := by
  have hm := target_retained queries target wrongOn history h
  unfold certifiedChoice at hc
  cases hd : candidates queries target wrongOn history with
  | nil => simp [hd] at hm
  | cons q tail =>
    cases tail with
    | nil => simp [hd] at hc hm; exact hc.symm.trans hm.symm
    | cons v vs => simp [hd] at hc

theorem actual_survival_product {n m : Nat} (P : Law (Fin m) Rat)
    (wrongOn : Fin n → Fin m → Bool) (r : Fin n) (t : Nat) :
    draws P t (fun history => mark (survivesAudits wrongOn r history = true)) =
      (1 - NineTraining.prob P (fun x => wrongOn r x = true))^t := by
  have he : (fun history : List (Fin m) => (mark (survivesAudits wrongOn r history = true) : Rat)) =
       fun history => mark (∀ x ∈ history, ¬ wrongOn r x = true) := by
    funext h
    have eq : (survivesAudits wrongOn r h = true) =
        (∀ x ∈ h, ¬wrongOn r x = true) := propext (by simp [survives_history_iff])
    rw [eq]
  rw [he]
  exact NineTraining.unvisited P (fun x => wrongOn r x = true) t

private theorem pow_eq (x : Rat) (t : Nat) : x^t = ratPow x t := by
  induction t with
  | zero => rw [Semiring.pow_zero,ratPow_zero]
  | succ t ih => rw [Semiring.pow_succ,ratPow_succ,ih]

private theorem const_total (xs : List α) (a : Rat) :
    total xs (fun _ => a) = (xs.length : Rat) * a := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    change a + total xs (fun _ => a) = ((xs.length + 1 : Nat) : Rat)*a
    rw [ih,Rat.natCast_add,Rat.natCast_ofNat,Rat.add_mul,Rat.one_mul,Rat.add_comm]

-- This bounds a hypothetical chooser that always selects a passing rule,
-- not authorization to launch when multiple candidates survive.
theorem actual_passer_risk {n m : Nat} (P : Law (Fin m) Rat)
    (queries : List (Fin n → Bool)) (target : Fin n)
    (wrongOn : Fin n → Fin m → Bool) (t : Nat) (γ : Rat)
    (_hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (gap : ∀ r : Fin n, passesQueries queries target r = true → r ≠ target →
      γ ≤ NineTraining.prob P (fun x => wrongOn r x = true))
    (sel : List (Fin m) → Fin n)
    (legal : ∀ history, actualPass queries target wrongOn history (sel history) = true) :
    draws P t (fun history => mark (sel history ≠ target)) ≤ (n : Rat) * (1-γ)^t := by
  let A (r : Fin n) (h : List (Fin m)) : Prop :=
    passesQueries queries target r = true ∧ r ≠ target ∧ survivesAudits wrongOn r h = true
  have control : ∀ r ∈ List.finRange n, draws P t (fun u => mark (A r u)) ≤ (1-γ)^t := by
    intro r _
    by_cases hp : passesQueries queries target r = true ∧ r ≠ target
    · have sep := gap r hp.1 hp.2
      have cap := (NineTraining.bounds P (fun x => wrongOn r x = true)).2
      have z : 0 ≤ 1 - NineTraining.prob P (fun x => wrongOn r x = true) := by grind
      have zg : 0 ≤ 1-γ := by grind
      have le : 1-NineTraining.prob P (fun x => wrongOn r x = true) ≤ 1-γ := by grind
      have q := ratPow_le_ratPow z zg le t
      rw [← pow_eq, ← pow_eq] at q
      have eq : (fun h : List (Fin m) => (mark (A r h) : Rat)) =
          fun h => mark (survivesAudits wrongOn r h = true) := by
        funext h
        simp [A,hp.1,hp.2]
      rw [eq,actual_survival_product]
      exact q
    · have eq : (fun h : List (Fin m) => (mark (A r h) : Rat)) = fun _ => 0 := by
        funext h
        have no : ¬ A r h := fun he => hp ⟨he.1,he.2.1⟩
        simp [mark,no]
      rw [eq,NineSampling.fixed]
      rw [pow_eq]
      exact ratPow_nonneg (by grind) t
  have all := NineSampling.anyEvent P t (List.finRange n) A (fun _ => (1-γ)^t) control
  rw [const_total,List.length_finRange] at all
  apply le_trans _ all
  apply NineSampling.monotone
  intro history
  apply NineBand.markMono
  intro hne
  have ll := legal history
  simp only [actualPass,Bool.and_eq_true] at ll
  exact ⟨sel history,List.mem_finRange _,ll.1,hne,ll.2⟩

-- The actual weighted audit-history expectation and the same independent
-- future law used in paired gains; no detached arbitrary survives oracle.
def drawsGain {n m M : Nat} (P : Law (Fin m) Rat) (t : Nat)
    (fresh : RatLaw M) (truth : Fin M → Bool) (teacher : Fin M → Option Bool)
    (candidate : Fin n → Fin M → Option Bool)
    (sel : List (Fin m) → Fin n) (samples : Nat) : Rat :=
  (samples : Rat) * draws P t (fun h => freshPairMean fresh truth teacher candidate (sel h))

theorem same_independent_draw_gain {n m M : Nat}
    (P : Law (Fin m) Rat) (t : Nat) (fresh : RatLaw M)
    (truth : Fin M → Bool) (teacher : Fin M → Option Bool)
    (candidate : Fin n → Fin M → Option Bool)
    (sel : List (Fin m) → Fin n) (target : Fin n) (g h δ : Rat) (samples : Nat)
    (ng : 0 ≤ g) (nh : 0 ≤ h)
    (hg : g ≤ freshPairMean fresh truth teacher candidate target)
    (hh : ∀ k : Fin n, k ≠ target → -h ≤ freshPairMean fresh truth teacher candidate k)
    (risk : draws P t (fun hist => mark (sel hist ≠ target)) ≤ δ) :
    freshGainLower samples g h δ ≤ drawsGain P t fresh truth teacher candidate sel samples := by
  let bad := fun hist : List (Fin m) => (mark (sel hist ≠ target) : Rat)
  let good := fun hist : List (Fin m) => (mark (sel hist = target) : Rat)
  have mono : draws P t (fun hist => g*good hist + (-h)*bad hist) ≤
       draws P t (fun hist => freshPairMean fresh truth teacher candidate (sel hist)) := by
    apply NineSampling.monotone
    intro hist
    by_cases he : sel hist = target
    · simpa [good,bad,mark,he,Rat.mul_one,Rat.mul_zero,Rat.add_zero] using hg
    · simpa [good,bad,mark,he,Rat.mul_one,Rat.mul_zero,Rat.zero_add] using hh (sel hist) he
  rw [NineSampling.linear] at mono
  have eq : (fun hist => (1:Rat)*good hist + (1:Rat)*bad hist) = fun _ => 1 := by
    funext hist
    by_cases e : sel hist = target <;> simp [good,bad,mark,e,Rat.add_zero,Rat.zero_add]
  have sum := NineSampling.linear P t good bad (1:Rat) 1
  rw [eq,NineSampling.fixed,Rat.one_mul,Rat.one_mul] at sum
  let p := draws P t bad
  have goodMass : draws P t good = 1-p := by
    change 1 = draws P t good + p at sum
    grind
  rw [goodMass] at mono
  change g*(1-p) + (-h)*p ≤ _ at mono
  have fine : gainAtWrongProb g h p ≤ draws P t (fun hist => freshPairMean fresh truth teacher candidate (sel hist)) := by
    unfold gainAtWrongProb
    grind
  have upper := freshGainLower_le_of_risk_le samples ng nh (show p ≤ δ from risk)
  exact Rat.le_trans upper (Rat.mul_le_mul_of_nonneg_left fine (rat_natCast_nonneg samples))

theorem actual_risk_gain_together {n m M : Nat}
    (P : Law (Fin m) Rat) (t : Nat) (fresh : RatLaw M)
    (queries : List (Fin n → Bool)) (target : Fin n)
    (wrongOn : Fin n → Fin m → Bool) (γ : Rat)
    (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (gap : ∀ r : Fin n, passesQueries queries target r = true → r ≠ target →
      γ ≤ NineTraining.prob P (fun x => wrongOn r x = true))
    (sel : List (Fin m) → Fin n)
    (legal : ∀ history, actualPass queries target wrongOn history (sel history) = true)
    (truth : Fin M → Bool) (teacher : Fin M → Option Bool)
    (candidate : Fin n → Fin M → Option Bool)
    (g h : Rat) (samples : Nat) (ng : 0 ≤ g) (nh : 0 ≤ h)
    (hg : g ≤ freshPairMean fresh truth teacher candidate target)
    (hh : ∀ k : Fin n, k ≠ target → -h ≤ freshPairMean fresh truth teacher candidate k) :
    freshGainLower samples g h ((n : Rat) * (1-γ)^t) ≤
      drawsGain P t fresh truth teacher candidate sel samples :=
  same_independent_draw_gain P t fresh truth teacher candidate sel target g h
    ((n : Rat)*(1-γ)^t) samples ng nh hg hh
    (actual_passer_risk P queries target wrongOn t γ hγ0 hγ1 gap sel legal)

private theorem sum_identity (xs : List Rat) : xs.sum = ratSum xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [ih]

theorem full_table_same_mass {n m : Nat} (P : Law (Fin m) Rat)
    (full : P.xs = List.finRange m) (wrongOn : Fin n → Fin m → Bool) (r : Fin n) :
    NineTraining.prob P (fun x => wrongOn r x = true) =
      mismatchMass P.w wrongOn r := by
  unfold NineTraining.prob avg total mismatchMass
  rw [full,sum_identity]
  congr 1
  apply List.map_congr_left
  intro x _
  by_cases h : wrongOn r x = true <;> simp [mark,h,Rat.mul_one,Rat.mul_zero]

def twoLaw : Law (Fin 2) Rat :=
  ⟨[0,1],(fun _ => 1/2),(fun _ _ => by change (0 : Rat) < 1/2; decide +kernel),by decide +kernel⟩

def exampleWrong (r x : Fin 2) : Bool := r == 1 && x == 1

theorem actual_two_draw_wrong_survival :
    draws twoLaw 2 (fun hist => mark (survivesAudits exampleWrong 1 hist = true)) =
      (1/4 : Rat) := by
  rw [actual_survival_product]
  have mass : NineTraining.prob twoLaw (fun x => exampleWrong 1 x = true) = (1/2 : Rat) := by
    unfold NineTraining.prob avg total twoLaw exampleWrong
    simp [mark,Rat.mul_zero,Rat.mul_one,Rat.zero_add,Rat.add_zero]
  rw [mass]
  decide +kernel

theorem actual_singleton_and_ambiguous :
    certifiedChoice [] (0 : Fin 2) exampleWrong [0,0] = none ∧
    certifiedChoice [] (0 : Fin 2) exampleWrong [0,1] = some 0 := by decide

end ActualAudit244
