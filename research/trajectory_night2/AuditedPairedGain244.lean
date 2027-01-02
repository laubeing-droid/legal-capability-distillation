import AuditReplacementGain

namespace AuditedPairedGain244
open AuditReplacementGain

def correct (actual : Option Bool) (truth : Bool) : Rat :=
  if actual = some truth then 1 else 0

def pairGain (teacher candidate : Option Bool) (truth : Bool) : Rat :=
  correct candidate truth - correct teacher truth

def expectation {M : Nat} (law : RatLaw M) (f : Fin M → Rat) : Rat :=
  ratSum ((List.finRange M).map (fun x => law.weight x * f x))

def freshPairMean {r m : Nat} (law : RatLaw m)
    (truth : Fin m → Bool) (teacher : Fin m → Option Bool)
    (candidate : Fin r → Fin m → Option Bool) (k : Fin r) : Rat :=
  expectation law (fun x => pairGain (teacher x) (candidate k x) (truth x))

-- Independent future input law is common to each audit history: no
-- recomputing the denominator on the candidate's selected cases.
def conditionalChoose {r m : Nat} (law : RatLaw m)
    (truth : Fin m → Bool) (teacher : Fin m → Option Bool)
    (candidate : Fin r → Fin m → Option Bool) (k : Option (Fin r)) : Rat :=
  match k with
  | none => 0
  | some c => freshPairMean law truth teacher candidate c

def actualGain {r m N : Nat} (future : RatLaw m) (history : RatLaw N)
    (truth : Fin m → Bool) (teacher : Fin m → Option Bool)
    (candidate : Fin r → Fin m → Option Bool) (sel : Fin N → Option (Fin r))
    (samples : Nat) : Rat :=
  (samples : Rat) * expectation history
    (fun ω => conditionalChoose future truth teacher candidate (sel ω))

def goodEvent {r N : Nat} (sel : Fin N → Option (Fin r)) (target : Fin r) : Fin N → Bool :=
  fun ω => decide (sel ω = some target)

def wrongEvent {r N : Nat} (sel : Fin N → Option (Fin r)) (target : Fin r) : Fin N → Bool :=
  fun ω => match sel ω with
    | none => false
    | some k => decide (k ≠ target)

private theorem sum_scale {α : Type} (s : List α) (f : α → Rat) (a : Rat) :
    ratSum (s.map (fun x => f x * a)) = ratSum (s.map f) * a := by
  induction s with
  | nil => simp
  | cons x xs ih => simp only [List.map_cons,ratSum_cons,ih,Rat.add_mul]

theorem actual_average_bound {r m N : Nat}
    (future : RatLaw m) (history : RatLaw N)
    (truth : Fin m → Bool) (teacher : Fin m → Option Bool)
    (candidate : Fin r → Fin m → Option Bool) (sel : Fin N → Option (Fin r))
    (target : Fin r) (g h : Rat)
    (hg : g ≤ freshPairMean future truth teacher candidate target)
    (hh : ∀ c : Fin r, c ≠ target → -h ≤ freshPairMean future truth teacher candidate c) :
    history.eventProb (goodEvent sel target) * g -
      history.eventProb (wrongEvent sel target) * h ≤
    expectation history (fun ω => conditionalChoose future truth teacher candidate (sel ω)) := by
  let good := fun ω : Fin N => if goodEvent sel target ω then history.weight ω else 0
  let bad := fun ω : Fin N => if wrongEvent sel target ω then history.weight ω else 0
  have lo (ω : Fin N) : good ω * g + bad ω * (-h) ≤
      history.weight ω * conditionalChoose future truth teacher candidate (sel ω) := by
    cases e : sel ω with
    | none => simp [good,bad,goodEvent,wrongEvent,conditionalChoose,e,Rat.add_zero]
    | some k =>
      by_cases ht : k = target
      · subst k
        simpa [good,bad,goodEvent,wrongEvent,conditionalChoose,e,Rat.add_zero] using Rat.mul_le_mul_of_nonneg_left hg (history.nonneg ω)
      · simpa [good,bad,goodEvent,wrongEvent,conditionalChoose,e,ht,Rat.zero_add] using Rat.mul_le_mul_of_nonneg_left (hh k ht) (history.nonneg ω)
  have ht := ratSum_map_le (fun ω => good ω * g + bad ω * (-h))
      (fun ω => history.weight ω * conditionalChoose future truth teacher candidate (sel ω))
      (List.finRange N) (fun ω _ => lo ω)
  rw [ratSum_map_add, sum_scale, sum_scale] at ht
  simpa [expectation,RatLaw.eventProb,good,bad,Rat.mul_neg,Rat.sub_eq_add_neg] using ht

theorem with_abstention_bound {r m N : Nat}
    (future : RatLaw m) (history : RatLaw N)
    (truth : Fin m → Bool) (teacher : Fin m → Option Bool)
    (candidate : Fin r → Fin m → Option Bool) (sel : Fin N → Option (Fin r))
    (target : Fin r) (g h : Rat) (samples : Nat)
    (hg : g ≤ freshPairMean future truth teacher candidate target)
    (hh : ∀ c : Fin r, c ≠ target → -h ≤ freshPairMean future truth teacher candidate c) :
    (samples : Rat) * (history.eventProb (goodEvent sel target) * g -
      history.eventProb (wrongEvent sel target) * h) ≤
    actualGain future history truth teacher candidate sel samples :=
  Rat.mul_le_mul_of_nonneg_left
    (actual_average_bound future history truth teacher candidate sel target g h hg hh)
    (rat_natCast_nonneg samples)

theorem selected_partition {r N : Nat} (law : RatLaw N) (sel : Fin N → Fin r)
    (target : Fin r) :
    law.eventProb (goodEvent (fun i => some (sel i)) target) +
      law.eventProb (wrongEvent (fun i => some (sel i)) target) = 1 := by
  let good := fun ω : Fin N => if goodEvent (fun i => some (sel i)) target ω then law.weight ω else 0
  let bad := fun ω : Fin N => if wrongEvent (fun i => some (sel i)) target ω then law.weight ω else 0
  have point (x : Fin N) : good x + bad x = law.weight x := by
    by_cases e : sel x = target <;> simp [good,bad,goodEvent,wrongEvent,e,Rat.add_zero,Rat.zero_add]
  have he : (List.finRange N).map (fun x => good x + bad x) =
      (List.finRange N).map law.weight := by exact List.map_congr_left (fun x _ => point x)
  have hs := ratSum_map_add (List.finRange N) good bad
  rw [he,law.total] at hs
  exact hs.symm

theorem actual_gain_from_wrong_bound {r m N : Nat}
    (future : RatLaw m) (history : RatLaw N)
    (truth : Fin m → Bool) (teacher : Fin m → Option Bool)
    (candidate : Fin r → Fin m → Option Bool) (sel : Fin N → Fin r)
    (target : Fin r) (g h δ : Rat) (samples : Nat)
    (ng : 0 ≤ g) (nh : 0 ≤ h)
    (hg : g ≤ freshPairMean future truth teacher candidate target)
    (hh : ∀ c : Fin r, c ≠ target → -h ≤ freshPairMean future truth teacher candidate c)
    (risk : history.eventProb (wrongEvent (fun i => some (sel i)) target) ≤ δ) :
    freshGainLower samples g h δ ≤
      actualGain future history truth teacher candidate (fun i => some (sel i)) samples := by
  have b := with_abstention_bound future history truth teacher candidate
    (fun i => some (sel i)) target g h samples hg hh
  have part := selected_partition history sel target
  let p := history.eventProb (wrongEvent (fun i => some (sel i)) target)
  have eq : history.eventProb (goodEvent (fun i => some (sel i)) target) = 1-p := by
    change history.eventProb (goodEvent (fun i => some (sel i)) target) + p = 1 at part
    grind
  rw [eq] at b
  have bound := freshGainLower_le_of_risk_le samples ng nh (show p ≤ δ from risk)
  exact Rat.le_trans bound b

theorem strict_actual_gain {r m N : Nat}
    (future : RatLaw m) (history : RatLaw N)
    (truth : Fin m → Bool) (teacher : Fin m → Option Bool)
    (candidate : Fin r → Fin m → Option Bool) (sel : Fin N → Fin r)
    (target : Fin r) (g h δ : Rat) (samples : Nat)
    (ng : 0 ≤ g) (nh : 0 ≤ h)
    (hg : g ≤ freshPairMean future truth teacher candidate target)
    (hh : ∀ c : Fin r, c ≠ target → -h ≤ freshPairMean future truth teacher candidate c)
    (risk : history.eventProb (wrongEvent (fun i => some (sel i)) target) ≤ δ)
    (positive : 0 < freshGainLower samples g h δ) :
    0 < actualGain future history truth teacher candidate (fun i => some (sel i)) samples := by
  have b := actual_gain_from_wrong_bound future history truth teacher candidate sel target g h δ samples ng nh hg hh risk
  apply Rat.lt_of_le_of_ne (Rat.le_trans (Rat.le_of_lt positive) b)
  intro e
  rw [← e] at b
  exact (Rat.not_lt.mpr b) positive

theorem identical_correct_results_gain_zero {r m : Nat} (law : RatLaw m)
    (truth : Fin m → Bool) (k : Fin r) :
    freshPairMean law truth (fun x => some (truth x))
      (fun _ x => some (truth x)) k = 0 := by
  unfold freshPairMean expectation
  apply ratSum_map_eq_zero
  intro x _
  simp [pairGain,correct,Rat.sub_self,Rat.mul_zero]

-- Counterexample to assigning g=1 merely because identification is correct.
theorem both_correct_no_gain {r m : Nat} (law : RatLaw m) (truth : Fin m → Bool) (k : Fin r) :
    ¬ (1 ≤ freshPairMean law truth (fun x => some (truth x)) (fun _ x => some (truth x)) k) := by
  rw [identical_correct_results_gain_zero law truth k]
  decide +kernel

end AuditedPairedGain244
