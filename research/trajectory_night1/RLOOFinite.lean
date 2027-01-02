import Std

/-! XE5.1–3. Ahmadian et al., arXiv:2402.14740 §2.3;
    VisionCoder arXiv:2612.48731v1 §3.4 Eq.5–6, B.3.
    Exact arithmetic on finite distributions. No claimed real model gradient. -/
namespace RLOOFinite

private theorem sum_affine (xs : List Rat) (a b : Rat) :
    ((xs.map fun x => a*x+b).sum) = a*xs.sum+(xs.length : Rat)*b := by
  induction xs with
  | nil => simp <;> grind
  | cons x xs ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons, Rat.natCast_add, Rat.natCast_ofNat]
    rw [ih]
    grind

def advantage (rs : List Rat) (r : Rat) : Rat :=
  ((rs.length : Rat) * r - rs.sum) / ((rs.length : Rat) - 1)

private theorem divisor_ne_zero {n : Nat} (h : 2 ≤ n) : (n : Rat)-1 ≠ 0 := by
  have ht : (1 : Rat) < (n : Rat) := Rat.natCast_lt_natCast.mpr (by omega : 1 < n)
  grind

theorem advantage_eq_leave_one_out (pre post : List Rat) (r : Rat)
    (h : 2 ≤ (pre ++ r :: post).length) :
    advantage (pre ++ r :: post) r =
      r - (pre.sum + post.sum) / ((pre ++ post).length : Rat) := by
  unfold advantage
  simp only [List.length_append, List.length_cons, List.sum_append, List.sum_cons, Rat.natCast_add, Rat.natCast_ofNat] at *
  have hn : ((pre.length+post.length : Nat) : Rat) ≠ 0 := by
    intro hz
    have he := Rat.natCast_eq_zero_iff.mp hz
    omega
  rw [Rat.natCast_add] at hn
  grind

theorem advantages_sum_zero (rs : List Rat) (_h : 2 ≤ rs.length) :
    (rs.map (advantage rs)).sum = 0 := by
  unfold advantage
  have hfun : (fun r : Rat => ((rs.length : Rat)*r-rs.sum)/((rs.length : Rat)-1)) =
      (fun r : Rat => ((rs.length : Rat)/((rs.length : Rat)-1))*r + ((-rs.sum)/((rs.length : Rat)-1))) := by
    funext r
    grind
  rw [hfun, sum_affine]
  grind

theorem shifted_advantage (rs : List Rat) (c r : Rat) :
    advantage (rs.map (· + c)) (r+c) = advantage rs r := by
  have hs := sum_affine rs 1 c
  simp only [Rat.one_mul] at hs
  unfold advantage
  rw [List.length_map, hs]
  grind

theorem constant_advantage (n : Nat) (r : Rat) :
    advantage (List.replicate n r) r = 0 := by
  have hs : (List.replicate n r).sum = (n : Rat) * r := by
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [List.replicate_succ, List.sum_cons, ih, Rat.natCast_add, Rat.natCast_ofNat]
      grind
  unfold advantage
  rw [List.length_replicate, hs]
  grind

def sumF {A : Type} (f : A → Rat) (xs : List A) : Rat := (xs.map f).sum

private theorem map_eq_const {A : Type} (xs : List A) (f : A → Rat) (r : Rat)
    (h : ∀ x, x ∈ xs → f x = r) : xs.map f = List.replicate xs.length r := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp : x ∈ x :: xs)
    have ht : ∀ y, y ∈ xs → f y = r := fun y hy => h y (by simp [hy])
    simp only [List.map_cons, List.length_cons, List.replicate_succ, hx, ih ht]

private theorem replicate_zero_sum (n : Nat) : (List.replicate n (0 : Rat)).sum = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ,List.sum_cons,ih,Rat.add_zero]

private theorem map_congr_mem {A B : Type} (xs : List A) (f g : A → B)
    (h : ∀ x, x ∈ xs → f x = g x) : xs.map f = xs.map g := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := h x (by simp : x ∈ x :: xs)
    have ht := ih (fun y hy => h y (by simp [hy]))
    simp only [List.map_cons,hx,ht]

theorem sample_gradient_zero_when_equal {A : Type} (xs : List A)
    (reward score : A → Rat) (r : Rat)
    (h : ∀ x, x ∈ xs → reward x = r) :
    sumF (fun x => advantage (xs.map reward) (reward x) * score x) xs = 0 := by
  have hm := map_eq_const xs reward r h
  rw [hm]
  unfold sumF
  have hp : (xs.map (fun x => advantage (List.replicate xs.length r) (reward x)*score x)) =
      List.replicate xs.length 0 := by
    apply map_eq_const
    intro x hx
    rw [h x hx,constant_advantage,Rat.zero_mul]
  rw [hp,replicate_zero_sum]

-- Explicit finite weighted expectation; entries are support outcomes with mass.
def E {A : Type} (d : List (A × Rat)) (f : A → Rat) : Rat :=
  sumF (fun z => z.2 * f z.1) d

private theorem sumF_congr {A : Type} (xs : List A) (f g : A → Rat)
    (h : ∀ x, x ∈ xs → f x = g x) : sumF f xs = sumF g xs := by
  unfold sumF
  congr 1
  exact map_congr_mem xs f g h

private theorem sumF_add {A : Type} (xs : List A) (f g : A → Rat) :
    sumF (fun x => f x + g x) xs = sumF f xs + sumF g xs := by
  induction xs with
  | nil => simp [sumF] <;> grind
  | cons x xs ih =>
    simp only [sumF, List.map_cons, List.sum_cons] at *
    rw [ih]
    grind

private theorem sumF_scale {A : Type} (xs : List A) (f : A → Rat) (c : Rat) :
    sumF (fun x => c * f x) xs = c * sumF f xs := by
  induction xs with
  | nil => simp [sumF]
  | cons x xs ih =>
    simp only [sumF, List.map_cons, List.sum_cons] at *
    rw [ih]
    grind

private theorem E_congr {A : Type} (d : List (A × Rat)) (f g : A → Rat)
    (h : ∀ x, f x = g x) : E d f = E d g := by
  apply sumF_congr
  intro x _
  rw [h]

private theorem E_add {A : Type} (d : List (A × Rat)) (f g : A → Rat) :
    E d (fun x => f x + g x) = E d f + E d g := by
  unfold E
  rw [←sumF_add]
  apply sumF_congr
  intro z _
  grind

private theorem E_scale {A : Type} (d : List (A × Rat)) (f : A → Rat) (c : Rat) :
    E d (fun x => c*f x) = c*E d f := by
  unfold E
  rw [←sumF_scale]
  apply sumF_congr
  intro z _
  grind

private theorem E_const {A : Type} (d : List (A × Rat)) (h : E d (fun _ => 1) = 1) (c : Rat) :
    E d (fun _ => c) = c := by
  have hh := E_scale d (fun _ => 1) c
  simpa [h] using hh

private theorem E_sub {A : Type} (d : List (A × Rat)) (f g : A → Rat) :
    E d (fun x => f x - g x) = E d f - E d g := by
  have h := E_add d f (fun x => (-1 : Rat)*g x)
  rw [E_scale] at h
  simp only [Rat.neg_mul, Rat.one_mul, ←Rat.sub_eq_add_neg] at h
  exact h

-- Repeated nested finite sums: distribution of n independent samples.
def En {A : Type} (d : List (A × Rat)) : (n : Nat) → (List A → Rat) → Rat
  | 0, f => f []
  | n+1, f => E d (fun x => En d n (fun xs => f (x::xs)))

private theorem En_congr {A : Type} (d : List (A × Rat)) (n : Nat)
    (f g : List A → Rat) (h : ∀ xs, xs.length = n → f xs = g xs) :
    En d n f = En d n g := by
  induction n generalizing f g with
  | zero => exact h [] rfl
  | succ n ih =>
    unfold En
    apply E_congr
    intro x
    apply ih
    intro xs hx
    apply h
    simp [hx]

private theorem En_add {A : Type} (d : List (A × Rat)) (n : Nat) (f g : List A → Rat) :
    En d n (fun xs => f xs + g xs) = En d n f + En d n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    unfold En
    rw [←E_add]
    apply E_congr
    intro x
    exact ih (fun xs => f (x::xs)) (fun xs => g (x::xs))

private theorem En_scale {A : Type} (d : List (A × Rat)) (n : Nat) (f : List A → Rat) (c : Rat) :
    En d n (fun xs => c*f xs) = c*En d n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih =>
    unfold En
    rw [←E_scale]
    apply E_congr
    intro x
    exact ih (fun xs => f (x::xs))

private theorem En_const {A : Type} (d : List (A × Rat)) (h : E d (fun _ => 1) = 1) (n : Nat) (c : Rat) :
    En d n (fun _ => c) = c := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold En
    have he : E d (fun _ => En d n (fun _ => c)) = E d (fun _ => c) := by rw [ih]
    rw [he, E_const d h]

private theorem En_sub {A : Type} (d : List (A × Rat)) (n : Nat) (f g : List A → Rat) :
    En d n (fun xs => f xs-g xs) = En d n f - En d n g := by
  have h := En_add d n f (fun xs => (-1 : Rat)*g xs)
  rw [En_scale] at h
  simp only [Rat.neg_mul, Rat.one_mul, ←Rat.sub_eq_add_neg] at h
  exact h

theorem independent_product {A : Type} (d : List (A × Rat)) (n : Nat)
    (score : A → Rat) (baseline : List A → Rat) :
    E d (fun a => En d n (fun peers => score a * baseline peers)) =
      E d score * En d n baseline := by
  have hc : E d (fun a => En d n (fun peers => score a * baseline peers)) =
      E d (fun a => En d n baseline * score a) := by
    apply E_congr
    intro a
    rw [En_scale]
    exact Rat.mul_comm _ _
  rw [hc,E_scale]
  exact Rat.mul_comm _ _

theorem normalized_score_mean_zero {A : Type} (p : List A) (mass deriv score : A → Rat)
    (hscore : ∀ a, mass a * score a = deriv a)
    (hnormDerivative : sumF deriv p = 0) :
    E (p.map fun a => (a,mass a)) score = 0 := by
  have hh : E (p.map fun a => (a,mass a)) score = sumF deriv p := by
    unfold E sumF
    rw [List.map_map]
    congr 1
    exact map_congr_mem p _ _ (fun a _ => hscore a)
  rw [hh, hnormDerivative]

theorem expected_sum {A : Type} (d : List (A × Rat)) (h : E d (fun _ => 1) = 1)
    (n : Nat) (f : A → Rat) :
    En d n (sumF f) = (n : Rat)*E d f := by
  induction n with
  | zero => simp [En, sumF]
  | succ n ih =>
    unfold En
    have hh : E d (fun x => En d n (fun xs => sumF f (x::xs))) =
        E d (fun x => f x + (n : Rat)*E d f) := by
      apply E_congr
      intro x
      have h1 : En d n (fun xs => sumF f (x::xs)) =
          En d n (fun xs => f x + sumF f xs) := by
        apply En_congr
        intro xs _
        rfl
      rw [h1, En_add, En_const d h, ih]
    rw [hh,E_add,E_const d h]
    simp only [Rat.natCast_add, Rat.natCast_ofNat]
    grind

-- Cross moment with centered score, all terms with unequal sample indices cancel.
theorem centered_cross_moment {A : Type} (d : List (A × Rat)) (h : E d (fun _ => 1) = 1)
    (reward score : A → Rat) (hscore : E d score = 0) (n : Nat) :
    En d n (fun xs => sumF reward xs * sumF score xs) =
      (n : Rat) * E d (fun x => reward x * score x) := by
  induction n with
  | zero => simp [En,sumF]
  | succ n ih =>
    unfold En
    let rs := E d (fun x => reward x * score x)
    let rr := E d reward
    have he : E d (fun x => En d n (fun xs => sumF reward (x :: xs) * sumF score (x :: xs))) =
      E d (fun x => reward x * score x + (n : Rat)*rr*score x + (n : Rat)*rs) := by
      apply E_congr
      intro x
      have hei : En d n (fun xs => sumF reward (x::xs)*sumF score (x::xs)) =
        En d n (fun xs => (reward x*score x + reward x*sumF score xs) +
                           (score x*sumF reward xs + sumF reward xs*sumF score xs)) := by
        apply En_congr
        intro xs _
        simp only [sumF,List.map_cons,List.sum_cons]
        grind
      rw [hei, En_add, En_add, En_add, En_const d h, En_scale, En_scale,
          expected_sum d h n score, expected_sum d h n reward, hscore, ih]
      dsimp [rs,rr]
      grind
    rw [he, E_add, E_add, E_const d h, E_scale, hscore]
    simp only [Rat.natCast_add,Rat.natCast_ofNat]
    dsimp [rs]
    grind

def groupGradient {A : Type} (reward score : A → Rat) (xs : List A) : Rat :=
   sumF (fun x => advantage (xs.map reward) (reward x) * score x) xs / (xs.length : Rat)

theorem group_gradient_formula {A : Type} (reward score : A → Rat) (xs : List A) :
    groupGradient reward score xs =
      (((xs.length : Rat) * sumF (fun x => reward x * score x) xs -
           sumF reward xs * sumF score xs) /
        ((xs.length : Rat)-1)) / (xs.length : Rat) := by
  unfold groupGradient
  simp only [advantage,List.length_map]
  change sumF (fun x => (((xs.length : Rat)*reward x - sumF reward xs)/((xs.length : Rat)-1))*score x) xs / (xs.length : Rat) = _
  have hv : sumF (fun x => (((xs.length : Rat)*reward x - sumF reward xs)/((xs.length : Rat)-1))*score x) xs =
      (((xs.length : Rat)*sumF (fun x => reward x * score x) xs - sumF reward xs * sumF score xs)/((xs.length : Rat)-1)) := by
    have hx : ∀ x : A, (((xs.length : Rat)*reward x - sumF reward xs)/((xs.length : Rat)-1))*score x =
      ((xs.length : Rat)/((xs.length : Rat)-1))*(reward x*score x) +
        (-sumF reward xs/((xs.length : Rat)-1))*score x := by
      intro x
      grind
    have hy := sumF_congr xs _ _ (fun x _ => hx x)
    rw [hy,sumF_add,sumF_scale,sumF_scale]
    grind
  rw [hv]

theorem group_gradient_unbiased {A : Type} (d : List (A × Rat)) (h : E d (fun _ => 1) = 1)
    (reward score : A → Rat) (hscore : E d score = 0) (n : Nat) (hn : 2 ≤ n) :
    En d n (groupGradient reward score) = E d (fun a => reward a * score a) := by
  have hf : En d n (groupGradient reward score) =
      En d n (fun xs =>
        (((n : Rat)*sumF (fun a => reward a*score a) xs - sumF reward xs*sumF score xs)/((n : Rat)-1))/(n : Rat)) := by
    apply En_congr
    intro xs hl
    rw [group_gradient_formula,hl]
  rw [hf]
  have he : En d n (fun xs =>
        (((n : Rat)*sumF (fun a => reward a*score a) xs - sumF reward xs*sumF score xs)/((n : Rat)-1))/(n : Rat)) =
    En d n (fun xs => (1/(n : Rat))*(1/((n : Rat)-1)) *
        ((n : Rat)*sumF (fun a => reward a*score a) xs - sumF reward xs*sumF score xs)) := by
      apply En_congr
      intro xs _
      grind
  rw [he,En_scale,En_sub,En_scale,expected_sum d h,centered_cross_moment d h reward score hscore]
  have hn0 : (n : Rat) ≠ 0 := fun hz => (show n ≠ 0 by omega) (Rat.natCast_eq_zero_iff.mp hz)
  have hn1 := divisor_ne_zero hn
  grind

-- Exact two-action witnesses for importance truncation / sample-selection bias.
def newMass (a : Bool) : Rat := if a then 3/4 else 1/4
def oldMass (a : Bool) : Rat := if a then 1/4 else 3/4
def payoff (a : Bool) : Rat := if a then 1 else 0
def scoreExample (a : Bool) : Rat := if a then 1 else -3
def oldDist : List (Bool × Rat) := [(false,oldMass false),(true,oldMass true)]
def newDist : List (Bool × Rat) := [(false,newMass false),(true,newMass true)]
def target : Rat := E newDist (fun a => payoff a * scoreExample a)
def ordinaryIS : Rat := E oldDist (fun a => newMass a / oldMass a * (payoff a * scoreExample a))
def clippedIS : Rat := E oldDist (fun a => min 2 (newMass a / oldMass a) * (payoff a * scoreExample a))

theorem exact_two_action_is : target = 3/4 ∧ ordinaryIS = target := by decide +kernel
theorem clipped_two_action_bias : clippedIS = 1/2 ∧ clippedIS ≠ target := by decide +kernel

def equalMassDist : List (Bool × Rat) := [(false,1/2),(true,1/2)]
theorem clipping_not_always_biased :
    E equalMassDist (fun a => payoff a) =
      E equalMassDist (fun a => min 2 ((1/2 : Rat)/(1/2))*payoff a) := by decide +kernel

def binaryScore (a : Bool) : Rat := if a then 1 else -1
def contrast (xs : List Bool) : Bool := xs.contains true && xs.contains false
def filtWeight (xs : List Bool) : Rat := if contrast xs then 1 else 0
def filtered : Rat := En equalMassDist 2 (fun xs => filtWeight xs * groupGradient payoff binaryScore xs) /
                          En equalMassDist 2 filtWeight

theorem two_draw_low_range_filter_bias :
    En equalMassDist 2 filtWeight = 1/2 ∧
    En equalMassDist 2 (groupGradient payoff binaryScore) = 1/2 ∧ filtered = 1 ∧
    filtered ≠ En equalMassDist 2 (groupGradient payoff binaryScore) := by decide +kernel

theorem no_filter_no_bias :
    En equalMassDist 2 (fun xs => 1 * groupGradient payoff binaryScore xs) /
      En equalMassDist 2 (fun _ => 1) =
      E equalMassDist (fun a => payoff a * binaryScore a) := by decide +kernel

-- The retention predicate below exactly tests a positive reward range via
-- existence of a strictly different pair. All rewards are 0 or 1, so it
-- equals the >= 0.08 test from VisionCoder B.3 for this witness.
def rewardRangeKeep {A : Type} (reward : A → Rat) (xs : List A) : Bool :=
  xs.any fun x => xs.any fun y => decide (reward x < reward y)

theorem binary_filter_is_reward_range_two (x y : Bool) :
    contrast [x,y] = rewardRangeKeep payoff [x,y] := by
  cases x <;> cases y <;> decide +kernel

def triDist : List (Nat × Rat) := [(0,1/3),(1,1/3),(2,1/3)]
def triReward (x : Nat) : Rat := if x=0 then 0 else 1
def triScore (x : Nat) : Rat := if x=0 then 0 else if x=1 then 1 else -1
def triKeep (xs : List Nat) : Rat := if rewardRangeKeep triReward xs then 1 else 0

theorem low_range_filter_not_always_bias :
    E triDist triScore = 0 ∧
    En triDist 2 triKeep = 4/9 ∧
    E triDist (fun x => triReward x * triScore x) = 0 ∧
    En triDist 2 (fun xs => triKeep xs * groupGradient triReward triScore xs) /
      En triDist 2 triKeep = 0 := by decide +kernel

end RLOOFinite
