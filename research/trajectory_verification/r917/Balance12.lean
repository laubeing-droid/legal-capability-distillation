import Init

namespace Balance12

-- Nonnegative integer minor units. Selection of the branch is external.
inductive Rounding where
  | down | nearest

def fifth (r : Rounding) (m : Nat) : Nat :=
  match r with
  | .down => m / 5
  | .nearest => (m+2) / 5

theorem fifthError (m : Nat) :
    5 * fifth .down m ≤ m ∧ m < 5 * fifth .down m + 5 ∧
    5 * fifth .nearest m ≤ m+2 ∧ m ≤ 5 * fifth .nearest m + 2 ∧
    (fifth .nearest m = fifth .down m + 1 ↔ 3 ≤ m % 5) := by
  simp only [fifth]
  omega

def portions (u v : Nat) := (min u v, v - min u v)
def retype (k u v : Nat) := k * (portions u v).1 + (portions u v).2

theorem branches (u v : Nat) :
    (portions u v).1 + (portions u v).2 = v ∧ (portions u v).1 ≤ u ∧
    retype 0 u v = v-u ∧ retype 1 u v = v ∧ retype 2 u v = v + min u v := by
  simp only [retype,portions]
  omega

theorem strictBetween (k u v : Nat) (hk : 2 ≤ k) (hv : u < v) :
    k*u < retype k u v ∧ retype k u v < k*v := by
  have lower := Nat.mul_le_mul_right (v-u) hk
  have eq : k*u + k*(v-u) = k*v := by rw [← Nat.mul_add]; congr 1; omega
  simp only [retype,portions,Nat.min_eq_left (Nat.le_of_lt hv)]
  omega

inductive Pattern where
  | linear | discard | reclass | conditional
  deriving DecidableEq

def applyPattern (m : Pattern) (k u v : Nat) (active : Bool) :=
  match m with
  | .linear => k*v
  | .discard => k * min u v
  | .reclass => retype k u v
  | .conditional => if active then retype k u v else k*v

def probes (k u v : Nat) (m : Pattern) :=
  (applyPattern m k u v true, applyPattern m k u v false)

theorem twoProbes (k u v : Nat) (hk : 2 ≤ k) (hv : u < v) (a b : Pattern) :
    probes k u v a = probes k u v b ↔ a = b := by
  obtain ⟨lo,hi⟩ := strictBetween k u v hk hv
  cases a <;> cases b <;>
    simp [probes,applyPattern,Nat.min_eq_left (Nat.le_of_lt hv)] <;> omega

theorem singleCollision (k u v : Nat) (active : Bool) :
    ∃ a b : Pattern, a ≠ b ∧ applyPattern a k u v active = applyPattern b k u v active := by
  cases active
  · exact ⟨.linear,.conditional,by decide,rfl⟩
  · exact ⟨.reclass,.conditional,by decide,rfl⟩

inductive Cap where
  | none | always | gated
  deriving DecidableEq

def cap (mode : Cap) (u v : Nat) (g : Bool) :=
  match mode with
  | .none => v
  | .always => min u v
  | .gated => if g then min u v else v

def keepFloor (baseline proposed : Nat) (authorized : Bool) :=
  if authorized then max baseline proposed else baseline

theorem unitClasses (u v : Nat) (over : u < v) (a b : Cap) :
    probes 1 u v .linear = probes 1 u v .reclass ∧
    ((cap a u v true,cap a u v false) = (cap b u v true,cap b u v false) ↔ a = b) := by
  constructor
  · have h := (branches u v).2.2.2.1
    simp [probes,applyPattern,h]
  · cases a <;> cases b <;> simp [cap,Nat.min_eq_left (Nat.le_of_lt over)] <;> omega

theorem examples :
    probes 2 20 35 .conditional = (55,70) ∧ retype 0 20 35 = 15 ∧
    retype 2 (fifth .down 103) 35 = 55 ∧ retype 2 (fifth .nearest 103) 35 = 56 ∧
    8 * cap .gated 12 16 false = 128 ∧ 8 * cap .always 12 16 false = 96 ∧
    keepFloor 12 8 true = 12 ∧ keepFloor 12 16 false = 12 := by
  decide

-- The execution is for one debt after allocation to that debt.
structure Account where
  principal : Nat
  interest : Nat
  delay : Nat
  fees : Nat
  excess : Nat
  deriving DecidableEq

def debt (s : Account) := s.principal + s.interest + s.delay + s.fees

inductive Rank where
  | interestFirst | principalFirst
  deriving DecidableEq

def pay (r : Rank) (a : Nat) (s : Account) : Account :=
  match r with
  | .interestFirst =>
    let b := a - s.fees
    let c := b - s.interest
    let d := c - s.delay
    ⟨s.principal - d, s.interest - b, s.delay - c, s.fees - a, s.excess + (d-s.principal)⟩
  | .principalFirst =>
    let b := a - s.principal
    let c := b - s.interest
    let d := c - s.delay
    ⟨s.principal - a, s.interest - b, s.delay - c, s.fees - d, s.excess + (d-s.fees)⟩

theorem waterfall (r : Rank) (a : Nat) (s : Account) :
    debt (pay r a s) = debt s - a ∧
    (pay r a s).excess = s.excess + (a - debt s) ∧
    debt s + (pay r a s).excess = debt (pay r a s) + a + s.excess := by
  cases r <;> simp only [debt,pay] <;> omega

-- Per-period integer ticks; rate numerators may include the elapsed days.
structure Rate where
  numerator : Nat
  denominator : Nat
  nonzero : 0 < denominator

def fee (r : Rate) (base : Nat) := r.numerator * base / r.denominator

def accrue (gen late : Rate) (enabled : Bool) (s : Account) : Account :=
  {s with interest := s.interest + (if enabled then fee gen s.principal else 0),
          delay := s.delay + fee late s.principal}

theorem insulated (g l : Rate) (b : Bool) (s : Account) (i : Nat) :
    (accrue g l b {s with interest := i}).delay = s.delay + fee l s.principal ∧
    (accrue g l false s).interest = s.interest ∧
    debt (accrue g l b s) = debt s + (if b then fee g s.principal else 0) +
      fee l s.principal := by
  simp [debt,accrue]
  omega

inductive Event where
  | transfer (r : Rank) (amount : Nat)
  | assessment (cost : Nat)
  | period (gen late : Rate) (enabled : Bool)

def act (s : Account) : Event → Account
  | .transfer r a => pay r a s
  | .assessment f => {s with fees := s.fees + f}
  | .period g l b => accrue g l b s

def run (s : Account) (xs : List Event) := xs.foldl act s

theorem concatenation (s : Account) (xs ys : List Event) :
    run s (xs ++ ys) = run (run s xs) ys := by
  exact List.foldl_append

def cash : List Event → Nat
  | [] => 0
  | .transfer _ a :: xs => a + cash xs
  | .assessment _ :: xs => cash xs
  | .period .. :: xs => cash xs

def earned (s : Account) : List Event → Nat
  | [] => 0
  | .transfer r a :: xs => earned (pay r a s) xs
  | .assessment f :: xs => f + earned {s with fees := s.fees + f} xs
  | .period g l b :: xs =>
      (if b then fee g s.principal else 0) + fee l s.principal + earned (accrue g l b s) xs

theorem pathConservation (s : Account) (xs : List Event) :
    debt s + earned s xs + (run s xs).excess =
      debt (run s xs) + cash xs + s.excess := by
  induction xs generalizing s with
  | nil => simp [run,earned,cash]
  | cons x xs ih =>
    cases x with
    | transfer r a =>
      have h := (waterfall r a s).2.2
      have k := ih (pay r a s)
      simp only [earned,cash,run,List.foldl_cons,act] at k ⊢
      omega
    | assessment f =>
      have k := ih {s with fees := s.fees + f}
      simp only [earned,cash,run,List.foldl_cons,act,debt] at k ⊢
      omega
    | period g l b =>
      have h := (insulated g l b s 0).2.2
      have k := ih (accrue g l b s)
      simp only [earned,cash,run,List.foldl_cons,act,accrue] at k h ⊢
      omega

-- One intervening payment. Interest i is already posted. Keep the second
-- period exact by reporting the answer in 1/denominator units.
def interim (r : Rank) (p i a : Nat) : Account := pay r a ⟨p,i,0,0,0⟩

def released (r : Rank) (p i a : Nat) :=
  match r with
  | .interestFirst => min p (a-i)
  | .principalFirst => min p a

def due (k : Rate) (r : Rank) (p i a : Nat) :=
  k.denominator * debt (interim r p i a) + k.numerator * (interim r p i a).principal
def surplus (k : Rate) (p i a : Nat) := k.denominator * (a-(p+i))

def booked (k : Rate) (r : Rank) (p i a : Nat) : Int :=
  (due k r p i a : Int) - surplus k p i a

def deferred (k : Rate) (p i a : Nat) : Int :=
  (k.denominator * (p+i) + k.numerator*p : Nat) - (k.denominator*a : Int)

theorem paymentBase (r : Rank) (p i a : Nat) :
    (interim r p i a).principal + released r p i a = p ∧
    debt (interim r p i a) = (p+i)-a ∧ (interim r p i a).excess = a-(p+i) := by
  have h := waterfall r a ⟨p,i,0,0,0⟩
  refine ⟨?_,h.1,?_⟩
  · cases r <;> simp [interim,pay,released] <;> omega
  · simpa [interim,debt] using h.2.1

theorem clippedBias (k : Rate) (r : Rank) (p i a : Nat) :
    deferred k p i a - booked k r p i a = (k.numerator * released r p i a : Nat) := by
  obtain ⟨cut,d,_⟩ := paymentBase r p i a
  have h := congrArg (k.numerator * ·) cut
  dsimp only at h
  rw [Nat.mul_add] at h
  have total : p+i + (a-(p+i)) = (p+i)-a + a := by omega
  have scaler := congrArg (k.denominator * ·) total
  dsimp only at scaler
  rw [Nat.mul_add _ (p+i), Nat.mul_add _ (p+i-a)] at scaler
  unfold deferred booked due surplus
  rw [d]
  omega

private theorem productPos (a b : Nat) : 0 < a*b ↔ 0 < a ∧ 0 < b := by
  constructor
  · intro h
    have n : a*b ≠ 0 := by omega
    rw [Ne, Nat.mul_eq_zero] at n
    omega
  · exact fun h => Nat.mul_pos h.1 h.2

theorem noOverpayment (k : Rate) (p i a : Nat) (limit : a ≤ p+i) :
    deferred k p i a - due k .interestFirst p i a = (k.numerator * (a-i) : Nat) ∧
    (due k .interestFirst p i a < deferred k p i a ↔ 0 < k.numerator ∧ i < a) := by
  have h := clippedBias k .interestFirst p i a
  simp only [booked,surplus,Nat.sub_eq_zero_of_le limit,Nat.mul_zero,Int.natCast_zero,
    Int.sub_zero,released,Nat.min_eq_right (show a-i ≤ p by omega)] at h
  have nz : 0 < k.numerator * (a-i) ↔ 0 < k.numerator ∧ i < a := by
    rw [productPos]; omega
  exact ⟨h,by omega⟩

theorem debitOnly (k : Rate) (r : Rank) (p i a : Nat) :
    max 0 (deferred k p i a) - due k r p i a =
      max 0 ((k.numerator * released r p i a : Nat) - (surplus k p i a : Int)) := by
  have h := clippedBias k r p i a
  unfold booked at h
  by_cases g : a ≤ p+i
  · have z : surplus k p i a = 0 := by simp [surplus,Nat.sub_eq_zero_of_le g]
    omega
  · have b := (paymentBase r p i a).1
    have e : released r p i a = p := by cases r <;> simp only [released] <;> omega
    have z : due k r p i a = 0 := by
      have t : (interim r p i a).principal = 0 := by omega
      rw [due, (paymentBase r p i a).2.1,t,Nat.sub_eq_zero_of_le (by omega)]
      simp
    omega

theorem orderGap (k : Rate) (p i a : Nat) :
    due k .interestFirst p i a = due k .principalFirst p i a +
      k.numerator * (min p a - min p (a-i)) ∧
    (due k .principalFirst p i a < due k .interestFirst p i a ↔
      0 < k.numerator ∧ 0 < p ∧ 0 < i ∧ 0 < a ∧ a < p+i) := by
  have x := clippedBias k .interestFirst p i a
  have y := clippedBias k .principalFirst p i a
  simp only [booked,released] at x y
  have h : 0 < k.numerator * (min p a - min p (a-i)) ↔
      0 < k.numerator ∧ 0 < p ∧ 0 < i ∧ 0 < a ∧ a < p+i := by
    rw [productPos]
    omega
  rw [Nat.mul_sub] at h ⊢
  have le := Nat.mul_le_mul_left k.numerator (show min p (a-i) ≤ min p a by omega)
  omega

def tenth : Rate := ⟨1,10,by decide⟩
def zero : Rate := ⟨0,1,by decide⟩

theorem overpaymentCounterexample :
    let r := Rank.interestFirst
    deferred tenth 100 10 200 = -800 ∧ due tenth r 100 10 200 = 0 ∧
    surplus tenth 100 10 200 = 900 ∧ booked tenth r 100 10 200 = -900 ∧
    deferred tenth 100 10 200 - due tenth r 100 10 200 ≠
      (tenth.numerator * released r 100 10 200 : Nat) := by
  decide

theorem orderWitness :
    let s : Account := ⟨1000,0,0,0,0⟩
    let t := Event.period tenth zero true
    let p := Event.transfer .interestFirst 600
    debt (run s [t,t,p]) = 600 ∧ debt (run s [t,p,t]) = 550 ∧
    debt (run s [t,.transfer .principalFirst 600,t]) = 540 ∧
    fee tenth 1 = 0 ∧ fee tenth 9 = 0 ∧ fee tenth (1+9) = 1 ∧
    debt (run ⟨1,1,0,0,0⟩ [.transfer .interestFirst 1,t]) =
      debt (run ⟨1,1,0,0,0⟩ [.transfer .principalFirst 1,t]) := by
  decide

theorem nonnegativeBounds (k : Rate) (r : Rank) (p i a : Nat) :
    max 0 (booked k r p i a) = due k r p i a ∧
    0 ≤ max 0 (deferred k p i a) - due k r p i a ∧
    max 0 (deferred k p i a) - due k r p i a ≤
      (k.numerator * released r p i a : Nat) := by
  have h := debitOnly k r p i a
  constructor
  · unfold booked
    by_cases g : a ≤ p+i
    · have z : surplus k p i a = 0 := by simp [surplus,Nat.sub_eq_zero_of_le g]
      omega
    · have b := paymentBase r p i a
      have d : debt (interim r p i a) = 0 := by omega
      have t : (interim r p i a).principal = 0 := by unfold debt at d; omega
      simp [due,d,t]
      omega
  · omega

theorem strictDebit (k : Rate) (p i a : Nat) :
    (due k .interestFirst p i a : Int) < max 0 (deferred k p i a) ↔
      0 < k.numerator ∧ i < a ∧ 0 < deferred k p i a := by
  have h := debitOnly k .interestFirst p i a
  have nz : 0 < k.numerator * released .interestFirst p i a ↔
      0 < k.numerator ∧ 0 < p ∧ i < a := by
    rw [productPos]
    simp only [released]
    omega
  by_cases g : a ≤ p+i
  · have z : surplus k p i a = 0 := by simp [surplus,Nat.sub_eq_zero_of_le g]
    omega
  · have b := paymentBase .interestFirst p i a
    have d : debt (interim .interestFirst p i a) = 0 := by omega
    have t : (interim .interestFirst p i a).principal = 0 := by unfold debt at d; omega
    have q : due k .interestFirst p i a = 0 := by simp [due,d,t]
    omega

theorem zeroRateCounterexample :
    10 < (15:Nat) ∧ 0 < deferred zero 100 10 15 ∧
    (due zero .interestFirst 100 10 15 : Int) = max 0 (deferred zero 100 10 15) := by
  decide


-- Subject caps and assets have been checked externally. Every shared
-- limit and every recurring obligor must be assigned the same pool key.
structure Slice where
  cap : Nat
  asset : Nat
  pools : List Nat
  deriving DecidableEq

structure Budget where
  left : Nat
  room : Nat → Nat

def limit (x : Slice) := min x.cap x.asset

def meet (f : Nat → Nat) (k : Nat) : List Nat → Nat
  | [] => k
  | i::is => min (f i) (meet f k is)

def draw (s : Budget) (x : Slice) :=
  meet s.room (min s.left (limit x)) x.pools

def nextBudget (s : Budget) (x : Slice) : Budget :=
  let y := draw s x
  ⟨s.left - y, fun i => if i ∈ x.pools then s.room i-y else s.room i⟩

private theorem meetSpec (f : Nat → Nat) (k : Nat) (is : List Nat) :
    meet f k is ≤ k ∧ ∀ i ∈ is, meet f k is ≤ f i := by
  induction is with
  | nil => simp [meet]
  | cons i is ih =>
    rw [meet]
    constructor
    · omega
    · intro j hj
      rcases List.mem_cons.mp hj with e|mem
      · subst j; omega
      · have h := ih.2 j mem
        omega

theorem drawBounds (s : Budget) (x : Slice) :
    draw s x ≤ s.left ∧ draw s x ≤ x.cap ∧ draw s x ≤ x.asset ∧
    ∀ i ∈ x.pools, draw s x ≤ s.room i := by
  have h := meetSpec s.room (min s.left (limit x)) x.pools
  simp only [draw]
  unfold limit at *
  exact ⟨by omega, by omega, by omega, h.2⟩

structure Allocation where
  budget : Budget
  allocated : List (Slice × Nat)

def settle (s : Budget) : List Slice → Allocation
  | [] => ⟨s,[]⟩
  | x :: xs =>
    let out := settle (nextBudget s x) xs
    ⟨out.budget, (x,draw s x) :: out.allocated⟩

def used (i : Nat) : List (Slice × Nat) → Nat
  | [] => 0
  | (x,a)::ys => (if i ∈ x.pools then a else 0) + used i ys

def collected (s : Budget) (xs : List Slice) :=
  ((settle s xs).allocated.map Prod.snd).sum

theorem allLimits (s : Budget) (xs : List Slice) :
    collected s xs + (settle s xs).budget.left = s.left ∧
    (∀ i, used i (settle s xs).allocated + (settle s xs).budget.room i = s.room i) ∧
    (settle s xs).allocated.map Prod.fst = xs ∧
    ∀ x a, (x,a) ∈ (settle s xs).allocated → a ≤ x.cap ∧ a ≤ x.asset := by
  induction xs generalizing s with
  | nil => simp [settle,collected,used]
  | cons x xs ih =>
    obtain ⟨l,u,ids,bd⟩ := ih (nextBudget s x)
    obtain ⟨total,cap,asset,pool⟩ := drawBounds s x
    refine ⟨?_,?_,?_,?_⟩
    · have h : (nextBudget s x).left = s.left - draw s x := rfl
      simp only [collected,settle,List.map_cons,List.sum_cons] at l ⊢
      omega
    · intro i
      have h := u i
      have e : (nextBudget s x).room i =
          if i ∈ x.pools then s.room i - draw s x else s.room i := rfl
      simp only [settle,used]
      by_cases member : i ∈ x.pools
      · have b := pool i member
        rw [if_pos member] at e ⊢
        omega
      · rw [if_neg member] at e ⊢
        omega
    · simp only [settle,List.map_cons,ids]
    · intro y b hb
      rcases List.mem_cons.mp hb with eq|mem
      · cases eq
        exact ⟨cap,asset⟩
      · exact bd _ _ mem

theorem noShared (s : Budget) (xs : List Slice) (separate : ∀ x ∈ xs, x.pools = []) :
    collected s xs = min s.left (xs.map limit).sum := by
  induction xs generalizing s with
  | nil => simp [settle,collected]
  | cons x xs ih =>
    have sub := ih (nextBudget s x) (fun y hy => separate y (List.mem_cons_of_mem _ hy))
    have h : draw s x = min s.left (limit x) := by
      simp [draw,separate x (by simp),meet]
    have b : (nextBudget s x).left = s.left - draw s x := rfl
    simp only [collected,settle,List.map_cons,List.sum_cons] at sub ⊢
    omega

-- A withheld phase produces no actual charge. Keep pending caps in scope.
def phase (s : Budget) (first second : List Slice) (cleared : Bool) :=
  if cleared then some (settle (settle s first).budget second) else none

theorem tierLimits (s : Budget) (first second : List Slice) :
    phase s first second false = none ∧
    ∀ out, phase s first second true = some out →
      collected s first + (out.allocated.map Prod.snd).sum + out.budget.left = s.left ∧
      (∀ i, used i (settle s first).allocated + used i out.allocated +
        out.budget.room i = s.room i) ∧
      (collected s first = s.left → (out.allocated.map Prod.snd).sum = 0) := by
  refine ⟨rfl,?_⟩
  intro out h
  have e := Option.some.inj h
  subst out
  have a := allLimits s first
  have b := allLimits (settle s first).budget second
  simp only [collected] at a b ⊢
  refine ⟨by omega,?_,by omega⟩
  intro i
  have x := a.2.1 i
  have y := b.2.1 i
  omega

theorem sharedCounterexamples :
    let s : Budget := ⟨100,fun _ => 60⟩
    let x : Slice := ⟨60,60,[0]⟩
    let a : Budget := ⟨2,fun _ => 1⟩
    let both : Slice := ⟨1,1,[0,1]⟩
    let l : Slice := ⟨1,1,[0]⟩
    let r : Slice := ⟨1,1,[1]⟩
    collected s [x] + collected (settle s [x]).budget [x] = 60 ∧
    min 100 (collected s [x] + collected s [x]) = 100 ∧
    collected a [both,l,r] = 1 ∧ collected a [l,r,both] = 2 ∧
    collected s [⟨100,70,[]⟩,⟨60,60,[]⟩,⟨80,80,[]⟩] = 100 ∧
    ((settle s [⟨100,70,[]⟩,⟨60,60,[]⟩,⟨80,80,[]⟩]).allocated.map Prod.snd) = [70,30,0] := by
  decide +kernel

-- The requested observable is the maximum admissible amount for the
-- second party, not just the amount selected by one execution policy.
inductive Tier where
  | share | joint | supplemental
  deriving DecidableEq

def maximumSecond (mode : Tier) (p cut a b : Nat) :=
  match mode with
  | .share => min p (min cut b)
  | .joint => min p b
  | .supplemental => min (p - min p a) b

def feasible (mode : Tier) (p cut a b x y : Nat) : Prop :=
  x ≤ a ∧ y ≤ b ∧ x+y ≤ p ∧
  match mode with
  | .share => x ≤ p-cut ∧ y ≤ cut
  | .joint => True
  | .supplemental => x = min p a

theorem exactMaximum (mode : Tier) (p cut a b : Nat) :
    (∀ x y, feasible mode p cut a b x y → y ≤ maximumSecond mode p cut a b) ∧
    ∃ x, feasible mode p cut a b x (maximumSecond mode p cut a b) := by
  cases mode <;> simp only [maximumSecond,feasible] <;> constructor
  · intros; omega
  · exact ⟨0,by omega⟩
  · intros; omega
  · exact ⟨0,by simp; omega⟩
  · intros; omega
  · exact ⟨min p a,by omega⟩

def firstPaid (p a b : Nat) := min (p - min p a) b

theorem maximumProbe (u v : Tier) :
    (maximumSecond u 100 50 100 100 = maximumSecond v 100 50 100 100 ↔ u = v) ∧
    maximumSecond .joint 100 50 20 100 = 100 ∧
    maximumSecond .supplemental 100 50 20 100 = 80 := by
  cases u <;> cases v <;> decide

theorem selectedCollision (p a b : Nat) :
    min p a + firstPaid p a b ≤ p ∧
    firstPaid p a b ≤ maximumSecond .joint p 0 a b ∧
    firstPaid p a b = maximumSecond .supplemental p 0 a b := by
  simp only [firstPaid,maximumSecond]
  exact ⟨by omega,by omega,trivial⟩

end Balance12
