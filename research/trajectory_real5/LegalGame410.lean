import Std
import PartialRegretBounds

namespace LegalGame410
-- Finite search over a nonempty list; keeps a concrete attaining witness.
def pickMax {A : Type} (v : A → Int) (a : A) : List A → A
  | [] => a
  | b::bs => pickMax v (if v a ≤ v b then b else a) bs

theorem pick_max_member {A : Type} (v : A→Int) (a : A) (xs : List A) :
    pickMax v a xs ∈ a::xs := by
  induction xs generalizing a with
  | nil => simp [pickMax]
  | cons b bs ih =>
    simp only [pickMax]
    split
    · exact List.mem_cons_of_mem _ (ih b)
    · rcases List.mem_cons.1 (ih a) with he|hm
      · exact List.mem_cons.2 (Or.inl he)
      · exact List.mem_cons.2 (Or.inr (List.mem_cons_of_mem _ hm))

theorem pick_max_upper {A : Type} (v : A→Int) (a x : A) (xs : List A)
    (hx : x ∈ a::xs) : v x ≤ v (pickMax v a xs) := by
  induction xs generalizing a x with
  | nil => simp at hx; simp [pickMax,hx]
  | cons b bs ih =>
    simp only [pickMax]
    split
    next h =>
      rcases List.mem_cons.1 hx with rfl | hb
      · exact Int.le_trans h (ih b b (List.mem_cons_self))
      · exact ih b x hb
    next h =>
      rcases List.mem_cons.1 hx with rfl | hb
      · exact ih _ _ List.mem_cons_self
      · rcases List.mem_cons.1 hb with rfl | ht
        · exact Int.le_trans (Int.le_of_lt (Int.lt_of_not_ge h)) (ih a a List.mem_cons_self)
        · exact ih a x (List.mem_cons_of_mem _ ht)

-- Every stage's legal remedy is an independently supplied action; asset and procedural
-- transitions, stage-specific outside options, and payoffs all depend on current state.
structure Bargain (S A P : Type) where
  mover : Nat → S → P
  remedy : Nat → S → A
  menu : Nat → S → List A
  remedyLegal : Nat → S → Bool
  legal : Nat → S → A → Bool
  admissibleRemedy : ∀ n s, remedyLegal n s = true ∧ legal n s (remedy n s) = true
  transition : Nat → S → A → S
  reward : Nat → S → A → P → Int
  outside : S → P → Int

def menuOf {S A P} (g : Bargain S A P) (n : Nat) (s : S) : List A :=
  g.remedy n s :: (g.menu n s).filter (g.legal n s)

theorem mandatory_remedy_retained {S A P} (g : Bargain S A P) (n : Nat) (s : S) :
    g.remedy n s ∈ menuOf g n s := by simp [menuOf]

theorem menu_legal {S A P} (g : Bargain S A P) (n : Nat) (s : S) (a : A)
    (ha : a∈menuOf g n s) : g.legal n s a = true := by
  rcases List.mem_cons.1 ha with rfl|hx
  · exact (g.admissibleRemedy n s).2
  · exact (List.mem_filter.1 hx).2

abbrev Policy (S A : Type) := Nat → S → A

def payout {S A P} (g : Bargain S A P) (π : Policy S A) (p : P) : Nat → S → Int
  | 0,s => g.outside s p
  | n+1,s =>
    let a := π n s
    g.reward n s a p + payout g π p n (g.transition n s a)

-- Build all earlier continuation values first, then pick the current mover's
-- best action in the legal menu. A stage-neutral fallback is never evaluated.
def backwardsValues {S A P} (g : Bargain S A P) : Nat → S → P → Int
  | 0,s,p => g.outside s p
  | n+1,s,p =>
    let value := backwardsValues g n
    let score := fun a => g.reward n s a (g.mover n s) +
         value (g.transition n s a) (g.mover n s)
    let a := pickMax score (g.remedy n s) ((g.menu n s).filter (g.legal n s))
    g.reward n s a p + value (g.transition n s a) p

def backward {S A P} (g : Bargain S A P) (n : Nat) (s : S) : A :=
  let score := fun a => g.reward n s a (g.mover n s) +
      backwardsValues g n (g.transition n s a) (g.mover n s)
  pickMax score (g.remedy n s) ((g.menu n s).filter (g.legal n s))

theorem backward_value_exact {S A P} (g : Bargain S A P) (n : Nat) (s : S) (p : P) :
    payout g (backward g) p n s = backwardsValues g n s p := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih => simp only [payout,backwardsValues,←ih]; rfl

def localBest {S A P} (g : Bargain S A P) (π : Policy S A) (n : Nat) (s : S) : Prop :=
  ∀ a∈menuOf g n s,
    g.reward n s a (g.mover n s) + payout g π (g.mover n s) n (g.transition n s a)
    ≤ payout g π (g.mover n s) (n+1) s

def validPolicy {S A P} (g : Bargain S A P) (π : Policy S A) : Prop :=
  ∀ n s, π n s ∈ menuOf g n s

theorem backward_is_legal {S A P} (g : Bargain S A P) : validPolicy g (backward g) := by
  intro n s
  exact pick_max_member _ _ _

theorem backward_local_best {S A P} (g : Bargain S A P) (n : Nat) (s : S) :
    localBest g (backward g) n s := by
  intro a ha
  simp only [backward_value_exact]
  change g.reward n s a (g.mover n s) + backwardsValues g n (g.transition n s a) (g.mover n s)
      ≤ g.reward n s (backward g n s) (g.mover n s) +
        backwardsValues g n (g.transition n s (backward g n s)) (g.mover n s)
  exact pick_max_upper (fun x=>g.reward n s x (g.mover n s)+backwardsValues g n (g.transition n s x) (g.mover n s))
    _ _ _ ha

def deviation {S A P} [DecidableEq P] (g : Bargain S A P)
    (π alt : Policy S A) (p : P) : Policy S A :=
  fun n s => if g.mover n s=p then alt n s else π n s

theorem local_best_no_deviation {S A P} [DecidableEq P] (g : Bargain S A P)
    (π alt : Policy S A) (p : P) (ha : validPolicy g alt)
    (hb : ∀ n s, localBest g π n s) (n : Nat) (s : S) :
    payout g (deviation g π alt p) p n s ≤ payout g π p n s := by
  induction n generalizing s with
  | zero => exact Int.le_refl _
  | succ n ih =>
    by_cases hm : g.mover n s=p
    · have hx := hb n s (alt n s) (ha n s)
      rw [hm] at hx
      simp only [payout,deviation,if_pos hm]
      exact Int.le_trans (Int.add_le_add_left (ih (g.transition n s (alt n s))) _) hx
    · simp only [payout,deviation,if_neg hm]
      exact Int.add_le_add_left (ih (g.transition n s (π n s))) _

theorem payout_same_before {S A P} (g : Bargain S A P) (π σ : Policy S A) (p : P)
    (n : Nat) (s : S) (h : ∀ k<n, ∀ t, π k t=σ k t) :
    payout g π p n s=payout g σ p n s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp only [payout]
    rw [h n (by omega) s,ih _ (fun k hk t => h k (by omega) t)]

theorem no_deviation_local_best {S A P} [DecidableEq S] [DecidableEq P]
    (g : Bargain S A P) (π : Policy S A) (hp : validPolicy g π)
    (h : ∀ alt, validPolicy g alt → ∀ p n s,
       payout g (deviation g π alt p) p n s ≤ payout g π p n s) (n : Nat) (s : S) :
    localBest g π n s := by
  intro a ha
  let alt : Policy S A := fun k t => if k=n ∧ t=s then a else π k t
  have hv : validPolicy g alt := by
    intro k t
    by_cases hh : k=n ∧ t=s
    · obtain ⟨rfl,rfl⟩ := hh
      simpa [alt] using ha
    · simpa [alt,hh] using hp k t
  have he := h alt hv (g.mover n s) (n+1) s
  have hc : ∀ k<n, ∀ t, (deviation g π alt (g.mover n s)) k t=π k t := by
    intro k hk t
    simp [deviation,alt,show k≠n by omega]
  have hd : deviation g π alt (g.mover n s) n s = a := by simp [deviation,alt]
  change g.reward n s (deviation g π alt (g.mover n s) n s) (g.mover n s) +
     payout g (deviation g π alt (g.mover n s)) (g.mover n s) n
       (g.transition n s (deviation g π alt (g.mover n s) n s))
       ≤ payout g π (g.mover n s) (n+1) s at he
  rw [hd,payout_same_before g _ π _ n _ hc] at he
  exact he

-- Legal agreement is not merely privately preferred.
structure Settlement where
  privatelyAcceptable : Bool
  violatesMandatory : Bool
  harmsThirdParty : Bool
  deriving DecidableEq

def lawfulSettlement (x : Settlement) : Bool :=
  x.privatelyAcceptable && !x.violatesMandatory && !x.harmsThirdParty

theorem lawful_acceptance_exact (x : Settlement) :
    lawfulSettlement x=true ↔ x.privatelyAcceptable=true ∧ x.violatesMandatory=false ∧ x.harmsThirdParty=false := by
  cases x; simp [lawfulSettlement,Bool.and_eq_true,and_assoc]

theorem private_agreement_can_be_excluded :
    ∃ x : Settlement, x.privatelyAcceptable=true ∧ lawfulSettlement x=false := by
  exact ⟨⟨true,false,true⟩,rfl,rfl⟩

-- Common legal interpretation and opponent-type scenario is carried through all transitions.
structure ScenarioTree (Θ S A : Type) where
  choose : Nat → S → A
  step : Θ → Nat → S → A → S
  pay : Θ → Nat → S → A → Int
  final : Θ → S → Int

def fixedValue {Θ S A} (g : ScenarioTree Θ S A) (θ : Θ) : Nat → S → Int
  | 0,s => g.final θ s
  | n+1,s =>
    let a := g.choose n s
    g.pay θ n s a + fixedValue g θ n (g.step θ n s a)

def switchingValue {Θ S A} (g : ScenarioTree Θ S A) (terminalθ : Θ) : List Θ → S → Int
  | [],s => g.final terminalθ s
  | θ::ts,s =>
    let n := ts.length
    let a := g.choose n s
    g.pay θ n s a + switchingValue g terminalθ ts (g.step θ n s a)

theorem fixed_is_constant_scenario {Θ S A} (g : ScenarioTree Θ S A) (θ : Θ) (n : Nat) (s : S) :
    fixedValue g θ n s = switchingValue g θ (List.replicate n θ) s := by
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    simp [fixedValue,switchingValue,List.replicate_succ,←ih]

-- Actual enumeration of rectangular paths at arbitrary horizon.
def allPaths {Θ : Type} (choices : List Θ) : Nat → List (List Θ)
  | 0 => [[]]
  | n+1 => choices.flatMap fun θ => (allPaths choices n).map (List.cons θ)

theorem constant_path_enumerated {Θ} (choices : List Θ) (θ : Θ) (h : θ∈choices) (n : Nat) :
    List.replicate n θ ∈ allPaths choices n := by
  induction n with
  | zero => simp [allPaths]
  | succ n ih =>
    simp only [allPaths,List.replicate_succ,List.mem_flatMap,List.mem_map]
    exact ⟨θ,h,_,ih,rfl⟩

def argMin {A : Type} (v : A→Int) (a : A) (xs : List A) := pickMax (fun x => -v x) a xs

theorem argmin_lower {A} (v : A→Int) (a x : A) (xs : List A) (hx : x∈a::xs) :
    v (argMin v a xs) ≤ v x := by
  have hh := pick_max_upper (fun x=> -v x) a x xs hx
  unfold argMin
  change -v x ≤ -(v (pickMax (fun x=> -v x) a xs)) at hh
  omega

theorem robust_common_sharp {Θ S A} (g : ScenarioTree Θ S A) (θ₀ : Θ) (others : List Θ) (n : Nat) (s : S) :
    let score := fun θ => fixedValue g θ n s
    let w := argMin score θ₀ others
    w ∈ θ₀::others ∧ ∀ θ∈θ₀::others, score w≤score θ := by
  dsimp only
  exact ⟨pick_max_member _ _ _,fun θ h => argmin_lower (fun θ=>fixedValue g θ n s) _ _ _ h⟩

-- Every constant scenario occurs among the rectangular candidates. The relaxed
-- robust minimum may be smaller, never larger, than the fixed-scenario one.
theorem rectangular_min_le_common {Θ S A} (g : ScenarioTree Θ S A) (θ₀ : Θ)
    (others : List Θ) (n : Nat) (s : S) :
    let choices := θ₀::others
    let v := fun x : Θ × List Θ => switchingValue g x.1 x.2 s
    let cand := choices.flatMap fun θ => (allPaths choices n).map (Prod.mk θ)
    v (argMin v (θ₀,List.replicate n θ₀) cand) ≤
      fixedValue g (argMin (fun θ=>fixedValue g θ n s) θ₀ others) n s := by
  dsimp only
  let θ := argMin (fun θ=>fixedValue g θ n s) θ₀ others
  have hθ : θ∈θ₀::others := pick_max_member _ _ _
  rw [fixed_is_constant_scenario]
  change (fun x : Θ×List Θ=>switchingValue g x.1 x.2 s) (argMin _ _ _) ≤ (fun x : Θ×List Θ=>switchingValue g x.1 x.2 s) (θ,List.replicate n θ)
  refine argmin_lower (fun x : Θ×List Θ=>switchingValue g x.1 x.2 s) (θ₀,List.replicate n θ₀) (θ,List.replicate n θ)
    ((θ₀::others).flatMap fun t=>(allPaths (θ₀::others) n).map (Prod.mk t)) ?_
  apply List.mem_cons_of_mem
  simp only [List.mem_flatMap,List.mem_map]
  exact ⟨θ,hθ,_,constant_path_enumerated _ _ hθ _,rfl⟩

-- Three genuinely nonzero stage rewards: the law interpretation/opponent type
-- pair is constant, and arbitrary switching can construct an impossible worst case.
def threeStage : ScenarioTree Bool Unit Unit where
  choose := fun _ _ => ()
  step := fun _ _ _ _ => ()
  pay := fun θ n _ _ => if (n%2=0) = θ then 0 else 1
  final := fun _ _ => 0

theorem three_stage_rectangular_strict :
    fixedValue threeStage false 3 () = 2 ∧
    fixedValue threeStage true 3 () = 1 ∧
    switchingValue threeStage false [true,false,true] () = 0 := by decide

-- Finite institutional strategy admission and individual incentives, independent
-- of statutory permission and organization welfare.
structure Organization (I A : Type) where
  agents : List I
  admissible : I → A → Bool
  outside : I → Int
  payoff : I → (I→A) → Int
  welfare : (I→A) → Int

def admission {I A} (o : Organization I A) (π : I→A) : Bool :=
  o.agents.all fun i => o.admissible i (π i)

def irCheck {I A} (o : Organization I A) (π : I→A) : Bool :=
  o.agents.all fun i => decide (o.outside i ≤ o.payoff i π)

def icCheck {I A} [DecidableEq I] (o : Organization I A) (as : List A) (π : I→A) : Bool :=
  o.agents.all fun i => as.all fun a =>
    !o.admissible i a || decide (o.payoff i (fun j => if j=i then a else π j) ≤ o.payoff i π)

def implementable {I A} [DecidableEq I] (o : Organization I A) (as : List A) (π : I→A) : Bool :=
  admission o π && irCheck o π && icCheck o as π

theorem implementation_exact {I A} [DecidableEq I] (o : Organization I A) (as : List A) (π : I→A)
    (hc : ∀ a : A, a∈as) :
    implementable o as π=true ↔
      (∀ i∈o.agents, o.admissible i (π i)=true) ∧
      (∀ i∈o.agents, o.outside i≤o.payoff i π) ∧
      (∀ i∈o.agents, ∀ a, o.admissible i a=true →
        o.payoff i (fun j=>if j=i then a else π j)≤o.payoff i π) := by
  simp only [implementable,admission,irCheck,icCheck,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,Bool.or_eq_true]
  constructor
  · intro h
    refine ⟨h.1.1,h.1.2,?_⟩
    intro i hi a ha
    rcases h.2 i hi a (hc a) with hn|hp
    · rw [ha] at hn; contradiction
    · exact hp
  · rintro ⟨h1,h2,h3⟩
    refine ⟨⟨h1,h2⟩,?_⟩
    intro i hi a _
    cases he : o.admissible i a
    · exact Or.inl rfl
    · exact Or.inr (h3 i hi a he)

def mismatchOrg : Organization Bool Bool where
  agents := [false,true]
  admissible := fun _ _ => true
  outside := fun _ => 0
  payoff := fun i π => if π i then 2 else 1
  welfare := fun π => (if π false then 0 else 3)+(if π true then 0 else 3)

theorem private_ic_not_org_optimum :
    implementable mismatchOrg [false,true] (fun _=>true)=true ∧
    mismatchOrg.welfare (fun _=>true) < mismatchOrg.welfare (fun _=>false) := by decide

-- Sharp partial identification over constrained joint completions, directly
-- consuming the earlier B104 regret function rather than repeating its box theorem.
open PartialRegretBounds in
theorem constrained_regret_sharp (rs : List Rec) (M : Nat) (base : List Nat)
    (choices : List (List Nat)) (hf : ∀ u∈base::choices, Completes M rs u) :
    let lo := argMin (regret rs) base choices
    let hi := pickMax (regret rs) base choices
    Completes M rs lo ∧ Completes M rs hi ∧
    (∀ u∈base::choices, regret rs lo ≤ regret rs u ∧ regret rs u ≤ regret rs hi) ∧
    lowerBound rs ≤ regret rs lo ∧ regret rs hi ≤ upperBound M rs := by
  dsimp only
  have hl := hf _ (pick_max_member (fun x=> -regret rs x) base choices)
  have hh := hf _ (pick_max_member (regret rs) base choices)
  exact ⟨hl,hh,(fun u hu=>⟨argmin_lower (regret rs) _ _ _ hu,pick_max_upper (regret rs) _ _ _ hu⟩),
    (regret_between_bounds _ _ _ hl).1,(regret_between_bounds _ _ _ hh).2⟩

open PartialRegretBounds in
def observedExample : List Rec := [⟨.a0,3⟩,⟨.a1,3⟩]

open PartialRegretBounds in
theorem independent_box_both_endpoints_unattainable :
    let rs := observedExample
    let u := [2,5]
    let v := [5,2]
    Completes 10 rs u ∧ Completes 10 rs v ∧
    regret rs u=2 ∧ regret rs v=2 ∧
    lowerBound rs=0 ∧ upperBound 10 rs=7 := by simp [observedExample,Completes,regret,advantage,totalFixed,observedTotal,lowerBound,upperBound,upperFor]; decide

open PartialRegretBounds in
theorem identical_observations_different_evaluations :
    Completes 10 observedExample [3,3] ∧ Completes 10 observedExample [5,5] ∧
    regret observedExample [3,3] ≠ regret observedExample [5,5] := by simp [observedExample,Completes,regret,advantage,totalFixed,observedTotal]; decide

end LegalGame410
