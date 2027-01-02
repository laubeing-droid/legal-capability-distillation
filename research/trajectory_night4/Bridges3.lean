import Init
namespace Bridges3

-- One affected holder and period. "rights" contains nonfungible protected
-- identifiers. Additional benefits outside this floor need separate review.
structure Account where
  amount : Nat
  rights : List Nat
  deriving DecidableEq

def above (a b : Account) : Prop :=
  a.amount ≤ b.amount ∧ ∀ r ∈ a.rights, r ∈ b.rights

inductive Bridge where
  | keep
  | split (post : Account)
  | exit (payout : Nat) (surviving : List Nat)

structure Case where
  old : Account
  minimum : Nat
  entitledExit : Bool
  elapsed : Nat
  lead : Nat

def transfer (a : Account) : Bridge → Account
  | .keep => a
  | .split post => ⟨a.amount + post.amount,a.rights ++ post.rights⟩
  | .exit payout surviving => ⟨payout,surviving⟩

def feasible (c : Case) : Bridge → Bool
  | .exit p ids => c.entitledExit && decide (c.minimum ≤ p) &&
    (c.old.rights.all fun r => ids.contains r)
  | _ => true

def usable (c : Case) (b : Bridge) := decide (c.lead ≤ c.elapsed) && feasible c b

-- Specialization to a regime where exit also preserves the accrued amount.
theorem noDisplacement (c : Case) (b : Bridge)
    (floor : c.old.amount ≤ c.minimum) (accepted : usable c b = true) :
    c.lead ≤ c.elapsed ∧ above c.old (transfer c.old b) := by
  simp only [usable,Bool.and_eq_true,decide_eq_true_eq] at accepted
  refine ⟨accepted.1,?_⟩
  cases b with
  | keep => simp [transfer,above]
  | split p => simp [transfer,above]; exact fun _ h => Or.inl h
  | exit p ids =>
    have := accepted.2
    simp only [feasible,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
      List.contains_iff_mem] at this
    exact ⟨Nat.le_trans floor this.1.2,this.2⟩

def walk : Account → List (Case × Bridge) → Option Account
  | a, [] => some a
  | a, (c,b)::tail =>
    if c.old = a ∧ a.amount ≤ c.minimum ∧ usable c b = true
    then walk (transfer a b) tail else none

theorem survive (a : Account) (xs : List (Case × Bridge)) (z : Account)
    (h : walk a xs = some z) : above a z := by
  induction xs generalizing a with
  | nil => simp [walk] at h; simp [h,above]
  | cons cb xs ih =>
    obtain ⟨c,b⟩ := cb
    rw [walk] at h
    split at h
    next ok =>
      obtain ⟨rfl,floor,accept⟩ := ok
      have one := (noDisplacement c b floor accept).2
      have rest := ih _ h
      exact ⟨Nat.le_trans one.1 rest.1,fun r hr => rest.2 r (one.2 r hr)⟩
    next bad => contradiction

theorem cashOnly :
    let c : Case := ⟨⟨8,[1]⟩,8,true,3,2⟩
    let b := Bridge.exit 100 []
    c.old.amount < (transfer c.old b).amount ∧ ¬above c.old (transfer c.old b) ∧
    usable c b = false := by
  simp [above,transfer,usable,feasible]

theorem basesDiffer :
    let c : Case := ⟨⟨8,[1]⟩,3,true,3,2⟩
    let b := Bridge.exit 3 [1]
    usable c b = true ∧ ¬above c.old (transfer c.old b) ∧
    walk c.old [(c,b)] = none := by
  simp [above,transfer,usable,feasible,walk]

-- Net cost of a delay counts the funding benefit as negative; face-value
-- interest is replaced by what is actually collectible in the scenario.
structure Step where
  collected : Int
  extra : Int
  benefit : Int
  deriving DecidableEq

def bill (base : Int) : List Step → Int
  | [] => base
  | s::ss => bill (base + s.collected + s.extra - s.benefit) ss

def load : List Step → Int
  | [] => 0
  | s::ss => s.collected + s.extra + load ss

def gains : List Step → Int
  | [] => 0
  | s::ss => s.benefit + gains ss

theorem premium (base : Int) (ss : List Step) :
    bill base ss = base + load ss - gains ss := by
  induction ss generalizing base with
  | nil => simp [bill,load,gains]
  | cons s ss ih => rw [bill,ih,load,gains]; omega

def choose (menus : List (List (List Step))) (margin : Int) :=
  menus.filter fun menu =>
    decide (0 ≤ margin) && !menu.isEmpty &&
    menu.all fun ds => decide (gains ds + margin < load ds)

theorem exactDelay (menus : List (List (List Step))) (menu : List (List Step))
    (base margin : Int) :
    menu ∈ choose menus margin ↔
    menu ∈ menus ∧ 0 ≤ margin ∧ menu ≠ [] ∧
      ∀ ds ∈ menu, base + margin < bill base ds := by
  have k : ∀ ds, gains ds + margin < load ds ↔ base + margin < bill base ds := by
    intro ds
    rw [premium]
    omega
  simp [choose,List.all_eq_true,k,and_assoc]

theorem counterIncentives :
    let cheap := [Step.mk 1 0 2]
    let costly := [Step.mk 5 0 2]
    bill 100 cheap < 100 ∧ [costly] ∈ choose [[cheap],[costly]] 1 ∧
      ¬(∀ actions ∈ [[],costly], actions = []) := by
  decide
end Bridges3
