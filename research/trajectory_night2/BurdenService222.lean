import Std
namespace BurdenService222
inductive Fact where | yes | no | unknown
deriving DecidableEq
inductive Tier where | signed | ratified | daily | beyondDaily | unresolved
deriving DecidableEq
inductive Result where | common | individual | unresolved
deriving DecidableEq

structure Evidence where
  duringMarriage : Fact
  coSigned : Fact
  ratified : Fact
  ordinaryScope : Fact
  refutedOrdinary : Fact
  jointUseOrIntent : Fact
  legalRuleConfirmed : Bool
deriving DecidableEq

def tier (e : Evidence) : Tier :=
  if !e.legalRuleConfirmed || e.duringMarriage != .yes then .unresolved
  else if e.coSigned = .yes then .signed
  else if e.ratified = .yes then .ratified
  else if e.coSigned = .unknown ∨ e.ratified = .unknown then .unresolved
  else if e.ordinaryScope = .yes then .daily
  else if e.ordinaryScope = .no then .beyondDaily
  else .unresolved

def adjudicate (e : Evidence) : Result :=
  match tier e with
  | .signed | .ratified => .common
  | .daily =>
    match e.refutedOrdinary with
    | .no => .common
    | .yes => .individual
    | .unknown => .unresolved
  | .beyondDaily =>
    match e.jointUseOrIntent with
    | .yes => .common
    | .no => .individual
    | .unknown => .unresolved
  | .unresolved => .unresolved

theorem marriage_alone_insufficient (e : Evidence)
    (h : e.coSigned = .no) (hr : e.ratified = .no) (hd : e.ordinaryScope = .no)
    (hj : e.jointUseOrIntent ≠ .yes) : adjudicate e ≠ .common := by
  by_cases hx : e.legalRuleConfirmed = false ∨ e.duringMarriage ≠ .yes
  · simp [adjudicate,tier,h,hr,hd,hx]
  · cases eq : e.jointUseOrIntent <;> simp_all [adjudicate,tier]

theorem independently_proven_signature (e : Evidence)
    (hl : e.legalRuleConfirmed = true) (hm : e.duringMarriage = .yes) (hs : e.coSigned = .yes) :
    adjudicate e = .common := by simp [adjudicate,tier,hl,hm,hs]

theorem above_daily_requires_creditor_evidence (e : Evidence)
    (hl : e.legalRuleConfirmed = true) (hm : e.duringMarriage = .yes)
    (hs : e.coSigned = .no) (hr : e.ratified = .no) (hd : e.ordinaryScope = .no) :
    adjudicate e = .common ↔ e.jointUseOrIntent = .yes := by
  cases eq : e.jointUseOrIntent <;> simp [adjudicate,tier,hl,hm,hs,hr,hd,eq]

def ownRecovery (debt asset ownShare : Nat) := min debt (min ownShare asset)

theorem individual_execution_retains_other_share (debt asset ownShare : Nat)
    (h : ownShare ≤ asset) :
    ownRecovery debt asset ownShare ≤ ownShare ∧
    asset - ownRecovery debt asset ownShare ≥ asset - ownShare := by
  simp only [ownRecovery,Nat.min_eq_left h]
  omega

inductive Kind where | notice | judgment | ruling | mediation
deriving DecidableEq
structure Authorization where
  actor : Nat
  targetSystem : Nat
  version : Nat
  effectiveFrom : Nat
  effectiveUntil : Nat
  allowed : List Kind
  excluded : List Kind
  confirmed : Bool
deriving DecidableEq
structure Gateway where
  actor : Nat
  targetSystem : Nat
  version : Nat
  kind : Kind
  uploaded : Bool
  sentAt : Nat
  arrivedAt : Option Nat
  gatewayConfirmed : Bool
  accessDefect : Fact
deriving DecidableEq

def deliveryDate (a : Authorization) (g : Gateway) (lawAllows : Bool) : Option Nat :=
  match g.arrivedAt with
  | none => none
  | some t =>
    if lawAllows && a.confirmed && g.gatewayConfirmed && decide
      (a.actor = g.actor ∧ a.targetSystem = g.targetSystem ∧ a.version = g.version ∧
       g.kind ∈ a.allowed ∧ g.kind ∉ a.excluded ∧ a.effectiveFrom ≤ t ∧ t < a.effectiveUntil ∧
       g.sentAt ≤ t ∧ g.accessDefect = .no)
    then some t else none

theorem delivery_gate (a : Authorization) (g : Gateway) (l : Bool) (t : Nat)
    (h : deliveryDate a g l = some t) :
    g.arrivedAt = some t ∧ l = true ∧ a.confirmed = true ∧ g.gatewayConfirmed = true ∧
    a.actor = g.actor ∧ a.targetSystem = g.targetSystem ∧ a.version = g.version ∧
    g.kind ∈ a.allowed ∧ g.kind ∉ a.excluded ∧ a.effectiveFrom ≤ t ∧ t < a.effectiveUntil ∧
    g.sentAt ≤ t ∧ g.accessDefect = .no := by
  unfold deliveryDate at h
  cases hg : g.arrivedAt with
  | none => simp [hg] at h
  | some q =>
    simp only [hg] at h
    split at h
    · rename_i condition
      simp only [Option.some.injEq] at h
      subst t
      simp [Bool.and_eq_true,and_assoc] at condition
      exact ⟨rfl,condition⟩
    · contradiction

theorem generated_not_delivered (a : Authorization) (g : Gateway) (l : Bool)
    (h : g.arrivedAt = none) : deliveryDate a g l = none := by simp [deliveryDate,h]

theorem old_template_excluded (a : Authorization) (g : Gateway) (l : Bool)
    (h : g.kind ∈ a.excluded) : deliveryDate a g l = none := by
  cases eq : deliveryDate a g l
  · rfl
  · rename_i t
    have all := delivery_gate a g l t eq
    exact False.elim (all.2.2.2.2.2.2.2.2.1 h)

def authorization : Authorization := ⟨1,2,3,1,10,[.notice,.judgment],[.judgment],true⟩
def receipt : Gateway := ⟨1,2,3,.notice,true,4,some 5,true,.no⟩
theorem exact_scope_and_arrival_example :
    deliveryDate authorization receipt true = some 5 ∧
    deliveryDate authorization {receipt with kind := .judgment} true = none ∧
    deliveryDate authorization {receipt with actor := 9} true = none ∧
    deliveryDate authorization {receipt with gatewayConfirmed := false} true = none ∧
    deliveryDate authorization {receipt with accessDefect := .unknown} true = none := by decide
end BurdenService222
