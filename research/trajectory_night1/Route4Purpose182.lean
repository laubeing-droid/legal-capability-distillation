import Std
namespace Route4Purpose182

inductive Track where
  | arbitration | litigation | preSuitFreeze | settlement | distribution | bankruptcy
  | liveSeal | substituteBond | excessObjection | counterBond
  deriving DecidableEq, Repr

inductive Requirement (α : Type) where
  | unspecified
  | notRequired
  | required (value : α)
  deriving DecidableEq, Repr

inductive Assessment where
  | met | unmet | pending
  deriving DecidableEq, Repr

def assess (r : Requirement α) (check : α → Bool) : Assessment :=
  match r with
  | .unspecified => .pending
  | .notRequired => .met
  | .required a => if check a then .met else .unmet

structure Purpose where
  goal : Requirement Nat
  horizon : Requirement Nat
  upfront : Requirement Nat
  continuityAsset : Requirement Nat
  preserveRelationship : Requirement Bool
  deriving DecidableEq, Repr

structure Stage where
  action : Nat
  entry : Nat
  exit : Nat
  days : Nat
  cost : Nat
  legal : Assessment
  reason : Nat
  deriving DecidableEq, Repr

structure Outcome where
  goal : Nat
  endState : Nat
  asset : Option Nat
  relationship : Bool
  deriving DecidableEq, Repr

structure Plan where
  displayNumber : Nat
  matter : Nat
  actor : Nat
  track : Track
  ruleVersion : Nat
  startState : Nat
  stages : List Stage
  final : Outcome
  deriving DecidableEq, Repr

def fullKey (p : Plan) : Plan := p
def days (p : Plan) : Nat := (p.stages.map Stage.days).sum
def cost (p : Plan) : Nat := (p.stages.map Stage.cost).sum

def tests (purpose : Purpose) (p : Plan) : List Assessment :=
  [assess purpose.goal (fun g => decide (p.final.goal = g)),
   assess purpose.horizon (fun d => decide (days p ≤ d)),
   assess purpose.upfront (fun c => decide (cost p ≤ c)),
   assess purpose.continuityAsset (fun a => decide (p.final.asset = some a)),
   assess purpose.preserveRelationship (fun b => decide (p.final.relationship = b))]

def Satisfies (r : Requirement α) (predicate : α → Prop) : Prop :=
  match r with
  | .unspecified => False
  | .notRequired => True
  | .required x => predicate x

theorem assess_met_iff (r : Requirement α) (check : α → Bool) :
    assess r check = .met ↔ Satisfies r (fun x => check x = true) := by
  cases r with
  | unspecified => simp [assess,Satisfies]
  | notRequired => simp [assess,Satisfies]
  | required a => cases h : check a <;> simp [assess,Satisfies,h]


theorem fullKey_equal (p q : Plan) : fullKey p = fullKey q ↔ p = q := by rfl

theorem key_terms (p q : Plan) (h : fullKey p = fullKey q) : days p = days q ∧ cost p = cost q := by
  have e := (fullKey_equal p q).mp h
  subst q; simp

def chains : Nat → List Stage → Nat → Bool
  | state, [], final => decide (state = final)
  | state, s::ss, final => decide (state = s.entry) && chains s.exit ss final

inductive Chain : Nat → List Stage → Nat → Prop
  | nil (x : Nat) : Chain x [] x
  | cons (s : Stage) {ss : List Stage} {final : Nat} :
      Chain s.exit ss final → Chain s.entry (s::ss) final

theorem chains_iff (state : Nat) (ss : List Stage) (final : Nat) :
    chains state ss final = true ↔ Chain state ss final := by
  induction ss generalizing state with
  | nil =>
    simp [chains]
    constructor
    · intro h; subst final; exact Chain.nil state
    · intro h; cases h; rfl
  | cons s ss ih =>
    simp [chains,ih]
    constructor
    · rintro ⟨h,k⟩; subst state; exact Chain.cons s k
    · intro h; cases h with
      | cons _ k => exact ⟨rfl,k⟩

structure PatternTable where
  track : Track
  version : Nat
  patterns : List (List Nat)
  deriving DecidableEq, Repr

def shape (table : PatternTable) (p : Plan) : Bool :=
  decide (p.track = table.track ∧ p.ruleVersion = table.version ∧
    p.stages ≠ [] ∧ p.stages.map Stage.action ∈ table.patterns) &&
  chains p.startState p.stages p.final.endState

theorem shape_iff (table : PatternTable) (p : Plan) : shape table p = true ↔
    p.track = table.track ∧ p.ruleVersion = table.version ∧ p.stages ≠ [] ∧
    p.stages.map Stage.action ∈ table.patterns ∧ Chain p.startState p.stages p.final.endState := by
  simp [shape,chains_iff,and_assoc]

-- Each level contains certified possible completions and source reason.
-- Earlier levels have strict priority; skipped levels delegate.
inductive Decision where
  | skipped
  | applies (allowed : List Track)
  deriving DecidableEq, Repr

structure Policy where
  mandatory : List Decision
  exclusiveForum : List Decision
  arbitrationClause : List Decision
  agreedForum : List Decision
  statutoryForum : List Decision
  complete : Bool
  reason : Nat
  deriving Repr

def rows : List (List Decision) → List (List Decision)
  | [] => [[]]
  | ds::tail => ds.flatMap (fun d => (rows tail).map (d::·))

def levels (p : Policy) : List (List Decision) :=
  [p.mandatory,p.exclusiveForum,p.arbitrationClause,p.agreedForum,p.statutoryForum]

def resolve : List Decision → Option (List Track)
  | [] => none
  | .skipped::ds => resolve ds
  | .applies ts::_ => some ts

def permits (track : Track) (row : List Decision) : Option Bool :=
  (resolve row).map (fun ts => decide (track ∈ ts))

theorem first_applicable (ts : List Track) (rest : List Decision) :
    resolve (.applies ts::rest) = some ts := rfl

theorem skip_priority (rest : List Decision) :
    resolve (.skipped::rest) = resolve rest := rfl

theorem rows_member_cons (ds : List Decision) (tail : List (List Decision)) (row : List Decision) :
    row ∈ rows (ds::tail) ↔ ∃ d ∈ ds, ∃ t ∈ rows tail, row = d::t := by
  simp [rows,List.mem_flatMap,List.mem_map,eq_comm]

def policyTest (p : Policy) (t : Track) : Assessment :=
  if p.complete = false ∨ rows (levels p) = [] then .pending
  else if (rows (levels p)).all (fun r => permits t r == some true) then .met
  else if (rows (levels p)).all (fun r => permits t r == some false) then .unmet
  else .pending

theorem policy_met_iff (p : Policy) (t : Track) :
    policyTest p t = .met ↔ p.complete = true ∧ rows (levels p) ≠ [] ∧
      ∀ r ∈ rows (levels p), permits t r = some true := by
  cases hc : p.complete with
  | false => simp [policyTest,hc]
  | true =>
    by_cases he : rows (levels p) = []
    · simp [policyTest,hc,he]
    · by_cases hAll : (rows (levels p)).all (fun r => permits t r == some true) = true
      · have a : ∀ r ∈ rows (levels p), permits t r = some true := by
          simpa [List.all_eq_true] using hAll
        simp [policyTest,hc,he,hAll]
        exact a
      · have notAll : ¬ (∀ r ∈ rows (levels p), permits t r = some true) := by
          simpa [List.all_eq_true] using hAll
        simp [policyTest,hc,he,hAll,notAll]
        split <;> decide

theorem policy_unmet_iff (p : Policy) (t : Track) :
    policyTest p t = .unmet ↔ p.complete = true ∧ rows (levels p) ≠ [] ∧
      ∀ r ∈ rows (levels p), permits t r = some false := by
  cases hc : p.complete with
  | false => simp [policyTest,hc]
  | true =>
    by_cases he : rows (levels p) = []
    · simp [policyTest,hc,he]
    · by_cases hAll : (rows (levels p)).all (fun r => permits t r == some false) = true
      · have a : ∀ r ∈ rows (levels p), permits t r = some false := by
          simpa [List.all_eq_true] using hAll
        obtain ⟨r,hr⟩ := List.exists_mem_of_ne_nil _ he
        have nAll : ¬ (rows (levels p)).all (fun r => permits t r == some true) = true := by
          intro ht
          have e := List.all_eq_true.mp ht r hr
          simp [a r hr] at e
        simp [policyTest,hc,he,hAll,nAll]
        exact a
      · have notAll : ¬ (∀ r ∈ rows (levels p), permits t r = some false) := by
          simpa [List.all_eq_true] using hAll
        simp [policyTest,hc,he,hAll,notAll]
        split <;> decide

theorem empty_policy_pending (p : Policy) (t : Track) (h : rows (levels p) = []) :
    policyTest p t = .pending := by simp [policyTest,h]

theorem incomplete_policy_pending (p : Policy) (t : Track) (h : p.complete = false) :
    policyTest p t = .pending := by simp [policyTest,h]

theorem split_policy_pending (p : Policy) (t : Track) (pos neg : List Decision)
    (hp : pos ∈ rows (levels p)) (hn : neg ∈ rows (levels p))
    (yes : permits t pos = some true) (no : permits t neg = some false) :
    policyTest p t = .pending := by
  unfold policyTest
  split
  · rfl
  · split
    · rename_i hall
      have k := List.all_eq_true.mp hall neg hn
      simp [no] at k
    · split
      · rename_i hall
        have k := List.all_eq_true.mp hall pos hp
        simp [yes] at k
      · rfl

def blockReasons (p : Policy) (plan : Plan) : List Nat :=
  (if policyTest p plan.track = .unmet then [p.reason] else []) ++
    (plan.stages.filter (fun s => s.legal == .unmet)).map Stage.reason

def everyStageMet (plan : Plan) : Bool := plan.stages.all (fun s => s.legal == .met)
def allGoalsMet (purpose : Purpose) (plan : Plan) : Bool := (tests purpose plan).all (· == .met)
theorem goals_exact (purpose : Purpose) (p : Plan) :
    allGoalsMet purpose p = true ↔
      Satisfies purpose.goal (fun g => p.final.goal = g) ∧
      Satisfies purpose.horizon (fun d => days p ≤ d) ∧
      Satisfies purpose.upfront (fun c => cost p ≤ c) ∧
      Satisfies purpose.continuityAsset (fun a => p.final.asset = some a) ∧
      Satisfies purpose.preserveRelationship (fun b => p.final.relationship = b) := by
  rcases purpose with ⟨g,h,c,a,b⟩
  cases g <;> cases h <;> cases c <;> cases a <;> cases b <;>
    simp [allGoalsMet,tests,assess,Satisfies,Bool.and_eq_true] <;> grind

def unmetGoal (purpose : Purpose) (plan : Plan) : Bool := (tests purpose plan).any (· == .unmet)

inductive Disposition where
  | hardBlocked (reasons : List Nat)
  | invalidKeyOrPath
  | unsatisfiesPurpose
  | conditional
  | feasible
  deriving DecidableEq, Repr

def classify (policy : Policy) (table : PatternTable) (purpose : Purpose)
    (declared : Plan) (actual : Plan) : Disposition :=
  if fullKey declared ≠ fullKey actual ∨ shape table actual = false then .invalidKeyOrPath
  else if blockReasons policy actual ≠ [] then .hardBlocked (blockReasons policy actual)
  else if unmetGoal purpose actual = true then .unsatisfiesPurpose
  else if policyTest policy actual.track = .met ∧ everyStageMet actual = true ∧ allGoalsMet purpose actual = true then .feasible
  else .conditional

theorem blocks_empty_of_met (policy : Policy) (plan : Plan)
    (hp : policyTest policy plan.track = .met) (hs : everyStageMet plan = true) :
    blockReasons policy plan = [] := by
  have hm : ∀ s ∈ plan.stages, s.legal = .met := by simpa [everyStageMet,List.all_eq_true] using hs
  simp [blockReasons,hp]
  intro a ha
  simp [hm a ha]

theorem goals_met_not_unmet (purpose : Purpose) (p : Plan) (h : allGoalsMet purpose p = true) :
    unmetGoal purpose p = false := by
  have ha : ∀ s ∈ tests purpose p, s = .met := by simpa [allGoalsMet,List.all_eq_true] using h
  simp [unmetGoal,List.any_eq_false]
  intro s hs
  simp [ha s hs]

theorem feasible_iff (policy : Policy) (table : PatternTable) (purpose : Purpose)
    (declared actual : Plan) :
    classify policy table purpose declared actual = .feasible ↔
      fullKey declared = fullKey actual ∧ shape table actual = true ∧
      policyTest policy actual.track = .met ∧ everyStageMet actual = true ∧
      allGoalsMet purpose actual = true := by
  constructor
  · intro h
    unfold classify at h
    split at h
    · contradiction
    · rename_i he
      have first : fullKey declared = fullKey actual ∧ shape table actual = true := by
        simpa [not_or] using he
      split at h
      · contradiction
      · split at h
        · contradiction
        · split at h
          · rename_i yes
            exact ⟨first.1,first.2,yes⟩
          · contradiction
  · rintro ⟨eq,shapeOK,hp,hs,hg⟩
    simp [classify,eq,shapeOK,blocks_empty_of_met policy actual hp hs,
      goals_met_not_unmet purpose actual hg,hp,hs,hg]

def feasibleSet (policy : Policy) (table : PatternTable) (purpose : Purpose)
    (candidates : List (Plan × Plan)) : List (Plan × Plan) :=
  candidates.filter (fun c => classify policy table purpose c.1 c.2 == .feasible)

theorem feasible_set_exact (policy : Policy) (table : PatternTable) (purpose : Purpose)
    (candidates : List (Plan × Plan)) (c : Plan × Plan) :
    c ∈ feasibleSet policy table purpose candidates ↔
      c ∈ candidates ∧ fullKey c.1 = fullKey c.2 ∧ shape table c.2 = true ∧
      policyTest policy c.2.track = .met ∧ everyStageMet c.2 = true ∧ allGoalsMet purpose c.2 = true := by
  simp [feasibleSet,List.mem_filter,feasible_iff]

theorem blocked_not_feasible (policy : Policy) (table : PatternTable) (purpose : Purpose)
    (declared actual : Plan) (r : List Nat)
    (h : classify policy table purpose declared actual = .hardBlocked r) :
    r = blockReasons policy actual ∧ r ≠ [] := by
  unfold classify at h
  split at h
  · contradiction
  · split at h
    · rename_i hnon
      cases h
      exact ⟨rfl,hnon⟩
    · split at h
      · contradiction
      · split at h <;> contradiction

def allTracks (t : Track) : Policy :=
  ⟨[.skipped],[.skipped],[.skipped],[.skipped],[.applies [t]],true,10⟩
def freeze : Stage := ⟨1,0,1,3,5,.met,100⟩
def file : Stage := ⟨2,1,2,8,7,.met,101⟩
def demoPlan : Plan := ⟨1,20,3,.preSuitFreeze,1,0,[freeze,file],⟨5,2,none,true⟩⟩
def demoTable : PatternTable := ⟨.preSuitFreeze,1,[[1,2]]⟩
def demoPurpose : Purpose := ⟨.required 5,.required 12,.required 13,.notRequired,.required true⟩

theorem same_number_not_same_route :
    demoPlan.displayNumber = ({demoPlan with stages := [{freeze with cost := 8},file]} : Plan).displayNumber ∧
    fullKey demoPlan ≠ fullKey {demoPlan with stages := [{freeze with cost := 8},file]} ∧
    classify (allTracks .preSuitFreeze) demoTable demoPurpose demoPlan
      {demoPlan with stages := [{freeze with cost := 8},file]} = .invalidKeyOrPath := by decide

theorem route_examples :
    classify (allTracks .preSuitFreeze) demoTable demoPurpose demoPlan demoPlan = .feasible ∧
    classify (allTracks .preSuitFreeze) demoTable {demoPurpose with horizon := .unspecified}
      demoPlan demoPlan = .conditional ∧
    classify {allTracks .preSuitFreeze with mandatory := []} demoTable demoPurpose demoPlan demoPlan = .conditional ∧
    classify {allTracks .preSuitFreeze with mandatory := [.applies []]} demoTable demoPurpose demoPlan demoPlan =
      .hardBlocked [10] ∧
    classify (allTracks .preSuitFreeze) demoTable demoPurpose {demoPlan with stages := [freeze]}
      {demoPlan with stages := [freeze]} = .invalidKeyOrPath := by decide

end Route4Purpose182
