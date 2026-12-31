import JointA

namespace WitnessA
open TraceA TransferA RunA JointA Closure19

-- Mathematical fixture only. A payment-evidence inventory with two authorised indices.
-- 0/4: two intake aliases, 10: current record, 11: current link failed, use archive.
-- 20/21: retrieved and checked source ids. Neither value establishes payment.
def key (s : Nat) := if s = 4 then 0 else s

def materials : GroupA19.TrueTaskSpec19 Nat Nat Int where
  admissibleReceipts := [0,1]
  stepLegal := fun s a => decide ((key s = 0 ∧ (a = 0 ∨ a = 3)) ∨
    (key s = 10 ∧ a = 1) ∨ (key s = 11 ∧ a = 2))
  transition := fun s _ r =>
    if key s = 0 then (if r = 1 then 10 else 11) else 20 + r.toNat
  terminalGoal := fun s => decide (key s = 20 ∨ key s = 21)

-- Use the old synthetic two-step DAG unchanged as a deliberately fallible scorer.
-- No formal artifact from this borrowed fixture is used.
def sys := { twoStepPaymentSystem19 with
  trueTaskSpecOf := fun _ => materials
  initTaskStateOf := fun _ => 4
  domainStatutoryCheck19 := fun _ _ => false }
def x := twoStepNormalWorld19.xObs

def db : List (Sample Nat) := [⟨0,[(0,1),(1,1)]⟩,⟨0,[(3,1),(1,0)]⟩]
def study : Study Nat := ⟨db,fun i j => decide (key i = key j),key⟩
def p := freeze sys x study

theorem aliasSim : Simulation (task sys x) study.rel := by
  constructor
  · intro i j e
    change decide (key i = key j) = true at e
    simp only [task,sys,materials,of_decide_eq_true e]
    exact id
  · intro i j e a _ _
    change decide (key i = key j) = true at e
    simp only [task,sys,materials,of_decide_eq_true e]
    exact id
  · intro i j e a _ _ _ r _
    change decide (key i = key j) = true at e
    simp [task,sys,materials,study,of_decide_eq_true e]

def service (r : Int) (cut : Option Phase) : World where
  current := fun k _ c => if cut = some k then none else some c.scope
  exchange := fun xs c =>
    some ⟨c,⟨c.matter,c.version,c.runId,c.scope,true,0,if xs.isEmpty then r else 1⟩⟩

def trial (r : Int) (cut : Option Phase := none) := execute sys x study (service r cut) 2

def sources : Journal → List Route
  | .step src _ _ t => src::sources t
  | _ => []

theorem retained :
    (db.map Sample.start) = [0,0] ∧ hits p.bank p.rel 1 4 = [0,3] ∧
    hits p.bank p.rel 0 11 = [] := ⟨rfl,rfl,rfl⟩

theorem differentPaths :
    accepted p.task 4 [(0,1),(1,1)] = true ∧
    accepted p.task 4 [(3,0),(2,1)] = true ∧
    accepted p.task 4 [(0,0),(1,1)] = false := ⟨rfl,rfl,rfl⟩

theorem recovery :
    (trial 1).log = [(0,1),(1,1)] ∧ sources (trial 1) = [.rule,.rule] ∧
    propose sys x [(0,0)] = some 1 ∧
    (trial 0).log = [(0,0),(2,1)] ∧ sources (trial 0) = [.rule,.search] ∧
    (trial 0).passed = true ∧ (trial 1).passed = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem modelWithoutRules :
    let j := execute sys x {study with db := []} (service 1 none) 2
    j.passed = true ∧ sources j = [.model,.model] ∧ j.log = (trial 1).log :=
  ⟨rfl,rfl,rfl⟩

theorem cannotUseOldGrant :
    let c := bindCall p 4 [] 0
    let v := service 1 (some .commit)
    v.current .dispatch [] c = some c.scope ∧
    ((v.exchange [] c).map fun r => r.envelope.authActive) = some true ∧
    (trial 1 (some .commit)).calls = 0 ∧ (trial 1 (some .commit)).passed = false ∧
    (trial 1 (some .receive)).calls = 1 ∧ (trial 1 (some .receive)).passed = false ∧
    (trial 1 (some .receive)).log = [] := ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem accounting :
    tally Journal.passed [trial 1,trial 0,trial 1 (some .commit),trial 2] = (1,1,2,0) ∧
    tally Journal.passed [trial 0 (some .dispatch),trial 1 (some .dispatch)] = (0,0,2,0) :=
  ⟨rfl,rfl⟩

theorem cannotMergeHistory (s : Nat) :
    bindCall p s [(0,0),(2,1)] 1 ≠ bindCall p s [(3,0),(2,1)] 1 := by
  intro e
  have t := congrArg Call.history e
  change [(0,0),(2,1)] = ([(3,0),(2,1)] : Log) at t
  contradiction

theorem noPaymentRelease (j : Journal) : deliver sys x j = none := by
  cases e : deliver sys x j with
  | none => rfl
  | some a =>
    have law := (delivered sys x j a e).2.2.2.2.2.1
    contradiction

theorem countedCalls :
    (trial 1).calls + (trial 0).calls + (trial 1 (some .commit)).calls + (trial 2).calls = 5 :=
  rfl

end WitnessA
