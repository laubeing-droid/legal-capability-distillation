import BranchRules
import DecisionImage

namespace ToolChoice

-- p = hits / mass, with one fixed candidate class and common loss schedule.
structure Quote where
  hits : Nat
  mass : Nat
  cost : Nat
  failure : Nat
  value : Nat

def trigger (q : Quote) :=
  decide (0 < q.mass ∧ q.hits ≤ q.mass ∧
    q.mass*q.cost + (q.mass-q.hits)*q.failure < q.hits*q.value)

theorem threshold (q : Quote) :
    trigger q = true ↔ 0 < q.mass ∧ q.hits ≤ q.mass ∧
    0 < q.value + q.failure ∧ q.mass*(q.cost+q.failure) < q.hits*(q.value+q.failure) := by
  simp only [trigger,decide_eq_true_eq,Nat.sub_mul,Nat.mul_add]
  by_cases h : q.hits ≤ q.mass
  · have m := Nat.mul_le_mul_right q.failure h
    by_cases a : 0 < q.value + q.failure
    · omega
    · have v : q.value = 0 := by omega
      simp [v]; omega
  · simp [h]

theorem badDenominator :
    let q : Quote := ⟨1,3,3,1,9⟩
    q.mass*(q.cost+q.failure) < q.hits*(q.value+q.cost+q.failure) ∧
    q.hits*q.value < q.mass*q.cost + (q.mass-q.hits)*q.failure ∧ trigger q = false ∧
    trigger ⟨2,5,3,1,9⟩ = false ∧ trigger ⟨1,2,3,1,9⟩ = true ∧
    trigger ⟨1,1,0,0,0⟩ = false := by
  decide +kernel

structure Tool where
  name : Nat
  version : Nat
  epoch : Nat
  deriving DecidableEq

structure Aim where
  tool : Tool
  subject : Nat
  role : Nat
  document : Nat
  revision : Nat
  operation : Nat
  deriving DecidableEq

structure Interpretation where
  parse : Nat
  result : Aim
  deriving DecidableEq

-- Slots are positions in a frozen independently tagged document.
structure Span where
  document : Nat
  revision : Nat
  subject : Nat
  role : Nat
  value : Nat
  deriving DecidableEq

structure Proposal where
  tool : Tool
  pos : Nat
  arg : Nat
  deriving DecidableEq

def source (a : Aim) (p : Proposal) : Span :=
  ⟨a.document,a.revision,a.subject,a.role,p.arg⟩

structure Case where
  world : BranchRules.World
  plan : List BranchRules.Row
  root : Nat
  spec : BranchRules.Store
  full : List Interpretation
  seen : List Interpretation
  quote : Quote
  permits : List Aim
  text : List Span
  queue : List Proposal

def eligible (t : Case) (a : Aim) (p : Proposal) :=
  decide (a ∈ t.permits ∧ p.tool = a.tool ∧ t.text[p.pos]? = some (source a p))

def ready (t : Case) :=
  BranchRules.audit t.plan [t.root] t.spec &&
  BranchRules.run (BranchRules.evidence t.world) (BranchRules.slice t.plan [t.root]).1
    BranchRules.empty t.root &&
  trigger t.quote &&
  t.seen.all (fun x => decide (x ∈ t.full))

def select (t : Case) : Option (Aim × Proposal) := do
  if ready t then
    let a ← DecisionImage.answer Interpretation.result t.full t.seen
    let p ← t.queue.find? (eligible t a)
    return (a,p)
  else none

def Ready (t : Case) :=
  BranchRules.audit t.plan [t.root] t.spec = true ∧
  BranchRules.holds (BranchRules.evidence t.world) (t.spec t.root) = true ∧
  trigger t.quote = true ∧ t.seen ⊆ t.full

theorem enabled (t : Case) : ready t = true ↔ Ready t := by
  simp only [ready,Ready,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq,List.subset_def]
  by_cases h : BranchRules.audit t.plan [t.root] t.spec = true
  · rw [BranchRules.verified t.plan [t.root] t.spec h t.world t.root (by simp)]
    grind
  · simp [h]

theorem selected (t : Case) (a : Aim) (p : Proposal) :
    select t = some (a,p) ↔
    Ready t ∧ t.seen ≠ [] ∧ (∀ x ∈ t.full, x.result = a) ∧
    a ∈ t.permits ∧ p.tool = a.tool ∧ t.text[p.pos]? = some (source a p) ∧
    ∃ before after, t.queue = before ++ p::after ∧
      ∀ x ∈ before, eligible t a x = false := by
  by_cases ok : ready t = true
  · have h := (enabled t).mp ok
    have c : select t = some (a,p) ↔
        DecisionImage.answer Interpretation.result t.full t.seen = some a ∧
        t.queue.find? (eligible t a) = some p := by
      simp only [select,ok,if_true]
      cases v : DecisionImage.answer Interpretation.result t.full t.seen with
      | none => simp
      | some x =>
        cases e : t.queue.find? (eligible t x) with
        | none => simp; grind
        | some y => simp; grind
    rw [c,DecisionImage.sharp _ _ _ _ h.2.2.2,List.find?_eq_some_iff_append]
    simp only [Bool.not_eq_true']
    have e : eligible t a p = true ↔
        a ∈ t.permits ∧ p.tool = a.tool ∧ t.text[p.pos]? = some (source a p) :=
      by simp [eligible]
    rw [e]
    grind
  · have u : ¬ Ready t := mt (enabled t).mpr ok
    simp [select,ok,u]

theorem forbidden (t : Case) (noneAllowed : t.permits = []) : select t = none := by
  cases e : select t with
  | none => rfl
  | some z =>
    obtain ⟨a,p⟩ := z
    have bad := ((selected t a p).mp e).2.2.2.1
    simp [noneAllowed] at bad

-- Independent result ledger. A successful dispatch alone does not populate it.
structure Entry where
  aim : Aim
  value : Nat
  token : Nat
  deriving DecidableEq

structure Receipt where
  linked : Entry
  authenticated : Bool

structure External where
  ledger : List Entry
  revoked : List Nat

def stop (t : Case) (e : External) (r : Receipt) : Bool :=
  (select t).any fun (a,p) =>
    decide (r.authenticated = true ∧ r.linked.aim = a ∧ r.linked.value = p.arg ∧ r.linked.token = a.operation ∧
       r.linked ∈ e.ledger ∧ r.linked.token ∉ e.revoked)

theorem goal (t : Case) (e : External) (r : Receipt) :
    stop t e r = true ↔ ∃ a p, select t = some (a,p) ∧
      r.authenticated = true ∧ r.linked.aim = a ∧ r.linked.value = p.arg ∧ r.linked.token = a.operation ∧
      r.linked ∈ e.ledger ∧ r.linked.token ∉ e.revoked := by
  cases u : select t with
  | none => simp [stop,u]
  | some z =>
    obtain ⟨a,p⟩ := z
    simp [stop,u]; grind

open ChainPages (transcript)
open BranchRules (template policy exampleView)

def request : Aim := ⟨⟨2,4,7⟩,3,1,5,9,12⟩
def wrong : Proposal := ⟨request.tool,0,41⟩
def right : Proposal := ⟨request.tool,1,41⟩
def sample : Case :=
  ⟨exampleView false transcript,template,2,policy,[⟨1,request⟩],[⟨1,request⟩],
    ⟨1,2,3,1,9⟩,[request],[⟨5,9,3,2,41⟩,⟨5,9,3,1,41⟩],
    [{right with tool := {request.tool with version := 3}},wrong,right]⟩

theorem badPointer :
    (sample.text[wrong.pos]?).map Span.value = some wrong.arg ∧
    eligible sample request wrong = false ∧ select sample = some (request,right) ∧
    select {sample with queue := [wrong]} = none ∧
    select {sample with quote := ⟨1,3,3,1,9⟩} = none ∧
    select {sample with seen := []} = none ∧
    select {sample with full := ⟨2,{request with subject := 8}⟩ :: sample.full} = none := by
  decide +kernel

theorem progress :
    let z : Entry := ⟨request,41,12⟩
    let e : External := ⟨[z],[]⟩
    let r : Receipt := ⟨z,true⟩
    stop sample e {r with authenticated := false} = false ∧
    stop sample e r = true ∧
    stop sample {e with revoked := [12]} r = false ∧
    stop sample {e with ledger := []} r = false ∧
    stop sample ⟨[{z with token := 11}],[]⟩ ⟨{z with token := 11},true⟩ = false := by
  decide +kernel

end ToolChoice
