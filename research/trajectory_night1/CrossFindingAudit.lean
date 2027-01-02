import FifthAxisAudit

namespace CrossFindingAudit
open JointOutcomeAudit ManifestAudit37 Cohort40 Mixed42 Mixed42Audit

-- An independent branch link asserts that an exact global value is also
-- constrained by this particular named branch. Unlinked alternatives do not
-- impose their bounds on that value.
abbrev BranchLink := Nat × Nat

def linkedPair (links : List BranchLink) (a b : Finding) : Bool :=
  match a,b with
  | .exactValue i x, .band j k lo hi =>
    if i = j ∧ (j,k) ∈ links then decide (lo ≤ x ∧ x ≤ hi) else true
  | .band j k lo hi, .exactValue i x =>
    if i = j ∧ (j,k) ∈ links then decide (lo ≤ x ∧ x ≤ hi) else true
  | _,_ => true

def compatible (links : List BranchLink) (fs : List Finding) : Bool :=
  fs.all (fun a => fs.all (linkedPair links a))

theorem cross_compatibility_iff (links : List BranchLink) (fs : List Finding) :
    compatible links fs = true ↔
    ∀ a ∈ fs, ∀ b ∈ fs, linkedPair links a b = true := by simp [compatible,List.all_eq_true]

theorem linked_exact_inside (links : List BranchLink) (fs : List Finding) (i k lo hi x : Nat)
    (h : compatible links fs = true) (hl : (i,k) ∈ links)
    (hx : Finding.exactValue i x ∈ fs) (hb : Finding.band i k lo hi ∈ fs) :
    lo ≤ x ∧ x ≤ hi := by
  have p := (cross_compatibility_iff links fs).mp h _ hx _ hb
  simpa [linkedPair,hl] using p

theorem linked_inconsistent_rejected (links : List BranchLink) (fs : List Finding) (i k lo hi x : Nat)
    (hl : (i,k) ∈ links) (hx : Finding.exactValue i x ∈ fs)
    (hb : Finding.band i k lo hi ∈ fs) (hn : ¬ (lo ≤ x ∧ x ≤ hi)) :
    compatible links fs = false := by
  cases h : compatible links fs
  · rfl
  · exact False.elim (hn (linked_exact_inside links fs i k lo hi x h hl hx hb))

theorem unlinked_not_imposed (links : List BranchLink) (i k lo hi x : Nat)
    (h : (i,k) ∉ links) :
    linkedPair links (.exactValue i x) (.band i k lo hi) = true := by simp [linkedPair,h]

theorem independent_gap_and_clash :
    compatible [] [.gap 4 0 1,.clash 4 0 1] = true := by decide

-- Named events, legal order constraints supplied independently. Distinct total
-- orderings may both satisfy the very same partial-order obligations.
def before (events : List Nat) (p : Nat × Nat) : Bool :=
  decide (p.1 ∈ events ∧ p.2 ∈ events ∧ events.idxOf p.1 < events.idxOf p.2)

def orderOK (events : List Nat) (edges : List (Nat × Nat)) : Bool :=
  decide events.Nodup && edges.all (before events)

theorem order_iff (events : List Nat) (edges : List (Nat × Nat)) :
    orderOK events edges = true ↔
    events.Nodup ∧ ∀ (p : Nat × Nat), p ∈ edges →
       p.1 ∈ events ∧ p.2 ∈ events ∧ events.idxOf p.1 < events.idxOf p.2 := by
  simp [orderOK,before,List.all_eq_true]

theorem distinct_orders_legal :
    orderOK [1,2,3] [(1,3),(2,3)] = true ∧ orderOK [2,1,3] [(1,3),(2,3)] = true ∧
      orderOK [3,1,2] [(1,3),(2,3)] = false ∧ orderOK [1,2] [(1,3)] = false ∧
      orderOK [1,2,3,1] [(1,3)] = false := by decide

structure CrossSpec where
  key : Nat × Nat
  links : List BranchLink
  edges : List (Nat × Nat)

structure Trace where
  key : Stamp
  events : List Nat

def specKey (s : CrossSpec) := s.key
def traceId (t : Trace) := t.key

def conditions (cs : CrossSpec) (truth : Truth) (r : Ticket) (tr : Trace) : Bool :=
  decide (cs.key = (truth.task,truth.version) ∧ pairId r.bill.key = cs.key ∧
    tr.key = r.bill.key) &&
  compatible cs.links truth.needed &&
  compatible cs.links r.findings &&
  orderOK tr.events cs.edges

def crossGate (b : Batch) (s : System) (specs : List CrossSpec) (traces : List Trace) : Bool :=
  decide ((specs.map specKey).Perm (keys b.other) ∧ (specs.map specKey).Nodup ∧
    (traces.map traceId).Perm (s.other.map fun r => r.bill.key) ∧ (traces.map traceId).Nodup) &&
  b.other.all (fun truth => specs.any (fun cs => s.other.any (fun r =>
    traces.any (fun tr => conditions cs truth r tr))))

theorem gate_witness (b : Batch) (s : System) (specs : List CrossSpec) (traces : List Trace)
    (truth : Truth) (ht : truth ∈ b.other) (h : crossGate b s specs traces = true) :
    ∃ cs ∈ specs, ∃ r ∈ s.other, ∃ tr ∈ traces,
      cs.key = (truth.task,truth.version) ∧ pairId r.bill.key = cs.key ∧
      tr.key = r.bill.key ∧ compatible cs.links truth.needed = true ∧
      compatible cs.links r.findings = true ∧ orderOK tr.events cs.edges = true := by
  simp only [crossGate,Bool.and_eq_true,List.all_eq_true,List.any_eq_true] at h
  obtain ⟨cs,hc,r,hr,tr,htr,hcond⟩ := h.2 truth ht
  simp only [conditions,Bool.and_eq_true,decide_eq_true_eq] at hcond
  exact ⟨cs,hc,r,hr,tr,htr,hcond.1.1.1.1,hcond.1.1.1.2.1,hcond.1.1.1.2.2,
    hcond.1.1.2,hcond.1.2,hcond.2⟩

-- Actual composition with the adopted audited four-axis checker, no replacement.
def checked (roster : List ClassifiedKey) (b : ClassifiedBatch)
    (s t d : System) (so tobs dobs : List Observation) (sh th dh : List Ledger)
    (δ : Vector4) (n : Nat) (specs : List CrossSpec) (traces : List Trace) : Bool :=
  auditedFixed roster b s t d so tobs dobs sh th dh δ n &&
  crossGate (toBatch b) s specs traces

theorem checked_safe (roster : List ClassifiedKey) (b : ClassifiedBatch)
    (s t d : System) (so tobs dobs : List Observation) (sh th dh : List Ledger)
    (δ : Vector4) (n : Nat) (specs : List CrossSpec) (traces : List Trace)
    (h : checked roster b s t d so tobs dobs sh th dh δ n specs traces = true) :
    auditedFixed roster b s t d so tobs dobs sh th dh δ n = true ∧
    crossGate (toBatch b) s specs traces = true := by simpa [checked] using h

theorem cross_kind_old_unique_not_enough :
    let t : Truth := ⟨8,1,[.exactValue 4 10,.band 4 7 2 3]⟩
    strictOther t = true ∧ compatible [(4,7)] t.needed = false ∧
      compatible [] t.needed = true := by decide

def demoSpecs : List CrossSpec := [⟨(8,1),[],[(1,3)]⟩,⟨(9,1),[],[(2,3)]⟩]
def demoTraces : List Trace := [⟨⟨0,8,1,1⟩,[1,3]⟩,⟨⟨0,9,1,1⟩,[2,3]⟩]

theorem gate_positive_demo :
    let s := demoSide 0 1 true
    let t := demoSide 1 10 false
    let d := demoSide 2 2 true
    checked (frozenRows classExample) classExample s t d
      (observedFinals s) (observedFinals t) (observedFinals d) [] [] []
      nilCost 1 demoSpecs demoTraces = true := by decide

theorem wrong_attempt_trace_rejected :
    crossGate (toBatch classExample) (demoSide 0 1 true) demoSpecs
      [⟨⟨0,8,1,2⟩,[1,3]⟩,⟨⟨0,9,1,1⟩,[2,3]⟩] = false := by decide
-- Both residuals compose with each other, not just with the old four-axis gate.
def jointFive (roster : List ClassifiedKey) (b : ClassifiedBatch)
    (s t d : System) (so tobs dobs : List Observation) (sh th dh : List Ledger)
    (δ4 : Vector4) (n : Nat) (i : Axis)
    (marksS marksD : List FifthAxisAudit.PreFallbackMark)
    (rowsD rowsS : List MatchedVolume36.Row) (δ5 : Nat) (num den err : Int)
    (specs : List CrossSpec) (traces : List Trace) : Bool :=
  FifthAxisAudit.fiveAxis roster b s t d so tobs dobs sh th dh δ4 n i
    marksS marksD rowsD rowsS δ5 num den err &&
    crossGate (toBatch b) s specs traces

theorem jointFive_iff (roster : List ClassifiedKey) (b : ClassifiedBatch)
    (s t d : System) (so tobs dobs : List Observation) (sh th dh : List Ledger)
    (δ4 : Vector4) (n : Nat) (i : Axis)
    (marksS marksD : List FifthAxisAudit.PreFallbackMark)
    (rowsD rowsS : List MatchedVolume36.Row) (δ5 : Nat) (num den err : Int)
    (specs : List CrossSpec) (traces : List Trace) :
    jointFive roster b s t d so tobs dobs sh th dh δ4 n i
      marksS marksD rowsD rowsS δ5 num den err specs traces = true ↔
    FifthAxisAudit.fiveAxis roster b s t d so tobs dobs sh th dh δ4 n i
      marksS marksD rowsD rowsS δ5 num den err = true ∧
      crossGate (toBatch b) s specs traces = true := by simp [jointFive]

theorem jointFive_demo :
    let s := demoSide 0 1 true
    let t := demoSide 1 10 false
    let d := FifthAxisAudit.demoFallbackSide
    jointFive (frozenRows classExample) classExample s t d
      (observedFinals s) (observedFinals t) (observedFinals d) [] [] []
      nilCost 1 0 (FifthAxisAudit.marksDemo false) (FifthAxisAudit.marksDemo true)
      (FifthAxisAudit.demoRows false) (FifthAxisAudit.demoRows true)
      0 100 1 0 demoSpecs demoTraces = true := by decide +kernel
end CrossFindingAudit
