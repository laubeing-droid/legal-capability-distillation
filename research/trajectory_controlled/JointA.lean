import RunA

namespace JointA
open TraceA TransferA RunA Closure19 GroupF19 GroupE19
variable {S : Type} {f : Origin.Image}
variable (sys : BoundUnifiedSystem19 f S) (inp : Clocked.Input f)

def task : TraceA.Task S :=
  ⟨sys.trueTaskSpecOf inp,sys.authorityMaskOf inp,sys.actionMenu⟩

-- The model receives the same input and the committed prefix only.
def propose (xs : Log) : Option Nat := do
  let arr ← derivedCheckedArrayOutAt19 sys inp xs
  guard (allActionHeadsInBounds19 sys arr)
  match sys.actionMenu with
  | [] => none
  | a::as => some (argmaxMenu19 (derivedHeadScore19 sys arr) a as)

structure Study (S : Type) where
  db : List (Sample S)
  rel : S → S → Bool
  gap : S → Nat

variable (d : Study S)

def freeze : Policy f S :=
  ⟨derivedInitState19 sys inp,sys.authExpiryOf inp,d.gap,task sys inp,
    cache (task sys inp) d.db,d.rel,propose sys inp⟩

def execute (w : World) (n : Nat) :=
  run (freeze sys inp d) w n (sys.initTaskStateOf inp) []

theorem aligned :
    (freeze sys inp d).task.auth = (freeze sys inp d).frame.2.authorityMask ∧
    (freeze sys inp d).frame.2.stamp = sys.stampOf inp := ⟨rfl,rfl⟩

theorem joint (sim : Simulation (task sys inp) d.rel) (w : World) (n : Nat) :
    let p := freeze sys inp d
    let s := sys.initTaskStateOf inp
    let j := execute sys inp d w n
    j.calls ≤ n ∧ inspect p w n s [] j ∧
    (Service p w → win (task sys inp) n s = true → j.passed = true) ∧
    (j.passed = true → ∃ t,
      replayTaskLog19 (sys.trueTaskSpecOf inp) (sys.authorityMaskOf inp) s j.log = some t ∧
      (sys.trueTaskSpecOf inp).terminalGoal t = true ∧
      ∀ ar ∈ j.log, ar.1 ∈ sys.actionMenu ∧ ar.1 ∈ (derivedInitState19 sys inp).2.authorityMask ∧
        ar.2 ∈ (sys.trueTaskSpecOf inp).admissibleReceipts) := by
  let p := freeze sys inp d
  let s := sys.initTaskStateOf inp
  have ok : Ready p := ⟨sim,certified _ _⟩
  exact ⟨bounded p w n s [],inspectAll p ok w n s [],
    fun live => progress p ok w live n s [],
    fun h => audited p.task s _ (success p ok w n s [] h)⟩

-- Separate final release check. State replay may reject even a task-complete prefix.
def precheck (j : Journal) (art : Artifact19) : Bool :=
  let start := derivedInitState19 sys inp
  j.passed && match replayStateLog19 start j.log with
    | none => false
    | some stop => derivedTerminalAccept19 sys start stop j.log art

theorem formalOnly (j : Journal) (art : Artifact19) (h : precheck sys inp j art = true) :
    j.passed = true ∧ j.log ≠ [] ∧ art.role = .lhFormalDelivery ∧
    sys.domainStatutoryCheck19 inp art = true ∧
    ∃ stop, replayStateLog19 (derivedInitState19 sys inp) j.log = some stop ∧
      stop.2.openObligations = [] := by
  simp only [precheck,Bool.and_eq_true] at h
  obtain ⟨pass,check⟩ := h
  split at check
  · contradiction
  · rename_i stop e
    simp only [derivedTerminalAccept19,Bool.and_eq_true,decide_eq_true_eq] at check
    obtain ⟨⟨⟨role,_,_,_,_,closed,nonempty⟩,_⟩,law⟩ := check
    exact ⟨pass,nonempty,role,law,stop,e,closed⟩

theorem notAutomatic (art : Artifact19) :
    Journal.done.passed = true ∧ precheck sys inp .done art = false := by
  simp [precheck,Journal.passed,Journal.log,replayStateLog19,derivedTerminalAccept19]

-- This helper consumes the trusted output of run only; it does not authenticate an arbitrary journal.
def build (j : Journal) : Option Artifact19 := do
  let start := derivedInitState19 sys inp
  let stop ← replayStateLog19 start j.log
  let final ← replayTaskLog19 (sys.trueTaskSpecOf inp) (sys.authorityMaskOf inp)
    (sys.initTaskStateOf inp) j.log
  let out ← derivedCheckedArrayOutAt19 sys inp j.log
  guard (allActionHeadsInBounds19 sys out)
  return sys.buildArtifactOf stop final j.log out

def deliver (j : Journal) : Option Artifact19 :=
  (build sys inp j).filter fun art =>
    decide (art.runId = (derivedInitState19 sys inp).2.runId) && precheck sys inp j art

theorem delivered (j : Journal) (a : Artifact19) (h : deliver sys inp j = some a) :
    build sys inp j = some a ∧ a.runId = (derivedInitState19 sys inp).2.runId ∧
    j.passed = true ∧ j.log ≠ [] ∧ a.role = .lhFormalDelivery ∧
    sys.domainStatutoryCheck19 inp a = true ∧
    ∃ stop, replayStateLog19 (derivedInitState19 sys inp) j.log = some stop ∧
      stop.2.openObligations = [] := by
  simp only [deliver,Option.filter_eq_some_iff,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1,formalOnly sys inp j a h.2.2⟩

-- Replay against a frozen service transcript, never re-dispatch live operations.
def verify (w : World) (n : Nat) (j : Journal) :=
  if j = execute sys inp d w n then deliver sys inp j else none

theorem authentic (w : World) (n : Nat) (j : Journal) (a : Artifact19)
    (h : verify sys inp d w n j = some a) :
    j = execute sys inp d w n ∧ build sys inp j = some a ∧
    sys.domainStatutoryCheck19 inp a = true := by
  unfold verify at h
  split at h
  · rename_i e
    have r := delivered sys inp j a h
    exact ⟨e,r.1,r.2.2.2.2.2.1⟩
  · contradiction

-- Cost in one common unit. Charges are ceilings for complete phases, not successful kernels.
structure Tariff where
  finalAudit : Nat
  common : Nat
  scoreAndVerify : Nat
  rescue : Nat
  callAndBind : Nat

def branchCost (b : Tariff) : Route → Nat
  | .rule => b.common
  | .model => b.common + b.scoreAndVerify
  | .search => b.common + b.scoreAndVerify + b.rescue

def fee (b : Tariff) : Journal → Nat
  | .done | .exhausted => b.finalAudit
  | .uncovered => branchCost b .search + b.finalAudit
  | .denied src _ => branchCost b src + b.finalAudit
  | .pending src _ _ => branchCost b src + b.callAndBind + b.finalAudit
  | .step src _ _ t => branchCost b src + b.callAndBind + fee b t

def worst (b : Tariff) := branchCost b .search + b.callAndBind

theorem branchBound (b : Tariff) (src : Route) :
    branchCost b src + b.callAndBind ≤ worst b := by
  cases src <;> simp only [worst,branchCost] <;> omega

theorem allFees (p : Policy f S) (b : Tariff) (w : World) (n : Nat) (s : S) (xs : Log) :
    fee b (run p w n s xs) ≤ n * worst b + b.finalAudit := by
  induction n generalizing s xs with
  | zero => rw [run]; split <;> simp [fee]
  | succ n ih =>
    simp only [run,Nat.succ_mul]
    split
    · simp only [fee]; omega
    split
    · simp only [fee,worst]; omega
    rename_i src a eq
    have upper := branchBound b src
    split
    · split
      · simp only [fee]; omega
      · rename_i r e
        split
        · rw [fee]
          have u := ih (p.task.spec.transition s a r.envelope.payload)
            (xs ++ [(a,r.envelope.payload)])
          change branchCost b src + b.callAndBind + fee b (run p w n
            (p.task.spec.transition s a r.envelope.payload) (xs ++ [(a,r.envelope.payload)])) ≤ _
          omega
        · simp only [fee]; omega
    · simp only [fee]; omega

def searched : Journal → Bool
  | .step r _ _ t => decide (r = .search) || searched t
  | .pending r _ _ | .denied r _ => decide (r = .search)
  | .uncovered => true
  | _ => false

-- The numerator uses the independent acceptance gate, not status, action or score.
def tally (accept : Journal → Bool) : List Journal → Nat × Nat × Nat × Nat
  | [] => (0,0,0,0)
  | j::js =>
    let (a,b,c,d) := tally accept js
    if accept j then
      if searched j then (a,b+1,c,d) else (a+1,b,c,d)
    else
      if searched j then (a,b,c,d+1) else (a,b,c+1,d)

theorem denominator (accept : Journal → Bool) (js : List Journal) :
    let t := tally accept js
    t.1 + t.2.1 + t.2.2.1 + t.2.2.2 = js.length := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    cases x : tally accept js with
    | mk a tail =>
      obtain ⟨b,c,d⟩ := tail
      rw [x] at ih
      cases ha : accept j <;> cases hs : searched j <;>
        simp [tally,x,ha,hs] at * <;> omega

-- The comparison cannot discard any run and requires both systems to have met the same target.
structure Case (f : Origin.Image) (S : Type) where
  input : Clocked.Input f
  world : World
  fuel : Nat
  artifact : Artifact19

def result (z : Case f S) := execute sys z.input d z.world z.fuel

-- Same guard and independent state replay; the comparator has no mined rules.
def baseline (z : Case f S) : Journal :=
  let q := task sys z.input
  let s := sys.initTaskStateOf z.input
  let native := fun xs => (replayTaskLog19 q.spec q.auth s xs).map fun state =>
    sys.nativeSolver19 z.input state xs
  let p := { freeze sys z.input d with bank := [], predict := native }
  run p z.world z.fuel s []

theorem sameBatch (batch : List (Case f S)) (b : Tariff)
    (off cap : Nat) (actual lower native : Case f S → Nat)
    (original : Case f S → Artifact19)
    (nonempty : 0 < batch.length)
    (cert : ∀ z ∈ batch, Simulation (task sys z.input) d.rel)
    (both : ∀ z ∈ batch, deliver sys z.input (result sys d z) = some z.artifact ∧
      deliver sys z.input (baseline sys d z) = some (original z))
    (fixed : off ≤ cap)
    (boundA : ∀ z ∈ batch, actual z ≤ fee b (result sys d z))
    (boundB : ∀ z ∈ batch, lower z ≤ native z)
    (strict : cap + batchCaseCostSum19 (fun z => fee b (result sys d z)) batch <
      batchCaseCostSum19 lower batch) :
    (∀ z ∈ batch, (result sys d z).passed = true ∧ (baseline sys d z).passed = true ∧
      inspect (freeze sys z.input d) z.world z.fuel (sys.initTaskStateOf z.input) []
        (result sys d z) ∧
      actual z ≤ z.fuel * worst b + b.finalAudit) ∧
    off + batchCaseCostSum19 actual batch < batchCaseCostSum19 native batch := by
  refine ⟨?_,(batchListSummedCostDominance19 batch off cap actual _ lower native nonempty
    fixed boundA boundB strict).2⟩
  intro z m
  exact ⟨(delivered sys z.input _ _ (both z m).1).2.2.1,
    (delivered sys z.input _ _ (both z m).2).2.2.1,
    (joint sys z.input d (cert z m) z.world z.fuel).2.1,
    Nat.le_trans (boundA z m) (allFees _ _ _ _ _ _)⟩

end JointA
