import WitnessA

namespace ResourceA
open TraceA TransferA RunA JointA Closure19 GroupF19 Spine19

-- Reuse the frozen settlement *simulation*. No production operation is authorised here.
abbrev sys := twoStepPaymentSystem19
abbrev inp := twoStepNormalWorld19.xObs
abbrev empty : Study Nat := ⟨[],fun x y => decide (x = y),id⟩

def channel (time : Int) : World where
  current := fun _ _ c => some c.scope
  exchange := fun _ c =>
    some ⟨c,⟨c.matter,c.version,c.runId,c.scope,true,time,1⟩⟩

def history := channel 20260115
def later := channel 20260116
def logOf (d : Study Nat) (w : World) := execute sys inp d w 2
def output (d : Study Nat) (w : World) :=
  let j := logOf d w
  verify sys inp d w 2 j

-- Archive import is gated by the unassisted graph run, before any new request.
def fromArchive : Study Nat :=
  let j := logOf empty history
  {empty with db := if (verify sys inp empty history 2 j).isSome then
    [⟨sys.initTaskStateOf inp,j.log⟩] else []}

theorem imported :
    (output empty history).isSome = true ∧
    (freeze sys inp fromArchive).bank.length = 2 ∧
    (logOf empty history).log = (logOf fromArchive later).log ∧
    logOf empty history ≠ logOf empty later := by
  refine ⟨rfl,rfl,rfl,?_⟩
  intro h
  let time : Journal → Int
    | .step _ _ r _ => r.envelope.obsTime
    | _ => 0
  have e : (20260115 : Int) = 20260116 := congrArg time h
  contradiction

theorem sameObjective :
    Simulation (task sys inp) fromArchive.rel ∧
    WitnessA.sources (logOf empty later) = [.model,.model] ∧
    WitnessA.sources (logOf fromArchive later) = [.rule,.rule] ∧
    ∃ a, output empty later = some a ∧ output fromArchive later = some a ∧
      a.effectiveCap = 10000 ∧ a.returnAmount = 10000 ∧ a.excessAmount = 2 ∧
      sys.domainStatutoryCheck19 inp a = true := by
  have heq : ∀ x y, fromArchive.rel x y = true → x = y :=
    fun _ _ e => of_decide_eq_true e
  constructor
  · constructor
    · intro x y h
      rw [heq x y h]
      exact id
    · intro x y h a _ _
      rw [heq x y h]
      exact id
    · intro x y h a _ _ _ r _
      rw [heq x y h]
      exact decide_eq_true rfl
  · exact ⟨rfl,rfl,(output empty later).get (by rfl),rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Ordered decision sites; failed probes are retained, not just confirmed dispatches.
def offers : Journal → List Route
  | .step src _ _ t => src :: offers t
  | .pending src _ _ | .denied src _ => [src]
  | .uncovered => [.search]
  | .done | .exhausted => []

def attempt (src : Route) (xs : Log) : List Log :=
  if src = .rule then [] else [xs]

def decisionInputs : Log → Journal → List Log
  | xs,.step src c r t =>
      attempt src xs ++ decisionInputs (xs ++ [(c.tool,r.envelope.payload)]) t
  | xs,.pending src _ _ | xs,.denied src _ => attempt src xs
  | xs,.uncovered => [xs]
  | _,.done | _,.exhausted => []

theorem partition (j : Journal) (xs : Log) :
    (decisionInputs xs j).length + ((offers j).filter (· == .rule)).length =
      (offers j).length := by
  induction j generalizing xs with
  | step src c r t ih =>
    have step := ih (xs ++ [(c.tool,r.envelope.payload)])
    cases src <;> simp [decisionInputs,attempt,offers] <;> omega
  | denied src _ | pending src _ _ => cases src <;> rfl
  | done | uncovered | exhausted => rfl

-- The build phase tries the graph exactly after *both* replays have succeeded.
def buildInputs (j : Journal) : List Log :=
  match replayStateLog19 (derivedInitState19 sys inp) j.log with
  | none => []
  | some _ =>
    match replayTaskLog19 (sys.trueTaskSpecOf inp) (sys.authorityMaskOf inp)
        (sys.initTaskStateOf inp) j.log with
    | none => []
    | some _ => [j.log]

def allInputs (j : Journal) : List Log :=
  decisionInputs [] j ++ decisionInputs [] j ++ buildInputs j

-- Successful graph attempts get the frozen checked-array ledger. A rejected graph
-- invalidates this exact cost certificate; it is never counted as a zero-cost result.
def bill : List Log → Option CostVec19
  | [] => some CostVec19.zero
  | xs :: rest => do
      let c ← derivedCheckedArrayCostOpt19 sys inp xs
      let b ← bill rest
      return c.add b

def unitGraph := dagArrayExecCost19
  (layerNormAccBits19 sys.arch.candBitWidth sys.arch.lnDimBits) sys.sharedDAG19

theorem graphLedger :
    unitGraph.arithOps = 20 ∧ unitGraph.certOps = 38 ∧
    bill (allInputs (logOf empty history)) = some (CostVec19.scale 5 unitGraph) ∧
    bill (allInputs (logOf empty later)) = some (CostVec19.scale 5 unitGraph) ∧
    bill (allInputs (logOf fromArchive later)) = some unitGraph :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- A complete session includes the audit recomputation. It uses the archived
-- response function, not a second external submission. The policy is prepared once.
abbrev Prepared := Policy GroupA19.sampleImg19 Nat

structure Session where
  environment : World
  fuel : Nat

def transact (p : Prepared) (z : Session) :=
  let j := run p z.environment z.fuel (sys.initTaskStateOf inp) []
  let checked := run p z.environment z.fuel (sys.initTaskStateOf inp) []
  (j, if j = checked then deliver sys inp j else none)

theorem staged (d : Study Nat) (z : Session) :
    let j := execute sys inp d z.environment z.fuel
    transact (freeze sys inp d) z = (j, verify sys inp d z.environment z.fuel j) := rfl

def probeCount (p : Prepared) (j : Journal) :=
  -- Two passes, with List.filter scanning every cached row on each decision.
  2 * (offers j).length * p.bank.length

def searchCount (j : Journal) :=
  2 * ((offers j).filter (· == .search)).length

structure Report where
  released : Bool
  calls : Nat
  scans : Nat
  searches : Nat
  graphs : Nat
  charged : Option CostVec19
  deriving DecidableEq

def record (p : Prepared) (z : Session) : Report :=
  let (j,a) := transact p z
  let heads := allInputs j
  ⟨a.isSome,j.calls,probeCount p j,searchCount j,heads.length,bill heads⟩

def acceptedJob : Session := ⟨later,2⟩
def denied : Session := ⟨WitnessA.service 1 (some .commit),2⟩
def lost : Session := ⟨{later with exchange := fun _ _ => none},2⟩
def stale : Session := ⟨channel 20260201,2⟩
def short : Session := ⟨later,1⟩
def dry : Session := ⟨later,0⟩

-- One retained successful case and five counterfactual controls, not independent samples.
def suite := [acceptedJob,denied,lost,stale,short,dry]

def baselinePolicy := freeze sys inp empty
def candidate := freeze sys inp fromArchive

def row (ok : Bool) (calls scans searches graphs : Nat) : Report :=
  ⟨ok,calls,scans,searches,graphs,some (CostVec19.scale graphs unitGraph)⟩

theorem noDiscard :
    suite.map (record candidate) =
      [row true 2 8 0 1,row false 0 4 0 1,row false 1 4 0 1,
       row false 1 4 0 1,row false 0 4 2 3,row false 0 0 0 1] ∧
    suite.map (record baselinePolicy) =
      [row true 2 0 0 5,row false 0 0 0 3,row false 1 0 0 3,
       row false 1 0 0 3,row false 0 0 2 3,row false 0 0 0 1] := ⟨rfl,rfl⟩

-- The search branch spends its proposal and exhausts the menu without a call.
theorem shortfall :
    (transact candidate short).1 = .uncovered ∧
    (transact baselinePolicy short).1 = .uncovered ∧
    (record candidate short).charged = some (CostVec19.scale 3 unitGraph) ∧
    (sys.actionMenu.find? (safe (task sys inp) 0 (sys.initTaskStateOf inp))) = none :=
  ⟨rfl,rfl,rfl,rfl⟩

-- A graph attempt, a rule row read and a rescue search are distinct counters.
-- This function is only defined as an exact checked-DAG certificate for completed
-- graph evaluations; the attempt count and journal survive even if a graph rejected.
def checkedCost : List Report → Option CostVec19
  | [] => some CostVec19.zero
  | r::rs => do
      let c ← r.charged
      let b ← checkedCost rs
      return c.add b

theorem rejectedNotFree (r : Report) (rs : List Report) (h : r.charged = none) :
    checkedCost (r::rs) = none := by simp [checkedCost,h]

def firstBuild := record baselinePolicy ⟨history,2⟩
def measured (p : Prepared) := suite.map (record p)

theorem counts :
    checkedCost (firstBuild :: measured candidate) = some (CostVec19.scale 13 unitGraph) ∧
    checkedCost (measured baselinePolicy) = some (CostVec19.scale 18 unitGraph) ∧
    ((measured candidate).map Report.scans).sum = 24 ∧
    ((measured baselinePolicy).map Report.scans).sum = 0 ∧
    ((measured candidate).map Report.calls).sum = 4 ∧
    ((measured baselinePolicy).map Report.calls).sum = 4 ∧
    firstBuild.calls = 2 :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- All clock, binding, tool calls, reads and state verification are still live.
-- Count *transition applications* in cache certification by actual short-circuit paths.
-- Here the receipt alphabet is the existing singleton [1]. Nothing is sampled.
def q := task sys inp

def permits (s a : Nat) : Bool :=
  decide (a ∈ q.auth) && q.spec.stepLegal s a

def stopped : Nat → Nat → List Nat → Nat
  | _,_,[] => 0
  | n,s,a::as =>
      (if permits s a then 1 else 0) +
      if safe q n s a then 0 else stopped n s as

-- Fixed to the depth-one residual budget of the *actual* two-step seed.
-- The prefix state/check and transition are reached only when permitted.
def certTransitions (x : Row Nat) :=
  if permits x.state x.act then
    let next := q.spec.transition x.state x.act 1
    1 + if x.remaining = 1 && !q.spec.terminalGoal next then stopped 0 next q.menu else 0
  else 0

def seedRows := mine q fromArchive.db
def buildTransitions :=
  -- accepted replays the seed once; steps walks it once more.
  2 * (logOf empty history).log.length + (seedRows.map certTransitions).sum

theorem construction :
    q.spec.admissibleReceipts = [1] ∧
    seedRows = [⟨0,1,0⟩,⟨1,0,1⟩] ∧
    (seedRows.map certTransitions) = [2,1] ∧
    buildTransitions = 7 ∧ candidate.bank = seedRows := ⟨rfl,rfl,rfl,rfl,rfl⟩

-- A second, price-free metric. Instrument exactly the multiplications performed
-- by dotIntChecked, including multiplications by zero. Preserve each rejection.
def dotTicks : List Int → List Int → Option (Int × Nat)
  | [], [] => some (0,0)
  | w::ws, x::xs =>
    match dotTicks ws xs with
    | none => none
    | some (p,k) => some (w*x+p,k+1)
  | _, _ => none

theorem dotRefinement (ws xs : List Int) :
    dotTicks ws xs = (dotIntChecked ws xs).map (fun p => (p,ws.length)) := by
  induction ws generalizing xs with
  | nil => cases xs <;> rfl
  | cons w ws ih =>
    cases xs with
    | nil => rfl
    | cons x xs =>
      rw [dotTicks,ih,dotIntChecked]
      cases dotIntChecked ws xs <;> rfl

def weightCount : MultiOp19 → Nat
  | .affineDot _ _ weights => weights.length
  | _ => 0

def opTicks (input : Array Int) (op : MultiOp19) (parents : List Int) :
    Option (Int × Nat) :=
  match op with
  | .affineDot scale bias weights =>
    if scale = 0 then none
    else (dotTicks weights parents).map fun (p,k) =>
      (Delta.nearest (scale : Int) (bias+p),k)
  | other => (evalMultiOpArrayChecked19 input other parents).map (fun v => (v,0))

theorem opRefinement (input : Array Int) (op : MultiOp19) (parents : List Int) :
    opTicks input op parents =
      (evalMultiOpArrayChecked19 input op parents).map (fun v => (v,weightCount op)) := by
  cases op <;> try rfl
  rename_i d b ws
  simp only [opTicks,evalMultiOpArrayChecked19,dotRefinement]
  split
  · rfl
  · cases dotIntChecked ws parents <;> rfl

def stepTicks (input acc : Array Int) (node : MultiNode19) :
    Option (Array Int × Nat) :=
  if node.jacobian.length = node.parents.length then
    match gatherParentsArrayChecked19 acc node.parents with
    | none => none
    | some xs =>
      if checkDomainBoxes19 node.domainBox xs then
        (opTicks input node.op xs).map fun (v,k) => (acc.push v,k)
      else none
  else none

theorem stepRefinement (input acc : Array Int) (node : MultiNode19) :
    stepTicks input acc node =
      (evalMultiStepArrayChecked19 input acc node).map (fun a => (a,weightCount node.op)) := by
  simp only [stepTicks,evalMultiStepArrayChecked19]
  split
  · cases gatherParentsArrayChecked19 acc node.parents with
    | none => rfl
    | some xs =>
      simp only [opRefinement]
      split
      · cases evalMultiOpArrayChecked19 input node.op xs <;> rfl
      · rfl
  · rfl

def loopTicks (input : Array Int) : MultiDAG19 → Array Int → Option (Array Int × Nat)
  | [],acc => some (acc,0)
  | node::rest,acc =>
    match stepTicks input acc node with
    | none => none
    | some (next,k) => (loopTicks input rest next).map fun (v,t) => (v,k+t)

theorem loopRefinement (input acc : Array Int) (g : MultiDAG19) :
    loopTicks input g acc =
      (evalMultiLoopArrayChecked19 input g acc).map
        (fun out => (out,(g.map (fun node => weightCount node.op)).sum)) := by
  induction g generalizing acc with
  | nil => rfl
  | cons node rest ih =>
    rw [loopTicks,stepRefinement,evalMultiLoopArrayChecked19]
    cases evalMultiStepArrayChecked19 input acc node with
    | none => rfl
    | some next =>
      simp only [Option.map_some,ih,List.map_cons,List.sum_cons]
      cases evalMultiLoopArrayChecked19 input rest next <;> rfl

def graphTicks (xs : Log) : Option (Array Int × Nat) :=
  let c := derivedCutRepAt19 sys inp xs
  if inBitRange19 c then
    if WellFormedDAG19 c.coords.toArray.size sys.sharedDAG19 then
      loopTicks c.coords.toArray sys.sharedDAG19 #[]
    else none
  else none

theorem graphRefinement (xs : Log) :
    graphTicks xs = (derivedCheckedArrayOutAt19 sys inp xs).map (fun out => (out,6)) := by
  simp only [graphTicks,derivedCheckedArrayOutAt19,evalMultiArrayChecked19,loopRefinement]
  split
  · split <;> rfl
  · rfl

def ticks : List Log → Option Nat
  | [] => some 0
  | xs::rest => do
    let (_,k) ← graphTicks xs
    return k + (← ticks rest)

def work (j : Journal) := ticks (allInputs j)
def total (p : Prepared) : List Session → Option Nat
  | [] => some 0
  | z::zs => do
    let k ← work (transact p z).1
    return k + (← total p zs)

theorem noFreeSeed :
    work (logOf empty history) = some 30 ∧
    work (logOf empty later) = some 30 ∧
    work (logOf fromArchive later) = some 6 ∧
    total candidate suite = some 48 ∧ total baselinePolicy suite = some 108 :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- Count the exact invocation sites of the scorer: the branch test precedes predict.
def scoreSite (p : Prepared) (n s : Nat) (xs : Log) : List Log :=
  if (hits p.bank p.rel n s).isEmpty then [xs] else []

theorem decisionSite (p : Prepared) (n s : Nat) (xs : Log) :
    scoreSite p n s xs =
      match decideAt p n s xs with
      | none => [xs]
      | some (src,_) => attempt src xs := by
  unfold scoreSite decideAt
  cases hits p.bank p.rel n s with
  | cons a tail => rfl
  | nil =>
    simp only [choose,hits,List.filter_nil,List.map_nil]
    cases (p.predict xs).filter (fun a => decide (a ∈ p.task.menu) && safe p.task n s a) with
    | some a => rfl
    | none => cases p.task.menu.find? (safe p.task n s) <;> rfl

-- Dynamic count taken from the branching computation, independent of the journal tags.
def sites (p : Prepared) (w : World) : Nat → Nat → Log → List Log
  | 0,_,_ => []
  | n+1,s,xs =>
    if p.task.spec.terminalGoal s then [] else
    let first := scoreSite p n s xs
    match decideAt p n s xs with
    | none => first
    | some (_,a) =>
      let c := bindCall p s xs a
      if authorized w xs c then
        match w.exchange xs c with
        | none => first
        | some r =>
          if fresh w .receive xs c && bindOK p c r then
            first ++ sites p w n (p.task.spec.transition s a r.envelope.payload)
              (xs ++ [(a,r.envelope.payload)])
          else first
      else first

theorem liveLedger (p : Prepared) (w : World) (n s : Nat) (xs : Log) :
    sites p w n s xs = decisionInputs xs (run p w n s xs) := by
  induction n generalizing s xs with
  | zero => rw [sites,run]; split <;> rfl
  | succ n ih =>
    simp only [sites,run,decisionSite]
    by_cases t : p.task.spec.terminalGoal s = true
    · simp [t,decisionInputs]
    rw [if_neg t,if_neg t]
    cases d : decideAt p n s xs with
    | none => rfl
    | some pair =>
      obtain ⟨src,a⟩ := pair
      by_cases auth : authorized w xs (bindCall p s xs a) = true
      · simp only [auth,↓reduceIte]
        cases w.exchange xs (bindCall p s xs a) with
        | none => rfl
        | some r =>
          by_cases ok : (fresh w .receive xs (bindCall p s xs a) && bindOK p (bindCall p s xs a) r) = true
          · simp only [ok,↓reduceIte,decisionInputs,ih]; rfl
          · simp only [ok]; rfl
      · simp only [auth]; rfl

-- No arbitrary tariff, external success label or resource comparison premise.
theorem nonemptySaving :
    (∃ art, output empty later = some art ∧ output fromArchive later = some art ∧
      sys.domainStatutoryCheck19 inp art = true) ∧
    (∃ seed hot cold, work (logOf empty history) = some seed ∧
      total candidate suite = some hot ∧ total baselinePolicy suite = some cold ∧
      seed + hot < cold) ∧
    (measured candidate).length = 6 ∧ (measured baselinePolicy).length = 6 ∧
    firstBuild.calls + ((measured candidate).map Report.calls).sum >
      ((measured baselinePolicy).map Report.calls).sum := by
  obtain ⟨a,h1,h2,_,_,_,leg⟩ := sameObjective.2.2.2
  exact ⟨⟨a,h1,h2,leg⟩,
    ⟨30,48,108,noFreeSeed.1,noFreeSeed.2.2.2.1,noFreeSeed.2.2.2.2,by decide⟩,
    rfl,rfl,by rw [counts.2.2.2.2.2.2,counts.2.2.2.2.1,counts.2.2.2.2.2.1]; decide⟩

-- Consecutive invocations of the frozen policy in isolated simulations. No new
-- training examples and no claim that any physical state could be debited twice.
def repeated (p : Prepared) : Nat → Option Nat
  | 0 => some 0
  | n+1 => do
    let k ← work (transact p acceptedJob).1
    return k + (← repeated p n)

theorem amortized (n : Nat) :
    repeated candidate n = some (6*n) ∧ repeated baselinePolicy n = some (30*n) ∧
    (30 + 6*n < 30*n ↔ 2 ≤ n) := by
  induction n with
  | zero => exact ⟨rfl,rfl,by decide⟩
  | succ n ih =>
    have a : work (transact candidate acceptedJob).1 = some 6 := noFreeSeed.2.2.1
    have b : work (transact baselinePolicy acceptedJob).1 = some 30 := noFreeSeed.2.1
    simp only [repeated,a,b,ih.1,ih.2.1,Option.pure_def]
    exact ⟨congrArg some (by omega),congrArg some (by omega),by omega⟩

-- No claimed wall-clock saving. Expose the exact residual budget after charging
-- the seed, cache work, and any unequal work outside the scorer.
def accounted (unit shared : Nat) (other : List Nat) (count : Nat) :=
  count * unit + shared + other.sum

theorem residual (unit shared : Nat) (candidateOther baseOther : List Nat)
    (seed hot cold : Nat)
    (hseed : work (logOf empty history) = some seed)
    (hhot : total candidate suite = some hot)
    (hcold : total baselinePolicy suite = some cold) :
    (accounted unit shared candidateOther (seed + hot) <
        accounted unit shared baseOther cold ↔
      candidateOther.sum < 30 * unit + baseOther.sum) ∧
    (candidateOther.sum = baseOther.sum → 0 < unit →
      accounted unit shared candidateOther (seed + hot) <
        accounted unit shared baseOther cold) := by
  rw [noFreeSeed.1] at hseed
  rw [noFreeSeed.2.2.2.1] at hhot
  rw [noFreeSeed.2.2.2.2] at hcold
  cases hseed; cases hhot; cases hcold
  unfold accounted
  simp only [show 30 + 48 = 78 by decide]
  omega

end ResourceA
