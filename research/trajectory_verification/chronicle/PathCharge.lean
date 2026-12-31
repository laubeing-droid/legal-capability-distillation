import JointScope

namespace PathCharge
open SeriesWatch
open Repair78 (sumOf Episode retryBill backup)

-- One fixed header per note includes time, advance flag and Count fields.
-- Count payload records separately, including each copied deadline and
-- each bell. These are logical records, not byte or cycle estimates.
def sourceRows : SourceChange → Nat
  | .stay => 0
  | .externalSheet _ => 1
  | .byReceipt _ msgs => 1 + msgs.length

def dates (row : Nat × Option (Nat × Watch19.Result)) : Nat :=
  match row.2 with
  | none => 0
  | some (_,r) => r.deadlines.length

def detail (n : Note) :=
  n.frame.facts.length + sourceRows n.frame.change + sumOf dates n.snapshot +
    n.fired.length + n.pending.length

def evidence (n : Note) := 1 + n.snapshot.length + detail n

-- Six existing incremental event counters. Validation and replay are
-- different runs; only incremental notes supply an execution counter.
def work (n : Note) :=
  paid Count.changes n + paid Count.keys n + paid Count.probes n +
    paid Count.visits n + paid Count.writes n + paid Count.checks n

def units (n : Note) := work n + evidence n

def overhead (ns : List Note) : Nat := sumOf units ns

def charge (c : RiskValue.Case) (w : Frontier17.World) (r : Nat × LawfulTree.Log)
    (ns : List Note) : Nat :=
  Choice20.charge (c.route r.1 w) + LawfulTree.bill c.terms.fee r.2 + overhead ns

theorem parts (c : RiskValue.Case) (w : Frontier17.World) (r : Nat × LawfulTree.Log)
    (ns : List Note) :
    charge c w r ns =
      Choice20.charge (c.route r.1 w) + LawfulTree.bill c.terms.fee r.2 + overhead ns := rfl

def ledger (x : Choice20.Route) (fee : Nat) (ns : List Note) :=
  x.diagnosis + x.search + sumOf (fun e => e.first.paid) x.work +
    sumOf retryBill x.work + sumOf backup x.work +
    sumOf Episode.audit x.work + sumOf Episode.rebuild x.work + fee +
    sumOf work ns + sumOf evidence ns

private theorem payments (es : List Episode) :
    sumOf Repair78.total es =
      sumOf (fun e => e.first.paid) es + sumOf retryBill es + sumOf backup es +
        sumOf Episode.audit es + sumOf Episode.rebuild es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp only [sumOf,ih,Repair78.total,Repair78.fixed]
    omega

theorem columns (ns : List Note) :
    overhead ns = sumOf work ns + sumOf evidence ns := by
  unfold overhead
  induction ns with
  | nil => rfl
  | cons n ns ih => simp only [sumOf,ih,units]; omega

theorem expanded (c : RiskValue.Case) (w : Frontier17.World) (r : Nat × LawfulTree.Log)
    (ns : List Note) :
    charge c w r ns = ledger (c.route r.1 w) (LawfulTree.bill c.terms.fee r.2) ns := by
  rw [parts,Choice20.charge,payments,columns,ledger]
  omega

-- A rejected timestamp still leaves the input, snapshot and pending list.
theorem stale (d : Domain) (x : Running) (f : Input) (h : f.time < x.base.floor) :
    let n := (incremental d x f).2
    n.advanced = false ∧ n.cost.isSome = true ∧ work n = 0 ∧
    units n = 1 + d.ids.length + (f.facts.length + sourceRows f.change +
      sumOf dates (photo d x.values) + x.queue.length) := by
  simp [incremental,h,work,paid,units,evidence,detail,photo]

private theorem measured (d : Domain) (x : Running) (f : Input) :
    let n := (incremental d x f).2
    n.cost.isSome = true ∧ n.snapshot.length = d.ids.length := by
  simp only [incremental]
  split <;> simp [photo]

theorem material (d : Domain) (x : Running) (fs : List Input) :
    let ns := (drive (incremental d) x fs).1
    (∀ n ∈ ns, n.cost.isSome = true) ∧
    sumOf evidence ns = fs.length * (1 + d.ids.length) + sumOf detail ns := by
  induction fs generalizing x with
  | nil => simp [drive,sumOf]
  | cons f fs ih =>
    obtain ⟨count,size⟩ := measured d x f
    obtain ⟨rest,cost⟩ := ih (incremental d x f).1
    simp only [drive,headNote,List.forall_mem_cons,sumOf,cost,List.length_cons,
      Nat.succ_mul,evidence,size]
    exact ⟨⟨count,rest⟩,by omega⟩

theorem recorded (d : Domain) (x : Running) (fs : List Input) :
    let ns := (drive (incremental d) x fs).1
    fs.length * (1 + d.ids.length) ≤ overhead ns := by
  dsimp only
  rw [columns,(material d x fs).2]
  omega

private theorem lengthEq {a : FieldGate.Permit} {fs : List Input}
    {ls : List PolicyDiary.Label} (b : FieldGate.Bound a fs ls) :
    fs.length = ls.length := by
  induction b with
  | nil => rfl
  | cons _ _ _ _ _ ih => simp [ih]

theorem auditedFloor (j : LiveChoice.Job) (ts : List Nat) (w : Frontier17.World)
    (r : Nat × LawfulTree.Log) (h : JointScope.Audit j ts w r) :
    let x := TimedLog.replay j.d j.s (TimedLog.frames j.c j.a ts r)
    Choice20.charge (j.c.route r.1 w) + LawfulTree.bill j.c.terms.fee r.2 +
      (r.2.length + 1) * (1 + j.d.ids.length) ≤ charge j.c w r x.1 := by
  have low := recorded j.d (openAt j.d j.s) (TimedLog.frames j.c j.a ts r)
  rw [lengthEq h.2.1] at low
  simp only [PolicyDiary.labels,List.length_append,List.length_map,List.length_cons,
    List.length_nil,Nat.zero_add] at low
  exact Nat.add_le_add_left low _

-- Reuse the exact incremental counter relations, for the whole diary
-- and independently for a single evaluated stream.
def Meter (t : (Note → Nat) → Nat) (size : Nat) :=
  t units = t evidence + t (paid Count.changes) + 4 * t (paid Count.keys) +
    t (paid Count.visits) + t (paid Count.writes) + t (paid Count.checks) ∧
  t units ≤ t evidence + 2 * t (paid Count.changes) + 4 * t (paid Count.keys) +
    2 * t (paid Count.visits) + t (fun n => n.fired.length) + size

private theorem addCosts (x : Diary Running) :
    total units x = total evidence x + total (paid Count.changes) x +
      total (paid Count.keys) x + total (paid Count.probes) x +
      total (paid Count.visits) x + total (paid Count.writes) x + total (paid Count.checks) x := by
  induction x with
  | finish => rfl
  | note n tail ih => simp only [total,units,work]; omega
  | fork l r il ir => simp only [total]; omega

theorem treeMeter (d : Domain) (s : Source) (p : Plan) :
    let x := run (incremental d) (openAt d s) p
    Meter (fun f => total f x) (noteCount p) := by
  obtain ⟨_,rate,writes,checks⟩ := wholeBill d s p
  have eq := addCosts (run (incremental d) (openAt d s) p)
  simp only [Meter]
  omega

private theorem prefixTotal (f : Note → Nat) (ns : List Note) (x : Diary Running) :
    total f (ns.foldr Diary.note x) = sumOf f ns + total f x := by
  induction ns with
  | nil => simp [sumOf]
  | cons n ns ih => simp [sumOf,total,ih,Nat.add_assoc]

theorem streamMeter (d : Domain) (s : Source) (fs : List Input) :
    let ns := (TimedLog.replay d s fs).1
    Meter (fun f => sumOf f ns) fs.length := by
  have count : noteCount (stem fs .stop) = fs.length := by
    induction fs with
    | nil => rfl
    | cons f fs ih =>
      change 1 + noteCount (stem fs .stop) = fs.length + 1
      omega
  have h := treeMeter d s (stem fs .stop)
  simp only [noPeek,run,prefixTotal,total,Nat.add_zero,count] at h
  exact h

-- Keep one occurrence per leaf, even for identical observation rows.
def paths : Diary Running → List (Path Running)
  | .finish x => [([],x)]
  | .note n p => (paths p).map (headNote n)
  | .fork p q => paths p ++ paths q

def leaves : Diary Running → Nat
  | .finish _ => 1
  | .note _ p => leaves p
  | .fork p q => leaves p + leaves q

def copies : Diary Running → Nat
  | .finish _ => 0
  | .note n p => units n * (leaves p - 1) + copies p
  | .fork p q => copies p + copies q

def independent (x : Diary Running) :=
  sumOf (fun z => overhead z.1) (paths x)

theorem multiplicity (x : Diary Running) : (paths x).length = leaves x ∧ 0 < leaves x := by
  induction x with
  | finish => exact ⟨rfl,Nat.one_pos⟩
  | note n p ih => simpa only [paths,List.length_map,leaves] using ih
  | fork p q ip iq =>
    simp only [paths,List.length_append,leaves]
    omega

private theorem addLists {A : Type} (f : A → Nat) (xs ys : List A) :
    sumOf f (xs ++ ys) = sumOf f xs + sumOf f ys := by
  induction xs with
  | nil => simp [sumOf]
  | cons x xs ih => simp [sumOf,ih,Nat.add_assoc]

private theorem sumHeads (n : Note) (xs : List (Path Running)) :
    sumOf (fun z => overhead z.1) (xs.map (headNote n)) =
      units n * xs.length + sumOf (fun z => overhead z.1) xs := by
  induction xs with
  | nil => simp [sumOf]
  | cons z zs ih =>
    rw [List.map_cons,sumOf,ih,sumOf,List.length_cons,Nat.mul_succ]
    have eq : overhead (headNote n z).1 = units n + overhead z.1 := rfl
    rw [eq]
    omega

theorem shared (x : Diary Running) :
    independent x = total units x + copies x := by
  unfold independent
  induction x with
  | finish => rfl
  | note n p ih =>
    rw [paths,sumHeads,(multiplicity p).1,ih,total,copies]
    have eq : units n * leaves p = units n * (leaves p - 1) + units n := by
      rw [← Nat.mul_succ]
      exact congrArg (units n * ·) (show leaves p = (leaves p - 1).succ by
        have := (multiplicity p).2
        omega)
    omega
  | fork p q ip iq =>
    rw [paths,addLists,ip,iq,total,copies]
    omega

theorem branches (x : Diary Running) (z : Path Running) :
    z ∈ paths x ↔ ∃ bs, follow x bs = some z := by
  induction x generalizing z with
  | finish s =>
    constructor
    · intro h
      exact ⟨[],by simp only [paths,List.mem_singleton] at h; rw [h]; rfl⟩
    · rintro ⟨bs,h⟩
      cases bs with
      | nil => cases h; exact List.mem_cons_self
      | cons => contradiction
  | note n p ih =>
    rw [paths,List.mem_map]
    constructor
    · rintro ⟨y,m,rfl⟩
      obtain ⟨bs,h⟩ := (ih _).mp m
      exact ⟨bs,by rw [follow,h]; rfl⟩
    · rintro ⟨bs,h⟩
      obtain ⟨y,a,b⟩ := Option.map_eq_some_iff.mp h
      exact ⟨y,(ih _).mpr ⟨bs,a⟩,b⟩
  | fork l r il ir =>
    rw [paths,List.mem_append,il,ir]
    constructor
    · rintro (⟨bs,h⟩|⟨bs,h⟩)
      · exact ⟨false::bs,h⟩
      · exact ⟨true::bs,h⟩
    · rintro ⟨bs,h⟩
      cases bs with
      | nil => contradiction
      | cons b bs => cases b; exact .inl ⟨bs,h⟩; exact .inr ⟨bs,h⟩

private theorem dominates (x : Diary Running) (z : Path Running) (m : z ∈ paths x) :
    overhead z.1 ≤ total units x := by
  induction x generalizing z with
  | finish s =>
    rw [paths,List.mem_singleton] at m
    subst z
    exact Nat.le_refl _
  | note n p ih =>
    obtain ⟨y,u,rfl⟩ := List.mem_map.mp m
    exact Nat.add_le_add_left (ih _ u) _
  | fork p q ip iq =>
    rw [total]
    rcases List.mem_append.mp m with u|u
    · exact Nat.le_trans (ip _ u) (Nat.le_add_right _ _)
    · exact Nat.le_trans (iq _ u) (Nat.le_add_left _ _)

theorem selected (d : Domain) (x : Running) (p : Plan) (bs : List Bool)
    (fs : List Input) (ok : route p bs = some fs) :
    let y := run (incremental d) x p
    let z := drive (incremental d) x fs
    z ∈ paths y ∧ overhead z.1 ≤ total units y ∧ total units y ≤ independent y := by
  have m := (branches (run (incremental d) x p) _).mpr
    ⟨bs,selectedRun _ _ _ _ _ ok⟩
  exact ⟨m,dominates _ _ m,by rw [shared]; exact Nat.le_add_right _ _⟩

private theorem foldPrice (ns : List Note) (x : Diary Running) :
    leaves (ns.foldr Diary.note x) = leaves x ∧
    independent (ns.foldr Diary.note x) = overhead ns * leaves x + independent x := by
  induction ns with
  | nil => simp [independent,overhead,sumOf]
  | cons n ns ih =>
    have one (p : Diary Running) :
        independent (.note n p) = units n * leaves p + independent p := by
      unfold independent
      rw [paths,sumHeads,(multiplicity p).1]
    refine ⟨ih.1,?_⟩
    rw [List.foldr_cons,one,ih.1,ih.2]
    change _ = (units n + overhead ns) * leaves x + _
    rw [Nat.add_mul,Nat.add_assoc]

theorem prefixBill (d : Domain) (x : Running) (fs : List Input) (p : Plan) :
    let z := drive (incremental d) x fs
    let tail := run (incremental d) z.2 p
    let all := run (incremental d) x (stem fs p)
    total units all = overhead z.1 + total units tail ∧
    independent all = overhead z.1 * leaves tail + independent tail := by
  dsimp only
  rw [noPeek]
  exact ⟨prefixTotal _ _ _,(foldPrice _ _).2⟩

-- Advance the schedule by occurrence, not by observation key. Exhausted
-- schedules keep the fork structure without inventing extra frames.
private def postAt (a : FieldGate.Permit) (ts : List Nat) (k : Nat) (b : Bool)
    (tail : Plan) : Plan :=
  match ts with
  | [] => tail
  | t::_ => .post (TimedLog.frame a t (.answer (k,b))) tail

def timeline (c : RiskValue.Case) (a : FieldGate.Permit) (ts : List Nat) :
    LawfulTree.Plan → Plan
  | .finish i => stem (TimedLog.frames c a ts (i,[])) .stop
  | .ask k y z => .split
    (postAt a ts k false (timeline c a ts.tail z))
    (postAt a ts k true (timeline c a ts.tail y))

def bits (p : LawfulTree.Plan) (w : Frontier17.World) :=
  (LawfulTree.run w p).2.map Prod.snd

theorem clocked (c : RiskValue.Case) (a : FieldGate.Permit) (ts : List Nat)
    (p : LawfulTree.Plan) (w : Frontier17.World) :
    route (timeline c a ts p) (bits p w) = some (TimedLog.frames c a ts (LawfulTree.run w p)) := by
  unfold bits
  induction p generalizing ts with
  | finish i =>
    have line (fs : List Input) : route (stem fs .stop) [] = some fs := by
      induction fs with
      | nil => rfl
      | cons f fs ih =>
        change (route (stem fs .stop) []).map (List.cons f) = _
        rw [ih]; rfl
    exact line _
  | ask k y z iy iz =>
    cases e : w k <;> cases ts <;>
      simp [timeline,postAt,LawfulTree.run,e,route,iy,iz,TimedLog.frames,
        PolicyDiary.labels,TimedLog.stamp]

def allNotes (j : LiveChoice.Job) (ts : List Nat) (p : LawfulTree.Plan) :=
  run (incremental j.d) (openAt j.d j.s) (timeline j.c j.a ts p)

def onePath (j : LiveChoice.Job) (ts : List Nat) (p : LawfulTree.Plan)
    (w : Frontier17.World) :=
  TimedLog.replay j.d j.s (TimedLog.frames j.c j.a ts (LawfulTree.run w p))

theorem allocated (j : LiveChoice.Job) (ts : List Nat) (p : LawfulTree.Plan)
    (w : Frontier17.World) :
    let x := allNotes j ts p
    let y := onePath j ts p w
    y ∈ paths x ∧ overhead y.1 ≤ total units x ∧ total units x ≤ independent x :=
  selected j.d (openAt j.d j.s) _ _ _ (clocked j.c j.a ts p w)

def addresses : Diary Running → List (List Bool)
  | .finish _ => [[]]
  | .note _ p => addresses p
  | .fork p q =>
    (addresses p).map (List.cons false) ++ (addresses q).map (List.cons true)

private theorem enumerate (x : Diary Running) :
    (addresses x).map (follow x) = (paths x).map some := by
  induction x with
  | finish => rfl
  | note n p ih =>
    have eq := congrArg (List.map (Option.map (headNote n))) ih
    simpa only [addresses,paths,List.map_map,Function.comp_def,Option.map_some] using eq
  | fork l r il ir =>
    simp only [addresses,paths,List.map_append,List.map_map,Function.comp_def,follow,il,ir]

-- For a list of worlds, equality with a full leaf census requires the
-- actual bit strings to cover every leaf exactly once, in any order.
def covered (j : LiveChoice.Job) (ts : List Nat) (p : LawfulTree.Plan)
    (ws : List Frontier17.World) : Bool :=
  decide ((ws.map (bits p)).Perm (addresses (allNotes j ts p)))

def outside (c : RiskValue.Case) (p : LawfulTree.Plan) (w : Frontier17.World) :=
  let r := LawfulTree.run w p
  Choice20.charge (c.route r.1 w) + LawfulTree.bill c.terms.fee r.2

def realized (j : LiveChoice.Job) (ts : List Nat) (p : LawfulTree.Plan)
    (w : Frontier17.World) :=
  charge j.c w (LawfulTree.run w p) (onePath j ts p w).1

private theorem sumMap {A : Type} (f : A → Nat) (xs : List A) :
    sumOf f xs = (xs.map f).sum := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sumOf,ih]

private theorem splitRows (j : LiveChoice.Job) (ts : List Nat) (p : LawfulTree.Plan)
    (ws : List Frontier17.World) :
    sumOf (realized j ts p) ws =
      sumOf (outside j.c p) ws + sumOf (fun w => overhead (onePath j ts p w).1) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    have eq : realized j ts p w = outside j.c p w + overhead (onePath j ts p w).1 := rfl
    rw [sumOf,eq,ih,sumOf,sumOf]
    omega

theorem batch (j : LiveChoice.Job) (ts : List Nat) (p : LawfulTree.Plan)
    (ws : List Frontier17.World) (full : covered j ts p ws = true) :
    let x := allNotes j ts p
    sumOf (realized j ts p) ws =
      sumOf (outside j.c p) ws + total units x + copies x := by
  let x := allNotes j ts p
  have access (w) : follow x (bits p w) = some (onePath j ts p w) :=
    selectedRun _ _ _ _ _ (clocked j.c j.a ts p w)
  have order : (ws.map (bits p)).Perm (addresses x) := of_decide_eq_true full
  have traces := order.map (follow x)
  rw [enumerate,List.map_map] at traces
  have sums := (traces.map (fun y => (y.map (fun z => overhead z.1)).getD 0)).sum_nat
  simp only [List.map_map,Function.comp_def,access,Option.map_some,Option.getD_some] at sums
  have same : sumOf (fun w => overhead (onePath j ts p w).1) ws = independent x := by
    rw [independent,sumMap,sumMap]
    exact sums
  rw [splitRows,same,shared,← Nat.add_assoc]

private def domain : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩

theorem rejected :
    let s : Source := ⟨fun _ => some ⟨1,7,.leaf ⟨0,[8,12]⟩⟩,fun _ => none,7⟩
    let f : Input := ⟨6,[(0,some 1)],by decide,.externalSheet 17⟩
    let n := (incremental domain (openAt domain s) f).2
    n.advanced = false ∧ work n = 0 ∧ n.pending.length = 2 ∧ overhead [n] = 8 := by
  decide +kernel

-- An empty primary response, a failed retry and a successful fallback.
private def segment : Episode :=
  ⟨5,⟨1,[7],true,.empty,2⟩,1,[⟨2,[8],true,.failed,3⟩],
   some ⟨3,[9],true,.ok,5⟩,7,11⟩

private def path (i : Nat) : Choice20.Route :=
  ⟨[i],true,100,100,0,13,17,[segment],[]⟩

private def request : LiveChoice.Job :=
  let c := {ObserveValue.exampleCase with
    terms := ⟨[0,1],[0,1],[0,1],fun _ => 1,fun _ => 1⟩
    first := [fun _ => false,fun k => k == 0,fun _ => true]
    command := fun i => RiskValue.order (path i)
    route := fun i _ => path i
    time := 4
    budget := 60
    limit := 2
    retryMax := 3
    backMax := 5}
  let a : FieldGate.Permit := ⟨9,[0,1,9],4⟩
  let v : FrozenOrders.Stamp := ⟨1,2,3,4⟩
  let s : Source := ⟨fun _ => some ⟨1,7,.leaf ⟨0,[]⟩⟩,fun _ => none,0⟩
  ⟨c,domain,s,a,FrozenOrders.freeze v c a,v⟩

private def query : LawfulTree.Plan :=
  .ask 0 (.ask 1 (.finish 1) (.finish 1)) (.finish 0)

theorem chargedRetry :
    let j := request
    let ts := [1,3,4]
    let w := fun _ : Nat => true
    let y := onePath j ts query w
    RiskValue.screen j.c query = true ∧ LiveChoice.ready j ts query = true ∧
    Choice20.charge (path 1) = 58 ∧ outside j.c query w = j.c.budget ∧
    overhead y.1 = 9 ∧ realized j ts query w = 69 ∧ j.c.budget < realized j ts query w := by
  decide +kernel

theorem unequal :
    let j := request
    let ts := [1,3,4]
    let x := allNotes j ts query
    let ws := j.c.first
    covered j ts query ws = true ∧
    (ws.map fun w => overhead (onePath j ts query w).1) = [6,9,9] ∧
    total units x = 21 ∧ copies x = 3 ∧ independent x = 24 ∧
    sumOf (outside j.c query) ws = 179 ∧ sumOf (realized j ts query) ws = 203 := by
  decide +kernel

theorem missing :
    let j := request
    let ts := [1,3,4]
    let x := allNotes j ts query
    let ws := fun b => List.replicate 3 (fun _ : Nat => b)
    let unit := fun w => overhead (onePath j ts query w).1
    (ws false).length = leaves x ∧ (ws true).length = leaves x ∧
    covered j ts query (ws false) = false ∧ covered j ts query (ws true) = false ∧
    sumOf unit (ws false) < total units x ∧ independent x < sumOf unit (ws true) := by
  decide +kernel

end PathCharge
