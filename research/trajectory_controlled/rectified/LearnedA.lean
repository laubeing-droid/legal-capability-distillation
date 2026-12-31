import DynamicA
import InduceA

namespace LearnedA
open DynamicA

-- Observation at the decision point. No fields from the response being predicted.
def facts (s : Cursor) : InduceA.Obs :=
  [!s.blocked.isEmpty, !s.past.isEmpty, decide (s.limit ≤ 2), decide (s.pos % 2 = 0)]

-- Keep retry events in the state and source trail. Never learn them as positive page reads.
def rows : Cursor → Trail → List InduceA.Pair
  | _, .halt _ => []
  | s, .seen r t =>
    let tail := rows (accept s r) t
    match r.body with
    | .retry _ => tail
    | .pages _ => (facts s,r.echo.cap.tool)::tail

structure Sample where
  job : Job
  world : Host
  policy : Advice
  reserve : Nat
  fuel : Nat
  trail : Trail

def good (z : Sample) : Bool :=
  decide (z.job.first < z.job.stop) &&
    audit z.job z.world z.policy z.fuel (beginAt z.job z.reserve) z.trail &&
    decide (z.trail.finish = .complete)

def corpus (db : List Sample) : InduceA.Corpus :=
  (db.filter good).map fun z => rows (beginAt z.job z.reserve) z.trail

def advisor (b : InduceA.Book) : Advice := fun s => InduceA.predict b (facts s)
def train (db : List Sample) := InduceA.learn (corpus db)

theorem admitted (z : Sample) (h : good z = true) :
    z.trail = run z.job z.world z.policy z.fuel (beginAt z.job z.reserve) ∧
    z.trail.pieces = List.range' z.job.first (z.job.stop - z.job.first) ∧
    z.job.first < z.job.stop := by
  simp only [good,Bool.and_eq_true,decide_eq_true_eq] at h
  have e := (DynamicA.exact _ _ _ _ _ _).mp h.1.2
  refine ⟨e,?_,h.1.1⟩
  rw [e]
  exact coverage _ _ _ _ _ (e ▸ h.2)

theorem support (db : List Sample) (s : Cursor) (a : Nat) :
    a ∈ advisor (train db) s ↔
    ∃ z ∈ db, good z = true ∧ ∃ u ∈ rows (beginAt z.job z.reserve) z.trail,
      u.1.take (train db).depth = (facts s).take (train db).depth ∧ u.2 = a := by
  unfold advisor train
  rw [InduceA.source]
  constructor
  · rintro ⟨p,m,u,b,v⟩
    obtain ⟨z,mem,rfl⟩ := List.mem_map.mp m
    exact ⟨z,(List.mem_filter.mp mem).1,(List.mem_filter.mp mem).2,u,b,v⟩
  · rintro ⟨z,m,g,u,b,v⟩
    exact ⟨_,List.mem_map.mpr ⟨z,List.mem_filter.mpr ⟨m,g⟩,rfl⟩,u,b,v⟩

-- A bound on the number of consultations includes the failed final poll, even if no call was sent.
def probes : Trail → Nat
  | .seen _ t => 1 + probes t
  | .halt .complete | .halt .fuel => 0
  | .halt _ => 1

theorem pollBound (q : Job) (w : Host) (ad : Advice) (n : Nat) (s : Cursor) :
    probes (run q w ad n s) ≤ n := by
  induction n generalizing s with
  | zero => rw [run]; split <;> exact Nat.le_refl _
  | succ n ih =>
    rw [run]
    split
    · exact Nat.zero_le _
    split
    · rename_i reason _
      cases reason <;> simp [probes]
    · rw [probes,Nat.add_comm]; exact Nat.succ_le_succ (ih _)

-- A universal result for the learned policy: the conditional progress proof does not
-- rely on any empirical action being correct. Complete logs must cover the job exactly.
theorem auditedPolicy (db : List Sample) (q : Job) (w : Host) (reserve n : Nat)
    (t : Trail) :
    let s := beginAt q reserve
    let a := advisor (train db)
    audit q w a n s t = true ↔
      t = run q w a n s ∧ t.calls ≤ n ∧ probes t ≤ n ∧
      (t.finish = .complete → t.pieces = List.range' q.first (q.stop - q.first)) ∧
      (Service q w s → q.first ≤ q.stop → q.stop - q.first + reserve ≤ n →
        t.finish = .complete) := by
  let s := beginAt q reserve
  let ad := advisor (train db)
  constructor
  · intro h
    have e := (DynamicA.exact _ _ _ _ _ _).mp h
    subst t
    exact ⟨rfl,bounded q w ad n s,pollBound q w ad n s,coverage q w ad n s,
      fun live => progress q w ad live n s .root⟩
  · intro h
    exact (DynamicA.exact _ _ _ _ _ _).mpr h.1

-- Finite schedule witnesses, no physical document or service.
def oldJob : Job := ⟨17,Closure19.depositWitnessStamp19,0,4,4⟩
def newJob : Job := {oldJob with document := 91, first := 7, stop := 12, ceiling := 5}

def cap (q : Job) (id ep size : Nat) : Cap :=
  ⟨id,ep,q.document,q.scope,q.first,q.stop,size⟩

def plain : Advice := fun _ => []
def serve (v : Past → View) (payload : Request → Payload) : Host where
  view := v
  commit := fun xs _ => v xs
  reply := fun _ u => some ⟨u,payload u⟩
  receive := fun xs _ => v xs

def readPages (u : Request) := Payload.pages (List.range' u.start u.count)
def archive := serve (fun _ => ⟨[cap oldJob 4 1 2],[4]⟩) readPages
def seed : Sample :=
  ⟨oldJob,archive,plain,0,4,run oldJob archive plain 4 (beginAt oldJob 0)⟩
def model := train [seed]
def learned := advisor model

-- The slower service appears first. Neither its identifier nor the target document
-- was in the source trail. All parameters are regenerated from the new context.
def both := serve (fun _ => ⟨[cap newJob 1 8 1,cap newJob 4 9 5],[4,1]⟩) readPages
def read (h : Host) (ad : Advice) := run newJob h ad 6 (beginAt newJob 1)

def issued : Trail → List (Nat × Nat × Nat × Nat)
  | .seen r t => (r.echo.cap.tool,r.echo.cap.epoch,r.echo.start,r.echo.count)::issued t
  | .halt (.lost u) | .halt (.quarantined u _) => [(u.cap.tool,u.cap.epoch,u.start,u.count)]
  | .halt _ => []

theorem differentInput :
    good seed = true ∧ oldJob.document ≠ newJob.document ∧
    issued seed.trail = [(4,1,0,2),(4,1,2,2)] ∧
    model.depth = 0 ∧ model.rows = [([],4)] ∧
    issued (read both learned) = [(4,9,7,5)] ∧
    (read both learned).pieces = [7,8,9,10,11] ∧
    (read both plain).pieces = (read both learned).pieces ∧
    (read both learned).finish = .complete ∧ (read both plain).finish = .complete ∧
    (read both learned).calls = 1 ∧ (read both plain).calls = 5 :=
  ⟨rfl,by decide,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

-- Counterfactual perturbation: capability sizes swap, the same preference costs more.
def inverted := serve (fun _ => ⟨[cap newJob 1 8 5,cap newJob 4 9 1],[4,1]⟩) readPages

theorem slowdown :
    (read inverted learned).calls = 5 ∧ (read inverted plain).calls = 1 ∧
    (read inverted learned).pieces = (read inverted plain).pieces ∧
    (read inverted learned).finish = .complete ∧ (read inverted plain).finish = .complete :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

-- A bound business refusal lowers the ceiling. A newly available tool has a larger
-- capacity, but the admitted denial must still narrow the next request to two pages.
def shifting (xs : Past) : View :=
  if xs.isEmpty then ⟨[cap newJob 4 9 5],[4]⟩
  else ⟨[cap newJob 4 9 5,cap newJob 8 (10+xs.length) 4],[4,8]⟩

def reroute := serve shifting fun u => if u.cap.tool = 4 then .retry 2 else readPages u
def switched := read reroute learned

theorem replan :
    issued switched = [(4,9,7,5),(8,11,7,2),(8,12,9,2),(8,13,11,1)] ∧
    switched.finish = .complete ∧ switched.pieces = [7,8,9,10,11] ∧
    switched.calls = 4 ∧
    audit newJob reroute learned 6 (beginAt newJob 1) switched = true :=
  ⟨rfl,rfl,rfl,rfl,rfl⟩

def gone : Host := {reroute with
  commit := fun xs u =>
    if u.cap.tool = 8 then ⟨[cap newJob 8 12 4],[8]⟩ else shifting xs}

def withheld : Host := {reroute with
  receive := fun xs _ => if xs.isEmpty then shifting xs else ⟨(shifting xs).offered,[]⟩}

def malformed := serve shifting fun _ => .pages [7,7,7,7,7]

theorem denyNotComplete :
    let c := bind newJob (accept (beginAt newJob 1)
      ⟨bind newJob (beginAt newJob 1) (cap newJob 4 9 5),.retry 2⟩) (cap newJob 8 11 4)
    (read gone learned).finish = .revoked c ∧ (read gone learned).calls = 1 ∧
    (read withheld learned).calls = 2 ∧ (read withheld learned).pieces = [] ∧
    (read malformed learned).calls = 1 ∧ (read malformed learned).pieces = [] ∧
    audit newJob gone learned 6 (beginAt newJob 1) switched = false ∧
    audit newJob malformed learned 6 (beginAt newJob 1) (.halt .unavailable) = false :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

end LearnedA
