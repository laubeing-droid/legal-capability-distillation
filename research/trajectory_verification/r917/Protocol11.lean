import Init

namespace Protocol11

-- A key names one immutable version of one logical subrequest. Identity,
-- authorization, atomicity and authentic external messages are host duties.
structure Key where
  tenant : Nat
  action : Nat
  item : Nat
  seq : Nat
  payload : Nat
  deriving DecidableEq

inductive Phase where
  | draft | sent | issued | rejected | accepted | effective | superseded | blocked
  deriving DecidableEq

inductive Goal where
  | accept | effect

def reached (g : Goal) (q : Phase) : Bool :=
  match g, q with
  | _, .effective | .accept, .accepted => true
  | _, _ => false

inductive Service where
  | atomic | quiet
  deriving DecidableEq

-- 'issued' records a durable filing, not a merits decision. The pending
-- count is hidden server state. Timeouts reveal no value of this count.
structure State where
  q : Phase := .draft
  pending : Nat := 0
  writes : Nat := 0
  reports : List (Key × Phase) := []
  deriving DecidableEq

inductive Body where
  | dispatch (copies : Nat)
  | arrive
  | expire
  | absent
  | cleared
  | notice (result : Phase)
  | timeout

structure Msg where
  key : Key
  permit : Bool
  body : Body

def store (s : Service) (x : State) : State :=
  if x.pending = 0 then x else
    {x with pending := x.pending-1,
            writes := if s = .atomic ∧ x.writes ≠ 0 then x.writes else x.writes+1}

def report (k : Key) (x : State) (q : Phase) : State :=
  {x with q := q, reports := (k,q) :: x.reports}

def act (s : Service) (k : Key) (x : State) : Body → State
  | .dispatch n =>
      if x.q = .draft then
        {x with q := .sent, pending := x.pending + (if s = .atomic then n+1 else 1)}
      else x
  | .arrive => store s x
  | .expire => {x with pending := x.pending-1}
  | .timeout | .absent => x
  | .cleared =>
      if x.q = .sent ∧ x.pending = 0 ∧ x.writes = 0 then report k x .draft else x
  | .notice q =>
      if x.writes = 1 ∧
         ((x.q = .sent ∧ q = .issued) ∨
          ((x.q = .sent ∨ x.q = .issued) ∧
            (q = .rejected ∨ q = .accepted ∨ q = .blocked)) ∨
          (x.q = .accepted ∧ q = .effective) ∨
          ((x.q = .accepted ∨ x.q = .effective) ∧ q = .superseded))
      then report k x q else x

-- Arrival/expiry finish requests authorized earlier; new client calls
-- need a fresh grant. Revocation must not erase an already queued write.
def enabled (k : Key) (m : Msg) : Bool :=
  decide (m.key = k) && match m.body with
    | .arrive | .expire => true
    | _ => m.permit

def step (s : Service) (k : Key) (x : State) (m : Msg) :=
  if enabled k m then act s k x m.body else x

def run (s : Service) (k : Key) (trace : List Msg) :=
  trace.foldl (step s k) {}

def Safe (s : Service) (k : Key) (x : State) : Prop :=
  x.writes ≤ 1 ∧
  (s = .quiet → x.pending + x.writes ≤ 1) ∧
  (x.q = .draft → x.pending = 0 ∧ x.writes = 0) ∧
  (∀ g, reached g x.q = true → x.writes = 1 ∧ (k,x.q) ∈ x.reports)

private theorem unchanged {s : Service} {k : Key} {x y : State}
    (h : Safe s k x) (q : y.q = x.q) (l : y.reports = x.reports)
    (p : y.pending ≤ x.pending) (w : y.writes = x.writes) : Safe s k y := by
  unfold Safe at *
  rw [q,l,w]
  exact ⟨h.1,fun eq => Nat.le_trans (Nat.add_le_add_right p _) (h.2.1 eq),
    fun d => ⟨Nat.eq_zero_of_le_zero (Nat.le_trans p (Nat.le_of_eq (h.2.2.1 d).1)),(h.2.2.1 d).2⟩,
    h.2.2.2⟩

private theorem committed {s : Service} {k : Key} {x : State} (h : Safe s k x) :
    Safe s k (store s x) := by
  unfold store
  split
  · exact h
  · rename_i p
    have old := h.1
    have nd : x.q ≠ .draft := fun dr => p (h.2.2.1 dr).1
    have le : (if s = .atomic ∧ x.writes ≠ 0 then x.writes else x.writes+1) = 1 := by
      cases s with
      | atomic => simp; split <;> omega
      | quiet => have ht := h.2.1 rfl; simp; omega
    refine ⟨by simp [le],?_,fun e => False.elim (nd e),?_⟩
    · intro e
      have ht := h.2.1 e
      simp only [le]
      omega
    · intro g done
      exact ⟨le,(h.2.2.2 g done).2⟩

private theorem progress {s : Service} {k : Key} {x : State} (h : Safe s k x)
    (m : Msg) : Safe s k (step s k x m) := by
  unfold step
  split
  · cases m.body with
    | dispatch n =>
      simp only [act]
      split
      · rename_i dr
        have ⟨p,w⟩ := h.2.2.1 dr
        refine ⟨h.1,fun e => ?_,by simp,?_⟩
        · simp [e,p,w]
        · intro g
          cases g <;> simp [reached]
      · exact h
    | arrive => exact committed h
    | expire => exact unchanged h rfl rfl (Nat.sub_le _ _) rfl
    | absent | timeout => exact h
    | cleared =>
      simp only [act]
      split
      · rename_i reset
        refine ⟨h.1,h.2.1,fun _ => reset.2,?_⟩
        intro g
        cases g <;> simp [reached,report]
      · exact h
    | notice q =>
      simp only [act]
      split
      · rename_i guard
        exact ⟨h.1,h.2.1,fun e => by change q = .draft at e; grind,
          fun _ _ => ⟨guard.1,List.mem_cons_self⟩⟩
      · exact h
  · exact h

theorem singleEffect (s : Service) (k : Key) (trace : List Msg) :
    Safe s k (run s k trace) := by
  have loop : ∀ (ms : List Msg) (x : State), Safe s k x →
      Safe s k (ms.foldl (step s k) x) := by
    intro ms
    induction ms with
    | nil => exact fun _ h => h
    | cons m ms ih => exact fun _ h => ih _ (progress h m)
  apply loop
  refine ⟨by decide,fun _ => by decide,by simp,?_⟩
  intro g
  cases g <;> simp [reached]

theorem guarded (s : Service) (k j : Key) (x : State) (n : Nat) (permit : Bool) :
    step s k x ⟨j,permit,.dispatch n⟩ ≠ x →
      j = k ∧ permit = true ∧ x.q = .draft := by
  simp [step,enabled,act]
  split <;> grind

theorem noOrdinaryRetry (s : Service) (k : Key) (x : State)
    (openReq : x.q ≠ .draft) (n : Nat) :
    step s k (step s k x ⟨k,true,.absent⟩) ⟨k,true,.dispatch n⟩ = x := by
  simp [step,enabled,act,openReq]

def batch (s : Service) (g : Goal) (keys : List Key) (ms : List Msg) :=
  keys.all fun k => reached g (run s k ms).q

theorem batchAudit (s : Service) (g : Goal) (ks : List Key) (ms : List Msg)
    (ok : batch s g ks ms = true) (k : Key) (mem : k ∈ ks) :
    let x := run s k ms
    x.writes = 1 ∧ (k,x.q) ∈ x.reports ∧
      (x.q = .effective ∨ (g = .accept ∧ x.q = .accepted)) := by
  have reachedGoal := List.all_eq_true.mp ok k mem
  have h := (singleEffect s k ms).2.2.2 g reachedGoal
  refine ⟨h.1,h.2,?_⟩
  cases g <;> cases e : (run s k ms).q <;> simp [reached,e] at reachedGoal ⊢

def revision (k : Key) (q : Phase) (payload : Nat) (human : Bool) : Option (Key × Key) :=
  if (q = .accepted ∨ q = .effective) ∧ human ∧ payload ≠ k.payload then
    some (k,{k with seq := k.seq+1,payload := payload})
  else none

theorem amendment (k : Key) (q : Phase) (p : Nat) (h : Bool) (link : Key × Key)
    (ok : revision k q p h = some link) :
    reached .accept q = true ∧ h = true ∧ link.1 = k ∧ link.2 ≠ k ∧ p ≠ k.payload := by
  unfold revision at ok
  split at ok
  · rename_i valid
    obtain ⟨ha,hb,hc⟩ := valid
    cases ok
    rcases ha with rfl|rfl <;> simp [reached,hb,hc] <;> exact fun e => hc (congrArg Key.payload e)
  · contradiction

-- Same negative observation in two histories. In the delayed history
-- both pending writes may later commit, even with a linearizable read.
def blind (pending : Nat) (resend : Bool) := pending + if resend then 1 else 0

theorem ambiguous :
    ¬ ∃ resend : Bool, blind 0 resend = 1 ∧ blind 1 resend ≤ 1 := by
  decide

theorem concurrent :
    let remote : State := {q := .sent, pending := 2}
    (store .quiet (store .quiet remote)).writes = 2 ∧
    (store .atomic (store .atomic remote)).writes = 1 ∧
    ¬reached .accept .issued ∧ ¬reached .accept .blocked ∧
    ¬reached .effect .superseded := by
  decide

-- One live capability checked at the dispatch boundary.
structure Grant where
  key : Key
  epoch : Nat
  valid : Bool

def submit (s : Service) (k : Key) (epoch n : Nat) (x : State) (g : Grant) :=
  step s k x ⟨g.key, g.valid && decide (g.epoch = epoch), .dispatch n⟩

theorem liveGrant (s : Service) (k : Key) (t n : Nat) (x : State) (g : Grant)
    (h : submit s k t n x g ≠ x) :
    g.key = k ∧ g.valid = true ∧ g.epoch = t ∧ x.q = .draft := by
  have ⟨ke,ok,q⟩ := guarded s k g.key x n _ h
  simpa [ke,q] using ok

theorem resetNeedsSilence (s : Service) (k : Key) (x : State) (m : Msg)
    (old : x.q ≠ .draft) (reset : (step s k x m).q = .draft) :
    m.key = k ∧ m.permit = true ∧ m.body = .cleared ∧
    x.pending = 0 ∧ x.writes = 0 := by
  unfold step at reset
  split at reset
  · rename_i valid
    cases hm : m.body <;> simp [act,store,hm,old] at reset
    all_goals split at reset <;> simp [report,old] at reset
    · simp [enabled,hm] at valid
      grind
    · grind
  · contradiction

def poll (s : Service) (k : Key) (x : State) (K : Nat) (xs : List Phase) :=
  (xs.take K).foldl (fun y q => step s k y ⟨k,true,.notice q⟩) x

theorem waiting (s : Service) (k : Key) (x : State) (K : Nat) (atIssue : x.q = .issued) :
    poll s k x K (List.replicate K .issued) = x ∧ reached .accept x.q = false ∧
    1 < 1 + (List.replicate (K+1) Phase.issued).length := by
  unfold poll
  rw [List.take_of_length_le (by simp)]
  refine ⟨?_,by simp [atIssue,reached],by simp⟩
  induction K with
  | zero => rfl
  | succ K ih =>
    rw [List.replicate_succ,List.foldl_cons]
    simpa [step,enabled,act,atIssue] using ih

def negative (scope : List Nat) (more certified : Bool) (pages : List (Nat × Bool)) : Bool :=
  certified && !more && !scope.isEmpty &&
    (scope.all fun p => pages.contains (p,false)) && (pages.all fun p => !p.2)

theorem completeNegative (scope : List Nat) (more certified : Bool)
    (pages : List (Nat × Bool)) (hit : Nat → Bool)
    (auth : ∀ t ∈ pages, hit t.1 = t.2)
    (ok : negative scope more certified pages = true) :
    certified = true ∧ more = false ∧ scope ≠ [] ∧ ∀ p ∈ scope, hit p = false := by
  simp [negative] at ok
  refine ⟨ok.1.1.1.1, ok.1.1.1.2, ok.1.1.2, ?_⟩
  exact fun p mem => auth (p,false) (ok.1.2 p mem)

theorem cutoff :
    negative [0,1] false true [(0,false)] = false ∧
    negative [0] true true [(0,false)] = false ∧
    negative [0] false true [(0,false)] = true ∧
    negative [0,1] false true [(0,false),(1,true)] = false := by
  decide

-- A block is an independently constrained Cartesian factor. Its local rows
-- may already have been narrowed. The predicate comes from the contract.
abbrev Tuple := List Nat

inductive Cert where
  | marginalBad (j v : Nat)
  | coupledNogood (j v k w : Nat) (extra : List (Nat × Nat))

def denies (c : Cert) (x : Tuple) : Bool :=
  match c with
  | .marginalBad j v => x[j]? == some v
  | .coupledNogood j v k w more =>
    j != k && x[j]? == some v && x[k]? == some w &&
    more.all fun e => x[e.1]? == some e.2

structure Block where
  legal : Tuple → Bool
  live : List Tuple

def solutions (b : Block) := b.live.filter b.legal

def patch (b : Block) (x : Tuple) (c : Cert) : Option Block :=
  if x ∈ b.live ∧ denies c x ∧
     (b.live.all (fun t => !denies c t || !b.legal t)) ∧
     !((solutions b).isEmpty) then
    some {b with live := b.live.filter fun t => !denies c t}
  else none

theorem localElimination {b b' : Block} {x : Tuple} {c : Cert}
    (h : patch b x c = some b') :
    (∀ t, t ∈ b'.live ↔ t ∈ b.live ∧ denies c t = false) ∧
    x ∈ b.live ∧ x ∉ b'.live ∧ b'.legal = b.legal ∧
    solutions b' = solutions b ∧ b'.live.length - 1 < b.live.length - 1 := by
  unfold patch at h
  split at h
  · rename_i ok
    obtain ⟨mem,dx,checked,feas⟩ := ok
    cases h
    have preserved : (b.live.filter fun t => !denies c t).filter b.legal = solutions b := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro t ht
      have verified := List.all_eq_true.mp checked t ht
      cases he : denies c t <;> simp [he] at verified ⊢
      assumption
    refine ⟨by simp,mem,by simp [dx],rfl,preserved,?_⟩
    have lt : (b.live.filter fun t => !denies c t).length < b.live.length := by
      apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
      intro eq
      have bad := List.length_filter_eq_length_iff.mp eq x mem
      simp [dx] at bad
    have pos : 0 < (b.live.filter fun t => !denies c t).length := by
      rw [← preserved] at feas
      cases he : b.live.filter (fun t => !denies c t) <;> simp [he] at feas ⊢
    exact Nat.sub_lt_sub_right pos lt
  · contradiction

def potential (bs : List Block) := (bs.map (fun b => b.live.length - 1)).sum

-- Each accepted local edit changes one block, retaining all siblings.
inductive Repairs : List Block → List Block → Nat → Prop where
  | done (bs) : Repairs bs bs 0
  | fixOne {pre post tail : List Block} {b b' : Block} {x : Tuple} {c : Cert} {n : Nat}
      (a : patch b x c = some b')
      (rest : Repairs (pre ++ b'::post) tail n) :
      Repairs (pre ++ b::post) tail (n+1)

theorem repairsBound {bs endBs : List Block} {n : Nat} (h : Repairs bs endBs n) :
    endBs.map solutions = bs.map solutions ∧ n + potential endBs ≤ potential bs := by
  induction h with
  | done bs => simp
  | fixOne a _ ih =>
    obtain ⟨_,_,_,_,eq,lt⟩ := localElimination a
    constructor
    · rw [ih.1]
      simp [eq]
    · have rem := ih.2
      simp [potential,List.sum_append] at rem ⊢
      omega

-- Tests exercise actual masks rather than merely counting rows.
def courts : Block := ⟨fun t => t[0]? != t[1]?, [[0,0],[0,1],[1,0],[1,1]]⟩

theorem coupledCounter :
    denies (.marginalBad 0 0) [0,1] = true ∧
    [0,1] ∈ solutions courts ∧
    (patch courts [0,0] (.marginalBad 0 0)).isNone = true ∧
    (patch courts [0,0] (.coupledNogood 0 0 1 0 [])).map Block.live =
      some [[0,1],[1,0],[1,1]] ∧
    (patch courts [0,0] (.coupledNogood 0 0 1 0 []) >>= fun b =>
       patch b [0,0] (.coupledNogood 0 0 1 0 [])).isNone = true := by
  decide

-- Offsets r-1 count earlier incorrect values at fixed coordinate order.
def advance : Nat → List Nat → List Nat
  | 0, rs => rs
  | n+1, rs => (advance n rs).map fun v => v-1

theorem parallelRank (n : Nat) (rs : List Nat) :
    (advance n rs).all (· == 0) = true ↔ ∀ v ∈ rs, v ≤ n := by
  have formula : advance n rs = rs.map (fun v => v-n) := by
    induction n with
    | zero => simp [advance]
    | succ n ih =>
      simp [advance,ih,List.map_map,Function.comp_def,Nat.sub_sub]
  simp [formula,Nat.sub_eq_zero_iff_le]

theorem retriesNotCalls :
    (advance 1 [1,2,1,0]).all (· == 0) = false ∧
    (advance 2 [1,2,1,0]).all (· == 0) = true ∧
    potential [⟨fun _ => true,[[0]]⟩] = 0 := by
  decide

def domainAt : List Block → Nat → List Tuple
  | [], _ => []
  | b::_, 0 => b.live
  | _::bs, i+1 => domainAt bs i

private theorem shrink {b b' : Block} {x : Tuple} {c : Cert}
    (h : patch b x c = some b') (pre post : List Block) (i : Nat) (t : Tuple) :
    t ∈ domainAt (pre ++ b'::post) i → t ∈ domainAt (pre ++ b::post) i := by
  induction pre generalizing i with
  | nil =>
    cases i with
    | zero => exact fun ht => ((localElimination h).1 _ |>.mp ht).1
    | succ i => exact id
  | cons b pre ih => cases i with
    | zero => exact id
    | succ i => exact ih i

private theorem shrinking {bs endBs : List Block} {n : Nat} (h : Repairs bs endBs n)
    (i : Nat) (t : Tuple) : t ∈ domainAt endBs i → t ∈ domainAt bs i := by
  induction h with
  | done => exact id
  | fixOne edit _ ih => exact fun ht => shrink edit _ _ i t (ih ht)

theorem excludedForever {b b' : Block} {x : Tuple} {c : Cert}
    (h : patch b x c = some b') (pre post : List Block) {endBs : List Block}
    {n : Nat} (later : Repairs (pre ++ b'::post) endBs n)
    (t : Tuple) (killed : denies c t = true) : t ∉ domainAt endBs pre.length := by
  intro live
  have atEdit := shrinking later pre.length t live
  have projection : ∀ u : List Block, domainAt (u ++ b'::post) u.length = b'.live := by
    intro u
    induction u with
    | nil => rfl
    | cons _ _ ih => exact ih
  rw [projection] at atEdit
  have d := ((localElimination h).1 t |>.mp atEdit).2
  simp [d] at killed

-- The acceptable axis tuples and canonical payloads are frozen by
-- independent adjudication. No item can be removed by the candidate.
structure Axes where
  exec : Nat
  decision : Nat
  review : Nat
  completeness : Nat
  interruption : Nat
  certificate : Nat
  deriving DecidableEq

inductive Verdict where
  | solved (claim : Nat)
  | missing (required : List Nat)
  | conflict (arcs : List (Nat × Nat))
  | discretion (lower upper : Int) (factors : List Nat)
  deriving DecidableEq

structure Task where
  service : Service
  milestone : Goal
  keys : List Key
  answers : List (Axes × Verdict)

structure Record where
  axes : Axes
  verdict : Verdict
  checked : Bool
  audit : List Msg

def passes (t : Task) (r : Record) : Bool :=
  r.checked && decide ((r.axes,r.verdict) ∈ t.answers) &&
  batch t.service t.milestone t.keys r.audit

structure Case where
  task : Task
  student : Record
  teacher : Record
  callback : Bool
  frontErr : Bool

def auto (a : Case) : Bool := !a.callback && passes a.task a.student

theorem autonomous (a : Case) (h : auto a = true) :
    a.callback = false ∧ a.student.checked = true ∧
    (a.student.axes,a.student.verdict) ∈ a.task.answers ∧
    ∀ k ∈ a.task.keys,
      let x := run a.task.service k a.student.audit
      x.writes = 1 ∧ (k,x.q) ∈ x.reports ∧
      (x.q = .effective ∨ (a.task.milestone = .accept ∧ x.q = .accepted)) := by
  simp only [auto,passes,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at h
  exact ⟨h.1,h.2.1.1,h.2.1.2,batchAudit _ _ _ _ h.2.2⟩

def residual (a : Case) := !a.callback && !a.frontErr && !passes a.task a.student

def teacherOK (a : Case) := passes a.task a.teacher

def tally (f : Case → Bool) (xs : List Case) : Nat :=
  (xs.map fun x => if f x then 1 else 0).sum

def lossBound (xs : List Case) :=
  tally Case.frontErr xs + tally Case.callback xs + tally residual xs

theorem samePopulation (xs : List Case) :
    xs.length ≤ tally auto xs + lossBound xs ∧
    tally teacherOK xs + tally (fun a => !teacherOK a) xs = xs.length := by
  unfold lossBound tally
  induction xs with
  | nil => simp
  | cons a xs ih =>
    simp only [List.length_cons,List.map_cons,List.sum_cons] at ih ⊢
    have one : (if teacherOK a then 1 else 0) + (if !teacherOK a then 1 else 0) = 1 := by
      by_cases u : teacherOK a = true <;> simp [u]
    have other : auto a = true ∨ a.frontErr = true ∨ a.callback = true ∨ residual a = true := by
      unfold auto residual
      cases a.frontErr <;> cases a.callback <;> cases passes a.task a.student <;> decide
    rcases other with e|e|e|e <;> rw [if_pos e] <;> omega

theorem strictAdvantage (xs : List Case)
    (h : lossBound xs < tally (fun a => !teacherOK a) xs) :
    tally teacherOK xs < tally auto xs := by
  obtain ⟨b,m⟩ := samePopulation xs
  omega

private def pin : Axes := ⟨0,0,0,0,0,0⟩
private def demo (v : Verdict) (cb : Bool) : Case :=
  let good : Record := ⟨pin,v,true,[]⟩
  ⟨⟨.atomic,.accept,[],[(pin,v)]⟩,good,good,cb,false⟩

theorem hiddenFallback :
    let ordinary := demo (.solved 0) false
    let missing := demo (.missing [1]) true
    let xs := [ordinary,missing]
    tally Case.callback [ordinary] = 0 ∧ tally Case.frontErr xs = 0 ∧
    tally auto xs = 1 ∧ tally teacherOK xs = 2 ∧
    tally Case.callback xs = 1 ∧ lossBound xs = 1 := by
  decide

theorem otherFailures :
    let a := demo (.solved 0) false
    let b := {a with student := {a.student with checked := false}}
    tally Case.callback [b] = 0 ∧ tally Case.frontErr [b] = 0 ∧
    tally auto [b] = 0 ∧ tally residual [b] = 1 := by
  decide

end Protocol11
