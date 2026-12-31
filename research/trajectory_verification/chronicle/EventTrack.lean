import JointScope

namespace EventTrack
open SeriesWatch Watch19

-- Reference post-states exclude the initial state. Rejected beats still
-- occupy their own positions, even when several sources coincide.
def states (d : Domain) (s : Source) : List Input → List Source
  | [] => []
  | f :: fs =>
    let t := (fullStep d s f).1
    t :: states d t fs

theorem size (d : Domain) (s : Source) (fs : List Input) :
    (states d s fs).length = fs.length := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih => simp only [states,List.length_cons,ih]

-- This traversal retains the actual note and the actual state of each
-- incremental step. It never calls the reference evaluator.
def trail (d : Domain) (x : Running) : List Input → List (Note × Source)
  | [] => []
  | f :: fs =>
    let r := incremental d x f
    (r.2,r.1.base) :: trail d r.1 fs

private theorem align (d : Domain) (s : Source) (x : Running) (fs : List Input)
    (i : Inv d x s) :
    (trail d x fs).map Prod.fst = (drive (incremental d) x fs).1 ∧
    (trail d x fs).map Prod.snd = states d s fs ∧
    ((states d s fs).getLast?.getD s) = (drive (incremental d) x fs).2.base := by
  induction fs generalizing s x with
  | nil => exact ⟨rfl,rfl,i.1.symm⟩
  | cons f fs ih =>
    have r := (synchronise d x s f i).1
    obtain ⟨a,b,c⟩ := ih _ _ r
    simp only [trail,states,drive,headNote,List.map_cons,List.getLast?_cons,Option.getD_some,
      r.1,a,b,c,and_self]

theorem finalState (d : Domain) (s : Source) (fs : List Input) :
    ((states d s fs).getLast?.getD s) = (TimedLog.replay d s fs).2.base :=
  (align d s _ fs (initialized d s)).2.2

theorem extracted (d : Domain) (s : Source) (fs : List Input) :
    let ts := trail d (openAt d s) fs
    ts.map Prod.fst = (TimedLog.replay d s fs).1 ∧ ts.map Prod.snd = states d s fs :=
  ⟨(align d s _ fs (initialized d s)).1,(align d s _ fs (initialized d s)).2.1⟩

theorem prefixes (d : Domain) (s : Source) (fs : List Input) (n : Nat) :
    (states d s fs).take n = states d s (fs.take n) ∧
    (((states d s fs).take n).getLast?.getD s) = (TimedLog.replay d s (fs.take n)).2.base := by
  have a : (states d s fs).take n = states d s (fs.take n) := by
    induction fs generalizing s n with
    | nil => simp [states]
    | cons f fs ih =>
      cases n with
      | zero => rfl
      | succ n => simp only [states,List.take_succ_cons,ih]
  exact ⟨a,by rw [a,finalState]⟩

def receipt (d : Domain) (s : Source) (k : Protocol11.Key) (ms : List Protocol11.Msg) :=
  match d.registry k with
  | none => false
  | some a =>
    decide (k.item ∈ d.ids ∧ k.tenant = d.org ∧ a.tenant = d.org ∧ k.action = d.action ∧
      k.item = a.slot ∧ s.rules a.slot = some a.before ∧ a.before.version < a.after.version) &&
      Scope17.release d.service .effect [k] ms

-- The clock is checked separately. True for stay means that no change
-- was requested. An accepted sheet can itself be an identity.
def clear (d : Domain) (s : Source) (f : Input) :=
  match f.change with
  | .stay => true
  | .externalSheet id => (d.sheets id).any (allowed d s f.time)
  | .byReceipt k ms => receipt d s k ms

def Authorized (d : Domain) (s : Source) (f : Input) : Prop :=
  match f.change with
  | .stay => True
  | .externalSheet id =>
    ∃ p, d.sheets id = some p ∧ p.org = d.org ∧ p.stamp = f.time ∧
      (p.entries.map Release.slot).Nodup ∧
      ∀ e ∈ p.entries, e.slot ∈ d.ids ∧ s.rules e.slot = e.parent
  | .byReceipt k ms =>
    ∃ a, d.registry k = some a ∧ k.item ∈ d.ids ∧
      k.tenant = d.org ∧ a.tenant = d.org ∧ k.action = d.action ∧ k.item = a.slot ∧
      s.rules a.slot = some a.before ∧ a.before.version < a.after.version ∧
      Scope17.release d.service .effect [k] ms = true

theorem clearance (d : Domain) (s : Source) (f : Input) :
    clear d s f = true ↔ Authorized d s f := by
  unfold clear Authorized
  cases f.change with
  | stay => simp
  | externalSheet id =>
    cases h : d.sheets id <;> simp [h,allowed,List.all_eq_true,and_assoc]
  | byReceipt k ms =>
    cases h : d.registry k <;> simp [receipt,h,and_assoc]

-- A rejected source action cannot install a replacement. An ordinary
-- accepted clock step may nevertheless write facts and consume alarms.
theorem refused (d : Domain) (s : Source) (f : Input) (bad : clear d s f = false) :
    (intake d s f).rules = s.rules := by
  unfold clear at bad
  simp only [intake]
  cases h : f.change with
  | stay => rfl
  | externalSheet id =>
    simp only [h] at bad
    cases v : d.sheets id with
    | none => simp [revision,publish,v]
    | some p =>
      simp [v] at bad
      simp [revision,publish,v,bad]
  | byReceipt k ms =>
    simp only [h,receipt] at bad
    cases r : d.registry k with
    | none => simp [revision,Seal19.installAt,r]
    | some a =>
      rw [r] at bad
      simp only [revision,Seal19.installAt,r]
      split
      · rename_i mem
        split
        · rename_i good
          have m : Scope17.release d.service .effect [k] ms = false := by
            simpa only [decide_eq_true (And.intro mem good),Bool.true_and] using bad
          funext i
          split
          · rename_i eq
            subst i
            simp [renew,m,good.2.2.2.2.1]
          · rfl
        · rfl
      · rfl

def Effective (d : Domain) (s : Source) (f : Input) (k : Protocol11.Key)
    (ms : List Protocol11.Msg) (i : Nat) :=
  let r := Protocol11.run d.service k ms
  k.item = i ∧ r.q = .effective ∧ r.writes = 1 ∧ (k,.effective) ∈ r.reports ∧
  (∀ m ∈ ms, m.key = k ∧ m.permit = true) ∧
  Scope17.ordered d.service k {} ms = true ∧
  (∀ j, j ≠ i → (intake d s f).rules j = s.rules j) ∧
  ∃ a, d.registry k = some a ∧ s.rules i = some a.before ∧
    a.before.version < a.after.version ∧ (intake d s f).rules i = some a.after

def Cause (d : Domain) (s : Source) (f : Input) (i : Nat) :=
  Authorized d s f ∧ i ∈ d.ids ∧
  match f.change with
  | .stay => False
  | .externalSheet id =>
    ∃ p, d.sheets id = some p ∧
      ∃ e ∈ p.entries, e.slot = i ∧ s.rules i = e.parent ∧ (intake d s f).rules i = e.next
  | .byReceipt k ms => Effective d s f k ms i

theorem identify (d : Domain) (s : Source) (f : Input) (i : Nat)
    (ne : (intake d s f).rules i ≠ s.rules i) : Cause d s f i := by
  have a : clear d s f = true := by
    cases h : clear d s f with
    | true => rfl
    | false => exact False.elim (ne (congrFun (refused _ _ _ h) i))
  refine ⟨(clearance _ _ _).mp a,?_⟩
  simp only [intake] at ne
  cases h : f.change with
  | stay => rw [h] at ne; exact False.elim (ne rfl)
  | externalSheet id =>
    rw [h] at ne
    obtain ⟨p,r,_,_,_,entry,e,m,z,next⟩ := sheetBound d s f.time id i ne
    obtain ⟨reg,parent⟩ := entry e m
    rw [z] at reg parent
    exact ⟨reg,p,r,e,m,z,parent,by simpa only [intake,h,revision] using next⟩
  | byReceipt k ms =>
    rw [h] at ne
    have rel : Scope17.release d.service .effect [k] ms = true := by
      simp only [clear,h,receipt] at a
      split at a
      · contradiction
      · exact (Bool.and_eq_true_iff.mp a).2
    have pairedKeys : ∀ m ∈ ms, m.key = k ∧ m.permit = true := by
      simpa using (Scope17.domain _ _ _ _ rel).2.2.1
    have ord := List.all_eq_true.mp (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp rel).1).2 k (by simp)
    simp only [revision] at ne
    split at ne
    · rename_i mem
      obtain ⟨p,r,_,_,_,kitem,_,old,lt,new,q,rep,other⟩ :=
        Seal19.bound _ _ _ _ _ _ _ _ ne
      have w := ((Scope17.domain _ _ _ _ rel).2.2.2.1 k (by simp)).1
      refine ⟨kitem ▸ mem,kitem,q,w,rep,pairedKeys,ord,?_,p,r,old,lt,?_⟩
      · simpa only [intake,h,revision,if_pos mem] using other
      · simpa only [intake,h,revision,if_pos mem] using new
    · contradiction

theorem receiptEffect (d : Domain) (s : Source) (f : Input)
    (k : Protocol11.Key) (ms : List Protocol11.Msg) (h : f.change = .byReceipt k ms) :
    clear d s f = true ↔ (intake d s f).rules k.item ≠ s.rules k.item := by
  constructor
  · intro ok
    have a := (clearance _ _ _).mp ok
    simp only [Authorized,h] at a
    obtain ⟨p,r,mem,u,v,w,kp,parent,inc,rel⟩ := a
    have good := And.intro u (And.intro v (And.intro w (And.intro kp (And.intro parent inc))))
    have ne : p.after ≠ p.before := fun e => by rw [e] at inc; omega
    simp only [intake,h,revision,if_pos mem,Seal19.installAt,r,if_pos good,if_pos kp,renew,if_pos rel]
    rw [kp,parent,ne_eq,Option.some.injEq]
    exact ne
  · intro changed
    exact (clearance _ _ _).mpr (identify _ _ _ _ changed).1

private theorem noAge (time : Nat) (t : Env) (p : Tree)
    (quiet : ∀ n ∈ (Watch19.read t p).deadlines, time < n) : settle time t p = p := by
  induction p with
  | leaf r =>
    have q : r.deadlines.filter (fun n => !decide (n ≤ time)) = r.deadlines :=
      List.filter_eq_self.mpr fun n h => by simp [Nat.not_le.mpr (quiet n h)]
    simp only [settle,clip,q]
  | test k v y n hy hn =>
    by_cases h : t k = v
    · simp only [settle,if_pos h]
      rw [hy (by simpa only [Watch19.read,if_pos h] using quiet)]
    · simp only [settle,if_neg h]
      rw [hn (by simpa only [Watch19.read,if_neg h] using quiet)]

def Consumed (d : Domain) (s : Source) (f : Input) (z : Note) (i : Nat) :=
  let u := intake d s f
  ∃ p, u.rules i = some p ∧
    let v := ReadSupport.record u.facts p.body
    ReadSupport.check u.facts v.value p.body v.log = true ∧
    (∀ a ∈ v.log, a.seen = u.facts a.key) ∧
    ∃ n ∈ v.value.deadlines, n ≤ f.time ∧
      (i ∈ d.ids → (⟨i,p.version,n⟩ : Bell) ∈ z.fired)

private theorem consume (d : Domain) (s : Source) (f : Input) (z : Note)
    (on : s.floor ≤ f.time) (h : Same f z (fullStep d s f).2) (i : Nat)
    (ne : (fullStep d s f).1.rules i ≠ (intake d s f).rules i) :
    Consumed d s f z i := by
  let u := intake d s f
  have perm := h.2.2.2.2.1
  simp only [fullStep,if_neg (Nat.not_lt.mpr on),residual] at ne perm
  change rollover f.time u.rules u.facts i ≠ u.rules i at ne
  cases q : u.rules i with
  | none => simp [rollover,q] at ne
  | some p =>
    have a : ∃ n ∈ (Watch19.read u.facts p.body).deadlines, n ≤ f.time := by
      apply Classical.byContradiction
      intro none
      have no : ∀ n ∈ (Watch19.read u.facts p.body).deadlines, f.time < n :=
        fun n m => Nat.lt_of_not_le fun le => none ⟨n,m,le⟩
      simp [rollover,q,noAge _ _ _ no] at ne
    obtain ⟨n,m,le⟩ := a
    have fid := ReadSupport.fidelity u.facts p.body
    refine ⟨p,q,(ReadSupport.checked _ _ _ _).mpr rfl,fid.2.2,n,?_,le,?_⟩
    · change n ∈ (ReadSupport.record u.facts p.body).value.deadlines
      rwa [fid.1]
    · intro reg
      apply perm.mem_iff.mpr
      apply List.mem_filter.mpr
      refine ⟨List.mem_flatMap.mpr ⟨i,reg,?_⟩,decide_eq_true le⟩
      change (⟨i,p.version,n⟩ : Bell) ∈ expand (full u.rules u.facts) i
      simp only [expand,full,q,Option.map_some]
      exact List.mem_map.mpr ⟨n,m,rfl⟩

def Stage (d : Domain) (s : Source) (f : Input) (z : Note) (t : Source) :=
  Same f z (fullStep d s f).2 ∧ t = (fullStep d s f).1 ∧
  z.snapshot = photo d (full t.rules t.facts) ∧
  (clear d s f = true ↔ Authorized d s f) ∧
  ((f.time < s.floor ∧ z.advanced = false ∧ t = s ∧ z.fired = []) ∨
    (s.floor ≤ f.time ∧ z.advanced = true ∧ t.floor = f.time + 1 ∧
      t.facts = written f.facts s.facts ∧
      (clear d s f = false → (intake d s f).rules = s.rules) ∧
      ∀ i, ((intake d s f).rules i ≠ s.rules i → Cause d s f i) ∧
        (t.rules i ≠ (intake d s f).rules i → Consumed d s f z i) ∧
        (t.rules i ≠ s.rules i → Cause d s f i ∨ Consumed d s f z i)))

private theorem step (d : Domain) (s : Source) (x : Running) (f : Input)
    (h : Inv d x s) :
    Stage d s f (incremental d x f).2 (incremental d x f).1.base := by
  obtain ⟨inv,eq⟩ := synchronise d x s f h
  refine ⟨eq,inv.1,?_,clearance d s f,?_⟩
  · rw [inv.1,eq.2.2.2.1]
    unfold fullStep
    split <;> rfl
  · by_cases e : f.time < s.floor
    · have fire := eq.2.2.2.2.1
      have adv := eq.2.2.1
      rw [inv.1]
      simp only [fullStep,if_pos e] at fire adv ⊢
      exact .inl ⟨e,adv,trivial,List.Perm.eq_nil fire⟩
    · have adv := eq.2.2.1
      have on := Nat.le_of_not_lt e
      rw [inv.1]
      refine .inr ⟨on,?_,?_,?_,refused d s f,fun i => ⟨identify d s f i,
        consume d s f _ on eq i,?_⟩⟩
      · simpa only [fullStep,if_neg e] using adv
      · simp [fullStep,e,residual,intake]
      · simp [fullStep,e,residual,intake]
      · intro diff
        by_cases ne : (intake d s f).rules i = s.rules i
        · exact .inr (consume d s f _ on eq i (fun z => diff (z.trans ne)))
        · exact .inl (identify d s f i ne)

private theorem indexed (d : Domain) (s : Source) (x : Running)
    (pre : List Input) (f : Input) (rest : List Input) (inv : Inv d x s) :
    let xs := pre ++ f :: rest
    let before := (drive (incremental d) x pre).2.base
    let after := (drive (incremental d) x (pre ++ [f])).2.base
    ∃ z, (drive (incremental d) x xs).1[pre.length]? = some z ∧
      (states d s xs)[pre.length]? = some after ∧ Stage d before f z after := by
  induction pre generalizing s x with
  | nil =>
    refine ⟨(incremental d x f).2,rfl,?_,?_⟩
    · exact congrArg some (synchronise d x s f inv).1.1.symm
    · change Stage d x.base f _ _
      rw [inv.1]
      exact step d s x f inv
  | cons a pre ih =>
    exact ih _ _ (synchronise d x s a inv).1

def At (d : Domain) (s : Source) (pre : List Input) (f : Input) (rest : List Input) :=
  let xs := pre ++ f :: rest
  let before := (TimedLog.replay d s pre).2.base
  let after := (TimedLog.replay d s (pre ++ [f])).2.base
  ∃ z, (TimedLog.replay d s xs).1[pre.length]? = some z ∧
    (states d s xs)[pre.length]? = some after ∧ Stage d before f z after

theorem occurrence (d : Domain) (s : Source) (pre : List Input) (f : Input) (rest : List Input) :
    At d s pre f rest :=
  indexed d s _ pre f rest (initialized d s)

-- Resolve the latest external installation, not merely the most recent
-- difference of two endpoint versions. Clock consumption is replayed
-- without consulting any catalogue or deciding a new installation.
def wear (b : Option Rule) (facts : Env) (floor : Nat) : List Input → Option Rule
  | [] => b
  | f :: fs =>
    if f.time < floor then wear b facts floor fs
    else
      let t := written f.facts facts
      let next := b.map fun p => {p with body := settle f.time t p.body}
      wear next t (f.time+1) fs

def replaced (d : Domain) (i : Nat) (s : Source) (f : Input) :=
  decide (s.floor ≤ f.time ∧ (intake d s f).rules i ≠ s.rules i)

def uninterrupted (d : Domain) (i : Nat) (s : Source) : List Input → Bool
  | [] => true
  | f :: fs => !replaced d i s f && uninterrupted d i (fullStep d s f).1 fs

def endpoint (d : Domain) (s : Source) (fs : List Input) :=
  (states d s fs).getLast?.getD s

private theorem nextEndpoint (d : Domain) (s : Source) (f : Input) (fs : List Input) :
    endpoint d s (f :: fs) = endpoint d (fullStep d s f).1 fs := by
  simp only [endpoint,states,List.getLast?_cons,Option.getD_some]

theorem ageing (d : Domain) (s : Source) (fs : List Input) (i : Nat)
    (h : uninterrupted d i s fs = true) :
    (endpoint d s fs).rules i = wear (s.rules i) s.facts s.floor fs := by
  induction fs generalizing s with
  | nil => rfl
  | cons f fs ih =>
    obtain ⟨n,w⟩ := Bool.and_eq_true_iff.mp h
    rw [nextEndpoint,ih _ w,wear]
    by_cases clock : f.time < s.floor
    · simp only [fullStep,if_pos clock]
    · have eq : (intake d s f).rules i = s.rules i := by
        simpa [replaced,Nat.le_of_not_lt clock] using n
      simp only [fullStep,if_neg clock,residual,rollover,eq]
      rfl

def Latest (d : Domain) (s : Source) (fs : List Input) (i : Nat) :=
  let out := (endpoint d s fs).rules i
  (uninterrupted d i s fs = true ∧ out = wear (s.rules i) s.facts s.floor fs) ∨
  ∃ pre f rest, fs = pre ++ f :: rest ∧
    let a := endpoint d s pre
    let b := (fullStep d a f).1
    replaced d i a f = true ∧ Cause d a f i ∧
    uninterrupted d i b rest = true ∧
    out = wear ((intake d a f).rules i) a.facts a.floor (f :: rest)

theorem lineage (d : Domain) (s : Source) (fs : List Input) (i : Nat) :
    Latest d s fs i := by
  induction fs generalizing s with
  | nil => exact .inl ⟨rfl,rfl⟩
  | cons f fs ih =>
    by_cases all : uninterrupted d i s (f::fs) = true
    · exact .inl ⟨all,ageing d s _ i all⟩
    refine .inr ?_
    rcases ih (fullStep d s f).1 with next|later
    · have yes : replaced d i s f = true := by
        cases e : replaced d i s f with
        | false => exact False.elim (all (by simp [uninterrupted,e,next.1]))
        | true => rfl
      obtain ⟨ok,ne⟩ := of_decide_eq_true yes
      refine ⟨[],f,fs,rfl,yes,identify _ _ _ _ ne,next.1,?_⟩
      change (endpoint d s (f::fs)).rules i =
        wear ((intake d s f).rules i) s.facts s.floor (f :: fs)
      rw [nextEndpoint,next.2,wear,if_neg (Nat.not_lt.mpr ok)]
      simp only [fullStep,if_neg (Nat.not_lt.mpr ok),residual,rollover]
      rfl
    · obtain ⟨pre,g,rest,eq,body⟩ := later
      refine ⟨f::pre,g,rest,by simp [eq],?_⟩
      dsimp only
      rw [nextEndpoint,nextEndpoint]
      exact body

-- Most recent accepted write, including explicit deletion. The outer
-- option distinguishes no write from a write carrying an absent value.
def latestWrite (k : Nat) : List Note → Option (Nat × Option Nat)
  | [] => none
  | z :: zs =>
    match latestWrite k zs with
    | some p => some p
    | none =>
      if z.advanced then (z.frame.facts.lookup k).map (Prod.mk z.frame.time) else none

private theorem traceFact (d : Domain) (x : Running) (fs : List Input) (k : Nat) :
    let r := drive (incremental d) x fs
    r.2.base.facts k = ((latestWrite k r.1).map Prod.snd).getD (x.base.facts k) := by
  induction fs generalizing x with
  | nil => rfl
  | cons f fs ih =>
    simp only [drive,headNote,latestWrite]
    rw [ih (incremental d x f).1]
    cases q : latestWrite k (drive (incremental d) (incremental d x f).1 fs).1 with
    | some => rfl
    | none =>
      simp only [Option.map_none,Option.getD_none]
      by_cases h : f.time < x.base.floor
      · simp [incremental,h]
      · simp only [incremental,if_neg h,if_true,residual,intake,written]
        cases f.facts.lookup k <;> rfl

theorem facts (d : Domain) (s : Source) (fs : List Input) (k : Nat) :
    let r := TimedLog.replay d s fs
    r.2.base.facts k = ((latestWrite k r.1).map Prod.snd).getD (s.facts k) :=
  traceFact d (openAt d s) fs k

def Audit (d : Domain) (s : Source) (fs : List Input) :=
  let ts := trail d (openAt d s) fs
  ts.map Prod.fst = (TimedLog.replay d s fs).1 ∧ ts.map Prod.snd = states d s fs ∧
  (states d s fs).length = fs.length ∧
  (∀ pre f rest, fs = pre ++ f :: rest → At d s pre f rest) ∧
  ∀ n,
    let r := TimedLog.replay d s (fs.take n)
    (states d s fs).take n = states d s (fs.take n) ∧
    (((states d s fs).take n).getLast?.getD s) = r.2.base ∧
    (∀ i, Latest d s (fs.take n) i) ∧
    ∀ k, r.2.base.facts k = ((latestWrite k r.1).map Prod.snd).getD (s.facts k)

theorem audit (d : Domain) (s : Source) (fs : List Input) : Audit d s fs := by
  obtain ⟨a,b⟩ := extracted d s fs
  exact ⟨a,b,size d s fs,fun pre f rest _ => occurrence d s pre f rest,
    fun n => ⟨(prefixes d s fs n).1,(prefixes d s fs n).2,
      lineage d s (fs.take n),facts d s (fs.take n)⟩⟩

-- A protocol report is backed by a particular received message. Locate
-- the transition from accepted, rather than scanning for a phase name.
private theorem activated (v : Protocol11.Service) (k : Protocol11.Key)
    (x : Protocol11.State) (m : Protocol11.Msg)
    (old : x.q ≠ .effective) (new : (Protocol11.step v k x m).q = .effective) :
    x.q = .accepted ∧ x.writes = 1 ∧ m = ⟨k,true,.notice .effective⟩ := by
  unfold Protocol11.step at new
  split at new
  · rename_i on
    obtain ⟨j,p,b⟩ := m
    cases b <;> simp [Protocol11.act,Protocol11.store,Protocol11.report] at new
    all_goals
      simp [Protocol11.enabled] at on
      grind
  · contradiction

private theorem receiptIndex (v : Protocol11.Service) (k : Protocol11.Key)
    (x : Protocol11.State) (ms : List Protocol11.Msg)
    (old : x.q ≠ .effective)
    (new : (ms.foldl (Protocol11.step v k) x).q = .effective) :
    ∃ pre rest, ms = pre ++ ⟨k,true,.notice .effective⟩ :: rest ∧
      let y := pre.foldl (Protocol11.step v k) x
      y.q = .accepted ∧ y.writes = 1 := by
  induction ms generalizing x with
  | nil => exact False.elim (old new)
  | cons m ms ih =>
    by_cases ok : (Protocol11.step v k x m).q = .effective
    · obtain ⟨a,b,rfl⟩ := activated v k x m old ok
      exact ⟨[],ms,rfl,a,b⟩
    · obtain ⟨pre,rest,h,q⟩ := ih _ ok new
      exact ⟨m::pre,rest,by rw [h]; rfl,q⟩

theorem notice (d : Domain) (s : Source) (f : Input)
    (k : Protocol11.Key) (ms : List Protocol11.Msg) (i : Nat) (ok : Effective d s f k ms i) :
    ∃ pre rest, ms = pre ++ ⟨k,true,.notice .effective⟩ :: rest ∧
      (Protocol11.run d.service k pre).q = .accepted ∧
      (Protocol11.run d.service k pre).writes = 1 :=
  receiptIndex d.service k {} ms (by decide) ok.2.1

private def a : Rule := ⟨1,7,.leaf ⟨0,[4]⟩⟩
private def b : Rule := ⟨2,7,.leaf ⟨1,[8]⟩⟩
private def key : Protocol11.Key := ⟨1,2,0,3,4⟩
private def batch : List Protocol11.Msg :=
  [⟨key,true,.dispatch 0⟩,⟨key,true,.arrive⟩,
    ⟨key,true,.notice .accepted⟩,⟨key,true,.notice .effective⟩]
private def demo : Domain :=
  ⟨[0],by decide,1,2,.atomic,fun k => if k = key then some ⟨1,0,a,b⟩ else none,
    fun id => if id = 5 then some ⟨1,2,[⟨0,some b,some a⟩]⟩ else none⟩
private def initial : Source := ⟨fun k => if k = 0 then some a else none,fun _ => none,1⟩
private def via (n : Nat) : Input := ⟨n,[],by decide,.byReceipt key batch⟩
private def back : Input := ⟨2,[],by decide,.externalSheet 5⟩
private def row (s : Source) := s.rules 0
private def labels (fs : List Input) :=
  (TimedLog.replay demo initial fs).1.map fun z => (z.frame.time,z.advanced,z.fired.map Bell.due)

-- A receipt raises the version. A later sheet can restore the exact
-- original parent. The same receipt then installs again in this model.
theorem aba :
    let fs := [via 1,back,via 3]
    let before := endpoint demo initial [via 1,back]
    let next := endpoint demo initial [via 1]
    (states demo initial fs).map row = [some b,some a,some b] ∧
    labels fs = [(1,true,[]),(2,true,[]),(3,true,[])] ∧
    row before = row initial ∧ uninterrupted demo 0 initial [via 1,back] = false ∧
    clear demo next (via 3) = false ∧ clear demo before (via 3) = true ∧
    replaced demo 0 initial (via 1) = true ∧ replaced demo 0 next back = true ∧
    replaced demo 0 before (via 3) = true := by
  decide +kernel

-- A final effective phase alone cannot authorize a duplicate notice.
-- Stale input loses both writes. A source refusal on a fresh tick still
-- permits the ordinary facts and the old active alarm to move forward.
theorem splitRejection :
    let ms := batch ++ [⟨key,true,.notice .effective⟩]
    let stale : Input := ⟨0,[(6,some 1)],by simp,.byReceipt key batch⟩
    let denied : Input := ⟨4,[(7,some 1)],by simp,.byReceipt key ms⟩
    let retract : Input := ⟨5,[(7,none)],by simp,.stay⟩
    let fs := [stale,denied,retract]
    let z := (TimedLog.replay demo initial fs).1
    (Protocol11.run .atomic key ms).q = .effective ∧
    Scope17.ordered .atomic key {} ms = false ∧ clear demo initial denied = false ∧
    clear demo initial stale = true ∧
    labels fs = [(0,false,[]),(4,true,[4]),(5,true,[])] ∧
    (states demo initial fs).map row = [some a,some ⟨1,7,.leaf ⟨0,[]⟩⟩,some ⟨1,7,.leaf ⟨0,[]⟩⟩] ∧
    latestWrite 6 z = none ∧ latestWrite 7 (z.take 2) = some (4,some 1) ∧
    latestWrite 7 z = some (5,none) := by
  decide +kernel

end EventTrack
