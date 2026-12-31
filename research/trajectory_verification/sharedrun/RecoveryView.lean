import ReceiptUse

namespace RecoveryView
open Protocol11

-- Two separate worker contexts for the same immutable key. Each worker
-- runs the original quiet protocol. Its local guard is not a shared store.
def writes (k : Key) (logs : List (List Msg)) :=
  (logs.map fun xs => (run .quiet k xs).writes).sum

theorem workerCount (k : Key) (logs : List (List Msg))
    (ok : ∀ xs ∈ logs, Scope17.release .quiet .effect [k] xs = true) :
    writes k logs = logs.length ∧ (run .quiet k logs.flatten).writes ≤ 1 := by
  refine ⟨?_,(singleEffect _ _ _).1⟩
  induction logs with
  | nil => rfl
  | cons xs rest ih =>
    have w := ((Scope17.domain _ _ _ _ (ok xs List.mem_cons_self)).2.2.2.1 k (by simp)).1
    have next := ih (fun ys h => ok ys (List.mem_cons_of_mem _ h))
    simp only [writes,List.map_cons,List.sum_cons,List.length_cons,w] at next ⊢
    omega

-- A cut includes the old process prefix and a current restart grant.
-- All later messages remain outside the input of the recovery policy.
structure Cut where
  past : List Msg
  epoch : Nat
  grant : Grant

structure Story where
  cut : Cut
  late : List Msg
  reply : List Msg

def old (h : Story) := h.cut.past ++ h.late

def start (c : Cut) : Msg :=
  ⟨c.grant.key,c.grant.valid && decide (c.grant.epoch = c.epoch),.dispatch 0⟩

def fresh (h : Story) := start h.cut :: h.reply

theorem submitted (k : Key) (c : Cut) :
    run .quiet k [start c] = submit .quiet k c.epoch 0 {} c.grant := rfl

def closed (k : Key) (xs : List Msg) :=
  Scope17.closed [k] xs && Scope17.ordered .quiet k {} xs

-- Waiting lets the old request finish, if it ever does in this story.
-- Retrying adds one independent recovery worker, never rewrites history.
def good (k : Key) (h : Story) (retry : Bool) :=
  let x := run .quiet k (old h)
  let y := run .quiet k (fresh h)
  closed k (old h) &&
    (if retry then closed k (fresh h) && decide (y.pending = 0) else true) &&
    decide (x.pending = 0 ∧ x.writes + (if retry then y.writes else 0) = 1) &&
    (Scope17.release .quiet .effect [k] (old h) ||
      (retry && Scope17.release .quiet .effect [k] (fresh h)))

def Completed (k : Key) (xs : List Msg) :=
  let x := run .quiet k xs
  x.q = .effective ∧ x.writes = 1 ∧ (k,.effective) ∈ x.reports ∧
  (∀ m ∈ xs, m.key = k ∧ m.permit = true) ∧ Scope17.ordered .quiet k {} xs = true

private theorem effect (k : Key) (xs : List Msg)
    (ok : Scope17.release .quiet .effect [k] xs = true) : Completed k xs := by
  obtain ⟨sent,hit,state⟩ := batchAudit _ _ _ _ (Bool.and_eq_true_iff.mp ok).2 k (by simp)
  have q : (run .quiet k xs).q = .effective := state.elim id (fun bad => by cases bad.1)
  rw [q] at hit
  exact ⟨q,sent,hit,by simpa using (Scope17.domain _ _ _ _ ok).2.2.1,
    List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 k (by simp)⟩

theorem settled (k : Key) (h : Story) (r : Bool) (ok : good k h r = true) :
    let xs := old h
    let ys := fresh h
    (run .quiet k xs).pending = 0 ∧
    (r = true → (run .quiet k ys).pending = 0 ∧ h.cut.grant.key = k ∧
      h.cut.grant.valid = true ∧ h.cut.grant.epoch = h.cut.epoch) ∧
    writes k (if r then [xs,ys] else [xs]) = 1 ∧
    (Completed k xs ∨ (r = true ∧ Completed k ys)) := by
  simp only [good,Bool.and_eq_true,Bool.or_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨_,claim⟩,oldOk,total⟩,either⟩ := ok
  refine ⟨oldOk,?_,?_,either.imp (effect _ _) (fun t => ⟨t.1,effect _ _ t.2⟩)⟩
  · intro yes
    simp only [yes,if_true,closed,Scope17.closed,fresh,List.all_cons,Bool.and_eq_true] at claim
    have m := claim.1.1.2.1
    simp [start] at m
    exact ⟨of_decide_eq_true claim.2,m.1,m.2⟩
  · cases r <;> simpa [writes] using total

variable {V : Type} [DecidableEq V]

-- No positive recommendation on an unseen observation. Permit an action
-- only if it covers every listed continuation with this observation.
def common (k : Key) (view : Cut → V) (xs : List Story) (v : V) (r : Bool) :=
  xs.all fun h => decide (view h.cut ≠ v) || good k h r

def recover (k : Key) (view : Cut → V) (xs : List Story) (v : V) : Option Bool :=
  if xs.any (fun h => decide (view h.cut = v)) then
    if common k view xs v false then some false
    else if common k view xs v true then some true else none
  else none

def valid (k : Key) (view : Cut → V) (xs : List Story) :=
  xs.all fun h => (recover k view xs (view h.cut)).isSome

private theorem meets (k : Key) (view : Cut → V) (xs : List Story) (v : V) (r : Bool) :
    common k view xs v r = true ↔
    ∀ h ∈ xs, view h.cut = v → good k h r = true := by
  simp only [common,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  grind

theorem answers (k : Key) (view : Cut → V) (xs : List Story) (v : V) (r : Bool)
    (ok : recover k view xs v = some r) :
    (∃ h ∈ xs, view h.cut = v) ∧
    ∀ h ∈ xs, view h.cut = v → good k h r = true := by
  unfold recover at ok
  split at ok
  · rename_i occurs
    simp only [List.any_eq_true,decide_eq_true_eq] at occurs
    refine ⟨occurs,(meets _ _ _ _ _).mp ?_⟩
    split at ok
    · cases ok; assumption
    · split at ok
      · cases ok; assumption
      · contradiction
  · contradiction

private theorem fail (k : Key) (view : Cut → V) (xs : List Story)
    (h : Story) (m : h ∈ xs) :
    recover k view xs (view h.cut) = none ↔
      common k view xs (view h.cut) false = false ∧
      common k view xs (view h.cut) true = false := by
  have seen : xs.any (fun y => decide (view y.cut = view h.cut)) = true :=
    List.any_eq_true.mpr ⟨h,m,decide_eq_true rfl⟩
  rw [recover,if_pos seen]
  split <;> simp_all

def Clash (k : Key) (view : Cut → V) (xs : List Story) :=
  ∃ a ∈ xs, ∃ b ∈ xs, view a.cut = view b.cut ∧
    good k a false = false ∧ good k b true = false

private theorem counter (k : Key) (view : Cut → V) (xs : List Story) (v : V) (r : Bool) :
    common k view xs v r = false ↔
      ∃ h ∈ xs, view h.cut = v ∧ good k h r = false := by
  simp [common,List.all_eq_false]

theorem conflict (k : Key) (view : Cut → V) (xs : List Story) :
    valid k view xs = false ↔ Clash k view xs := by
  rw [valid,List.all_eq_false]
  constructor
  · rintro ⟨h,m,z⟩
    have none : recover k view xs (view h.cut) = none := by
      cases e : recover k view xs (view h.cut) with
      | none => rfl
      | some r => exact False.elim (z (Option.isSome_iff_exists.mpr ⟨r,e⟩))
    obtain ⟨p,q⟩ := (fail k view xs h m).mp none
    obtain ⟨a,x,u,bad⟩ := (counter _ _ _ _ _).mp p
    obtain ⟨b,y,w,no⟩ := (counter _ _ _ _ _).mp q
    exact ⟨a,x,b,y,u.trans w.symm,bad,no⟩
  · rintro ⟨a,x,b,y,eq,bad,no⟩
    refine ⟨a,x,fun yes => ?_⟩
    obtain ⟨r,t⟩ := Option.isSome_iff_exists.mp yes
    have w := (answers _ _ _ _ _ t).2
    cases r with
    | false => have := w a x rfl; rw [bad] at this; contradiction
    | true => have := w b y eq.symm; rw [no] at this; contradiction

theorem criterion (k : Key) (view : Cut → V) (xs : List Story) :
    valid k view xs = true ↔
      ∃ policy : V → Bool, ∀ h ∈ xs, good k h (policy (view h.cut)) = true := by
  constructor
  · intro ok
    refine ⟨fun v => (recover k view xs v).getD false,?_⟩
    intro h m
    obtain ⟨r,p⟩ := Option.isSome_iff_exists.mp (List.all_eq_true.mp ok h m)
    dsimp only; rw [p]
    exact (answers _ _ _ _ _ p).2 h m rfl
  · rintro ⟨policy,ok⟩
    cases r : valid k view xs with
    | true => rfl
    | false =>
      obtain ⟨a,x,b,y,eq,bad,no⟩ := (conflict _ _ _).mp r
      have a1 := ok a x
      have b1 := ok b y
      rw [eq] at a1
      cases w : policy (view b.cut) <;> grind

theorem refinement (k : Key) (view : Cut → V) (xs : List Story)
    {W : Type} [DecidableEq W] (more : Cut → W)
    (fine : ∀ a ∈ xs, ∀ b ∈ xs, more a.cut = more b.cut → view a.cut = view b.cut)
    (yes : valid k view xs = true) : valid k more xs = true := by
  cases z : valid k more xs with
  | true => rfl
  | false =>
    obtain ⟨a,x,b,y,h,p,q⟩ := (conflict _ _ _).mp z
    have := (conflict k view xs).mpr ⟨a,x,b,y,fine a x b y h,p,q⟩
    exact this.symm.trans yes

-- Never hand out a positive certificate for a larger family solely on
-- the strength of a smaller one. Rechecking a subfamily is sound.
theorem restrict (k : Key) (view : Cut → V) (xs ys : List Story)
    (sub : ys ⊆ xs) (oldOK : valid k view xs = true) : valid k view ys = true := by
  obtain ⟨p,safe⟩ := (criterion _ _ _).mp oldOK
  exact (criterion _ _ _).mpr ⟨p,fun h m => safe _ (sub m)⟩

-- The old worker cannot dispatch again. Delivery, expiry, notices
-- and timeouts may all continue to arrive after the crash.
def silent (m : Msg) :=
  match m.body with
  | .dispatch _ => false
  | _ => true

def drained (k : Key) (h : Story) :=
  (run .quiet k h.cut.past).pending = 0 ∧ h.late.all silent = true

def blank (k : Key) (c : Cut) :=
  decide ((run .quiet k c.past).writes = 0)

private theorem frozenStep (k : Key) (x : State) (m : Msg)
    (z : x.pending = 0) (stop : silent m = true) :
    let y := step .quiet k x m
    y.pending = 0 ∧ y.writes = x.writes := by
  simp only [step]
  split
  · cases b : m.body <;> simp [silent,b,act,store,z,report] at stop ⊢
    all_goals split <;> simp [z]
  · exact ⟨z,rfl⟩

theorem frozen (k : Key) (h : Story) (q : drained k h) :
    (run .quiet k (old h)).pending = 0 ∧
    (run .quiet k (old h)).writes = (run .quiet k h.cut.past).writes := by
  have loop (xs : List Msg) (x : State) (z : x.pending = 0) (stop : xs.all silent = true) :
      let y := xs.foldl (step .quiet k) x
      y.pending = 0 ∧ y.writes = x.writes := by
    induction xs generalizing x with
    | nil => exact ⟨z,rfl⟩
    | cons m xs ih =>
      obtain ⟨hd,tail⟩ := Bool.and_eq_true_iff.mp stop
      obtain ⟨empty,eq⟩ := frozenStep k x m z hd
      obtain ⟨last,same⟩ := ih _ empty tail
      exact ⟨last,same.trans eq⟩
  simp only [run,old,List.foldl_append]
  exact loop _ _ q.1 q.2

-- One durable write bit suffices on a drained, fenced cut. In particular
-- the policy does not know whether a notice or a retry will succeed.
theorem prefer (k : Key) (h : Story) (q : drained k h) (a : Bool)
    (ok : good k h a = true) : good k h (blank k h.cut) = true := by
  have st := (frozen k h q).2
  by_cases e : (run .quiet k h.cut.past).writes = 0
  · have yes : a = true := by
      cases a
      · have w := (settled k h false ok).2.2.1
        simp [writes,st,e] at w
      · rfl
    simpa only [blank,decide_eq_true e,← yes] using ok
  · have val := (singleEffect .quiet k h.cut.past).1
    have one : (run .quiet k (old h)).writes = 1 := by omega
    obtain ⟨empty,_,count,out⟩ := settled k h a ok
    have eff : Scope17.release .quiet .effect [k] (old h) = true := by
      obtain ⟨_,which⟩ := Bool.and_eq_true_iff.mp ok
      rcases Bool.or_eq_true_iff.mp which with left|right
      · exact left
      · obtain ⟨r,new⟩ := Bool.and_eq_true_iff.mp right
        have double := (effect k _ new).2.1
        simp [writes,r,one,double] at count
    have first := (Bool.and_eq_true_iff.mp
      (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1).1
    simp [good,blank,e,first,empty,one,eff]

theorem durable (k : Key) (xs : List Story) (q : ∀ h ∈ xs, drained k h) :
    valid k (blank k) xs = true ↔ ∀ h ∈ xs, ∃ a, good k h a = true := by
  rw [criterion]
  constructor
  · rintro ⟨p,h⟩ x m
    exact ⟨_,h _ m⟩
  · intro h
    refine ⟨id,fun x m => ?_⟩
    obtain ⟨a,ok⟩ := h x m
    exact prefer k x (q x m) a ok

-- Preserve visible message order, grant identity and receipt state.
-- The worker's view excludes server arrival, expiry and server counters.
inductive Seen where
  | dispatch (copies : Nat)
  | timeout
  | absent
  | cleared
  | notice (result : Phase)
  deriving DecidableEq

def visible : Body → Option Seen
  | .dispatch n => some (.dispatch n)
  | .arrive | .expire => none
  | .timeout => some .timeout
  | .absent => some .absent
  | .cleared => some .cleared
  | .notice q => some (.notice q)

structure Record where
  epoch : Nat
  key : Key
  grantEpoch : Nat
  live : Bool
  phase : Phase
  reports : List (Key × Phase)
  client : List (Key × Bool × Seen)
  deriving DecidableEq

def inbox (k : Key) (c : Cut) : Record :=
  let x := run .quiet k c.past
  ⟨c.epoch,c.grant.key,c.grant.epoch,c.grant.valid,x.q,x.reports,
    c.past.filterMap fun m => (visible m.body).map fun b => (m.key,m.permit,b)⟩

private def idKey : Key := ⟨3,5,7,11,13⟩

private def send : Msg := ⟨idKey,true,.dispatch 0⟩
private def tick : Msg := ⟨idKey,true,.timeout⟩
private def arrive : Msg := ⟨idKey,true,.arrive⟩
private def expire : Msg := ⟨idKey,true,.expire⟩
private def cleared : Msg := ⟨idKey,true,.cleared⟩
private def notices : List Msg :=
  [⟨idKey,true,.notice .accepted⟩,⟨idKey,true,.notice .effective⟩]

private def cut (xs : List Msg) : Cut := ⟨xs,19,⟨idKey,19,true⟩⟩
private def situation (before after : List Msg) : Story :=
  ⟨cut before,after,arrive :: notices⟩

private def frame (t : Nat) (xs : List Msg) : SeriesWatch.Input :=
  ⟨t,[],by decide,.byReceipt idKey xs⟩

-- Distinct local transcripts, the same logical key. Each replay passes
-- the sealed parent and receipt checks in isolation, against the same
-- initial state. Concatenating local logs afterwards cannot undo a write.
theorem workers :
    let a : Watch19.Rule := ⟨1,8,.leaf ⟨0,[]⟩⟩
    let b : Watch19.Rule := ⟨2,8,.leaf ⟨1,[]⟩⟩
    let d : SeriesWatch.Domain :=
      ⟨[7],by decide,3,5,.quiet,fun k =>
        if k = idKey then some ⟨3,7,a,b⟩ else none,fun _ => none⟩
    let s : SeriesWatch.Source := ⟨fun _ => some a,fun _ => none,0⟩
    let xs := [send,tick,arrive] ++ notices
    let ys := [send,expire,cleared,send,arrive] ++ notices
    let f := frame 1 xs
    let g := frame 2 ys
    EventTrack.clear d s f = true ∧ EventTrack.clear d s g = true ∧
    (SeriesWatch.fullStep d s f).1.rules 7 = some b ∧
    (SeriesWatch.fullStep d s g).1.rules 7 = some b ∧
    ReceiptUse.clear [f] = true ∧ ReceiptUse.clear [g] = true ∧
    ReceiptUse.clear [f,g] = false ∧
    writes idKey [xs,ys] = 2 ∧ (run .quiet idKey (xs ++ ys)).writes = 1 ∧
    Scope17.release .quiet .effect [idKey] (xs ++ ys) = false := by
  decide +kernel

-- One slot already expired before the cut. Another has already been
-- written, but the notice appears only in the continuation.
theorem lostAck :
    let x := situation [send,expire,tick] []
    let y := situation [send,arrive,tick] notices
    let k := idKey
    inbox k x.cut = inbox k y.cut ∧
    good k x false = false ∧ good k x true = true ∧
    good k y false = true ∧ good k y true = false ∧
    valid k (inbox k) [x] = true ∧ valid k (inbox k) [y] = true ∧
    valid k (inbox k) [x,y] = false ∧
    recover k (inbox k) [x,y] (inbox k x.cut) = none ∧
    valid k (blank k) [x,y] = true ∧
    recover k (blank k) [x,y] true = some true ∧
    recover k (blank k) [x,y] false = some false ∧
    recover k (blank k) [x] false = none ∧
    -- Replaying an ordinary dispatch in the old sent state cannot restart it.
    (run .quiet k ([send,expire,tick,send,arrive] ++ notices)).writes = 0 ∧
    Scope17.release .quiet .effect [k] ([send,expire,tick,cleared,send,arrive] ++ notices)
      = true := by
  decide +kernel

-- No pending requests and one server write still need not constitute
-- business success. A revoked restart cannot be treated as a valid retry.
theorem incomplete :
    let noNotice := situation [send,arrive,tick] []
    let reject := situation [send,arrive,tick] [⟨idKey,true,.notice .rejected⟩]
    let stale := (⟨⟨[send,expire,tick],20,⟨idKey,19,true⟩⟩,[],arrive :: notices⟩ : Story)
    let k := idKey
    (run .quiet k (old noNotice)).writes = 1 ∧
    (run .quiet k (old reject)).q = .rejected ∧
    valid k (blank k) [noNotice] = false ∧ valid k (blank k) [reject] = false ∧
    valid k (blank k) [stale] = false ∧
    (run .quiet k (fresh stale)).writes = 0 := by
  decide +kernel

-- Regardless of a finite timeout budget, the *entire* prefix can be
-- identical while the old outstanding request expires or is delivered.
def waitingCut (k : Key) (n : Nat) : Cut :=
  ⟨⟨k,true,.dispatch 0⟩ :: List.replicate n ⟨k,true,.timeout⟩,21,⟨k,21,true⟩⟩

def fork (k : Key) (n : Nat) (lateOK : Bool) : Story :=
  let yes := [⟨k,true,.arrive⟩,⟨k,true,.notice .accepted⟩,⟨k,true,.notice .effective⟩]
  ⟨waitingCut k n,if lateOK then yes else [⟨k,true,.expire⟩],yes⟩

private theorem unchanged (k : Key) (n : Nat) (x : State) :
    (List.replicate n (⟨k,true,.timeout⟩ : Msg)).foldl (step .quiet k) x = x := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ,List.foldl_cons]
    simpa only [step,enabled,act,ite_self] using ih

private theorem waiting (k : Key) (n : Nat) :
    run .quiet k (waitingCut k n).past = {q := .sent, pending := 1} := by
  simp [waitingCut,run,unchanged,step,enabled,act]

private theorem remaining (k : Key) (n : Nat) (ok : Bool) :
    (run .quiet k (old (fork k n ok))).writes = (if ok then 1 else 0) ∧
    (run .quiet k (fresh (fork k n ok))).writes = 1 := by
  have a (xs : List Msg) : run .quiet k ((waitingCut k n).past ++ xs) =
      xs.foldl (step .quiet k) {q := .sent,pending := 1} := by
    rw [← waiting k n]
    simp only [run,List.foldl_append]
  simp only [old,fork,a]
  cases ok <;> simp [fresh,start,waitingCut,run,step,enabled,act,store,report]

theorem arbitraryWait (k : Key) (n : Nat) (view : Cut → V) :
    valid k view [fork k n false,fork k n true] = false := by
  apply (conflict _ _ _).mpr
  refine ⟨_,List.mem_cons_self,_,List.mem_cons_of_mem _ List.mem_cons_self,rfl,?_,?_⟩
  · cases h : good k (fork k n false) false with
    | false => rfl
    | true =>
      have w := (settled _ _ _ h).2.2.1
      simp [writes,(remaining k n false).1] at w
  · cases h : good k (fork k n true) true with
    | false => rfl
    | true =>
      have w := (settled _ _ _ h).2.2.1
      simp [writes,(remaining k n true).1,(remaining k n true).2] at w

theorem separate :
    let a := fork idKey 2 false
    let b := fork idKey 2 true
    (run .quiet idKey a.cut.past).pending = 1 ∧
    good idKey a true = true ∧ good idKey b false = true ∧
    writes idKey [old b,fresh b] = 2 ∧
    valid idKey (blank idKey) [a,b] = false := by
  decide +kernel

-- The obstruction is entirely informational. Both continuations remain
-- individually solvable, including after arbitrarily many timeouts.
private theorem ignoreTimeouts (k : Key) (n : Nat) (x : State) (ms : List Msg) :
    let blanks := List.replicate n (⟨k,true,.timeout⟩ : Msg)
    Scope17.ordered .quiet k x (blanks ++ ms) = Scope17.ordered .quiet k x ms ∧
    Scope17.closed [k] (blanks ++ ms) = Scope17.closed [k] ms := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp [List.replicate_succ,Scope17.ordered,Scope17.closed,Scope17.record,step,enabled,act] at ih ⊢
    exact ih

theorem solvableSides (k : Key) (n : Nat) (lateOK : Bool) :
    good k (fork k n lateOK) (!lateOK) = true := by
  let h := fork k n lateOK
  let tail := h.late
  let first : Msg := ⟨k,true,.dispatch 0⟩
  have oldrun : run .quiet k (old h) = run .quiet k (first :: tail) := by
    change run .quiet k ((waitingCut k n).past ++ tail) = _
    simp only [run,List.foldl_append]
    rw [show ((waitingCut k n).past.foldl (step .quiet k) {}) =
      ({q := .sent,pending := 1} : State) from waiting k n]
    simp [first,step,enabled,act]
  have ok : closed k (old h) = closed k (first :: tail) := by
    have aux := ignoreTimeouts k n (step .quiet k {} first) tail
    have e : old h = first :: (List.replicate n ⟨k,true,.timeout⟩ ++ tail) := rfl
    simp only [closed,e,Scope17.ordered,aux.1]
    have cl (ms : List Msg) : Scope17.closed [k] (first :: ms) = Scope17.closed [k] ms := by
      simp [Scope17.closed,first]
    rw [cl,cl,aux.2]
  have div (xs : List Msg) :
      Scope17.release .quiet .effect [k] xs = (closed k xs && reached .effect (run .quiet k xs).q) := by
    simp [Scope17.release,closed,batch]
  change good k h (!lateOK) = true
  simp only [good,div,oldrun,ok]
  cases lateOK <;> simp [tail,h,fork,first,fresh,start,waitingCut,run,closed,Scope17.closed,
    Scope17.ordered,Scope17.record,step,enabled,act,store,report,reached]

end RecoveryView
