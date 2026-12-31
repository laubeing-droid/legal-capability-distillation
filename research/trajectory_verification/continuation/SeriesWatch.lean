import Seal19

namespace SeriesWatch
open Watch19

-- One disclosure is selected by ID from an independently sealed catalogue.
-- Rule replacements are relative to the consumed state, never to a
-- caller-supplied copy of the old book.
structure Release where
  slot : Nat
  parent : Option Rule
  next : Option Rule

structure Sheet where
  org : Nat
  stamp : Nat
  entries : List Release

structure Domain where
  ids : List Nat
  separate : ids.Nodup
  org : Nat
  action : Nat
  service : Protocol11.Service
  registry : Seal19.Registry
  sheets : Nat → Option Sheet

inductive SourceChange where
  | stay
  | externalSheet (id : Nat)
  | byReceipt (k : Protocol11.Key) (messages : List Protocol11.Msg)

structure Input where
  time : Nat
  facts : List (Nat × Option Nat)
  distinct : (facts.map Prod.fst).Nodup
  change : SourceChange

structure Source where
  rules : Book
  facts : Env
  floor : Nat

def written {A : Type} (xs : List (Nat × A)) (old : Nat → A) : Nat → A :=
  fun i => (xs.lookup i).getD (old i)

def allowed (d : Domain) (s : Source) (time : Nat) (p : Sheet) : Bool :=
  decide (p.org = d.org ∧ p.stamp = time ∧ (p.entries.map Release.slot).Nodup) &&
  p.entries.all fun e => decide (e.slot ∈ d.ids ∧ s.rules e.slot = e.parent)

def publish (d : Domain) (s : Source) (time id : Nat) : Book :=
  match d.sheets id with
  | some p =>
    if allowed d s time p then written (p.entries.map fun e => (e.slot,e.next)) s.rules
    else s.rules
  | none => s.rules

def revision (d : Domain) (s : Source) (time : Nat) : SourceChange → Book
  | .stay => s.rules
  | .externalSheet id => publish d s time id
  | .byReceipt k ms =>
    if k.item ∈ d.ids then
      Seal19.installAt d.registry d.org d.action d.service k ms s.rules
    else s.rules

theorem sheetBound (d : Domain) (s : Source) (time id i : Nat)
    (changed : publish d s time id i ≠ s.rules i) :
    ∃ p, d.sheets id = some p ∧ p.org = d.org ∧ p.stamp = time ∧
      (p.entries.map Release.slot).Nodup ∧
      (∀ e ∈ p.entries, e.slot ∈ d.ids ∧ s.rules e.slot = e.parent) ∧
      ∃ e ∈ p.entries, e.slot = i ∧ publish d s time id i = e.next := by
  unfold publish at *
  cases h : d.sheets id with
  | none => simp [h] at changed
  | some p =>
    simp only [h] at changed
    split at changed
    · rename_i ok
      have z := ok
      simp [allowed,List.all_eq_true,and_assoc] at z
      obtain ⟨org,when_,once,prior⟩ := z
      refine ⟨p,rfl,org,when_,once,prior,?_⟩
      simp only [ok,if_true,written] at changed ⊢
      cases j : (p.entries.map fun e => (e.slot,e.next)).lookup i with
      | none => simp [j] at changed
      | some a =>
        obtain ⟨l,r,eq,_⟩ := List.lookup_eq_some_iff.mp j
        have m : (i,a) ∈ p.entries.map (fun e => (e.slot,e.next)) := by rw [eq]; simp
        obtain ⟨e,mem,eq⟩ := List.mem_map.mp m
        exact ⟨e,mem, (Prod.mk.inj eq).1,(Prod.mk.inj eq).2.symm⟩
    · contradiction

theorem receiptBound (d : Domain) (s : Source) (time i : Nat)
    (k : Protocol11.Key) (ms : List Protocol11.Msg)
    (changed : revision d s time (.byReceipt k ms) i ≠ s.rules i) :
    i ∈ d.ids ∧ k.item = i ∧
    (Protocol11.run d.service k ms).q = .effective ∧
    ∃ a, d.registry k = some a ∧ s.rules i = some a.before ∧
      a.before.version < a.after.version ∧
      revision d s time (.byReceipt k ms) i = some a.after := by
  simp only [revision] at changed ⊢
  split at changed
  · rename_i member
    obtain ⟨a,reg,_,_,_,eq,_,old,lt,w,ok,_⟩ := Seal19.bound _ _ _ _ _ _ _ _ changed
    rw [if_pos member]
    exact ⟨eq ▸ member,eq,ok,a,reg,old,lt,w⟩
  · contradiction

-- Construction of the new source and its residual are common to the two
-- evaluators. Their queues, cached readings and publication paths differ.
def intake (d : Domain) (s : Source) (f : Input) : Source :=
  ⟨revision d s f.time f.change,written f.facts s.facts,f.time+1⟩

def residual (s : Source) (now : Nat) : Source :=
  {s with rules := rollover now s.rules s.facts}

structure Running where
  base : Source
  ix : Index
  values : Cache
  queue : List Bell

def Inv (d : Domain) (x : Running) (s : Source) :=
  x.base = s ∧ Indexed d.ids s.rules x.ix ∧
  (∀ i ∈ d.ids, x.values i = full s.rules s.facts i) ∧
  x.queue.Perm (alarms x.values d.ids)

def openAt (d : Domain) (s : Source) : Running :=
  let c := full s.rules s.facts
  ⟨s,bucket d.ids s.rules,c,alarms c d.ids⟩

theorem initialized (d : Domain) (s : Source) : Inv d (openAt d s) s :=
  ⟨rfl,build d.ids s.rules,fun _ _ => rfl,List.Perm.refl _⟩


structure Count where
  changes : Nat := 0
  keys : Nat := 0
  probes : Nat := 0
  visits : Nat := 0
  writes : Nat := 0
  checks : Nat := 0

-- A receipt includes an ordered copy of the consumed ledger and the
-- actual pending alarm multiset. Recording it is separate work.
def photo (d : Domain) (c : Cache) := d.ids.map fun i => (i,c i)

structure Note where
  frame : Input
  advanced : Bool
  snapshot : List (Nat × Option (Nat × Result))
  fired : List Bell
  pending : List Bell
  cost : Option Count

def fullStep (d : Domain) (s : Source) (f : Input) : Source × Note :=
  if f.time < s.floor then
    let c := full s.rules s.facts
    (s,⟨f,false,photo d c,[],alarms c d.ids,none⟩)
  else
    let n := intake d s f
    let all := alarms (full n.rules n.facts) d.ids
    let t := residual n f.time
    (t,⟨f,true,photo d (full t.rules t.facts),all.filter (due f.time),
      all.filter (fun e => !due f.time e),none⟩)

def incremental (d : Domain) (x : Running) (f : Input) : Running × Note :=
  if f.time < x.base.floor then
    (x,⟨f,false,photo d x.values,[],x.queue,some {}⟩)
  else
    let n := intake d x.base f
    let rows := edits d.ids x.base.rules n.rules
    let ks := detect d.ids x.base.rules n.rules x.base.facts n.facts
    let idx := patch x.ix rows n.rules
    let w := seek x.ix idx ks
    let hits := Identity18.unique (rows ++ w.stream)
    let writes := materialize n.rules n.facts hits
    let values := install x.values writes
    let sweep := drain f.time (reset x.queue hits values)
    let post := afterTick f.time values
    let cost : Count := ⟨rows.length,ks.length,w.probes,w.visited,writes.length,sweep.checks⟩
    (⟨residual n f.time,idx,post,sweep.pending⟩,
      ⟨f,true,photo d post,sweep.fired,sweep.pending,some cost⟩)

def Charged (a : Note) (m : Count) :=
  m.probes = 3 * m.keys ∧ m.writes ≤ m.changes + m.visits ∧
  m.checks = if a.advanced then a.fired.length + (if a.pending = [] then 0 else 1) else 0

def Same (f : Input) (a b : Note) :=
  a.frame = f ∧ b.frame = f ∧ a.advanced = b.advanced ∧
  a.snapshot = b.snapshot ∧ a.fired.Perm b.fired ∧ a.pending.Perm b.pending ∧
  ∃ m, a.cost = some m ∧ Charged a m

private theorem tableEq (d : Domain) (c h : Cache) (ok : ∀ i ∈ d.ids, c i = h i) :
    photo d c = photo d h :=
  List.map_congr_left fun i m => by simp [ok i m]

private theorem queueEq (d : Domain) (c h : Cache) (ok : ∀ i ∈ d.ids, c i = h i) :
    alarms c d.ids = alarms h d.ids := by
  unfold alarms
  rw [List.flatMap_def,List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro i m
  simp [expand,ok i m]

theorem synchronise (d : Domain) (x : Running) (s : Source) (f : Input)
    (prior : Inv d x s) :
    Inv d (incremental d x f).1 (fullStep d s f).1 ∧
    Same f (incremental d x f).2 (fullStep d s f).2 := by
  obtain ⟨rfl,old,saved,pending⟩ := prior
  simp only [incremental,fullStep]
  split
  · refine ⟨⟨rfl,old,saved,pending⟩,rfl,rfl,rfl,tableEq d _ _ saved,
      List.Perm.refl _,?_,{},rfl,?_⟩
    · rw [← queueEq d _ _ saved]
      exact pending
    · simp [Charged]
  · let n := intake d x.base f
    let rows := edits d.ids x.base.rules n.rules
    let ks := detect d.ids x.base.rules n.rules x.base.facts n.facts
    have chg := changedRows d.ids x.base.rules n.rules
    have env := detection d.ids x.base.rules n.rules x.base.facts n.facts
    obtain ⟨idx,cache,fired,left,bill⟩ := joint f.time d.separate old chg env saved pending
    obtain ⟨afterIdx,afterCache,afterQueue⟩ := carry idx cache left
    have fee := traffic x.ix (patch x.ix rows n.rules) rows ks n.rules n.facts
    exact ⟨⟨rfl,afterIdx,afterCache,afterQueue⟩,rfl,rfl,rfl,tableEq d _ _ afterCache,
      fired,left,_,rfl,fee.2.1,fee.2.2.2.2,bill⟩


-- The edge chosen at a split is supplied externally. No rule reads
-- later edges. A common stem is evaluated before either continuation.
inductive Plan where
  | stop
  | post (f : Input) (tail : Plan)
  | split (left right : Plan)

inductive Diary (A : Type) where
  | finish (s : A)
  | note (n : Note) (tail : Diary A)
  | fork (left right : Diary A)

abbrev Step (A : Type) := A → Input → A × Note

def run {A : Type} (go : Step A) (s : A) : Plan → Diary A
  | .stop => .finish s
  | .post f tail =>
    let r := go s f
    .note r.2 (run go r.1 tail)
  | .split l r => .fork (run go s l) (run go s r)

inductive Sync (d : Domain) : Plan → Diary Running → Diary Source → Prop where
  | done {x s} (inv : Inv d x s) : Sync d .stop (.finish x) (.finish s)
  | both {f p a b u v} (eq : Same f a b) (next : Sync d p u v) :
    Sync d (.post f p) (.note a u) (.note b v)
  | branches {l r a b u v} (left : Sync d l a b) (right : Sync d r u v) :
    Sync d (.split l r) (.fork a u) (.fork b v)

private theorem simulate (d : Domain) (p : Plan) (x : Running) (s : Source)
    (prior : Inv d x s) :
    Sync d p (run (incremental d) x p) (run (fullStep d) s p) := by
  induction p generalizing x s with
  | stop => exact .done prior
  | post f p ih =>
    obtain ⟨h,w⟩ := synchronise d x s f prior
    exact .both w (ih _ _ h)
  | split l r ih jh => exact .branches (ih _ _ prior) (jh _ _ prior)

theorem tree (d : Domain) (s : Source) (p : Plan) :
    Sync d p (run (incremental d) (openAt d s) p) (run (fullStep d) s p) :=
  simulate d p _ _ (initialized d s)

def route : Plan → List Bool → Option (List Input)
  | .stop, [] => some []
  | .stop, _::_ => none
  | .post f p, bs => (route p bs).map (List.cons f)
  | .split _ _, [] => none
  | .split l _, false::bs => route l bs
  | .split _ r, true::bs => route r bs

abbrev Path (A : Type) := List Note × A

def headNote {A : Type} (n : Note) (r : Path A) : Path A :=
  (n :: r.1,r.2)

def follow {A : Type} : Diary A → List Bool → Option (Path A)
  | .finish s, [] => some ([],s)
  | .finish _, _::_ => none
  | .note n p, bs => (follow p bs).map (headNote n)
  | .fork _ _, [] => none
  | .fork l _, false::bs => follow l bs
  | .fork _ r, true::bs => follow r bs

def paired : List Input → List Note → List Note → Prop
  | [], [], [] => True
  | f::fs, a::as', b::bs => Same f a b ∧ paired fs as' bs
  | _, _, _ => False

def Aligned (d : Domain) :
    Option (List Input) → Option (Path Running) → Option (Path Source) → Prop
  | none, none, none => True
  | some fs, some a, some b => paired fs a.1 b.1 ∧ Inv d a.2 b.2
  | _, _, _ => False

private theorem joinNotes {d : Domain} {f : Input} {a b : Note} (ok : Same f a b)
    (fs : Option (List Input)) (x : Option (Path Running)) (y : Option (Path Source))
    (next : Aligned d fs x y) :
    Aligned d (fs.map (List.cons f)) (x.map (headNote a)) (y.map (headNote b)) := by
  cases fs <;> cases x <;> cases y <;> simp_all [Aligned,headNote,paired]

private theorem traverse {d : Domain} {p : Plan} {x : Diary Running} {s : Diary Source}
    (eq : Sync d p x s) (bs : List Bool) :
    Aligned d (route p bs) (follow x bs) (follow s bs) := by
  induction eq generalizing bs with
  | done ok => cases bs <;> simp [route,follow,Aligned,paired,ok]
  | both ok _ ih => exact joinNotes ok _ _ _ (ih bs)
  | branches _ _ ih jh =>
    cases bs with
    | nil => trivial
    | cons b rest =>
      cases b
      · exact ih rest
      · exact jh rest

theorem allPaths (d : Domain) (s : Source) (p : Plan) (bs : List Bool) :
    Aligned d (route p bs) (follow (run (incremental d) (openAt d s) p) bs)
      (follow (run (fullStep d) s p) bs) :=
  traverse (tree d s p) bs

theorem pathLength (fs : List Input) (xs ys : List Note) (h : paired fs xs ys) :
    xs.length = fs.length ∧ ys.length = fs.length ∧
    xs.map Note.frame = fs ∧ ys.map Note.frame = fs := by
  induction fs generalizing xs ys with
  | nil => cases xs <;> cases ys <;> simp [paired] at *
  | cons f fs ih =>
    cases xs with
    | nil => cases ys <;> contradiction
    | cons a xs =>
      cases ys with
      | nil => contradiction
      | cons b ys =>
        obtain ⟨match_,rest⟩ := h
        obtain ⟨m,n,r,t⟩ := ih _ _ rest
        simp [m,n,r,t,match_.1,match_.2.1]

def stem (xs : List Input) (p : Plan) := xs.foldr Plan.post p

def drive {A : Type} (go : Step A) (s : A) : List Input → Path A
  | [] => ([],s)
  | f::fs =>
    let r := go s f
    headNote r.2 (drive go r.1 fs)

-- A future fork cannot influence the already processed common prefix.
theorem noPeek {A : Type} (go : Step A) (s : A) (xs : List Input) (p : Plan) :
    let h := drive go s xs
    run go s (stem xs p) = h.1.foldr Diary.note (run go h.2 p) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    simp only [stem,List.foldr_cons,run,drive,headNote]
    exact congrArg (Diary.note (go s x).2) (ih _)


theorem branch (d : Domain) (s : Source) (p : Plan) (bs : List Bool)
    (fs : List Input) (selected : route p bs = some fs) :
    ∃ a b, follow (run (incremental d) (openAt d s) p) bs = some a ∧
      follow (run (fullStep d) s p) bs = some b ∧
      a.1.map Note.frame = fs ∧ b.1.map Note.frame = fs ∧
      paired fs a.1 b.1 ∧ Inv d a.2 b.2 := by
  have h := allPaths d s p bs
  rw [selected] at h
  cases x : follow (run (incremental d) (openAt d s) p) bs <;>
    cases y : follow (run (fullStep d) s p) bs <;> rw [x,y] at h <;>
    first | contradiction | skip
  exact ⟨_,_,rfl,rfl,(pathLength _ _ _ h.1).2.2.1,(pathLength _ _ _ h.1).2.2.2,h⟩

theorem clock (d : Domain) (x : Running) (f : Input) :
    let y := incremental d x f
    y.1.base.floor = max x.base.floor (f.time+1) ∧
    (y.2.advanced = true ↔ x.base.floor ≤ f.time) ∧
    y.2.frame = f ∧ (f.time < x.base.floor → y.1 = x ∧ y.2.fired = []) := by
  dsimp only [incremental]
  split
  · simp; omega
  · simp [residual,intake]; omega

def ticks (ns : List Note) :=
  (ns.filter Note.advanced).map fun n => n.frame.time

theorem chronology (d : Domain) (x : Running) (xs : List Input) :
    let h := drive (incremental d) x xs
    let ts := ticks h.1
    x.base.floor ≤ h.2.base.floor ∧ ts.Pairwise (· < ·) ∧
    ∀ t ∈ ts, x.base.floor ≤ t ∧ t < h.2.base.floor := by
  induction xs generalizing x with
  | nil => simp [drive,ticks]
  | cons f xs ih =>
    let z := incremental d x f
    let tail := drive (incremental d) z.1 xs
    have k : z.1.base.floor = max x.base.floor (f.time+1) := (clock d x f).1
    have forward : z.2.advanced = true ↔ x.base.floor ≤ f.time := (clock d x f).2.1
    have input : z.2.frame = f := (clock d x f).2.2.1
    obtain ⟨past,ord,inside⟩ := ih z.1
    change z.1.base.floor ≤ tail.2.base.floor at past
    change ∀ t ∈ ticks tail.1, z.1.base.floor ≤ t ∧ t < tail.2.base.floor at inside
    have view : drive (incremental d) x (f::xs) = (z.2::tail.1,tail.2) := rfl
    dsimp only
    rw [view]
    refine ⟨by simp only; omega,?_⟩
    have rest (t : Nat) (mem : t ∈ ticks tail.1) :=
      show x.base.floor ≤ t ∧ t < tail.2.base.floor from by
        have := inside t mem
        omega
    cases a : z.2.advanced with
    | false =>
      have hh : ticks (z.2::tail.1) = ticks tail.1 := by simp [ticks,a]
      rw [hh]
      exact ⟨ord,rest⟩
    | true =>
      have hh : ticks (z.2::tail.1) = f.time :: ticks tail.1 := by simp [ticks,a,input]
      rw [hh]
      refine ⟨List.pairwise_cons.mpr ⟨?_,ord⟩,?_⟩
      · intro t mem
        have := inside t mem
        omega
      · intro t mem
        rcases List.mem_cons.mp mem with rfl|later
        · exact ⟨forward.mp a,by simp only; omega⟩
        · exact rest _ later

def noteCount : Plan → Nat
  | .stop => 0
  | .post _ p => 1 + noteCount p
  | .split l r => noteCount l + noteCount r

def total {A : Type} (f : Note → Nat) : Diary A → Nat
  | .finish _ => 0
  | .note n tail => f n + total f tail
  | .fork l r => total f l + total f r

def paid (f : Count → Nat) (n : Note) := f (n.cost.getD {})

def Bill (p : Plan) (x : Diary Running) :=
  total (fun _ => 1) x = noteCount p ∧
  total (paid Count.probes) x = 3 * total (paid Count.keys) x ∧
  total (paid Count.writes) x ≤ total (paid Count.changes) x + total (paid Count.visits) x ∧
  total (paid Count.checks) x ≤ total (fun n => n.fired.length) x + noteCount p

private theorem billed {d : Domain} {p : Plan} {x : Diary Running} {s : Diary Source}
    (eq : Sync d p x s) : Bill p x := by
  induction eq with
  | done => simp [Bill,total,noteCount]
  | @both f p a b u v yes _ ih =>
    obtain ⟨_,_,_,_,_,_,m,h,rate,bound,limit⟩ := yes
    have cost : m.checks ≤ a.fired.length + 1 := by rw [limit]; split <;> grind
    simp only [Bill,total,noteCount,paid,h,Option.getD_some] at ih ⊢
    omega
  | branches _ _ ih jh =>
    simp only [Bill,total,noteCount] at ih jh ⊢
    omega

theorem wholeBill (d : Domain) (s : Source) (p : Plan) :
    Bill p (run (incremental d) (openAt d s) p) := billed (tree d s p)


theorem selectedRun {A : Type} (go : Step A) (s : A) (p : Plan)
    (bs : List Bool) (xs : List Input) (h : route p bs = some xs) :
    follow (run go s p) bs = some (drive go s xs) := by
  induction p generalizing s bs xs with
  | stop =>
    cases bs <;> simp [route] at h
    subst xs; rfl
  | post f p ih =>
    simp only [route,Option.map_eq_some_iff] at h
    obtain ⟨fs,q,rfl⟩ := h
    simp only [run,follow,ih _ _ _ q,Option.map_some,drive]
  | split l r ih jh =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      cases b
      · exact ih _ _ _ h
      · exact jh _ _ _ h

def Quiet (f : Input) := f.facts = [] ∧ f.change = .stay
def Current (x : Running) := ∀ e ∈ x.queue, x.base.floor ≤ e.due

private theorem quietStep (d : Domain) (x : Running) (s : Source) (f : Input)
    (prior : Inv d x s) (cur : Current x) (q : Quiet f) :
    let z := incremental d x f
    (z.2.fired ++ z.1.queue).Perm x.queue ∧
    (∀ e ∈ z.2.fired, e.due < z.1.base.floor) ∧ Current z.1 := by
  have ok := (synchronise d x s f prior).2
  obtain ⟨rfl,_,saved,before⟩ := prior
  obtain ⟨_,_,_,_,fire,left,_⟩ := ok
  by_cases rev : f.time < x.base.floor
  · simp [incremental,rev,cur]
  · have readout : (intake d x.base f).rules = x.base.rules := by
      simp [intake,q.2,revision]
    have facts : (intake d x.base f).facts = x.base.facts := by
      funext i; simp [intake,written,q.1]
    simp only [fullStep,if_neg rev,readout,facts] at fire left
    have e : (incremental d x f).1.queue = (incremental d x f).2.pending := by
      simp only [incremental,if_neg rev]
    have later : (incremental d x f).1.base.floor = f.time+1 := by
      rw [(clock d x f).1]; omega
    dsimp only
    refine ⟨?_,?_,?_⟩
    · rw [e]
      have fullQ := before
      rw [queueEq d _ _ saved] at fullQ
      exact ((fire.append left).trans (List.filter_append_perm _ _)).trans fullQ.symm
    · intro m mem
      have test := (List.mem_filter.mp (fire.mem_iff.mp mem)).2
      rw [later]
      exact Nat.lt_succ_of_le (of_decide_eq_true test)
    · intro m mem
      rw [e] at mem
      have test := (List.mem_filter.mp (left.mem_iff.mp mem)).2
      simp [due] at test
      rw [later]
      exact test

def emitted (ns : List Note) := ns.flatMap Note.fired

private theorem accounting (d : Domain) (x : Running) (s : Source) (xs : List Input)
    (prior : Inv d x s) (cur : Current x) (q : ∀ f ∈ xs, Quiet f) :
    let h := drive (incremental d) x xs
    (emitted h.1 ++ h.2.queue).Perm x.queue ∧
    (∀ e ∈ emitted h.1, e.due < h.2.base.floor) ∧ Current h.2 := by
  induction xs generalizing x s with
  | nil => simp [drive,emitted,cur]
  | cons f xs ih =>
    let z := incremental d x f
    have quiet := q f List.mem_cons_self
    obtain ⟨part,low,high⟩ := quietStep d x s f prior cur quiet
    obtain ⟨rest,lo,hi⟩ := ih z.1 _ (synchronise _ _ _ _ prior).1 high
      (fun g m => q g (List.mem_cons_of_mem _ m))
    have le := (chronology d z.1 xs).1
    simp only [drive,headNote,emitted,List.flatMap_cons,List.append_assoc]
    refine ⟨(rest.append_left _).trans part,?_,hi⟩
    intro e mem
    rcases List.mem_append.mp mem with old|new
    · exact Nat.lt_of_lt_of_le (low e old) le
    · exact lo e new

-- Over any quiet path, with an initially current queue, all and only
-- deadlines below the final watermark fire, with the original multiplicity.
theorem quietExact (d : Domain) (s : Source) (xs : List Input)
    (cur : Current (openAt d s)) (q : ∀ f ∈ xs, Quiet f) :
    let h := drive (incremental d) (openAt d s) xs
    let crossed := fun e : Bell => decide (e.due < h.2.base.floor)
    (emitted h.1).Perm ((openAt d s).queue.filter crossed) ∧
    h.2.queue.Perm ((openAt d s).queue.filter fun e => !crossed e) := by
  let h := drive (incremental d) (openAt d s) xs
  let crossed := fun e : Bell => decide (e.due < h.2.base.floor)
  obtain ⟨part,low,high⟩ := accounting d _ s xs (initialized d s) cur q
  have early (e : Bell) (m : e ∈ emitted h.1) : crossed e = true := decide_eq_true (low e m)
  have late (e : Bell) (m : e ∈ h.2.queue) : crossed e = false :=
    decide_eq_false (Nat.not_lt.mpr (high e m))
  constructor
  · have eq := part.filter crossed
    rw [List.filter_append,List.filter_eq_self.mpr early,
      List.filter_eq_nil_iff.mpr (fun e m => by simp [late e m]),List.append_nil] at eq
    exact eq
  · have eq := part.filter (fun e => !crossed e)
    rw [List.filter_append,List.filter_eq_nil_iff.mpr (fun e m => by simp [early e m]),
      List.filter_eq_self.mpr (fun e m => by simp [late e m])] at eq
    exact eq


private def plain : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
private def base (p : Tree) : Source := ⟨fun _ => some ⟨1,7,p⟩,fun _ => none,0⟩
private def tick (n : Nat) : Input := ⟨n,[],by decide,.stay⟩
private def swap (n : Nat) (v : Option Nat) : Input :=
  ⟨n,[(7,v)],by simp,.stay⟩
private def labs (ns : List Note) :=
  ns.map fun n => (n.advanced,n.fired.map Bell.due)
private def see (d : Domain) (s : Source) (p : Plan) (bs : List Bool) :=
  (follow (run (incremental d) (openAt d s) p) bs).map fun a => labs a.1

-- Two continuations activate the same dormant deadline at different
-- times. A stale time is recorded but cannot undo an emission.
theorem forkExample :
    let s := base (.test 7 (some 1) (.leaf ⟨1,[5]⟩) (.leaf ⟨0,[3]⟩))
    let l := stem [tick 3,tick 2,swap 6 (some 1)] .stop
    let r := stem [swap 3 (some 1),swap 6 none,swap 7 (some 1)] .stop
    let p := Plan.post (tick 1) (.split l r)
    see plain s p [false] = some [(true,[]),(true,[3]),(false,[]),(true,[5])] ∧
    see plain s p [true] = some [(true,[]),(true,[]),(true,[3]),(true,[5])] ∧
    see plain s p [] = none ∧ see plain s p [true,false] = none := by
  decide +kernel

theorem atomicBoundary :
    let s := base (.test 7 (some 1) (.leaf ⟨1,[]⟩) (.leaf ⟨0,[4]⟩))
    let runAt := fun fs => labs (drive (incremental plain) (openAt plain s) fs).1
    runAt [tick 4,swap 4 (some 1)] = [(true,[4]),(false,[])] ∧
    runAt [swap 4 (some 1),tick 4] = [(true,[]),(false,[])] ∧
    runAt [tick 4,tick 5] = [(true,[4]),(true,[])] ∧
    runAt [tick 5] = [(true,[4])] := by decide +kernel

private def renewalKey : Protocol11.Key := ⟨1,2,0,6,7⟩
private def renewal (old : Rule) : Domain :=
  {plain with registry := fun k =>
    if k = renewalKey then some ⟨1,0,old,⟨2,7,.leaf ⟨1,[9]⟩⟩⟩ else none}
private def updateAt (n : Nat) : Input :=
  let msg := fun b => Protocol11.Msg.mk renewalKey true b
  ⟨n,[],by decide,.byReceipt renewalKey
    [msg (.dispatch 0),msg .arrive,msg (.notice .issued),msg (.notice .accepted),
     msg (.notice .effective)]⟩

-- A genuine effective trace cannot renew a parent whose pending dates
-- have changed. Bind to the residual before the update, not a stale copy.
theorem wrongParent :
    let s := base (.leaf ⟨0,[2]⟩)
    let runFor := fun ds =>
      let d := renewal ⟨1,7,.leaf ⟨0,ds⟩⟩
      labs (drive (incremental d) (openAt d s) [tick 2,updateAt 5,tick 9]).1
    runFor [2] = [(true,[2]),(true,[]),(true,[])] ∧
    runFor [] = [(true,[2]),(true,[]),(true,[9])] := by
  decide +kernel

-- Equal-time alarms may appear in a different sequence. Consumers
-- depending on first place cannot rely on a multiset theorem.
theorem tie :
    let d := {plain with ids := [0,1], separate := by decide}
    let s : Source := ⟨fun i => some ⟨1,7,.test i (some 1)
      (.leaf ⟨1,[4]⟩) (.leaf ⟨0,[4]⟩)⟩,fun _ => none,0⟩
    let f : Input := ⟨4,[(0,some 1)],by decide,.stay⟩
    ((incremental d (openAt d s) f).2.fired.map Bell.slot = [1,0]) ∧
    ((fullStep d s f).2.fired.map Bell.slot = [0,1]) := by
  dsimp only [incremental,reset]
  rw [List.mergeSort_of_pairwise (by decide +kernel)]
  decide +kernel

end SeriesWatch
