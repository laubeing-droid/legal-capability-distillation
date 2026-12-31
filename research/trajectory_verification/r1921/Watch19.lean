import Scope17
import Identity18

namespace Watch19

-- Distinct typed external keys are injected into Nat before admission.
abbrev Env := Nat → Option Nat

structure Result where
  verdict : Nat
  deadlines : List Nat
  deriving DecidableEq

inductive Tree where
  | leaf (result : Result)
  | test (key : Nat) (expected : Option Nat) (yes no : Tree)
  deriving DecidableEq

def read (e : Env) : Tree → Result
  | .leaf r => r
  | .test k v y n => if e k = v then read e y else read e n

def refs : Tree → List Nat
  | .leaf _ => []
  | .test k _ y n => k :: (refs y ++ refs n)

theorem projection (s t : Env) (p : Tree) (eq : ∀ k ∈ refs p, s k = t k) :
    read s p = read t p := by
  induction p with
  | leaf => rfl
  | test k v y n ih jh =>
    have hk := eq k (by simp [refs])
    have hy := ih fun i hi => eq i (by simp [refs,hi])
    have hn := jh fun i hi => eq i (by simp [refs,hi])
    simp only [read,hk,hy,hn]

structure Rule where
  version : Nat
  family : Nat
  body : Tree
  deriving DecidableEq

-- Stable slots covering both snapshots. Absence removes this active
-- watch only. The independent archive is never an update target.
abbrev Book := Nat → Option Rule
abbrev Cache := Nat → Option (Nat × Result)

def inputs : Option Rule → List Nat
  | none => []
  | some p => p.family :: refs p.body

def full (b : Book) (s : Env) : Cache :=
  fun i => (b i).map fun p => (p.version,read s p.body)

def edits (ids : List Nat) (a b : Book) :=
  ids.filter (fun i => decide (a i ≠ b i))

-- Concrete way to generate the relevant changed keys when no
-- authenticated complete delta is supplied.
def detect (ids : List Nat) (a b : Book) (s t : Env) :=
  (ids.flatMap fun i => inputs (a i) ++ inputs (b i)).filter fun k => decide (s k ≠ t k)

def Covers (ids : List Nat) (a b : Book) (s t : Env) (ks : List Nat) :=
  ∀ i ∈ ids, ∀ k ∈ inputs (a i) ++ inputs (b i), s k ≠ t k → k ∈ ks

theorem detection (ids : List Nat) (a b : Book) (s t : Env) :
    Covers ids a b s t (detect ids a b s t) := by
  intro i hi k hk ne
  exact List.mem_filter.mpr ⟨List.mem_flatMap.mpr ⟨i,hi,hk⟩,decide_eq_true ne⟩

abbrev Index := Nat → List Nat

def bucket (ids : List Nat) (a : Book) : Index :=
  fun k => ids.filter fun i => decide (k ∈ inputs (a i))

def Indexed (ids : List Nat) (a : Book) (ix : Index) :=
  ∀ k i, i ∈ ix k ↔ i ∈ ids ∧ k ∈ inputs (a i)

theorem build (ids : List Nat) (a : Book) : Indexed ids a (bucket ids a) := by
  intro k i
  simp [bucket]

def patch (ix : Index) (changed : List Nat) (b : Book) : Index :=
  fun k => ((ix k).filter fun i => decide (i ∉ changed)) ++ bucket changed b k

def Changed (ids : List Nat) (a b : Book) (changed : List Nat) :=
  changed ⊆ ids ∧ ∀ i ∈ ids, a i ≠ b i → i ∈ changed

theorem changedRows (ids : List Nat) (a b : Book) :
    Changed ids a b (edits ids a b) := by
  exact ⟨fun _ h => (List.mem_filter.mp h).1, fun i m ne => List.mem_filter.mpr ⟨m,decide_eq_true ne⟩⟩

theorem reindex {ids rows : List Nat} {a b : Book} {ix : Index}
    (old : Indexed ids a ix) (chg : Changed ids a b rows) :
    Indexed ids b (patch ix rows b) := by
  intro k i
  simp only [patch,List.mem_append,List.mem_filter,decide_eq_true_eq,old k i,build rows b k i]
  by_cases r : i ∈ rows
  · simp [r,chg.1 r]
  · by_cases m : i ∈ ids
    · have eq : a i = b i := by
        apply Classical.byContradiction; intro ne
        exact r (chg.2 i m ne)
      simp [r,m,eq]
    · simp [r,m]

-- The plan is the edit list plus both posting lists per changed key.
def postings (x y : Index) (k : Nat) := x k ++ y k

def wake (x y : Index) (rows ks : List Nat) :=
  Identity18.unique (rows ++ ks.flatMap (postings x y))

private theorem uniqueSpec (l : List Nat) :
    (Identity18.unique l).Nodup ∧ ∀ i, i ∈ Identity18.unique l ↔ i ∈ l := by
  have h : (Identity18.unique l).filter (fun _ => true) = Identity18.unique l := List.filter_eq_self.mpr (fun _ _ => rfl)
  simpa [Identity18.support,Privacy16.people,h] using
    (Identity18.exactSupport l (fun _ => true) 0)

theorem wakeSet {ids : List Nat} {a b : Book} {x y : Index}
    (old : Indexed ids a x) (fresh : Indexed ids b y) (rows ks : List Nat) (i : Nat) :
    i ∈ wake x y rows ks ↔ i ∈ rows ∨
      (i ∈ ids ∧ ∃ k ∈ ks, k ∈ inputs (a i) ++ inputs (b i)) := by
  rw [wake,(uniqueSpec _).2,List.mem_append,List.mem_flatMap]
  unfold Indexed at old fresh
  simp only [postings,List.mem_append,old,fresh]
  grind

def materialize (b : Book) (t : Env) (hits : List Nat) :=
  hits.map fun i => (i,full b t i)

def install (c : Cache) (writes : List (Nat × Option (Nat × Result))) : Cache :=
  fun i => (writes.lookup i).getD (c i)

private theorem installed (b : Book) (t : Env) (hits : List Nat) (c : Cache) (i : Nat) :
    install c (materialize b t hits) i = if i ∈ hits then full b t i else c i := by
  induction hits with
  | nil => simp [install,materialize]
  | cons j js ih =>
    by_cases e : i = j
    · simp [install,materialize,e]
    · have h : (i == j) = false := by simp [e]
      simpa [install,materialize,List.lookup_cons,e,h] using ih

theorem migrate {ids rows ks : List Nat} {a b : Book} {s t : Env} {x : Index} {c : Cache}
    (old : Indexed ids a x) (chg : Changed ids a b rows)
    (env : Covers ids a b s t ks) (saved : ∀ i ∈ ids, c i = full a s i) :
    let y := patch x rows b
    let hits := wake x y rows ks
    Indexed ids b y ∧ hits.Nodup ∧ hits ⊆ ids ∧
      ∀ i ∈ ids, install c (materialize b t hits) i = full b t i := by
  dsimp only
  have fresh := reindex old chg
  refine ⟨fresh,(uniqueSpec _).1,?_,?_⟩
  · intro i m
    exact ((wakeSet old fresh rows ks i).mp m).elim (fun r => chg.1 r) And.left
  intro i m
  rw [installed]
  split
  · rfl
  · rename_i miss
    have absent := mt (wakeSet old fresh rows ks i).mpr miss
    have same : a i = b i := by
      apply Classical.byContradiction; intro ne
      exact absent (.inl (chg.2 i m ne))
    have agree (k : Nat) (mem : k ∈ inputs (a i)) : s k = t k := by
      apply Classical.byContradiction; intro ne
      have p := List.mem_append_left (inputs (b i)) mem
      exact absent (.inr ⟨m,k,env i m k p ne,p⟩)
    rw [saved i m]
    simp only [full,← same]
    cases e : a i with
    | none => rfl
    | some r =>
      have h := projection s t r.body (fun k hk => agree k (by simp [e,inputs,hk]))
      simp [h]


-- Materialize both posting lists. One environment-key read and two
-- index lookups per supplied entry. Posting cells include duplicates.
structure Work where
  stream : List Nat
  probes : Nat
  visited : Nat

def seek (x y : Index) : List Nat → Work
  | [] => ⟨[],0,0⟩
  | k::ks =>
    let left := x k
    let right := y k
    let tail := seek x y ks
    ⟨(left ++ right) ++ tail.stream,3+tail.probes,
      left.length + right.length + tail.visited⟩

private theorem seekSpec (x y : Index) (ks : List Nat) :
    let w := seek x y ks
    w.stream = ks.flatMap (postings x y) ∧ w.probes = 3 * ks.length ∧
    w.visited = w.stream.length := by
  dsimp only
  induction ks with
  | nil => simp [seek]
  | cons k ks ih =>
    simp only [seek,List.flatMap_cons,postings,List.length_append,List.length_cons]
    unfold postings at ih
    exact ⟨by rw [ih.1]; rfl,by omega,by omega⟩

private theorem shrinks (l : List Nat) : (Identity18.unique l).length ≤ l.length := by
  induction l with
  | nil => simp [Identity18.unique]
  | cons i is ih =>
    simp only [Identity18.unique,List.length_cons]
    split
    · omega
    · rw [List.length_cons]; omega

theorem traffic (x y : Index) (rows ks : List Nat) (b : Book) (t : Env) :
    let w := seek x y ks
    let writes := materialize b t (Identity18.unique (rows ++ w.stream))
    writes = materialize b t (wake x y rows ks) ∧
    w.probes = 3 * ks.length ∧
    w.visited = (ks.map (fun k => (x k).length + (y k).length)).sum ∧
    writes.length = (wake x y rows ks).length ∧
    writes.length ≤ rows.length + w.visited := by
  obtain ⟨h,p,v⟩ := seekSpec x y ks
  dsimp only
  refine ⟨by rw [h]; rfl,p,?_,?_,?_⟩
  · rw [v,h]
    clear h p v
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,ih]
      simp [postings]
  · simp [materialize,wake,h]
  · simpa [materialize,v] using shrinks (rows ++ (seek x y ks).stream)

private def sample : Rule := ⟨1,4,.test 7 (some 1) (.leaf ⟨1,[350]⟩) (.leaf ⟨0,[]⟩)⟩
private def dense : Book := fun _ => some sample
private def blank : Env := fun _ => none
private def set7 : Env := fun k => if k = 7 then some 1 else none

theorem worstCase (ids : List Nat) :
    let x := bucket ids dense
    (seek x x [7]).visited = 2 * ids.length ∧
    (∀ i ∈ ids, i ∈ wake x x [] [7] ∧ full dense blank i ≠ full dense set7 i) ∧
    (seek x x [8]).probes = 3 ∧ (seek x x [8]).visited = 0 := by
  dsimp only
  have all : bucket ids dense 7 = ids :=
    List.filter_eq_self.mpr (fun _ _ => rfl)
  have empty : bucket ids dense 8 = [] :=
    List.filter_eq_nil_iff.mpr (fun _ _ => by simp [dense,inputs,sample,refs])
  refine ⟨by simp [seek,all,Nat.two_mul],?_,rfl,by simp [seek,empty]⟩
  intro i m
  exact ⟨(uniqueSpec _).2 i |>.mpr (by simp [postings,all,m]),by
    simp [full,dense,sample,blank,set7,read]⟩

-- Value/version edits without changed keys; missing subscriptions
-- after a version transition; insertions, removals, and withdrawn facts.
theorem stale :
    let earlier : Book := fun _ => some ⟨1,4,.leaf ⟨0,[]⟩⟩
    let gone : Book := fun _ => none
    let x := bucket [0] earlier
    let y := patch x [0] dense
    let changeOnly : Book := fun _ => some ⟨1,4,.leaf ⟨0,[350]⟩⟩
    x 7 = [] ∧ wake x x [] [7] = [] ∧
    y 7 = [0] ∧ wake y y [] [7] = [0] ∧
    full dense set7 0 ≠ full dense blank 0 ∧
    detect [0] earlier changeOnly blank blank = [] ∧
    full earlier blank 0 ≠ full changeOnly blank 0 ∧
    wake x x (edits [0] earlier changeOnly) [] = [0] ∧
    edits [0] gone dense = [0] ∧ edits [0] dense gone = [0] ∧
    patch y [0] gone 7 = [] ∧
    install (full dense set7) (materialize gone blank [0]) 0 = none := by
  decide +kernel


structure Bell where
  slot : Nat
  version : Nat
  due : Nat
  deriving DecidableEq

def expand (c : Cache) (i : Nat) : List Bell :=
  match c i with
  | none => []
  | some (v,r) => r.deadlines.map fun d => ⟨i,v,d⟩

def alarms (c : Cache) (ids : List Nat) := ids.flatMap (expand c)

def retain (hits : List Nat) (q : List Bell) :=
  q.filter fun e => decide (e.slot ∉ hits)

private theorem owner (c : Cache) (i : Nat) (e : Bell) (m : e ∈ expand c i) :
    e.slot = i := by
  unfold expand at m
  split at m
  · contradiction
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp m
    rfl

private theorem remaining (a b : Cache) (hits ids : List Nat)
    (stable : ∀ i ∈ ids, i ∉ hits → a i = b i) :
    retain hits (alarms a ids) =
      alarms b (ids.filter fun i => decide (i ∉ hits)) := by
  induction ids with
  | nil => rfl
  | cons i is ih =>
    have tail := ih (fun j m => stable j (List.mem_cons_of_mem i m))
    simp only [alarms,List.flatMap_cons,retain,List.filter_append] at tail ⊢
    rw [tail]
    by_cases h : i ∈ hits
    · have drop : (expand a i).filter (fun e => decide (e.slot ∉ hits)) = [] :=
        List.filter_eq_nil_iff.mpr fun e he => by simp [owner _ _ _ he,h]
      rw [drop]; simp [h]
    · have keep : (expand a i).filter (fun e => decide (e.slot ∉ hits)) = expand a i :=
        List.filter_eq_self.mpr fun e he => by simp [owner _ _ _ he,h]
      have same : expand a i = expand b i := by
        unfold expand
        rw [stable i (by simp) h]
      rw [keep,same]; simp [h]

def before (a b : Bell) := decide (a.due ≤ b.due)

-- Pending queues are multisets. Changing an active row invalidates
-- all its old alarms, even when the new revision number was reused.
def reset (q : List Bell) (hits : List Nat) (newCache : Cache) :=
  (retain hits q ++ alarms newCache hits).mergeSort before

theorem replace {ids hits : List Nat} {a b c : Cache} {q : List Bell}
    (registry : ids.Nodup) (unique : hits.Nodup) (scope : hits ⊆ ids)
    (prior : q.Perm (alarms a ids))
    (stable : ∀ i ∈ ids, i ∉ hits → a i = b i)
    (newRows : ∀ i ∈ hits, c i = b i) :
    (reset q hits c).Perm (alarms b ids) := by
  have first : (retain hits q).Perm (alarms b (ids.filter fun i => decide (i ∉ hits))) := by
    rw [← remaining a b hits ids stable]
    exact prior.filter _
  have same : alarms c hits = alarms b hits := by
    unfold alarms
    rw [List.flatMap_def,List.flatMap_def]
    congr 1
    apply List.map_congr_left
    intro i m
    unfold expand
    rw [newRows i m]
  let p := fun i => decide (i ∉ hits)
  have h : hits.Perm (ids.filter (fun i => !p i)) := by
    apply List.perm_iff_count.mpr
    intro i
    have nd : (ids.filter (fun j => !p j)).Nodup := registry.sublist (List.filter_sublist)
    rw [unique.count,nd.count]
    by_cases m : i ∈ hits
    · simp [p,m,scope m]
    · simp [p,m]
  have cover := (List.filter_append_perm p ids).flatMap_right (expand b)
  rw [List.flatMap_append] at cover
  unfold reset
  rw [same]
  exact (List.mergeSort_perm _ _).trans
    ((first.append (h.flatMap_right (expand b))).trans cover)

structure Sweep where
  fired : List Bell
  pending : List Bell
  checks : Nat

def drain (now : Nat) : List Bell → Sweep
  | [] => ⟨[],[],0⟩
  | e::es =>
    if e.due ≤ now then
      let rest := drain now es
      ⟨e::rest.fired,rest.pending,rest.checks+1⟩
    else ⟨[],e::es,1⟩

def due (now : Nat) (e : Bell) := decide (e.due ≤ now)

theorem prefixCost (now : Nat) (q : List Bell)
    (sorted : q.Pairwise fun a b => a.due ≤ b.due) :
    let d := drain now q
    d.fired = q.filter (due now) ∧ d.pending = q.filter (fun e => !due now e) ∧
    d.fired ++ d.pending = q ∧
    d.checks = d.fired.length + (if d.pending = [] then 0 else 1) := by
  dsimp only
  induction q with
  | nil => simp [drain]
  | cons e es ih =>
    obtain ⟨head,tail⟩ := List.pairwise_cons.mp sorted
    obtain ⟨f,p,a,b⟩ := ih tail
    by_cases ok : e.due ≤ now
    · simp only [drain,if_pos ok,List.length_cons,List.cons_append,a,b]
      have h : due now e = true := decide_eq_true ok
      simp [h,f,p,Nat.add_right_comm]
    · have later (x : Bell) (m : x ∈ e::es) : due now x = false := by
        have h : e.due ≤ x.due := by
          rcases List.mem_cons.mp m with rfl|m
          · exact Nat.le_refl _
          · exact head x m
        simp [due, Nat.not_le.mpr (by omega : now < x.due)]
      have none : (e::es).filter (due now) = [] :=
        List.filter_eq_nil_iff.mpr (fun x m => by simp [later x m])
      have all : (e::es).filter (fun x => !due now x) = e::es :=
        List.filter_eq_self.mpr (fun x m => by simp [later x m])
      rw [none,all]
      simp [drain,ok]


private theorem sortedReset (q : List Bell) (hits : List Nat) (c : Cache) :
    (reset q hits c).Pairwise fun a b => a.due ≤ b.due := by
  have trans : ∀ a b c, before a b = true → before b c = true → before a c = true :=
    fun _ _ _ l r => decide_eq_true (Nat.le_trans (of_decide_eq_true l) (of_decide_eq_true r))
  have total : ∀ a b, (before a b || before b a) = true := by
    intro a b
    simp [before,Nat.le_total]
  simpa only [reset,before,decide_eq_true_eq] using
    (List.pairwise_mergeSort trans total (retain hits q ++ alarms c hits))

-- One atomic snapshot update followed by a tick. Reconciliation
-- precedes publication, including at a boundary shared by both.
theorem joint {ids rows ks : List Nat} {a b : Book} {s t : Env}
    {x : Index} {c : Cache} {q : List Bell} (now : Nat)
    (registry : ids.Nodup) (old : Indexed ids a x) (chg : Changed ids a b rows)
    (env : Covers ids a b s t ks) (saved : ∀ i ∈ ids, c i = full a s i)
    (pending : q.Perm (alarms c ids)) :
    let y := patch x rows b
    let w := seek x y ks
    let hits := Identity18.unique (rows ++ w.stream)
    let c' := install c (materialize b t hits)
    let d := drain now (reset q hits c')
    let all := alarms (full b t) ids
    Indexed ids b y ∧ (∀ i ∈ ids, c' i = full b t i) ∧
    d.fired.Perm (all.filter (due now)) ∧
    d.pending.Perm (all.filter (fun e => !due now e)) ∧
    d.checks = d.fired.length + (if d.pending = [] then 0 else 1) := by
  dsimp only
  rw [(seekSpec x (patch x rows b) ks).1]
  obtain ⟨fresh,nd,sub,equal⟩ := migrate old chg env saved
  let h := wake x (patch x rows b) rows ks
  let z := install c (materialize b t h)
  have unaffected : ∀ i ∈ ids, i ∉ h → c i = full b t i := by
    intro i m no
    have e := equal i m
    rw [installed,if_neg no] at e
    exact e
  have both : (reset q h z).Perm (alarms (full b t) ids) :=
    replace registry nd sub pending unaffected (fun i hi => equal i (sub hi))
  obtain ⟨fire,hold,_,cost⟩ := prefixCost now _ (sortedReset q h z)
  exact ⟨fresh,equal,fire.symm ▸ both.filter (due now),
    hold.symm ▸ both.filter (fun e => !due now e),cost⟩

open Protocol11

-- Renewal is a proposed replacement of one active rule and its
-- pending dates. Other validated change causes remain separate.
def renew (s : Service) (k : Key) (history : List Msg) (old proposed : Rule) :=
  if Scope17.release s .effect [k] history then proposed else old

theorem authorizedReset (s : Service) (k : Key) (history : List Msg) (old proposed : Rule)
    (changed : renew s k history old proposed ≠ old) :
    let state := run s k history
    state.q = .effective ∧ state.writes = 1 ∧ (k,.effective) ∈ state.reports ∧
    (∀ m ∈ history, m.key = k ∧ m.permit = true) ∧
    Scope17.ordered s k {} history = true := by
  dsimp only
  have ok : Scope17.release s .effect [k] history = true := by
    unfold renew at changed
    split at changed
    · assumption
    · contradiction
  have a := Scope17.domain _ _ _ _ ok
  have b := Bool.and_eq_true_iff.mp ok
  have f := batchAudit s .effect [k] history b.2 k (by simp)
  have reached : (run s k history).q = .effective := f.2.2.elim id (fun d => by cases d.1)
  have report := f.2.1
  rw [reached] at report
  refine ⟨reached,f.1,report,?_,?_⟩
  · simpa using a.2.2.1
  · exact List.all_eq_true.mp (Bool.and_eq_true_iff.mp b.1).2 k (by simp)

theorem keepPending (s : Service) (k : Key) (ms : List Msg) (old proposed : Rule)
    (waiting : (run s k ms).q ≠ .effective) : renew s k ms old proposed = old := by
  apply Classical.byContradiction
  intro h
  exact waiting (authorizedReset _ _ _ _ _ h).1

theorem boundaryTick :
    let k : Key := ⟨1,2,3,4,5⟩
    let old : Rule := ⟨1,0,.leaf ⟨0,[350,365]⟩⟩
    let next : Rule := ⟨2,0,.leaf ⟨0,[715,730]⟩⟩
    let pend : List Msg := [⟨k,true,.dispatch 0⟩,⟨k,true,.arrive⟩,⟨k,true,.notice .issued⟩]
    let reject := pend ++ [⟨k,true,.notice .rejected⟩]
    let ok := pend ++ [⟨k,true,.notice .accepted⟩,⟨k,true,.notice .effective⟩]
    let q : List Bell := [⟨3,1,350⟩,⟨3,1,365⟩]
    let update := fun ms => reset q [3] (full (fun _ => some (renew .atomic k ms old next)) blank)
    (run .atomic k pend).q = .issued ∧
    (drain 350 (update pend)).fired = [⟨3,1,350⟩] ∧
    (drain 350 (update reject)).pending = [⟨3,1,365⟩] ∧
    (drain 365 (update reject)).fired = q ∧
    (drain 365 (update ok)).fired = [] ∧
    (drain 365 (update ok)).pending = [⟨3,2,715⟩,⟨3,2,730⟩] ∧
    (drain 350 q.reverse).fired = [] := by
  dsimp only [reset]
  rw [List.mergeSort_of_pairwise (by decide +kernel),
      List.mergeSort_of_pairwise (by decide +kernel),
      List.mergeSort_of_pairwise (by decide +kernel)]
  decide +kernel


-- A tick consumes the emitted thresholds of the active leaf only.
-- Dormant branches keep their own pending events, including late ones.
def clip (now : Nat) (r : Result) : Result :=
  {r with deadlines := r.deadlines.filter fun d => !decide (d ≤ now)}

def settle (now : Nat) (t : Env) : Tree → Tree
  | .leaf r => .leaf (clip now r)
  | .test k v y n =>
    if t k = v then .test k v (settle now t y) n
    else .test k v y (settle now t n)

def rollover (now : Nat) (b : Book) (t : Env) : Book :=
  fun i => (b i).map fun p => {p with body := settle now t p.body}

def afterTick (now : Nat) (c : Cache) : Cache :=
  fun i => (c i).map fun vr => (vr.1,clip now vr.2)

private theorem clipRead (now : Nat) (t : Env) (p : Tree) :
    read t (settle now t p) = clip now (read t p) ∧
    refs (settle now t p) = refs p := by
  induction p with
  | leaf => exact ⟨rfl,rfl⟩
  | test k v y n ih jh =>
    by_cases h : t k = v <;> simp [read,settle,h,refs,ih,jh]

private theorem clipAlarms (ids : List Nat) (c : Cache) (now : Nat) :
    alarms (afterTick now c) ids = (alarms c ids).filter (fun e => !due now e) := by
  unfold alarms
  rw [List.filter_flatMap,List.flatMap_def,List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro i _
  cases h : c i with
  | none => simp [expand,afterTick,h]
  | some r =>
    rcases r with ⟨v,o⟩
    simp [expand,afterTick,h,clip,List.filter_map,due,Function.comp_def]

-- These are precisely the index, cache, and pending-queue premises
-- for the next invocation. A new source patch must address this
-- post-tick state rather than silently reinstating consumed alarms.
theorem carry {ids : List Nat} {b : Book} {t : Env} {y : Index}
    {c : Cache} {now : Nat} {q : List Bell}
    (src : Indexed ids b y) (cache : ∀ i ∈ ids, c i = full b t i)
    (waiting : q.Perm ((alarms (full b t) ids).filter (fun e => !due now e))) :
    Indexed ids (rollover now b t) y ∧
    (∀ i ∈ ids, afterTick now c i = full (rollover now b t) t i) ∧
    q.Perm (alarms (afterTick now c) ids) := by
  refine ⟨?_,?_,?_⟩
  · intro k i
    rw [src k i]
    cases h : b i with
    | none => simp [rollover,h]
    | some p => simp [rollover,h,inputs,(clipRead now t p.body).2]
  · intro i m
    unfold afterTick
    rw [cache i m]
    cases h : b i with
    | none => simp [rollover,full,h]
    | some p => simp [rollover,full,h,(clipRead now t p.body).1]
  · have a : alarms c ids = alarms (full b t) ids := by
      unfold alarms
      rw [List.flatMap_def,List.flatMap_def]
      congr 1
      apply List.map_congr_left
      intro i m
      unfold expand
      rw [cache i m]
    rw [clipAlarms,a]
    exact waiting

theorem lateBranch :
    let p := Tree.test 3 (some 1) (.leaf ⟨1,[4,8]⟩) (.leaf ⟨2,[2,9]⟩)
    let q := settle 5 blank p
    let on : Env := fun _ => some 1
    let r := settle 6 on q
    (read blank q).deadlines = [9] ∧ (read on q).deadlines = [4,8] ∧
    (read on r).deadlines = [8] ∧ (read blank r).deadlines = [9] := by
  decide +kernel

end Watch19
