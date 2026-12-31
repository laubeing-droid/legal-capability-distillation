import FieldGate

namespace CellIsolation
open Watch19 SeriesWatch

-- The counterfactual suppresses the command write, not the passage
-- of time. Keep other updates and their order exactly.
def erase (k : Nat) (f : Input) : Input :=
  ⟨f.time, f.facts.filter (fun e => decide (e.1 ≠ k)),
   (List.filter_sublist.map Prod.fst).nodup f.distinct,f.change⟩

private theorem keepLookup (k i : Nat) (ne : i ≠ k) (xs : List (Nat × Option Nat)) :
    (xs.filter (fun e => decide (e.1 ≠ k))).lookup i = xs.lookup i := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨j,v⟩ := x
    simp only [ne_eq,decide_not] at ih
    by_cases same : j = k
    · subst j
      have h : (i == k) = false := by simp [ne]
      simp [List.lookup_cons,h,ih]
    · simp [same,List.lookup_cons,ih]

theorem omits (k : Nat) (f : Input) (s : Env) :
    (erase k f).time = f.time ∧ (erase k f).change = f.change ∧
    written (erase k f).facts s k = s k ∧
    ∀ i, i ≠ k → written (erase k f).facts s i = written f.facts s i := by
  refine ⟨rfl,rfl,?_,fun i ne => by simp only [written,erase,keepLookup k i ne]⟩
  unfold written
  cases h : (erase k f).facts.lookup k with
  | none => rfl
  | some u =>
    obtain ⟨a,b,z,_⟩ := List.lookup_eq_some_iff.mp h
    have m : (k,u) ∈ (erase k f).facts := by rw [z]; simp
    simp [erase] at m

-- Outside the command address, tie each frame to the original
-- FieldGate label. A request becomes an empty tick.
theorem classified (c : RiskValue.Case) (a : FieldGate.Permit)
    (f : Input) (l : PolicyDiary.Label) (h : FieldGate.decode c a f = some l) :
    (erase a.destination f).change = .stay ∧
    (erase a.destination f).time = f.time ∧
    (erase a.destination f).facts =
      match l with
      | .request .. => []
      | .answer _ => f.facts := by
  have ac := FieldGate.exactFrame c a f l h
  refine ⟨ac.1,rfl,?_⟩
  cases l with
  | request i o => simp [erase,ac.2.1,FieldGate.cell]
  | answer p =>
    have ne : p.1 ≠ a.destination := by
      intro e
      simp [FieldGate.decode,ac.1,ac.2.1,FieldGate.cell,e] at h
    simp [erase,ac.2.1,FieldGate.cell,ne]

def Local (d : Domain) (k : Nat) (s t : Source) :=
  s.floor = t.floor ∧ (∀ i, i ≠ k → s.facts i = t.facts i) ∧
    (∀ i ∈ d.ids, s.rules i = t.rules i)

def Evidence (d : Domain) (s t : Source) :=
  ∀ i ∈ d.ids,
    ReadSupport.compute s.facts (s.rules i) = ReadSupport.compute t.facts (t.rules i)

def skips (k : Nat) (s : Source) (i : Nat) :=
  match s.rules i with
  | none => true
  | some r => decide (k ∉ ReadSupport.keys (ReadSupport.record s.facts r.body))

def clear (d : Domain) (k : Nat) (s : Source) :=
  d.ids.all (skips k s)

theorem dependency (d : Domain) (k : Nat) (s : Source) :
    clear d k s = true ↔
    ∀ t, Local d k s t → Evidence d s t := by
  rw [clear,List.all_eq_true]
  constructor
  · intro ok t rel i m
    have miss := ok i m
    rw [← rel.2.2 i m]
    unfold skips at miss
    cases h : s.rules i with
    | none => rfl
    | some r =>
      rw [h] at miss
      have no : k ∉ ReadSupport.keys (ReadSupport.record s.facts r.body) :=
        of_decide_eq_true miss
      have recEq := (ReadSupport.exactLog s.facts t.facts r.body).mpr
        (fun j hj => rel.2.1 j (fun e => no (e ▸ hj)))
      simp [ReadSupport.compute,recEq]
  · intro all i m
    unfold skips
    cases e : s.rules i with
    | none => rfl
    | some r =>
      apply decide_eq_true
      intro present
      let v := some ((s.facts k).getD 0 + 1)
      let t : Source := {s with facts := ReadSupport.put s.facts k v}
      have rel : Local d k s t :=
        ⟨rfl,fun j ne => by simp [t,ReadSupport.put,ne],fun _ _ => rfl⟩
      have same := all t rel i m
      simp only [t,e,ReadSupport.compute,Option.map_some,Option.some.injEq,
        ReadSupport.Entry.mk.injEq] at same
      have diff := (ReadSupport.exactLog _ _ _).mp same.2.2 k present
      cases h : s.facts k <;> simp [ReadSupport.put,v,h] at diff

theorem staticBound (d : Domain) (k : Nat) (s : Source)
    (out : ∀ i ∈ d.ids, k ∉ inputs (s.rules i)) : clear d k s = true := by
  apply List.all_eq_true.mpr
  intro i m
  have h := out i m
  unfold skips
  cases e : s.rules i with
  | none => rfl
  | some r =>
    rw [e] at h
    exact decide_eq_true fun mem =>
      h (List.mem_cons_of_mem _ ((ReadSupport.fidelity _ _).2.1.subset mem))


private theorem settling (now : Nat) (s t : Env) (p : Tree)
    (same : ReadSupport.record s p = ReadSupport.record t p) :
    settle now s p = settle now t p := by
  induction p with
  | leaf => rfl
  | test k v y n iy ine =>
    have key := (ReadSupport.exactLog _ _ _).mp same k
      (by simp [ReadSupport.keys,ReadSupport.record,ReadSupport.prepend])
    have tail := (ReadSupport.exactLog _ _ _).mp same
    by_cases h : s k = v
    · have next := iy ((ReadSupport.exactLog _ _ _).mpr
        (fun i m => tail i (by
          simp only [ReadSupport.record,if_pos h,ReadSupport.keys,ReadSupport.prepend,
            List.map_cons]
          exact List.mem_cons_of_mem _ m)))
      simp [settle,← key,h,next]
    · have next := ine ((ReadSupport.exactLog _ _ _).mpr
        (fun i m => tail i (by
          simp only [ReadSupport.record,if_neg h,ReadSupport.keys,ReadSupport.prepend,
            List.map_cons]
          exact List.mem_cons_of_mem _ m)))
      simp [settle,← key,h,next]

private theorem intakeClosed (d : Domain) (k : Nat) (s t : Source) (f : Input)
    (rel : Local d k s t) (stay : f.change = .stay) :
    Local d k (intake d s f) (intake d t (erase k f)) := by
  refine ⟨rfl,?_,?_⟩
  · intro i ne
    change written f.facts s.facts i = written (erase k f).facts t.facts i
    rw [(omits k f t.facts).2.2.2 i ne, written,written,rel.2.1 i ne]
  · intro i m
    simp only [intake,erase,stay,revision,rel.2.2 i m]

theorem residue (d : Domain) (k : Nat) (s t : Source) (now : Nat)
    (rel : Local d k s t) (proofs : Evidence d s t) :
    Local d k (residual s now) (residual t now) ∧
    Evidence d (residual s now) (residual t now) := by
  have rule : ∀ i ∈ d.ids, ∀ r, s.rules i = some r →
      ReadSupport.record s.facts r.body = ReadSupport.record t.facts r.body := by
    intro i m r e
    have z := proofs i m
    simp [← rel.2.2 i m,e,ReadSupport.compute] at z
    exact z
  refine ⟨⟨rel.1,rel.2.1,?_⟩,?_⟩
  · intro i m
    simp only [residual,rollover,← rel.2.2 i m]
    cases e : s.rules i with
    | none => rfl
    | some r => simp [settling now _ _ _ (rule i m r e)]
  · intro i m
    simp only [residual,rollover,← rel.2.2 i m]
    cases e : s.rules i with
    | none => rfl
    | some r =>
      simp [ReadSupport.compute,AuditTrace.consumed,rule i m r e]

private theorem sameCache {d : Domain} {s t : Source}
    (ok : Evidence d s t) (i : Nat) (m : i ∈ d.ids) :
    full s.rules s.facts i = full t.rules t.facts i := by
  let c := fun i => ReadSupport.compute s.facts (s.rules i)
  have a : ReadSupport.valid d.ids c s.rules s.facts := fun _ _ => rfl
  have b : ReadSupport.valid d.ids c t.rules t.facts := ok
  exact (ReadSupport.compatible a i m).1.symm.trans (ReadSupport.compatible b i m).1

private theorem photos (d : Domain) (s t : Source) (ok : Evidence d s t) :
    photo d (full s.rules s.facts) = photo d (full t.rules t.facts) :=
  List.map_congr_left fun i m => congrArg (Prod.mk i) (sameCache ok i m)

private theorem queues (ids : List Nat) (a b : Cache)
    (same : ∀ i ∈ ids, a i = b i) : alarms a ids = alarms b ids := by
  simp only [alarms,List.flatMap_def]
  congr 1
  exact List.map_congr_left fun i m => by simp [expand,same i m]

-- On a stale input the displayed snapshot is the unchanged source.
-- On a live input inspect the active reads AFTER the update.
def guard (d : Domain) (k : Nat) (s : Source) (f : Input) :=
  match f.change with
  | .stay => clear d k (if f.time < s.floor then s else intake d s f)
  | _ => false

def safe (d : Domain) (k : Nat) : Source → List Input → Bool
  | _,[] => true
  | s,f::fs => guard d k s f && safe d k (fullStep d s f).1 fs

def View (k : Nat) (u v : Note) :=
  v.frame = erase k u.frame ∧ u.advanced = v.advanced ∧ u.snapshot = v.snapshot ∧
    u.fired.Perm v.fired ∧ u.pending.Perm v.pending

def Related (d : Domain) (k : Nat) (s t : Source) :=
  Local d k s t ∧ Evidence d s t

theorem compareStep (d : Domain) (k : Nat) (s t : Source) (f : Input)
    (rel : Local d k s t) (pass : guard d k s f = true) :
    let a := fullStep d s f
    let b := fullStep d t (erase k f)
    View k a.2 b.2 ∧ Related d k a.1 b.1 := by
  have stay : f.change = .stay := by
    cases e : f.change <;> simp [guard,e] at pass ⊢
  simp only [guard,stay] at pass
  have tm := (omits k f s.facts).1
  dsimp only
  simp only [fullStep,tm,← rel.1]
  split
  · rename_i old
    rw [if_pos old] at pass
    have eq := (dependency _ _ _).mp pass t rel
    have same := queues d.ids _ _ (sameCache eq)
    exact ⟨⟨rfl,rfl,photos _ _ _ eq,.refl _,same ▸ .refl _⟩,rel,eq⟩
  · rename_i live
    rw [if_neg live] at pass
    have pre := intakeClosed d k s t f rel stay
    have eq := (dependency _ _ _).mp pass _ pre
    have post := residue d k _ _ f.time pre eq
    have same := queues d.ids _ _ (sameCache eq)
    have both := List.Perm.of_eq same
    exact ⟨⟨rfl,rfl,photos _ _ _ post.2,both.filter _,both.filter _⟩,post⟩


def Station (d : Domain) (k : Nat) (x y : Running) :=
  Related d k x.base y.base ∧
    (∀ i ∈ d.ids, x.values i = y.values i) ∧
    x.queue.Perm y.queue ∧
    ∀ j i, i ∈ x.ix j ↔ i ∈ y.ix j

def Views (k : Nat) : List Note → List Note → Prop
  | [],[] => True
  | a::as',b::bs => View k a b ∧ Views k as' bs
  | _,_ => False

def Equivalent (d : Domain) (k : Nat) (u v : Path Running) :=
  Views k u.1 v.1 ∧ Station d k u.2 v.2

private theorem state {d : Domain} {k : Nat} {x y : Running} {s t : Source}
    (ix : Inv d x s) (iy : Inv d y t) (rel : Related d k s t) :
    Station d k x y := by
  obtain ⟨rfl,index1,cached1,q1⟩ := ix
  obtain ⟨rfl,index2,cached2,q2⟩ := iy
  have eq : ∀ i ∈ d.ids, x.values i = y.values i :=
    fun i m => (cached1 i m).trans ((sameCache rel.2 i m).trans (cached2 i m).symm)
  refine ⟨rel,eq,?_,?_⟩
  · rw [queues _ _ _ eq] at q1
    exact q1.trans q2.symm
  · intro j i
    rw [index1 j i,index2 j i]
    apply and_congr_right
    intro m
    rw [rel.1.2.2 i m]

private theorem transport {a b x y : Note} {k : Nat} {f : Input}
    (u : Same f x a) (v : Same (erase k f) y b) (ok : View k a b) : View k x y := by
  obtain ⟨fx,_,adv,sn,fr,pd,_⟩ := u
  obtain ⟨fy,_,adv',sn',fr',pd',_⟩ := v
  obtain ⟨_,h,g,l,r⟩ := ok
  exact ⟨by rw [fx,fy],adv.trans (h.trans adv'.symm),sn.trans (g.trans sn'.symm),
     fr.trans (l.trans fr'.symm),pd.trans (r.trans pd'.symm)⟩

theorem continueFrom (d : Domain) (k : Nat) (fs : List Input) (x y : Running) (s t : Source)
    (left : Inv d x s) (right : Inv d y t) (rel : Related d k s t)
    (h : safe d k s fs = true) :
    Equivalent d k (drive (incremental d) x fs)
      (drive (incremental d) y (fs.map (erase k))) := by
  induction fs generalizing x y s t with
  | nil => exact ⟨trivial,state left right rel⟩
  | cons f fs ih =>
    obtain ⟨g,more⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨ia,va⟩ := synchronise d x s f left
    obtain ⟨ib,vb⟩ := synchronise d y t (erase k f) right
    obtain ⟨pub,next⟩ := compareStep d k s t f rel.1 g
    have rest := ih _ _ _ _ ia ib next more
    exact ⟨⟨transport va vb pub,rest.1⟩,rest.2⟩

theorem isolate (d : Domain) (k : Nat) (s : Source) (fs : List Input)
    (h : safe d k s fs = true) :
    Equivalent d k (drive (incremental d) (openAt d s) fs)
      (drive (incremental d) (openAt d s) (fs.map (erase k))) :=
  continueFrom d k fs _ _ s s (initialized d s) (initialized d s)
    ⟨⟨rfl,fun _ _ => rfl,fun _ _ => rfl⟩,fun _ _ => rfl⟩ h


theorem safeAppend (d : Domain) (k : Nat) (s : Source) (xs ys : List Input) :
    safe d k s (xs ++ ys) =
      (safe d k s xs && safe d k (drive (fullStep d) s xs).2 ys) := by
  induction xs generalizing s with
  | nil => simp [safe,drive]
  | cons f fs ih => simp [safe,drive,headNote,ih,Bool.and_assoc]

theorem every (d : Domain) (k : Nat) (s : Source) (fs : List Input)
    (h : safe d k s fs = true) (n : Nat) :
    Equivalent d k (drive (incremental d) (openAt d s) (fs.take n))
      (drive (incremental d) (openAt d s) ((fs.take n).map (erase k))) := by
  apply isolate
  rw [← List.take_append_drop n fs,safeAppend] at h
  exact (Bool.and_eq_true_iff.mp h).1

def screen (d : Domain) (k : Nat) : Source → Plan → Bool
  | _,.stop => true
  | s,.post f p => guard d k s f && screen d k (fullStep d s f).1 p
  | s,.split p q => screen d k s p && screen d k s q

def mask (k : Nat) : Plan → Plan
  | .stop => .stop
  | .post f p => .post (erase k f) (mask k p)
  | .split p q => .split (mask k p) (mask k q)

theorem shape (k : Nat) (p : Plan) (bs : List Bool) :
    route (mask k p) bs = (route p bs).map (List.map (erase k)) := by
  induction p generalizing bs with
  | stop => cases bs <;> rfl
  | post f p ih =>
    simp only [mask,route,ih]
    cases route p bs <;> rfl
  | split l r ih jh =>
    cases bs with
    | nil => rfl
    | cons b bs => cases b; exact ih _; exact jh _

theorem selected (d : Domain) (k : Nat) (s : Source) (p : Plan)
    (ok : screen d k s p = true) (bs : List Bool) (fs : List Input)
    (sel : route p bs = some fs) : safe d k s fs = true := by
  induction p generalizing bs fs s with
  | stop =>
    cases bs <;> simp [route] at sel
    subst fs; rfl
  | post f p ih =>
    simp only [route,Option.map_eq_some_iff] at sel
    obtain ⟨ys,e,rfl⟩ := sel
    obtain ⟨g,more⟩ := Bool.and_eq_true_iff.mp ok
    exact Bool.and_eq_true_iff.mpr ⟨g,ih _ more _ _ e⟩
  | split l r ih jh =>
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp ok
    cases bs with
    | nil => contradiction
    | cons c bs =>
      cases c
      · exact ih _ a bs fs sel
      · exact jh _ b bs fs sel

theorem branch (d : Domain) (k : Nat) (s : Source) (p : Plan)
    (ok : screen d k s p = true) (bs : List Bool) (fs : List Input)
    (sel : route p bs = some fs) :
    ∃ a b, follow (run (incremental d) (openAt d s) p) bs = some a ∧
      follow (run (incremental d) (openAt d s) (mask k p)) bs = some b ∧
      Equivalent d k a b := by
  have right : route (mask k p) bs = some (fs.map (erase k)) := by
    rw [shape,sel]; rfl
  exact ⟨_,_,selectedRun _ _ _ _ _ sel,selectedRun _ _ _ _ _ right,
    isolate d k s fs (selected d k s p ok bs fs sel)⟩


-- Public synthetic checks. The same request satisfies FieldGate in
-- all examples. The monitor (and only that) varies.
private def bench : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
private def src (p : Tree) : Source := ⟨fun _ => some ⟨1,7,p⟩,fun _ => none,0⟩
private def postAt (time key value : Nat) : Input :=
  ⟨time,[(key,some value)],by simp,.stay⟩
private def grant : FieldGate.Permit := ⟨9,[0,9],8⟩
private def req := postAt 1 9 1
private def setOn := postAt 2 0 1
private def setOff := postAt 2 0 0
private def exposed := src (.test 9 (some 1) (.leaf ⟨1,[1]⟩) (.leaf ⟨0,[2]⟩))

theorem admissibleLeak :
    9 ∉ ObserveValue.exampleCase.terms.grant ∧
    FieldGate.decode ObserveValue.exampleCase grant req =
      some (.request 1 (ObserveValue.exampleCase.command 1)) ∧
    safe bench 9 exposed [req] = false ∧
    (fullStep bench exposed req).2.fired.map Bell.due = [1] ∧
    (fullStep bench exposed (erase 9 req)).2.fired = [] ∧
    (fullStep bench exposed (erase 9 req)).2.pending.map Bell.due = [2] := by
  decide +kernel

private def delayed := src (.test 0 (some 1)
  (.test 9 (some 1) (.leaf ⟨1,[2]⟩) (.leaf ⟨0,[9]⟩)) (.leaf ⟨0,[1]⟩))
private def fork : Plan := .post req (.split (.post setOn .stop) (.post setOff .stop))
private def dueLists (s : Source) (fs : List Input) :=
  (drive (fullStep bench) s fs).1.map fun n => n.fired.map Bell.due

theorem revived :
    9 ∈ inputs (delayed.rules 0) ∧
    safe bench 9 delayed [req,setOff] = true ∧
    safe bench 9 delayed [req,setOn] = false ∧
    screen bench 9 delayed fork = false ∧
    dueLists delayed [req,setOn] = [[1],[2]] ∧
    dueLists delayed ([req,setOn].map (erase 9)) = [[1],[]] := by
  decide +kernel

theorem costDiffers :
    safe bench 9 delayed [req] = true ∧
    ((incremental bench (openAt bench delayed) req).2.cost.getD {}).keys = 2 ∧
    ((incremental bench (openAt bench delayed) (erase 9 req)).2.cost.getD {}).keys = 0 := by
  decide +kernel

private def twins := src (.test 9 (some 1) (.leaf ⟨1,[1]⟩) (.leaf ⟨1,[1]⟩))

theorem hiddenRemainder :
    let a := fullStep bench twins req
    let b := fullStep bench twins (erase 9 req)
    safe bench 9 twins [req] = false ∧
    a.2.snapshot = b.2.snapshot ∧ a.2.fired = b.2.fired ∧ a.2.pending = b.2.pending ∧
    a.1.rules 0 ≠ b.1.rules 0 ∧
    dueLists twins [req,postAt 2 9 0] = [[1],[1]] ∧
    dueLists twins ([req,postAt 2 9 0].map (erase 9)) = [[1],[]] := by
  decide +kernel


-- Erasing writes does not erase clocks. Overdue frames take no
-- effect, even if their payload would activate a dormant branch.
theorem tickAndStale :
    safe bench 9 delayed [req,postAt 1 0 1] = true ∧
    dueLists delayed ([req,postAt 1 0 1].map (erase 9)) = [[1],[]] ∧
    (drive (fullStep bench) delayed [erase 9 req]).2.floor = 2 ∧
    (drive (fullStep bench) delayed []).2.floor = 0 ∧
    dueLists delayed [erase 9 req] ≠ dueLists delayed [] := by
  decide +kernel

-- The tree check has no exceptional acceptance on an unvisited side.
private theorem inhabitedRoute (p : Plan) : ∃ bs fs, route p bs = some fs := by
  induction p with
  | stop => exact ⟨[],[],rfl⟩
  | post f p ih =>
    obtain ⟨bs,fs,h⟩ := ih
    exact ⟨bs,f::fs,by simp [route,h]⟩
  | split l r ih _ =>
    obtain ⟨bs,fs,h⟩ := ih
    exact ⟨false::bs,fs,h⟩

theorem allBranches (d : Domain) (k : Nat) (s : Source) (p : Plan) :
    screen d k s p = true ↔
      ∀ bs fs, route p bs = some fs → safe d k s fs = true := by
  refine ⟨selected d k s p,?_⟩
  induction p generalizing s with
  | stop => exact fun _ => rfl
  | post f p ih =>
    intro ok
    have step : ∀ bs fs, route p bs = some fs →
        guard d k s f = true ∧ safe d k (fullStep d s f).1 fs = true :=
      fun bs fs h => Bool.and_eq_true_iff.mp (ok bs (f::fs) (by simp [route,h]))
    obtain ⟨bs,fs,h⟩ := inhabitedRoute p
    exact Bool.and_eq_true_iff.mpr
      ⟨(step bs fs h).1, ih _ (fun a b e => (step a b e).2)⟩
  | split l r ih jh =>
    intro ok
    exact Bool.and_eq_true_iff.mpr
      ⟨ih _ (fun b => ok (false::b)),jh _ (fun b => ok (true::b))⟩

end CellIsolation
