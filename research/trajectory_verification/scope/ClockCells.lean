import SeriesWatch

namespace ClockCells
open SeriesWatch Watch19

-- A single write log with two actual schedules. No other source action.
structure Beat where
  left : Nat
  right : Nat
  facts : List (Nat × Option Nat)
  distinct : (facts.map Prod.fst).Nodup

def Beat.a (b : Beat) : Input := ⟨b.left,b.facts,b.distinct,.stay⟩
def Beat.b (b : Beat) : Input := ⟨b.right,b.facts,b.distinct,.stay⟩

def EqualBook (d : Domain) (s t : Source) :=
  s.facts = t.facts ∧ ∀ i ∈ d.ids, s.rules i = t.rules i

def event (u v : Note) :=
  u.advanced = v.advanced ∧ u.fired.Perm v.fired

def report (u v : Note) :=
  event u v ∧ u.snapshot = v.snapshot ∧ u.pending.Perm v.pending

def compared (rel : Note → Note → Prop) : List Note → List Note → Prop
  | [], [] => True
  | u::us, v::vs => rel u v ∧ compared rel us vs
  | _, _ => False

def visible (d : Domain) (x y : Running) :=
  EqualBook d x.base y.base ∧
  (∀ i ∈ d.ids, x.values i = y.values i) ∧ x.queue.Perm y.queue

def cells (l r : Nat) (xs : List Bell) :=
  xs.all fun e => due l e == due r e

def active (d : Domain) (s : Source) (b : Beat) :=
  alarms (full s.rules (written b.facts s.facts)) d.ids

def pass (d : Domain) (s : Source) (floor : Nat) (b : Beat) :=
  if b.left < s.floor then decide (b.right < floor)
  else decide (floor ≤ b.right) && cells b.left b.right (active d s b)

-- Right side needs only a watermark. The left state is the reference
-- state after processing the previous beats and consuming their deadlines.
def fits (d : Domain) (s : Source) (floor : Nat) : List Beat → Bool
  | [] => true
  | b::bs => pass d s floor b &&
    fits d (fullStep d s b.a).1 (max floor (b.right+1)) bs

theorem crossed (l r : Nat) (xs : List Bell) :
    cells l r xs = false ↔
      ∃ e ∈ xs, min l r < e.due ∧ e.due ≤ max l r := by
  simp only [cells,List.all_eq_false,due]
  grind

theorem partition (l r : Nat) (xs : List Bell) :
    cells l r xs = true ↔ (xs.filter (due l)).Perm (xs.filter (due r)) := by
  simp only [cells,List.all_eq_true,beq_iff_eq]
  constructor
  · intro h
    rw [List.filter_congr h]
  · intro h e m
    have eq : e ∈ xs.filter (due l) ↔ e ∈ xs.filter (due r) := h.mem_iff
    simpa [List.mem_filter,m] using eq

private theorem settleOn (l r : Nat) (t : Env) (p : Tree)
    (ok : ∀ n ∈ (Watch19.read t p).deadlines, decide (n ≤ l) = decide (n ≤ r)) :
    settle l t p = settle r t p := by
  induction p with
  | leaf v =>
    have h : v.deadlines.filter (fun n => !decide (n ≤ l)) =
        v.deadlines.filter (fun n => !decide (n ≤ r)) :=
      List.filter_congr fun n m => congrArg Bool.not (ok n m)
    simp only [settle,clip,h]
  | test k v y n iy ino =>
    by_cases h : t k = v
    · simp only [settle,if_pos h]
      rw [iy (by simpa only [Watch19.read,if_pos h] using ok)]
    · simp only [settle,if_neg h]
      rw [ino (by simpa only [Watch19.read,if_neg h] using ok)]

theorem consume (d : Domain) (b : Book) (t : Env) (l r : Nat)
    (ok : cells l r (alarms (full b t) d.ids) = true) :
    ∀ i ∈ d.ids, rollover l b t i = rollover r b t i := by
  simp only [cells,List.all_eq_true,beq_iff_eq] at ok
  intro i m
  cases e : b i with
  | none => simp [rollover,e]
  | some p =>
    have a : settle l t p.body = settle r t p.body := by
      apply settleOn
      intro n mem
      apply ok ⟨i,p.version,n⟩
      exact List.mem_flatMap.mpr ⟨i,m,by
        simp only [expand,full,e,Option.map_some]
        exact List.mem_map.mpr ⟨n,mem,rfl⟩⟩
    simp only [rollover,e,Option.map_some,a]

private theorem cache (d : Domain) (s t : Source) (h : EqualBook d s t) :
    ∀ i ∈ d.ids, full s.rules s.facts i = full t.rules t.facts i := by
  intro i m
  simp only [full,h.1,h.2 i m]

private theorem photoEq (d : Domain) (s t : Source) (h : EqualBook d s t) :
    photo d (full s.rules s.facts) = photo d (full t.rules t.facts) :=
  List.map_congr_left fun i m => congrArg (Prod.mk i) (cache d s t h i m)

private theorem alarmsEq (d : Domain) (a b : Cache) (h : ∀ i ∈ d.ids, a i = b i) :
    alarms a d.ids = alarms b d.ids := by
  simp only [alarms,List.flatMap_def]
  congr 1
  apply List.map_congr_left
  intro i m
  simp only [expand,h i m]

private theorem observation (d : Domain) (s t : Source) (x y : Running)
    (hx : Inv d x s) (hy : Inv d y t) (h : EqualBook d s t) : visible d x y := by
  have eq := fun i m => (hx.2.2.1 i m).trans ((cache d s t h i m).trans (hy.2.2.1 i m).symm)
  refine ⟨by rw [hx.1,hy.1]; exact h,eq,hx.2.2.2.trans ?_⟩
  rw [alarmsEq d _ _ eq]
  exact hy.2.2.2.symm

private def after (s : Source) (b : Beat) (time : Nat) : Source :=
  ⟨rollover time s.rules (written b.facts s.facts),written b.facts s.facts,time+1⟩

private theorem transfer (d : Domain) (s t : Source) (b : Beat)
    (h : EqualBook d s t) (ok : cells b.left b.right (active d s b) = true) :
    EqualBook d (after s b b.left) (after t b b.right) := by
  refine ⟨by simp only [after,h.1],?_⟩
  intro i m
  refine (consume d s.rules (written b.facts s.facts) _ _ ok i m).trans ?_
  simp only [after,rollover,h.1,h.2 i m]

private def rebuild (d : Domain) (s : Source) (b : Beat) (f : Input) : Source × Note :=
  if f.time < s.floor then
    let c := full s.rules s.facts
    (s,⟨f,false,photo d c,[],alarms c d.ids,none⟩)
  else
    let t := after s b f.time
    (t,⟨f,true,photo d (full t.rules t.facts),
      (active d s b).filter (due f.time),
      (active d s b).filter (fun e => !due f.time e),none⟩)

private theorem rebuilt (d : Domain) (s t : Source) (b : Beat) (h : EqualBook d s t) :
    let u := fullStep d s b.a
    let v := fullStep d t b.b
    (pass d s t.floor b = true ↔ event u.2 v.2) ∧
    (pass d s t.floor b = true → EqualBook d u.1 v.1 ∧ report u.2 v.2) := by
  have ra : fullStep d s b.a = rebuild d s b b.a := rfl
  have rb : fullStep d t b.b = rebuild d t b b.b := rfl
  dsimp only
  rw [ra,rb]
  by_cases le : b.left < s.floor
  · by_cases re : b.right < t.floor
    · simp only [rebuild,pass,Beat.a,Beat.b,if_pos le,if_pos re,decide_eq_true re]
      have q := alarmsEq d _ _ (cache d s t h)
      exact ⟨iff_of_true trivial ⟨rfl,List.Perm.refl _⟩,fun _ =>
        ⟨h,⟨rfl,List.Perm.refl _⟩,photoEq d s t h,q ▸ List.Perm.refl _⟩⟩
    · simp [rebuild,pass,Beat.a,Beat.b,le,re,event]
  · by_cases re : b.right < t.floor
    · simp [rebuild,pass,Beat.a,Beat.b,le,re,event,Nat.not_le.mpr re]
    · have eq : active d t b = active d s b := by
        apply alarmsEq
        intro i m
        simp only [full,h.1,h.2 i m]
      simp only [rebuild,pass,Beat.a,Beat.b,if_neg le,if_neg re,
        decide_eq_true (Nat.le_of_not_lt re),Bool.true_and,eq]
      constructor
      · simp only [event,true_and,partition]
      · intro ok
        have next := transfer d s t b h ok
        have z := ok
        simp only [cells,List.all_eq_true,beq_iff_eq] at z
        have left : (active d s b).filter (fun e => !due b.left e) =
            (active d s b).filter (fun e => !due b.right e) :=
          List.filter_congr fun e m => congrArg Bool.not (z e m)
        refine ⟨next,⟨rfl,(partition _ _ _).mp ok⟩,photoEq d _ _ next,?_⟩
        rw [left]

private theorem lower (d : Domain) (s : Source) (f : Input) :
    (fullStep d s f).1.floor = max s.floor (f.time+1) := by
  unfold fullStep
  split <;> simp [residual,intake] <;> omega

theorem beatCheck (d : Domain) (s t : Source) (b : Beat) (x y : Running)
    (hx : Inv d x s) (hy : Inv d y t) (h : EqualBook d s t) :
    let u := incremental d x b.a
    let v := incremental d y b.b
    (pass d s t.floor b = true ↔ event u.2 v.2) ∧
    (pass d s t.floor b = true →
      EqualBook d (fullStep d s b.a).1 (fullStep d t b.b).1 ∧ report u.2 v.2) := by
  obtain ⟨_,_,a,c,e,g,_⟩ := (synchronise _ _ _ b.a hx).2
  obtain ⟨_,_,w,z,f,k,_⟩ := (synchronise _ _ _ b.b hy).2
  obtain ⟨iff_,detail⟩ := rebuilt d s t b h
  have lift : pass d s t.floor b = true ↔
      event (incremental d x b.a).2 (incremental d y b.b).2 := by
    rw [iff_]
    exact ⟨fun u => ⟨a.trans (u.1.trans w.symm),e.trans (u.2.trans f.symm)⟩,
      fun u => ⟨a.symm.trans (u.1.trans w),e.symm.trans (u.2.trans f)⟩⟩
  refine ⟨lift,fun ok => ?_⟩
  obtain ⟨next,_,photo_,pending⟩ := detail ok
  exact ⟨next,lift.mp ok,c.trans (photo_.trans z.symm),g.trans (pending.trans k.symm)⟩

def leftRun (d : Domain) (x : Running) (bs : List Beat) :=
  drive (incremental d) x (bs.map Beat.a)

def rightRun (d : Domain) (y : Running) (bs : List Beat) :=
  drive (incremental d) y (bs.map Beat.b)

private theorem sequence (d : Domain) (bs : List Beat) (s t : Source) (x y : Running)
    (hx : Inv d x s) (hy : Inv d y t) (h : EqualBook d s t) :
    (fits d s t.floor bs = true ↔ compared event (leftRun d x bs).1 (rightRun d y bs).1) ∧
    (fits d s t.floor bs = true →
      compared report (leftRun d x bs).1 (rightRun d y bs).1 ∧
      ∀ n, visible d (leftRun d x (bs.take n)).2 (rightRun d y (bs.take n)).2) := by
  induction bs generalizing s t x y with
  | nil =>
    simp only [fits,leftRun,rightRun,List.map_nil,drive,compared,List.take_nil]
    exact ⟨trivial,fun _ => ⟨trivial,fun _ => observation d s t x y hx hy h⟩⟩
  | cons b bs ih =>
    let s' := (fullStep d s b.a).1
    let t' := (fullStep d t b.b).1
    let u := incremental d x b.a
    let v := incremental d y b.b
    have split_ : fits d s t.floor (b::bs) = true ↔
        pass d s t.floor b = true ∧ fits d s' t'.floor bs = true := by
      simp only [s',t',fits,Bool.and_eq_true,lower]
      rfl
    have tail (ok : pass d s t.floor b = true) := ih s' t' u.1 v.1
      (synchronise d x s b.a hx).1 (synchronise d y t b.b hy).1
      (((beatCheck d s t b x y hx hy h).2 ok).1)
    obtain ⟨iff_,more⟩ := beatCheck d s t b x y hx hy h
    constructor
    · rw [split_]
      change _ ↔ event u.2 v.2 ∧ compared event (leftRun d u.1 bs).1 (rightRun d v.1 bs).1
      exact ⟨fun z => ⟨iff_.mp z.1,(tail z.1).1.mp z.2⟩,
        fun z => ⟨iff_.mpr z.1,(tail (iff_.mpr z.1)).1.mpr z.2⟩⟩
    · intro ok
      obtain ⟨first,rest⟩ := split_.mp ok
      obtain ⟨reports,pre⟩ := (tail first).2 rest
      constructor
      · exact And.intro (more first).2 reports
      · intro n
        cases n with
        | zero => exact observation d s t x y hx hy h
        | succ n => exact pre n

theorem criterion (d : Domain) (s : Source) (bs : List Beat) :
    let x := openAt d s
    fits d s s.floor bs = true ↔ compared event (leftRun d x bs).1 (rightRun d x bs).1 :=
  (sequence d bs s s _ _ (initialized d s) (initialized d s) ⟨rfl,fun _ _ => rfl⟩).1

theorem prefixes (d : Domain) (s : Source) (bs : List Beat)
    (ok : fits d s s.floor bs = true) :
    let x := openAt d s
    compared report (leftRun d x bs).1 (rightRun d x bs).1 ∧
    ∀ n, visible d (leftRun d x (bs.take n)).2 (rightRun d x (bs.take n)).2 :=
  (sequence d bs s s _ _ (initialized d s) (initialized d s) ⟨rfl,fun _ _ => rfl⟩).2 ok

theorem routes (d : Domain) (s : Source) (bs : List Beat)
    (p q : Plan) (l r : List Bool)
    (a : route p l = some (bs.map Beat.a)) (b : route q r = some (bs.map Beat.b)) :
    let walk := run (incremental d) (openAt d s)
    fits d s s.floor bs = true ↔
      ∃ u v, follow (walk p) l = some u ∧ follow (walk q) r = some v ∧
        compared event u.1 v.1 := by
  dsimp only
  have bound := criterion d s bs
  dsimp only at bound
  rw [selectedRun _ _ _ _ _ a,selectedRun _ _ _ _ _ b,bound]
  simp only [Option.some.injEq]
  constructor
  · exact fun ok => ⟨_,_,rfl,rfl,ok⟩
  · rintro ⟨_,_,rfl,rfl,ok⟩
    exact ok

def discrepancy (d : Domain) (s : Source) (floor : Nat) (b : Beat) :=
  (b.left < s.floor ∧ floor ≤ b.right) ∨
  (s.floor ≤ b.left ∧ b.right < floor) ∨
  (s.floor ≤ b.left ∧ floor ≤ b.right ∧
    ∃ e ∈ active d s b, min b.left b.right < e.due ∧ e.due ≤ max b.left b.right)

theorem failed (d : Domain) (s : Source) (floor : Nat) (b : Beat) :
    pass d s floor b = false ↔ discrepancy d s floor b := by
  unfold pass discrepancy
  split
  · grind
  · rw [Bool.and_eq_false_iff, crossed]
    grind

def watermark (floor : Nat) (bs : List Beat) :=
  bs.foldl (fun z b => max z (b.right+1)) floor

theorem firstFailure (d : Domain) (s : Source) (floor : Nat) (bs : List Beat)
    (bad : fits d s floor bs = false) :
    ∃ pre b rest, bs = pre ++ b::rest ∧ fits d s floor pre = true ∧
      discrepancy d (drive (fullStep d) s (pre.map Beat.a)).2 (watermark floor pre) b := by
  induction bs generalizing s floor with
  | nil => contradiction
  | cons b bs ih =>
    cases p : pass d s floor b with
    | false => exact ⟨[],b,bs,rfl,rfl,(failed _ _ _ _).mp p⟩
    | true =>
      simp only [fits,p,Bool.true_and] at bad
      obtain ⟨pre,u,rest,eq,ok,w⟩ := ih _ _ bad
      exact ⟨b::pre,u,rest,by simp [eq],by simp only [fits,p,ok,Bool.true_and],w⟩

private def domain : Domain :=
  ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩

private def source : Source :=
  ⟨fun _ => some ⟨8,42,.test 9 (some 1) (.leaf ⟨69,[9]⟩) (.leaf ⟨0,[]⟩)⟩,
   fun _ => none,7⟩

private def writeOne (l r k : Nat) (v : Option Nat) : Beat := ⟨l,r,[(k,v)],by simp⟩
private def tick (l r : Nat) : Beat := ⟨l,r,[],by simp⟩

private def view (ns : List Note) :=
  ns.map fun n => (n.advanced,n.fired.map Bell.due,n.pending.map Bell.due)

-- Same final watermark, same terminal cache on the only registered slot,
-- even the same total emitted list. The second observation is different.
theorem shifted :
    let bs := [writeOne 7 7 0 (some 1),writeOne 8 10 9 (some 1),tick 11 11]
    let x := openAt domain source
    let a := leftRun domain x bs
    let b := rightRun domain x bs
    fits domain source source.floor bs = false ∧
    view a.1 = [(true,[],[]),(true,[],[9]),(true,[9],[])] ∧
    view b.1 = [(true,[],[]),(true,[9],[]),(true,[],[])] ∧
    a.2.base.floor = 12 ∧ b.2.base.floor = 12 ∧
    a.2.values 0 = some (8,⟨69,[]⟩) ∧ b.2.values 0 = some (8,⟨69,[]⟩) ∧
    a.2.base.rules 0 = b.2.base.rules 0 ∧ emitted a.1 = emitted b.1 := by
  decide +kernel

-- Crossing a sleeping deadline makes no difference. Waking the leaf
-- later produces one late alarm. A second wake cannot fire it again.
theorem sleeping :
    let bs := [writeOne 8 10 9 (some 0),writeOne 10 11 9 (some 1),
      writeOne 11 13 9 none,writeOne 15 14 9 (some 1)]
    let x := openAt domain source
    fits domain source source.floor bs = true ∧
    view (leftRun domain x bs).1 = [(true,[],[]),(true,[9],[]),(true,[],[]),(true,[],[])] ∧
    view (leftRun domain x bs).1 = view (rightRun domain x bs).1 := by
  decide +kernel

-- Matching the first report leaves two different next admission floors.
-- A common continuation can distinguish them with no live alarms.
theorem future :
    let pre := [tick 7 8]
    let bs := pre ++ [writeOne 8 8 0 (some 1)]
    let x := openAt domain source
    let a := leftRun domain x bs
    let b := rightRun domain x bs
    fits domain source source.floor pre = true ∧ fits domain source source.floor bs = false ∧
    view a.1 = [(true,[],[]),(true,[],[])] ∧ view b.1 = [(true,[],[]),(false,[],[])] ∧
    a.2.base.facts 0 = some 1 ∧ b.2.base.facts 0 = none ∧
    cells 8 9 [⟨0,8,9⟩] = false ∧ cells 9 10 [⟨0,8,9⟩] = true := by
  decide +kernel

end ClockCells
