import WitnessA

namespace InduceA

-- A trace is a chronological list of observable pre-action bit vectors and emitted action ids.
-- No task transition, gold answer, similarity relation or controllability oracle is used to fit.
abbrev Obs := List Bool
abbrev Pair := Obs × Nat
abbrev Corpus := List (List Pair)

structure Book where
  depth : Nat
  rows : List Pair
  deriving DecidableEq

def width : List Pair → Nat
  | [] => 0
  | (x,_)::xs => max x.length (width xs)

def conflictFree (xs : List Pair) (d : Nat) : Bool :=
  xs.all fun u => xs.all fun v =>
    decide (u.1.take d ≠ v.1.take d) || decide ((v.1,u.2) ∈ xs)

-- Each round attempts to delete the last remaining feature. Stop on the first conflict.
def shrink (xs : List Pair) : Nat → Nat
  | 0 => 0
  | d+1 => if conflictFree xs d then shrink xs d else d+1

def pack (d : Nat) : List Pair → List Pair
  | [] => []
  | (x,a)::xs =>
    let tail := pack d xs
    let row := (x.take d,a)
    if row ∈ tail then tail else row::tail

def fit (xs : List Pair) : Book :=
  let d := shrink xs (width xs)
  ⟨d,pack d xs⟩

def learn (traces : Corpus) : Book := fit traces.flatten

def predict (b : Book) (x : Obs) : List Nat :=
  let key := x.take b.depth
  (b.rows.filter fun row => decide (row.1 = key)).map Prod.snd

theorem widthCovers {xs : List Pair} {u : Pair} (hu : u ∈ xs) : u.1.length ≤ width xs := by
  induction xs with
  | nil => contradiction
  | cons hd tl ih =>
    rcases List.mem_cons.mp hu with rfl | h
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih h) (Nat.le_max_right _ _)

theorem testIff (xs : List Pair) (d : Nat) :
    conflictFree xs d = true ↔
    ∀ u ∈ xs, ∀ v ∈ xs, u.1.take d = v.1.take d → (v.1,u.2) ∈ xs := by
  simp only [conflictFree,List.all_eq_true,Bool.or_eq_true,decide_eq_true_eq]
  constructor
  · exact fun h u hu v hv e => (h u hu v hv).resolve_left (fun ne => ne e)
  · intro h u hu v hv
    by_cases e : u.1.take d = v.1.take d
    · exact .inr (h u hu v hv e)
    · exact .inl e

theorem fullPass (xs : List Pair) : conflictFree xs (width xs) = true := by
  apply (testIff _ _).mpr
  intro u hu v hv e
  rw [List.take_of_length_le (widthCovers hu),List.take_of_length_le (widthCovers hv)] at e
  rw [← e]
  exact hu

theorem refining {xs : List Pair} {d k : Nat} (dk : d ≤ k)
    (h : conflictFree xs d = true) : conflictFree xs k = true := by
  apply (testIff xs k).mpr
  intro u hu v hv eq
  have e := congrArg (List.take d) eq
  rw [List.take_take,List.take_take,Nat.min_eq_left dk] at e
  exact (testIff xs d).mp h u hu v hv e

theorem shrinkInvariant (xs : List Pair) (n : Nat) (ok : conflictFree xs n = true) :
    conflictFree xs (shrink xs n) = true ∧
    ∀ d, conflictFree xs d = true → shrink xs n ≤ d := by
  induction n with
  | zero => exact ⟨ok,fun d _ => Nat.zero_le d⟩
  | succ n ih =>
    rw [shrink]
    split
    · rename_i h
      exact ih h
    · rename_i h
      exact ⟨ok,fun _ hd => Nat.lt_of_not_ge (fun le => h (refining le hd))⟩

theorem packed (d : Nat) (xs : List Pair) (t : Pair) :
    t ∈ pack d xs ↔ ∃ u ∈ xs, (u.1.take d,u.2) = t := by
  induction xs with
  | nil => simp [pack]
  | cons hd tl ih =>
    obtain ⟨x,a⟩ := hd
    simp only [pack,List.mem_cons]
    split
    · rename_i found
      constructor
      · intro h
        obtain ⟨u,m,e⟩ := ih.mp h
        exact ⟨u,.inr m,e⟩
      · rintro ⟨u,m,e⟩
        rcases m with rfl | m
        · rw [← e]; exact found
        · exact ih.mpr ⟨u,m,e⟩
    · constructor
      · intro h
        rcases List.mem_cons.mp h with e | m
        · exact ⟨(x,a),.inl rfl,e.symm⟩
        · obtain ⟨u,m',e⟩ := ih.mp m
          exact ⟨u,.inr m',e⟩
      · rintro ⟨u,m,e⟩
        rcases m with rfl | m
        · exact List.mem_cons.mpr (.inl e.symm)
        · exact List.mem_cons.mpr (.inr (ih.mpr ⟨u,m,e⟩))

theorem compact (d : Nat) (xs : List Pair) :
    (pack d xs).Nodup ∧ (pack d xs).length ≤ xs.length := by
  induction xs with
  | nil => exact ⟨List.nodup_nil,Nat.le_refl _⟩
  | cons hd tl ih =>
    obtain ⟨x,a⟩ := hd
    simp only [pack,List.length_cons]
    split
    · exact ⟨ih.1,Nat.le_succ_of_le ih.2⟩
    · rename_i no
      exact ⟨List.nodup_cons.mpr ⟨no,ih.1⟩,Nat.succ_le_succ ih.2⟩

theorem source (traces : Corpus) (x : Obs) (a : Nat) :
    a ∈ predict (learn traces) x ↔
      ∃ path ∈ traces, ∃ u ∈ path,
        u.1.take (learn traces).depth = x.take (learn traces).depth ∧ u.2 = a := by
  let d := (learn traces).depth
  constructor
  · intro h
    obtain ⟨t,m,e⟩ := List.mem_map.mp h
    obtain ⟨p,k⟩ := List.mem_filter.mp m
    obtain ⟨u,hu,eq⟩ := (packed d traces.flatten t).mp p
    obtain ⟨path,hp,w⟩ := List.mem_flatten.mp hu
    subst t
    exact ⟨path,hp,u,w,of_decide_eq_true k,e⟩
  · rintro ⟨path,hp,u,w,k,e⟩
    exact List.mem_map.mpr ⟨(u.1.take d,u.2),List.mem_filter.mpr
      ⟨(packed d traces.flatten _).mpr ⟨u,List.mem_flatten.mpr ⟨path,hp,w⟩,rfl⟩,
       decide_eq_true k⟩,e⟩

theorem exactObserved (traces : Corpus) (v : Pair) (hv : v ∈ traces.flatten) (a : Nat) :
    a ∈ predict (learn traces) v.1 ↔ (v.1,a) ∈ traces.flatten := by
  rw [source]
  constructor
  · rintro ⟨p,hp,u,m,e,rfl⟩
    have pass := (shrinkInvariant _ _ (fullPass traces.flatten)).1
    exact (testIff _ _).mp pass u (List.mem_flatten.mpr ⟨p,hp,m⟩) v hv e
  · intro h
    obtain ⟨p,hp,m⟩ := List.mem_flatten.mp h
    exact ⟨p,hp,(v.1,a),m,rfl,rfl⟩

-- Competing decoders can be arbitrary set-valued maps of the same ordered prefix.
def Preserves (traces : Corpus) (d : Nat) (decode : Obs → Nat → Prop) : Prop :=
  ∀ u ∈ traces.flatten, ∀ a, decode (u.1.take d) a ↔ (u.1,a) ∈ traces.flatten

theorem minimal (traces : Corpus) (d : Nat) (decode : Obs → Nat → Prop)
    (h : Preserves traces d decode) : (learn traces).depth ≤ d := by
  apply (shrinkInvariant _ _ (fullPass traces.flatten)).2 d
  apply (testIff _ _).mpr
  intro u hu v hv eq
  apply (h v hv u.2).mp
  rw [← eq]
  exact (h u hu u.2).mpr hu

theorem identified (traces : Corpus) (x : Obs) (decode : Obs → Nat → Prop)
    (h : Preserves traces (learn traces).depth decode)
    (covered : ∃ v ∈ traces.flatten, v.1.take (learn traces).depth = x.take (learn traces).depth)
    (a : Nat) :
    decode (x.take (learn traces).depth) a ↔ a ∈ predict (learn traces) x := by
  obtain ⟨v,hv,e⟩ := covered
  rw [← e,h v hv,← exactObserved traces v hv]
  simp only [predict,e]

end InduceA

namespace InduceA

-- Generic origin bridge. Inputs are already admitted chronological action/receipt logs.
-- Only visible *past* actions and payloads enter a feature. No suffix length enters the observation.
def expose (view : TraceA.Log → Obs) : TraceA.Log → TraceA.Log → List Pair
  | _, [] => []
  | h, (a,r)::xs => (view h,a)::expose view (h ++ [(a,r)]) xs

def project (view : TraceA.Log → Obs) (logs : List TraceA.Log) : Corpus :=
  logs.map (expose view [])

theorem prefixOrigin (view : TraceA.Log → Obs) (h xs : TraceA.Log) (v : Pair) :
    v ∈ expose view h xs ↔ ∃ (pre : TraceA.Log) (r : Int) (post : TraceA.Log),
      xs = pre ++ (v.2,r)::post ∧ view (h ++ pre) = v.1 := by
  induction xs generalizing h with
  | nil =>
    constructor
    · intro m; contradiction
    · rintro ⟨pre,r,post,e,_⟩
      cases pre <;> contradiction
  | cons ar xs ih =>
    obtain ⟨a,y⟩ := ar
    rw [expose,List.mem_cons,ih]
    constructor
    · rintro (e | ⟨pre,r,post,e,k⟩)
      · subst v
        exact ⟨[],y,xs,rfl,by simp⟩
      · exact ⟨(a,y)::pre,r,post,by rw [e]; rfl,by simpa [List.append_assoc] using k⟩
    · rintro ⟨pre,r,post,e,k⟩
      cases pre with
      | nil =>
        simp only [List.nil_append,List.cons.injEq,Prod.mk.injEq] at e
        simp only [List.append_nil] at k
        left
        exact Prod.ext k.symm e.1.1.symm
      | cons u rest =>
        simp only [List.cons_append,List.cons.injEq] at e
        obtain ⟨rfl,g⟩ := e
        exact .inr ⟨rest,r,post,g,by simpa [List.append_assoc] using k⟩

theorem logOrigin (view : TraceA.Log → Obs) (logs : List TraceA.Log)
    (x : Obs) (a : Nat) :
    let b := learn (project view logs)
    a ∈ predict b x ↔ ∃ path ∈ logs, ∃ (pre : TraceA.Log) (r : Int) (post : TraceA.Log),
      path = pre ++ (a,r)::post ∧ (view pre).take b.depth = x.take b.depth := by
  dsimp only
  rw [source]
  constructor
  · rintro ⟨p,m,v,w,e,rfl⟩
    obtain ⟨path,h,rfl⟩ := List.mem_map.mp m
    obtain ⟨pre,r,post,eq,k⟩ := (prefixOrigin _ _ _ _).mp w
    rw [List.nil_append] at k
    exact ⟨path,h,pre,r,post,eq,by rw [k]; exact e⟩
  · rintro ⟨path,h,pre,r,post,eq,k⟩
    exact ⟨_,List.mem_map.mpr ⟨path,h,rfl⟩,(view pre,a),
      (prefixOrigin _ _ _ _).mpr ⟨pre,r,post,eq,rfl⟩,k,rfl⟩

-- Independent optional certification after induction. Rows at one common remaining budget.
abbrev States (S : Type) := List (List (S × Nat))

def encode {S : Type} (view : S → Obs) (traces : States S) : Corpus :=
  traces.map fun path => path.map fun v => (view v.1,v.2)

def same {S : Type} (view : S → Obs) (b : Book) (x y : S) :=
  decide ((view x).take b.depth = (view y).take b.depth)

def guardRows {S : Type} (q : TraceA.Task S) (n : Nat) (traces : States S) :=
  traces.flatten.all fun v => decide (v.2 ∈ q.menu) && TransferA.safe q n v.1 v.2

theorem certifiedTransfer {S : Type} (q : TraceA.Task S) (view : S → Obs)
    (traces : States S) (n : Nat) (domain : List S) (full : ∀ s, s ∈ domain)
    (localChecks : TransferA.testSim q (same view (learn (encode view traces))) domain = true)
    (checked : guardRows q n traces = true) (s : S) (a : Nat)
    (p : a ∈ predict (learn (encode view traces)) (view s)) :
    a ∈ q.menu ∧ TransferA.safe q n s a = true := by
  have sim := (TransferA.tested q _ domain full).mp localChecks
  obtain ⟨path,m,u,w,key,rfl⟩ := (source _ _ _).mp p
  obtain ⟨raw,h,rfl⟩ := List.mem_map.mp m
  obtain ⟨v,vh,rfl⟩ := List.mem_map.mp w
  simp only [guardRows,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at checked
  have z := checked v (List.mem_flatten.mpr ⟨raw,h,vh⟩)
  exact ⟨z.1,TransferA.transfer sim (decide_eq_true key) z.1 z.2⟩

-- A literal code format: self-delimiting unary naturals, length-prefixed Boolean keys.
def unary (n : Nat) := List.replicate n true ++ [false]

def serialize (b : Book) : List Bool :=
  unary b.depth ++ unary b.rows.length ++
    b.rows.flatMap fun v => unary v.1.length ++ v.1 ++ unary v.2

theorem bitCount (b : Book) :
    (serialize b).length = b.depth + 1 + (b.rows.length + 1) +
      (b.rows.map fun v => v.1.length + 1 + v.1.length + (v.2 + 1)).sum := by
  simp only [serialize,unary,List.length_flatMap,List.length_append,List.length_replicate,List.length_cons,List.length_nil]

theorem rowCount (traces : Corpus) :
    (learn traces).rows.Nodup ∧ (learn traces).rows.length ≤ traces.flatten.length :=
  compact _ _

-- Prior synthetic evidence fixture only. Each observation comes from the published prefix.
def flags (h : TraceA.Log) : Obs :=
  [!h.isEmpty,decide (h.getLast?.map Prod.snd = some 1),
    decide (h.head?.map Prod.fst = some 3)]

def demo : List TraceA.Log :=
  WitnessA.db.map TraceA.Sample.events ++ [(WitnessA.trial 0).log]

def raw : Corpus := project flags demo
def fitted := learn raw
def unpruned : Book := ⟨width raw.flatten,pack (width raw.flatten) raw.flatten⟩

theorem admittedInputs :
    demo.all (TraceA.accepted WitnessA.p.task 0) = true ∧
    raw.flatten.length = 6 ∧ unpruned.depth = 3 ∧ fitted.depth = 2 ∧
    conflictFree raw.flatten 1 = false ∧ conflictFree raw.flatten 2 = true :=
  ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem novel :
    (flags [(3,0)],2) ∉ raw.flatten ∧
    predict unpruned (flags [(3,0)]) = [] ∧
    predict fitted (flags [(3,0)]) = [2] ∧
    predict fitted (flags []) = [3,0] ∧
    TraceA.accepted WitnessA.p.task 4 [(3,0),(2,1)] = true := by
  refine ⟨?_,rfl,rfl,rfl,rfl⟩
  change ([true,false,true],2) ∉
    ([([false,false,false],0),([true,true,false],1),([false,false,false],3),
      ([true,true,true],1),([false,false,false],0),([true,false,false],2)] : List Pair)
  decide

theorem strictEncoding :
    unpruned.rows.length = 5 ∧ fitted.rows.length = 4 ∧
    (serialize unpruned).length = 57 ∧ (serialize fitted).length = 38 ∧
    (serialize fitted).length < (serialize unpruned).length :=
  ⟨rfl,rfl,rfl,rfl,by change 38 < 57; decide⟩

-- Independent semantics refute "empirical pruning alone guarantees legal transfer".
-- Here the true task makes the second action depend on the omitted index id.
def shifted : GroupA19.TrueTaskSpec19 Nat Nat Int :=
  { WitnessA.materials with
    stepLegal := fun s a =>
      if s = 12 then decide (a = 1) else WitnessA.materials.stepLegal s a
    transition := fun s a r =>
      if WitnessA.key s = 0 ∧ a = 3 ∧ r = 0 then 12
      else WitnessA.materials.transition s a r }

def changed : TraceA.Task Nat := { WitnessA.p.task with spec := shifted }

theorem indistinguishable :
    demo.all (TraceA.accepted changed 0) = true ∧
    TraceA.accepted changed 4 [(3,0),(2,1)] = false ∧
    TraceA.accepted changed 4 [(3,0),(1,1)] = true ∧
    TraceA.accepted WitnessA.p.task 4 [(3,0),(1,1)] = false :=
  ⟨rfl,rfl,rfl,rfl⟩

end InduceA

namespace InduceA

def readUnary : List Bool → Option (Nat × List Bool)
  | [] => none
  | false::xs => some (0,xs)
  | true::xs => (readUnary xs).map (fun p => (p.1+1,p.2))

private theorem roundUnary (n : Nat) (tail : List Bool) :
    readUnary (unary n ++ tail) = some (n,tail) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change readUnary (true::(unary n ++ tail)) = _
    rw [readUnary,ih]
    rfl

def readRows : Nat → List Bool → Option (List Pair × List Bool)
  | 0, xs => some ([],xs)
  | n+1,xs => do
    let (len,u) ← readUnary xs
    let (a,v) ← readUnary (u.drop len)
    let (tail,w) ← readRows n v
    return ((u.take len,a)::tail,w)

def deserialize (xs : List Bool) : Option Book := do
  let (d,u) ← readUnary xs
  let (n,v) ← readUnary u
  let (rows,tail) ← readRows n v
  guard tail.isEmpty
  return ⟨d,rows⟩

private theorem roundRows (rows : List Pair) :
    readRows rows.length (rows.flatMap fun v => unary v.1.length ++ (v.1 ++ unary v.2)) =
    some (rows,[]) := by
  induction rows with
  | nil => rfl
  | cons hd rows ih =>
    obtain ⟨x,a⟩ := hd
    simp only [List.flatMap_cons,List.append_assoc,readRows,roundUnary,
      Option.bind_eq_bind,Option.bind_some,List.drop_left,List.take_left,ih]
    rfl

theorem roundTrip (b : Book) : deserialize (serialize b) = some b := by
  simp only [deserialize,serialize,List.append_assoc,roundUnary,roundRows,Option.bind_eq_bind,
    Option.bind_some]
  rfl

end InduceA
