import Init

namespace Trace13

inductive Key where
  | fact (i : Nat)
  | exceptionKey (i : Nat)
  | source (i : Nat)
  | regime (i : Nat)
  deriving DecidableEq

-- Finite, named, normalized fields. Absence never means false.
abbrev Row := List (Key × Nat)
abbrev Answer := Nat × List Nat
def get (r : Row) (k : Key) := (r.find? (fun p => decide (p.1 = k))).map Prod.snd

def agrees (ks : List Key) (a b : Row) :=
  ks.all (fun i => decide (get a i = get b i))

theorem projection (ks : List Key) (a b : Row) :
    agrees ks a b = true ↔ ∀ i ∈ ks, get a i = get b i := by
  simp [agrees,List.all_eq_true]

-- Each observable port returns the value *and* grounds or no observation.
-- Read each domain row before constructing any witness; a missing row stops.
abbrev Sample := Row × Answer
def collect (ask : Row → Option Answer) : List Row → Option (List Sample)
  | [] => some []
  | x::xs => do
    let y ← ask x
    let ys ← collect ask xs
    return (x,y)::ys

theorem coverage (ask : Row → Option Answer) (rows : List Row) (ts : List Sample)
    (ok : collect ask rows = some ts) :
    ts.map Prod.fst = rows ∧ (∀ p ∈ ts, ask p.1 = some p.2) := by
  induction rows generalizing ts with
  | nil =>
    simp [collect] at ok
    simp [ok]
  | cons x xs ih =>
    cases a : ask x with
    | none => simp [collect,a] at ok
    | some y =>
      cases b : collect ask xs with
      | none => simp [collect,a,b] at ok
      | some zs =>
        have h := ih _ b
        have eq : ts = (x,y)::zs := by simpa [collect,a,b,eq_comm] using ok
        subst ts
        refine ⟨by simp [h.1],?_⟩
        intro u hu
        rcases List.mem_cons.mp hu with e|e
        · exact e ▸ a
        · exact h.2 _ e

def clash (ks : List Key) (u v : Sample) :=
  agrees ks u.1 v.1 && decide (u.2 ≠ v.2)

def exactWitnesses (all : List Key) (ts : List Sample) :=
  all.filter (fun i => ts.any (fun x => ts.any (clash (all.filter (· != i)) x)))

def certified (ks : List Key) (ts : List Sample) :=
  ts.all fun x => ts.all (fun y => !clash ks x y)

theorem witnesses (all : List Key) (ts : List Sample) (i : Key) :
    i ∈ exactWitnesses all ts ↔ i ∈ all ∧
    ∃ x ∈ ts, ∃ y ∈ ts, agrees (all.filter (· != i)) x.1 y.1 = true ∧ x.2 ≠ y.2 := by
  simp [exactWitnesses,List.any_eq_true,clash]

-- This second check is stronger than enumerating single-coordinate pairs
-- on a constrained domain. It is independent of the witness generator.
theorem consistent (ks : List Key) (ts : List Sample) :
    certified ks ts = true ↔
      ∀ x ∈ ts, ∀ y ∈ ts, agrees ks x.1 y.1 = true → x.2 = y.2 := by
  simp only [certified,List.all_eq_true,clash,Bool.not_eq_true',Bool.and_eq_false_imp,
    decide_eq_false_iff_not]
  grind

theorem necessary (all ks : List Key) (ts : List Sample) (sub : ks ⊆ all)
    (ok : certified ks ts = true) : exactWitnesses all ts ⊆ ks := by
  intro i hi
  obtain ⟨_,x,hx,y,hy,ag,ne⟩ := (witnesses all ts i).mp hi
  apply Classical.byContradiction
  intro missing
  apply ne
  apply (consistent ks ts).mp ok x hx y hy
  apply (projection _ _ _).mpr
  intro j hj
  have diff : j ≠ i := fun eq => missing (eq ▸ hj)
  exact (projection _ _ _).mp ag j (by simp [sub hj,diff])

-- Try the minimal witnessed set, then the full authorized schema. Never
-- release an unverified key set, even if the visible schema is incomplete.
def infer (all : List Key) (ts : List Sample) :=
  let ks := exactWitnesses all ts
  if certified ks ts then some ks else if certified all ts then some all else none

theorem safe (ask : Row → Option Answer) (rows : List Row) (ts : List Sample)
    (ok : collect ask rows = some ts) (all ks : List Key) (take : infer all ts = some ks) :
    ∀ a ∈ rows, ∀ b ∈ rows, agrees ks a b = true → ask a = ask b := by
  have tests : certified ks ts = true := by
    simp only [infer] at take
    split at take
    · cases take
      assumption
    · split at take
      · cases take
        assumption
      · contradiction
  obtain ⟨eq,origin⟩ := coverage _ _ _ ok
  rw [← eq]
  intro a ha b hb same
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp ha
  obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hb
  rw [origin x hx,origin y hy,(consistent _ _).mp tests x hx y hy same]

-- Pure read traces need no enumeration of all ambient assignments.
-- A continuation receives just the field read at its node.
inductive Program where
  | yield (y : Answer)
  | read (k : Key) (next : Nat → Program)

def run : Program → Row → Option (Answer × List Key)
  | .yield y,_ => some (y,[])
  | .read k next,r => do
    let n ← get r k
    let p ← run (next n) r
    return (p.1,k::p.2)

theorem traceReuse (p : Program) (a b : Row) (y : Answer) (ks : List Key)
    (ok : run p a = some (y,ks)) (same : agrees ks a b = true) :
    run p b = some (y,ks) := by
  induction p generalizing ks with
  | yield => exact ok
  | read k next ih =>
    cases e : get a k with
    | none => simp [run,e] at ok
    | some n =>
      cases g : run (next n) a with
      | none => simp [run,e,g] at ok
      | some pair =>
        obtain ⟨v,rest⟩ := pair
        simp [run,e,g] at ok
        obtain ⟨rfl,rfl⟩ := ok
        have h := (projection _ _ _).mp same
        have tail := ih n rest g ((projection _ _ _).mpr fun i hi =>
          h i (List.mem_cons_of_mem _ hi))
        simp [run,← h k (by simp),e,tail]

def frozen (old : Program) (r : Row) (y : Answer) :=
  (run old r).map Prod.fst == some y

inductive Review where
  | unavailable
  | stable
  | reground
  | newValue
  deriving DecidableEq

def current (p : Program) (r : Row) (old : Answer) : Review :=
  match run p r with
  | none => .unavailable
  | some (a,_) =>
      if a.1 ≠ old.1 then .newValue else if a.2 = old.2 then .stable else .reground

theorem currentStable (p : Program) (r : Row) (y : Answer) :
    current p r y = .stable ↔ ∃ ks, run p r = some (y,ks) := by
  cases e : run p r with
  | none => simp [current,e]
  | some pair =>
    obtain ⟨⟨u,v⟩,ks⟩ := pair
    rcases y with ⟨i,g⟩
    by_cases h : u = i <;> by_cases k : v = g <;> simp [current,e,h,k]

private def x := Key.fact 1
private def y := Key.fact 2
private def row (a b : Nat) : Row := [(x,a),(y,b)]
private def cell (a b : Nat) : Sample := (row a b,(a*b,[]))
private def almost := [cell 0 0,cell 0 1,cell 1 0]

theorem missedJoint :
    exactWitnesses [x,y] almost = [] ∧ certified [] almost = true ∧
    exactWitnesses [x,y] (cell 1 1::almost) = [x,y] ∧
    certified [] (cell 1 1::almost) = false ∧
    collect (fun _ => none) [row 1 1] = none := by
  decide +kernel

theorem disconnected :
    let ds := [cell 0 0,cell 1 1]
    exactWitnesses [x,y] ds = [] ∧ certified [] ds = false ∧
    certified [x] ds = true ∧ certified [y] ds = true ∧
    infer [x,y] ds = some [x,y] ∧ infer [] ds = none := by
  decide +kernel

theorem readNotEssential :
    let p := Program.read x (fun n => .yield (n-n,[]))
    run p (row 1 0) = some ((0,[]),[x]) ∧
    (∀ n, run p (row n 0) = some ((0,[]),[x])) := by
  refine ⟨rfl,?_⟩
  intro n
  simp [run,row,get,Nat.sub_self]

theorem unseenException :
    let old := Program.yield (100,[1])
    let now := Program.read (.exceptionKey 1) fun j =>
      .yield (if j = 0 then 100 else 0,[2])
    let obs : Answer := (100,[1])
    frozen old [] obs = true ∧ current now [] obs = .unavailable ∧
    current now [(.exceptionKey 1,0)] obs = .reground ∧
    current now [(.exceptionKey 1,1)] obs = .newValue ∧
    agrees [] [] [(.exceptionKey 1,1)] = true := by
  refine ⟨rfl,rfl,rfl,rfl,rfl⟩

end Trace13
