import Capacity

namespace P8Machine

variable {S I O : Type} {m : Nat}

-- The state includes any gate, clock, cache or ledger readable later.
structure Cell (S I O : Type) where
  advance : S → I → S
  emit : S → I → O

def run (a : Cell S I O) (s : S) : List I → List O
  | [] => []
  | i::is => a.emit s i :: run a (a.advance s i) is

def Same (a : Cell S I O) (s t : S) := ∀ is, run a s is = run a t is

-- Suffix behavior gives right invariance without an oracle at execution.
theorem right (a : Cell S I O) (s t : S) :
    Same a s t ↔ ∀ i, a.emit s i = a.emit t i ∧ Same a (a.advance s i) (a.advance t i) := by
  constructor
  · intro eq i
    exact ⟨(List.cons.inj (eq [i])).1,fun is => (List.cons.inj (eq (i::is))).2⟩
  · intro h is
    cases is with
    | nil => rfl
    | cons i is => rw [run,run,(h i).1,(h i).2 is]

structure Index (S : Type) (m : Nat) where
  code : S → Fin m
  rep : Fin m → S

def mealy (a : Cell S I O) (q : Index S m) : Cell (Fin m) I O :=
  ⟨fun j i => q.code (a.advance (q.rep j) i),fun j i => a.emit (q.rep j) i⟩

def Stable (a : Cell S I O) (q : Index S m) (domain : S → Prop) :=
  ∀ s, domain s → ∀ i, domain (a.advance s i) ∧
    a.emit s i = a.emit (q.rep (q.code s)) i ∧
    q.code (a.advance s i) = q.code (a.advance (q.rep (q.code s)) i)

theorem trace (a : Cell S I O) (q : Index S m) (domain : S → Prop)
    (h : Stable a q domain) (s : S) (hs : domain s) (is : List I) :
    run (mealy a q) (q.code s) is = run a s is := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih =>
    obtain ⟨valid,output,step⟩ := h s hs i
    rw [run,run,← ih _ valid,output,step]
    rfl

-- Canonical finite behavioral classes, when representatives are available.
theorem quotient (a : Cell S I O) (q : Index S m) (domain : S → Prop)
    (closed : ∀ s, domain s → ∀ i, domain (a.advance s i))
    (rep : ∀ j, domain (q.rep j) ∧ q.code (q.rep j) = j)
    (classes : ∀ s t, domain s → domain t → (q.code s = q.code t ↔ Same a s t)) :
    Stable a q domain ∧ ∀ s, domain s → ∀ is, run (mealy a q) (q.code s) is = run a s is := by
  have h : Stable a q domain := by
    intro s hs i
    obtain ⟨valid,id⟩ := rep (q.code s)
    have e := (classes s _ hs valid).mp id.symm
    have u := (right a _ _).mp e i
    exact ⟨closed s hs i,u.1,(classes _ _ (closed s hs i) (closed _ valid i)).mpr u.2⟩
  exact ⟨h,trace a q domain h⟩

-- A finite alternative to assuming that an equivalence oracle is available.
-- The registered states are the domain. All outgoing symbols must be listed.
def certify [DecidableEq S] [DecidableEq O] (a : Cell S I O) (q : Index S m)
    (states : List S) (alphabet : List I) :=
  states.all fun s =>
    let t := q.rep (q.code s)
    decide (t ∈ states) && decide (q.code t = q.code s) && alphabet.all fun i =>
      decide (a.advance s i ∈ states) && decide (a.emit s i = a.emit t i) &&
        decide (q.code (a.advance s i) = q.code (a.advance t i))

theorem checked [DecidableEq S] [DecidableEq O] (a : Cell S I O) (q : Index S m)
    (states : List S) (alphabet : List I) (all : ∀ i, i ∈ alphabet)
    (valid : certify a q states alphabet = true) :
    ∀ s ∈ states, ∀ is, run (mealy a q) (q.code s) is = run a s is := by
  apply trace a q (fun s => s ∈ states)
  intro s hs i
  simp only [certify,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq] at valid
  obtain ⟨⟨inside,output⟩,step⟩ := (valid s hs).2 i (all i)
  exact ⟨inside,output,step⟩

def responses (a : Cell S I O) (s : S) (tests : List (List I)) := tests.map (run a s)

-- No smaller coding on states separated by recorded distinguishing suffixes.
-- The size includes external mutable storage and control at the same cut.
theorem memory [DecidableEq O] (a : Cell S I O) (states : Fin m → S)
    (tests : List (List I))
    (apart : ∀ i j, i ≠ j → responses a (states i) tests ≠ responses a (states j) tests)
    (width cells control external : Nat)
    (store : S → Fin (2^(width*cells + control + external)))
    (read : Fin (2^(width*cells + control + external)) → List I → List O)
    (exactOn : ∀ s, ∀ z ∈ tests, read (store s) z = run a s z) :
    m ≤ 2^(width*cells + control + external) := by
  let c : Capacity.Cut S Unit _ (List (List O)) := {
    domain := fun _ => True
    side := fun _ => ()
    encode := store
    goal := fun s => responses a s tests
    readout := fun _ p => tests.map (read p)
    dist := fun x y => if x = y then 0 else 1
    viaCenter := by intro x y z; split <;> split <;> split <;> grind
    radius := fun _ => 0
    nonneg := by intros; exact Int.le_refl _
    fits := by
      intro s _
      have eq : tests.map (read (store s)) = responses a s tests :=
        List.map_inj_left.mpr (exactOn s)
      simp [eq] }
  exact Capacity.packing c m _ states (fun _ => trivial) (fun _ _ => rfl)
    (fun i j h => by simp [c,apart i j h]) id (fun _ _ h => h)

-- A bounded timer. Each distinguishable state can be reached by waiting
-- from the largest one. One symbol, one Boolean output per tick.
def clock (m : Nat) : Cell (Fin m) Unit Bool :=
  ⟨fun s _ => ⟨s.val-1,by omega⟩,fun s _ => decide (s.val = 0)⟩

private theorem fires (s : Fin m) (n : Nat) :
    true ∈ run (clock m) s (List.replicate n ()) ↔ s.val < n := by
  induction n generalizing s with
  | zero => simp [run]
  | succ n ih =>
    rw [List.replicate_succ,run,List.mem_cons,ih]
    simp [clock]
    omega

theorem timer (bits width cells control external : Nat)
    (store : Fin (2^bits) → Fin (2^(width*cells + control + external)))
    (read : Fin (2^(width*cells + control + external)) → List Unit → List Bool)
    (correct : ∀ s is, read (store s) is = run (clock _) s is) :
    bits ≤ width*cells + control + external := by
  let m := 2^bits
  let tests := (List.range (m+1)).map (fun n => List.replicate n ())
  have apart : ∀ i j : Fin m, i ≠ j →
      responses (clock m) i tests ≠ responses (clock m) j tests := by
    intro i j h same
    have e : ∀ n ≤ m, i.val < n ↔ j.val < n := by
      intro n le
      rw [← fires,← fires]
      have mem : List.replicate n () ∈ tests :=
        List.mem_map.mpr ⟨n,List.mem_range.mpr (by omega),rfl⟩
      rw [List.map_inj_left.mp same _ mem]
    exact h (Fin.ext (by have := e i.val (by omega); have := e j.val (by omega); omega))
  have bound := memory (clock m) id tests apart width cells control external store read
    (fun s t _ => correct s t)
  exact Capacity.bitFloor bound (fun _ lt => Nat.pow_lt_pow_right (by decide) lt)

-- An executable observation-table proposal. A failed lookup can propose 0,
-- never certify it by default. Check covers all transitions, not just tests.
def propose [DecidableEq O] (a : Cell S I O) (reps : Fin (m+1) → S)
    (tests : List (List I)) : Index S (m+1) :=
  ⟨fun s =>
    let row := responses a s tests
    ((List.finRange (m+1)).find? fun j => decide (row = responses a (reps j) tests)).getD 0,
   reps⟩

theorem canonical [DecidableEq S] [DecidableEq O] (a : Cell S I O)
    (states : List S) (alphabet : List I) (all : ∀ i, i ∈ alphabet)
    (reps : Fin (m+1) → S) (tests : List (List I))
    (ok : certify a (propose a reps tests) states alphabet = true)
    (s t : S) (hs : s ∈ states) (ht : t ∈ states) :
    let q := propose a reps tests
    (q.code s = q.code t ↔ Same a s t) ∧
      ∀ is, run (mealy a q) (q.code s) is = run a s is := by
  intro q
  have equal := checked a q states alphabet all ok
  refine ⟨⟨?_,?_⟩,equal s hs⟩
  · intro e is
    rw [← equal s hs is,← equal t ht is,e]
  · intro h
    have e : responses a s tests = responses a t tests :=
      List.map_inj_left.mpr (fun z _ => h z)
    dsimp only [q,propose]
    rw [e]

def words (alphabet : List I) : Nat → List (List I)
  | 0 => [[]]
  | k+1 => (words alphabet k).flatMap (fun z => alphabet.map (· :: z))

private theorem sizes (alphabet : List I) (rows : List (List I)) :
    (rows.flatMap (fun z => alphabet.map (· :: z))).length = rows.length * alphabet.length := by
  induction rows with
  | nil => simp
  | cons z zs ih => simp [ih,Nat.add_mul,Nat.add_comm]

private theorem replaySize (a : Cell S I O) (s : S) (is : List I) :
    (run a s is).length = is.length := by
  induction is generalizing s with
  | nil => rfl
  | cons i is ih => simp [run,ih]

-- Cumulative symbol steps of uncached membership queries. This is
-- one finite search, not an assertion that every learner uses this many.
theorem exhaustive (a : Cell S I O) (s : S) (alphabet : List I) (k : Nat) :
    let tests := words alphabet k
    (responses a s tests).length = alphabet.length^k ∧
    ((responses a s tests).map List.length).sum = alphabet.length^k * k ∧
    ∀ z, z ∈ tests ↔ z.length = k ∧ ∀ i ∈ z, i ∈ alphabet := by
  have count : (words alphabet k).length = alphabet.length ^ k := by
    induction k with
    | zero => simp [words]
    | succ k ih => rw [words,sizes,ih,Nat.pow_succ]
  have cover : ∀ z, z ∈ words alphabet k ↔ z.length = k ∧ ∀ i ∈ z, i ∈ alphabet := by
    clear count
    induction k with
    | zero => intro z; cases z <;> simp [words]
    | succ k ih =>
      intro z
      cases z <;> simp [words,List.mem_flatMap,ih] <;> grind
  have ticks (xs : List (List I)) (h : ∀ z ∈ xs, z.length = k) :
      ((responses a s xs).map List.length).sum = xs.length * k := by
    induction xs with
    | nil => simp [responses]
    | cons z zs ih =>
      simp only [responses,List.map_cons,List.sum_cons,replaySize,h z List.mem_cons_self,
        List.length_cons,Nat.succ_mul] at ih ⊢
      rw [ih (fun y m => h y (List.mem_cons_of_mem _ m)),Nat.add_comm]
  exact ⟨(List.length_map _).trans count,
    (ticks _ (fun z hz => ((cover z).mp hz).1)).trans (by rw [count]),cover⟩

-- No fixed testing horizon certifies all finite unknown machines.
theorem lateSignal (k : Nat) :
    let x : Fin (k+1) := ⟨k,by omega⟩
    let report := fun n => run (clock (k+1)) x (List.replicate n ())
    (∀ n ≤ k, report n = List.replicate n false) ∧
      report (k+1) ≠ List.replicate (k+1) false := by
  intro x report
  have e (n) : true ∈ report n ↔ k < n := fires x n
  constructor
  · intro n le
    have no := mt (e n).mp (Nat.not_lt.mpr le)
    have r : (report n).length = n := (replaySize _ _ _).trans List.length_replicate
    have a := List.eq_replicate_of_mem (l := report n) (a := false) (by
      intro b m
      cases b
      · rfl
      · contradiction)
    rwa [r] at a
  · intro bad
    have yes := (e (k+1)).mpr (Nat.lt_succ_self _)
    simp [bad] at yes

-- Materialize both outputs and next addresses. Execution takes a code and
-- the finite table, with no source cell, representative or query procedure.
abbrev Image (m n : Nat) (O : Type) := Vector (Vector (Fin m × O) n) m

def tabulate {n : Nat} (a : Cell (Fin m) (Fin n) O) : Image m n O :=
  Vector.ofFn fun s => Vector.ofFn fun i => (a.advance s i,a.emit s i)

def execute {n : Nat} (t : Image m n O) : Cell (Fin m) (Fin n) O :=
  ⟨fun s i => t[s.val][i.val].1,fun s i => t[s.val][i.val].2⟩

theorem table {n : Nat} (a : Cell (Fin m) (Fin n) O) :
    execute (tabulate a) = a := by
  cases a
  simp [execute,tabulate]

def compileTable {n : Nat} [DecidableEq S] [DecidableEq O] (a : Cell S (Fin n) O)
    (q : Index S m) (states : List S) (s : S) : Option (Image m n O × Fin m) :=
  if decide (s ∈ states) &&
      ((List.finRange m).all fun j => decide (q.rep j ∈ states ∧ q.code (q.rep j) = j)) &&
      certify a q states (List.finRange n) then
    some (tabulate (mealy a q),q.code s)
  else none

theorem independent {n : Nat} [DecidableEq S] [DecidableEq O] (a : Cell S (Fin n) O)
    (q : Index S m) (states : List S) (s : S) (t : Image m n O) (j : Fin m)
    (ok : compileTable a q states s = some (t,j)) (is : List (Fin n)) :
    run (execute t) j is = run a s is := by
  unfold compileTable at ok
  split at ok
  · next h =>
    simp only [Option.some.injEq,Prod.mk.injEq] at ok
    simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    rw [← ok.1,← ok.2,table]
    exact checked a q states _ List.mem_finRange h.2 s h.1.1 is
  · contradiction

-- The second bit is genuinely updated yet irrelevant on all continuations.
-- A single suffix proposes the partition. Empty tests collapse it and fail.
theorem hiddenBit :
    let a : Cell (Bool × Bool) (Fin 2) Bool :=
      ⟨fun s i => (if i.val = 1 then !s.1 else s.1,!s.2),fun s _ => s.1⟩
    let states := [(false,false),(false,true),(true,false),(true,true)]
    let q := propose a (fun i : Fin 2 => (decide (i.val = 1),false)) [[0]]
    let bad := propose a (fun _ : Fin 1 => (false,false)) []
    let t := compileTable a q states (true,true)
    t.isSome = true ∧
      t.map (fun r => run (execute r.1) r.2 [1,0,1,1]) = some [true,false,false,true] ∧
      compileTable a bad states (true,true) = none := by
  decide +kernel

end P8Machine
