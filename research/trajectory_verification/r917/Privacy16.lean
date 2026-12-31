import Init

namespace Privacy16

-- A predicate family is fixed before seeing a proposed substitution.
def faithful {A Q : Type} (obs : Q → A → Bool) (f : A → A) :=
  ∀ q x, obs q (f x) = obs q x

theorem rigidity {A Q : Type} [DecidableEq A] (obs : Q → A → Bool) :
    (∀ f, faithful obs f → ∀ x, f x = x) ↔
    (∀ x y, x ≠ y → ∃ q, obs q x ≠ obs q y) := by
  constructor
  · intro only x y ne
    apply Classical.byContradiction
    intro missing
    have h : faithful obs (fun z => if z = x then y else z) := by
      intro q z
      dsimp
      split
      · subst z
        exact Eq.symm (Classical.byContradiction fun hn => missing ⟨q,hn⟩)
      · rfl
    have := only _ h x
    exact ne (by simpa using this.symm)
  · intro separate f h x
    by_cases e : f x = x
    · exact e
    · obtain ⟨q,neq⟩ := separate _ _ e
      exact False.elim (neq (h q x))

theorem allCuts (f : Int → Int)
    (h : ∀ t x, decide (t ≤ f x) = decide (t ≤ x)) : ∀ x, f x = x := by
  intro x
  have a := h x x
  have b := h (f x) x
  simp at a b
  omega

theorem translate (cut d : Int)
    (h : ∀ x, decide (cut ≤ x+d) = decide (cut ≤ x)) : d = 0 := by
  have a := h cut
  have b := h (cut-1)
  simp at a b
  omega

def exchange (x : Nat) := if x = 0 then 1 else if x = 1 then 0 else x

theorem positiveCutsFail :
    exchange 0 ≠ 0 ∧ (∀ x, exchange (exchange x) = x) ∧
    ∀ c : Nat, 0 < c → ∀ x, decide (exchange x ≤ c) = decide (x ≤ c) := by
  refine ⟨by decide,?_,?_⟩
  · intro x
    unfold exchange
    grind
  · intro c hc x
    simp only [exchange,decide_eq_decide]
    grind

structure Schema (A : Type) where
  kind : A → Nat
  valid : A → Bool

inductive Atom (A : Type) where
  | same (u v : A)
  | atKind (u : A) (k : Nat)
  | valid (u : A)

def answer {A : Type} [DecidableEq A] (s : Schema A) : Atom A → Bool
  | .same a b => decide (a = b)
  | .atKind a k => decide (s.kind a = k)
  | .valid a => s.valid a

def rename {A B : Type} (f : A → B) : Atom A → Atom B
  | .same a b => .same (f a) (f b)
  | .atKind a k => .atKind (f a) k
  | .valid a => .valid (f a)

theorem nominal {A B : Type} [DecidableEq A] [DecidableEq B]
    (s : Schema A) (t : Schema B) (f : A → B) :
    (∀ q, answer t (rename f q) = answer s q) ↔
      ((∀ x y, f x = f y → x = y) ∧ (∀ x, t.kind (f x) = s.kind x) ∧
        (∀ x, t.valid (f x) = s.valid x)) := by
  constructor
  · intro h
    refine ⟨?_,?_,fun x => h (.valid x)⟩
    · intro x y eq
      simpa [rename,answer,eq] using (h (.same x y)).symm
    · intro x
      simpa [rename,answer] using h (.atKind x (s.kind x))
  · rintro ⟨inj,kind,valid⟩ q
    cases q with
    | same a b =>
      simp only [answer,rename,decide_eq_decide]
      exact ⟨inj a b,congrArg f⟩
    | atKind a k => simp [rename,answer,kind]
    | valid a => exact valid a

-- Adaptive control, including the transcript. Leaf labels need not be unique.
inductive Plan (Q L : Type) where
  | finish (label : L)
  | ask (q : Q) (yes no : Plan Q L)

def run {Q L : Type} (read : Q → Bool) : Plan Q L → List Bool × L
  | .finish l => ([],l)
  | .ask q a b =>
    let bit := read q
    let tail := if bit then run read a else run read b
    (bit :: tail.1,tail.2)

def tests {Q L : Type} : Plan Q L → List Q
  | .finish _ => []
  | .ask q a b => q :: (tests a ++ tests b)

theorem sameControl {Q L : Type} (p : Plan Q L) (x y : Q → Bool)
    (h : ∀ q ∈ tests p, x q = y q) : run x p = run y p := by
  induction p with
  | finish _ => rfl
  | ask q a b ih jh =>
    rw [run,run,h q (by simp [tests]),
      ih (by intro k hk; exact h k (by simp [tests,hk])),
      jh (by intro k hk; exact h k (by simp [tests,hk]))]

theorem nominalControl {A B L : Type} [DecidableEq A] [DecidableEq B]
    (s : Schema A) (t : Schema B) (f : A → B) (p : Plan (Atom A) L)
    (inj : ∀ x y, f x = f y → x = y)
    (kind : ∀ x, t.kind (f x) = s.kind x) (valid : ∀ x, t.valid (f x) = s.valid x) :
    run (fun q => answer t (rename f q)) p = run (answer s) p :=
  sameControl p _ _ fun q _ => (nominal _ _ _).mpr ⟨inj,kind,valid⟩ q

theorem localDeref {A H L : Type} (issue : A → H) (get : H → Option A)
    (lits : List A) (localEval : List (Option A) → L)
    (bound : ∀ x ∈ lits, get (issue x) = some x) :
    localEval ((lits.map issue).map get) = localEval (lits.map some) := by
  rw [List.map_map,List.map_inj_left.mpr (show ∀ x ∈ lits, (get ∘ issue) x = some x from bound)]

theorem wrongRole :
    (([1,0] : List Nat).map (fun i => [8,9][i]?)) ≠ [some 8,some 9] ∧
    (([0,1] : List Nat).map (fun i => [8,9][i]?)) = [some 8,some 9] := by
  decide


-- Fixed-arity integer inputs, sparse affine forms and a finite versioned
-- calendar table. The day code includes the work flag and roll offset.
abbrev Row (n : Nat) := Vector Int n

structure Form (n : Nat) where
  offset : Int
  terms : List (Fin n × Int)

def eval {n : Nat} (x : Row n) (f : Form n) :=
  f.offset + (f.terms.map (fun t => t.2 * x.get t.1)).sum

def sign (z : Int) := if z < 0 then (-1 : Int) else if z = 0 then 0 else 1

inductive Probe (n : Nat) where
  | cmp (f : Form n)
  | day (i : Fin n) (shift : Int) (table : List (Int × Int))

def probe {n : Nat} (x : Row n) : Probe n → Option Int
  | .cmp f => some (sign (eval x f))
  | .day i d table => (table.find? fun r => decide (r.1 = x.get i + d)).map Prod.snd

abbrev Test (n : Nat) := Probe n × Int

def branch {n : Nat} (x : Row n) (q : Test n) :=
  decide (probe x q.1 = some q.2)

structure Pack (n : Nat) where
  zero : List (Form n)
  plan : Plan (Test n) (Nat × Form n)

def validRow {n : Nat} (p : Pack n) (x : Row n) :=
  (p.zero.all fun f => decide (eval x f = 0)) &&
  ((tests p.plan).all fun q => (probe x q.1).isSome)

def cell {n : Nat} (p : Pack n) (x y : Row n) :=
  validRow p x && validRow p y &&
  ((tests p.plan).all fun q => decide (probe x q.1 = probe y q.1))

def execute {n : Nat} (p : Pack n) (x : Row n) :=
  if validRow p x then some (run (branch x) p.plan) else none

theorem cellIff {n : Nat} (p : Pack n) (x y : Row n) :
    cell p x y = true ↔ validRow p x = true ∧ validRow p y = true ∧
    ∀ q ∈ tests p.plan, probe x q.1 = probe y q.1 := by
  simp [cell,List.all_eq_true,and_assoc]

theorem preserved {n : Nat} (p : Pack n) (x y : Row n) (h : cell p x y = true) :
    execute p x = execute p y ∧ execute p x ≠ none ∧
    ∀ f ∈ p.zero, eval x f = 0 ∧ eval y f = 0 := by
  obtain ⟨a,b,s⟩ := (cellIff _ _ _).mp h
  have eq := sameControl p.plan (branch x) (branch y) (by
    intro q hq
    simp only [branch,s q hq])
  simp only [execute,a,b,if_true,eq]
  simp [validRow,List.all_eq_true] at a b
  exact ⟨trivial,by simp,fun f hf => ⟨a.1 f hf,b.1 f hf⟩⟩

theorem missingDay {n : Nat} (p : Pack n) (x y : Row n) (q : Test n)
    (used : q ∈ tests p.plan) (missing : probe y q.1 = none) :
    cell p x y = false ∧ execute p y = none := by
  have hy : validRow p y ≠ true := by
    intro h
    have e := (List.all_eq_true.mp (Bool.and_eq_true _ _ |>.mp h).2) q used
    simp [missing] at e
  simp [cell,execute,hy]

def alternatives {n : Nat} (p : Pack n) (x : Row n) (box : List (Row n)) :=
  box.filter fun y => cell p x y && decide (x ≠ y)

theorem alternativesIff {n : Nat} (p : Pack n) (x : Row n) (box : List (Row n)) :
    (alternatives p x box).head?.isSome = true ↔
    ∃ y ∈ box, cell p x y = true ∧ x ≠ y := by
  have aux : ∀ l : List (Row n), l.head?.isSome = true ↔ ∃ y, y ∈ l := by
    intro l
    cases l <;> simp
  rw [aux]
  simp only [alternatives,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]

theorem datePin (d a b : Int) (before : a < d) (after : d ≤ b) (gap : b-a = 1) :
    a = d-1 ∧ b = d := by omega

-- A nonsingular two-column submatrix of active affine equalities pins
-- both coordinates when all other terms on their right sides are fixed.
theorem rankPin (a b c d tx ty x y u v : Int) (det : a*d-b*c ≠ 0)
    (hx : a*x+b*y = tx) (hy : c*x+d*y = ty)
    (hu : a*u+b*v = tx) (hv : c*u+d*v = ty) : x = u ∧ y = v := by
  have first : (a*d-b*c)*(x-u) = 0 := by grind
  have second : (a*d-b*c)*(y-v) = 0 := by grind
  rcases Int.mul_eq_zero.mp first with h|h
  · contradiction
  rcases Int.mul_eq_zero.mp second with i|i
  · contradiction
  omega


def pair (a b : Int) : Row 2 := ⟨#[a,b],rfl⟩
def twin (i : Nat) := pair 7 i
def second : Form 2 := ⟨0,[(1,1)]⟩
def pinned : Pack 2 := ⟨[⟨-7,[(0,1)]⟩],.finish (4,second)⟩

theorem firstPinned (y : Row 2) (h : cell pinned (twin 0) y = true) :
    y.get 0 = 7 := by
  have v := ((cellIff _ _ _).mp h).2.1
  simp [validRow,pinned,eval,tests] at v
  omega

theorem manyTwins (k : Nat) :
    ((List.range k).map twin).Nodup ∧
    ((List.range k).map twin).length = k ∧
    ∀ y ∈ (List.range k).map twin, cell pinned (twin 0) y = true := by
  refine ⟨?_,by simp,?_⟩
  · unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp _ List.nodup_range
    intro a b ne h
    have e := congrArg (fun z : Row 2 => z.get 1) h
    change (a:Int) = (b:Int) at e
    exact ne (Int.ofNat_inj.mp e)
  · intro y hy
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hy
    rfl

def fork : Pack 2 :=
  ⟨[],.ask (.cmp second,0) (.finish (4,second)) (.finish (4,second))⟩

theorem terminalLimits :
    cell pinned (twin 0) (twin 1) = true ∧
    eval (twin 0) second ≠ eval (twin 1) second ∧
    cell fork (twin 0) (twin 1) = false ∧
    (run (branch (twin 0)) fork.plan).2 = (run (branch (twin 1)) fork.plan).2 ∧
    (run (branch (twin 0)) fork.plan).1 ≠ (run (branch (twin 1)) fork.plan).1 := by
  refine ⟨rfl,?_,rfl,rfl,?_⟩ <;> decide +kernel

-- Only the three indicators in the example. The code does not infer
-- that they exhaust a jurisdiction's rules.
def rateExample : Pack 2 :=
  let excess : Form 2 := ⟨0,[(0,-1),(1,5)]⟩
  let miss := Plan.finish (0,second)
  ⟨[],.ask (.cmp ⟨-100000000,[(0,1)]⟩,1)
    (.ask (.cmp ⟨-200000000,[(0,1)]⟩,-1)
      (.ask (.cmp excess,1) (.finish (1,excess)) miss) miss) miss⟩

theorem suppliedPair :
    let x := pair 137428966 31105799
    let y := pair 150000000 35000000
    cell rateExample x y = true ∧
    eval x (run (branch x) rateExample.plan).2.2 = 18100029 ∧
    eval y (run (branch y) rateExample.plan).2.2 = 25000000 := by decide +kernel

-- An actual roster is indexed by distinct people. Observable equality is
-- relative to a fixed adversary including their side information.
def people {I O : Type} [DecidableEq O] (roster : List I) (view : I → O) (target : I) :=
  roster.filter fun i => decide (view i = view target)

theorem supportIff {I O : Type} [DecidableEq O] (roster : List I) (view : I → O) (t i : I) :
    i ∈ people roster view t ↔ i ∈ roster ∧ view i = view t := by
  simp [people]

theorem linkage {I O P : Type} [DecidableEq O] [DecidableEq P]
    (roster : List I) (u : I → O) (v : I → P) (t : I) :
    people roster (fun i => (u i,v i)) t = people (people roster u t) v t ∧
    (people roster (fun i => (u i,v i)) t).length ≤ (people roster u t).length := by
  have e : people roster (fun i => (u i,v i)) t = people (people roster u t) v t := by
    simp [people,List.filter_filter,Bool.and_comm]
  rw [e]
  exact ⟨rfl,List.length_filter_le _ _⟩

theorem singleton (k : Nat) (hk : 2 ≤ k) (observe : Row 2 → Nat) :
    k ≤ ((List.range k).map twin).length ∧
    (∀ y ∈ (List.range k).map twin, cell pinned (twin 0) y = true) ∧
    (people [0] (fun i => observe (twin i)) 0).length < k := by
  obtain ⟨_,size,all⟩ := manyTwins k
  exact ⟨Nat.le_of_eq size.symm,all,by simp [people]; omega⟩

theorem twoReleases :
    let u := fun i : Nat => i/2
    let v := fun i : Nat => i%2
    people [0,1,2,3] u 0 = [0,1] ∧
    people [0,1,2,3] v 0 = [0,2] ∧
    people [0,1,2,3] (fun i => (u i,v i)) 0 = [0] ∧
    (people [0,0] u 0).length = 2 := by decide +kernel

end Privacy16
