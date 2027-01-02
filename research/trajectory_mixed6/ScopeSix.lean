import Init

namespace ScopeSix

-- Finite probes separate the order. For a finite carrier take all
-- principal lower tests. For finite sets take one probe per atom.
structure Domain (A : Type) where
  le : A → A → Prop
  refl : ∀ a, le a a
  trans : ∀ {a b c}, le a b → le b c → le a c
  antisym : ∀ {a b}, le a b → le b a → a = b
  bot : A
  top : A
  low : ∀ a, le bot a
  high : ∀ a, le a top
  join : A → A → A
  lub : ∀ a b c, le (join a b) c ↔ le a c ∧ le b c
  probes : List (A → Bool)
  reflect : ∀ a b, le a b ↔ ∀ f ∈ probes, f a = true → f b = true

variable {A Q T W : Type} {n : Nat}

structure Edge (d : Domain A) (n : Nat) where
  src : Fin n
  dst : Fin n
  push : A → A
  mono : ∀ {a b}, d.le a b → d.le (push a) (push b)
  empty : push d.bot = d.bot

abbrev MapN (n : Nat) (A : Type) := Fin n → A
variable {d : Domain A} (g : List (Edge d n)) (seed : MapN n A)

def below (d : Domain A) (x y : MapN n A) := ∀ i, d.le (x i) (y i)

def flow (g : List (Edge d n)) (seed x : MapN n A) (i : Fin n) :=
  g.foldr (fun e a => if e.dst=i then d.join (e.push (x e.src)) a else a) (seed i)

theorem bounds (x : MapN n A) (i : Fin n) (b : A) :
    d.le (flow g seed x i) b ↔ d.le (seed i) b ∧
      ∀ e ∈ g, e.dst=i → d.le (e.push (x e.src)) b := by
  induction g with
  | nil => simp [flow]
  | cons e es ih =>
    simp only [flow,List.foldr_cons] at *
    by_cases atI : e.dst=i
    · simp only [atI,if_true,d.lub,ih,List.forall_mem_cons]
      grind
    · simp only [if_neg atI,ih,List.forall_mem_cons]
      grind

theorem monotone (x y : MapN n A) (h : below d x y) :
    below d (flow g seed x) (flow g seed y) := by
  intro i
  obtain ⟨s,edges⟩ := (bounds g seed y i _).mp (d.refl _)
  exact (bounds g seed x i _).mpr ⟨s,fun e he t => d.trans (e.mono (h _)) (edges e he t)⟩

def tests (d : Domain A) (n : Nat) : List (Fin n × (A → Bool)) :=
  (List.finRange n).flatMap fun i => d.probes.map fun f => (i,f)

def on (x : MapN n A) (p : Fin n × (A → Bool)) := p.2 (x p.1)

theorem reflects (x y : MapN n A) :
    below d x y ↔ ∀ p ∈ tests d n, on x p = true → on y p = true := by
  constructor
  · intro h p hp
    obtain ⟨i,_,mem⟩ := List.mem_flatMap.mp hp
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp mem
    exact (d.reflect _ _).mp (h i) f hf
  · intro h i
    apply (d.reflect _ _).mpr
    intro f hf
    exact h (i,f) (List.mem_flatMap.mpr ⟨i,List.mem_finRange i,List.mem_map.mpr ⟨f,hf,rfl⟩⟩)

-- Inclusion and a non-increasing number of true tests force equality.
theorem countOrder {B : Type} (u v : B → Bool) (ps : List B)
    (h : ∀ p ∈ ps, u p = true → v p = true) :
    (ps.filter u).length ≤ (ps.filter v).length ∧
    ((ps.filter v).length ≤ (ps.filter u).length → ∀ p ∈ ps, v p = true → u p = true) := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    obtain ⟨le,back⟩ := ih (fun a ha => h a (List.mem_cons_of_mem p ha))
    have first := h p List.mem_cons_self
    simp only [List.filter_cons,List.forall_mem_cons]
    cases a : u p <;> cases b : v p <;> simp [a,b] at first ⊢
    · exact ⟨le,back⟩
    · omega
    · exact ⟨le,back⟩

def mass (d : Domain A) (x : MapN n A) := ((tests d n).filter (on x)).length

def loop (g : List (Edge d n)) (seed : MapN n A) : Nat → MapN n A → MapN n A
  | 0,x => x
  | k+1,x =>
    let y := flow g seed x
    if mass d y ≤ mass d x then x else loop g seed k y

def solve := loop g seed (tests d n).length seed

theorem least :
    flow g seed (solve g seed) = solve g seed ∧
    ∀ z, below d (flow g seed z) z → below d (solve g seed) z := by
  have aux : ∀ k x, below d x (flow g seed x) →
      (∀ z, below d (flow g seed z) z → below d x z) →
      (tests d n).length ≤ mass d x + k →
      flow g seed (loop g seed k x) = loop g seed k x ∧
      ∀ z, below d (flow g seed z) z → below d (loop g seed k x) z := by
    intro k
    induction k with
    | zero =>
      intro x up lo count
      have h : mass d (flow g seed x) ≤ mass d x :=
        Nat.le_trans (List.length_filter_le _ _) (by simpa using count)
      have rev := (countOrder _ _ _ ((reflects (d:=d) _ _).mp up)).2 h
      exact ⟨funext (fun i => d.antisym (((reflects (d:=d) _ _).mpr rev) i) (up i)),lo⟩
    | succ k ih =>
      intro x up lo count
      simp only [loop]
      split
      · next h =>
        have rev := (countOrder _ _ _ ((reflects (d:=d) _ _).mp up)).2 h
        exact ⟨funext (fun i => d.antisym (((reflects (d:=d) _ _).mpr rev) i) (up i)),lo⟩
      · next h =>
        apply ih _ (monotone g seed _ _ up) _ (by omega)
        exact fun z hz i => d.trans (monotone g seed _ _ (lo z hz) i) (hz i)
  exact aux _ seed (fun i => ((bounds g seed seed i _).mp (d.refl _)).1)
    (fun z hz i => ((bounds g seed z i _).mp (hz i)).1) (by omega)

inductive Path (g : List (Edge d n)) (seed : MapN n A) : Fin n → Prop
  | initial (i : Fin n) : seed i ≠ d.bot → Path g seed i
  | next (e : Edge d n) : e ∈ g → Path g seed e.src → Path g seed e.dst

theorem reachable (i : Fin n) (nonempty : solve g seed i ≠ d.bot) : Path g seed i := by
  classical
  let z := fun j => if Path g seed j then d.top else d.bot
  have post : below d (flow g seed z) z := by
    intro j
    by_cases hj : Path g seed j
    · simp only [z,if_pos hj]
      exact d.high _
    · apply (bounds g seed z j _).mpr
      constructor
      · have zu : seed j = d.bot := by
          by_cases h : seed j = d.bot
          · exact h
          · exact False.elim (hj (.initial j h))
        rw [zu]
        exact d.low _
      · intro e he eq
        have notSource : ¬ Path g seed e.src := fun p => hj (eq ▸ Path.next e he p)
        rw [show z e.src = d.bot by simp only [z,if_neg notSource],e.empty]
        exact d.low _
  by_cases hi : Path g seed i
  · exact hi
  · have h := (least g seed).2 z post i
    rw [show z i = d.bot by simp only [z,if_neg hi]] at h
    exact False.elim (nonempty (d.antisym h (d.low _)))

-- The semantic machine may read arbitrary coordinates of its incoming
-- rows. Its only non-local reads are explicit edge ports.
variable (covers : A → Q → Prop)
def Outside (covers : A → Q → Prop) (a : A) (x y : Q → T) :=
  ∀ q, ¬ covers a q → x q = y q

def input (g : List (Edge d n)) (read : Edge d n → (Q → T) → Q → W)
    (x : MapN n (Q → T)) (v : Fin n) (q : Q) :=
  (g.filter fun e => decide (e.dst=v)).map fun e => read e (x e.src) q

def run (g : List (Edge d n)) (read : Edge d n → (Q → T) → Q → W)
    (rule : Fin n → Q → List W → T) (base : MapN n (Q → T)) : Nat → MapN n (Q → T)
  | 0 => base
  | k+1 => fun v q => rule v q (input g read (run g read rule base k) v q)

theorem noMiss (inclusion : ∀ a b, d.le a b → ∀ q, covers a q → covers b q)
    (read : Edge d n → (Q → T) → Q → W)
    (localRead : ∀ e ∈ g, ∀ a x y, Outside covers a x y →
      Outside covers (e.push a) (read e x) (read e y))
    (old new : Fin n → Q → List W → T) (x y : MapN n (Q → T))
    (starts : ∀ v, Outside covers (seed v) (x v) (y v))
    (rules : ∀ v q, ¬ covers (seed v) q → ∀ args, old v q args = new v q args)
    (k : Nat) (v : Fin n) :
    Outside covers (solve g seed v) (run g read old x k v) (run g read new y k v) := by
  have closed : ∀ j, d.le (seed j) (solve g seed j) ∧
      ∀ e ∈ g, e.dst=j → d.le (e.push (solve g seed e.src)) (solve g seed j) := by
    intro j
    apply (bounds g seed (solve g seed) j _).mp
    rw [(least g seed).1]
    exact d.refl _
  induction k generalizing v with
  | zero =>
    intro q out
    exact starts v q (fun h => out (inclusion _ _ (closed v).1 q h))
  | succ k ih =>
    intro q out
    have same : input g read (run g read old x k) v q = input g read (run g read new y k) v q := by
      apply List.map_congr_left
      intro e he
      obtain ⟨mem,atV⟩ := List.mem_filter.mp he
      have transfer := (closed v).2 e mem (of_decide_eq_true atV)
      exact localRead e mem _ _ _ (ih e.src) q (fun h => out (inclusion _ _ transfer q h))
    simp only [run,same]
    exact rules v q (fun h => out (inclusion _ _ (closed v).1 q h)) _

theorem impact (inclusion : ∀ a b, d.le a b → ∀ q, covers a q → covers b q)
    (empty : ∀ q, ¬ covers d.bot q) (read : Edge d n → (Q → T) → Q → W)
    (localRead : ∀ e ∈ g, ∀ a x y, Outside covers a x y →
      Outside covers (e.push a) (read e x) (read e y))
    (old new : Fin n → Q → List W → T) (x y : MapN n (Q → T))
    (starts : ∀ v, Outside covers (seed v) (x v) (y v))
    (rules : ∀ v q, ¬ covers (seed v) q → ∀ args, old v q args = new v q args)
    (k : Nat) (v : Fin n) (q : Q) (changed : run g read old x k v q ≠ run g read new y k v q) :
    covers (solve g seed v) q ∧ solve g seed v ≠ d.bot ∧ Path g seed v := by
  have hit : covers (solve g seed v) q := by
    by_cases h : covers (solve g seed v) q
    · exact h
    · exact False.elim (changed (noMiss g seed covers inclusion read localRead old new x y starts rules k v q h))
  have nz : solve g seed v ≠ d.bot := fun eq => empty q (eq ▸ hit)
  exact ⟨hit,nz,reachable _ _ _ nz⟩

-- Finite atom semantics. An atom can contain jurisdiction, topic and
-- an endpoint cell. No convex hull or independent product of projections.
def sets (xs : List A) (all : ∀ a, a ∈ xs) : Domain (A → Bool) where
  le x y := ∀ a, x a = true → y a = true
  refl _ _ h := h
  trans h g i a := g i (h i a)
  antisym h k := funext fun i => Bool.eq_iff_iff.mpr ⟨h i,k i⟩
  bot _ := false
  top _ := true
  low _ _ h := by contradiction
  high _ _ _ := rfl
  join x y i := x i || y i
  lub x y z := by
    simp only [Bool.or_eq_true]
    exact ⟨fun h => ⟨fun i a => h i (.inl a),fun i a => h i (.inr a)⟩,
      fun h i a => a.elim (h.1 i) (h.2 i)⟩
  probes := xs.map fun a x => x a
  reflect x y := by
    constructor
    · intro h f hf
      obtain ⟨a,_,rfl⟩ := List.mem_map.mp hf
      exact h a
    · intro h a
      exact h (fun x => x a) (List.mem_map.mpr ⟨a,all a,rfl⟩)

def project (xs : List A) (edge : A → A → Bool) (x : A → Bool) (b : A) :=
  xs.any fun a => x a && edge a b

def mapped (xs : List A) (all : ∀ a, a ∈ xs) (s t : Fin n) (edge : A → A → Bool) :
    Edge (sets xs all) n where
  src := s
  dst := t
  push := project xs edge
  mono := by
    intro x y h i hi
    obtain ⟨a,m,both⟩ := List.any_eq_true.mp hi
    obtain ⟨hit,ok⟩ := Bool.and_eq_true_iff.mp both
    exact List.any_eq_true.mpr ⟨a,m,Bool.and_eq_true_iff.mpr ⟨h a hit,ok⟩⟩
  empty := by funext a; simp [sets,project]

def observe (xs : List A) (edge : A → A → Bool) (x : A → T) (b : A) :=
  (xs.filter fun a => edge a b).map x

theorem localProjection (xs : List A) (edge : A → A → Bool) (a : A → Bool) (x y : A → T)
    (same : Outside (fun r i => r i = true) a x y) :
    Outside (fun r i => r i = true) (project xs edge a) (observe xs edge x) (observe xs edge y) := by
  intro b outside
  apply List.map_congr_left
  intro u hu
  obtain ⟨m,ok⟩ := List.mem_filter.mp hu
  exact same u fun hit => outside (List.any_eq_true.mpr ⟨u,m,Bool.and_eq_true_iff.mpr ⟨hit,ok⟩⟩)

-- Two atoms: false is the narrow slice; true is admitted by the wider path.
def pair := [false,true]
def two : Domain (Bool → Bool) := sets pair (by intro a; cases a <;> simp [pair])
def wire (s t : Fin 3) (r : Bool → Bool → Bool) : Edge two 3 :=
  mapped pair (by intro a; cases a <;> simp [pair]) s t r

def narrow : Bool → Bool := fun a => !a
def late (a b : Bool) := a && b
def seed0 : MapN 3 (Bool → Bool) := fun i _ => decide (i=0)
def net := [wire 0 1 (fun a b => (!a) && (!b)),wire 0 1 (fun a b => a==b),wire 1 2 late]
def chain := [wire 0 1 (fun a b => a==b),wire 1 2 (fun a b => a==b)]

theorem missedSlice :
    project pair late narrow true = false ∧ solve net seed0 2 true = true ∧
    (let shift := fun a b : Bool => !a && b
     project pair late narrow true = false ∧ project pair late (project pair shift narrow) true = true) := by
  decide +kernel

-- In the chain 0 -> 1 -> 2, reachability covers all changed vertices.
-- But the unique predecessor of 2 is constant even when 2 changes.
theorem notNecessary :
    let changed := fun i : Fin 3 => i ≠ 1
    (∀ i, changed i → solve chain seed0 i true = true) ∧
    changed 2 ∧ seed0 2 true = false ∧ (∀ e ∈ chain, e.dst=2 → ¬ changed e.src) := by
  refine ⟨?_,by decide +kernel,by decide +kernel,?_⟩
  · intro i _
    have h : i=0 ∨ i=1 ∨ i=2 := by omega
    rcases h with rfl|rfl|rfl <;> decide +kernel
  · simp [chain,wire,mapped]

-- Unselected solutions of the local equation b = b can disagree, even
-- though the dependency graph contains the entire equation.
theorem selfLoop :
    let update := fun _ : Bool => fun b : Bool => b
    let edge := wire 1 1 (fun a b => a==b)
    update false false = false ∧ update true true = true ∧
    (∀ a b, a=b → update false a=update true b) ∧
    solve [edge] seed0 1 true = false ∧ (false:Bool) ≠ true := by
  exact ⟨rfl,rfl,fun _ _ h => h,by decide +kernel,by decide +kernel⟩


-- Snapshot-only localization on a well-founded dependency order. This
-- needs no common clock, but cannot be applied to an ungrounded cycle.
theorem acyclic (level : Fin n → Nat)
    (down : ∀ e ∈ g, level e.src < level e.dst)
    (x y : Fin n → T)
    (one : ∀ i, seed i = d.bot → (∀ e ∈ g, e.dst=i → x e.src = y e.src) → x i = y i)
    (i : Fin n) (changed : x i ≠ y i) : Path g seed i := by
  have no : ∀ k j, level j < k → ¬Path g seed j → x j = y j := by
    intro k
    induction k with
    | zero => intro j lt; omega
    | succ k ih =>
      intro j lt absent
      apply one
      · exact Classical.byContradiction fun h => absent (.initial j h)
      · intro e he atJ
        have ne : ¬Path g seed e.src := fun p => absent (atJ ▸ Path.next e he p)
        have l := down e he
        rw [atJ] at l
        exact ih _ (by omega) ne
  exact Classical.byContradiction fun h => changed (no (level i+1) i (by omega) h)

-- The unknown marker is distinct from a list of known atoms. A hit on
-- an expanding edge goes to every atom including the unknown marker.
def guarded (eligible : A → Bool) (target : A → A → Bool) (expand : Bool) :
    Option A → Option A → Bool
  | none,_ => true
  | some a,none => eligible a && expand
  | some a,some b => eligible a && (expand || target a b)

theorem guardedImage (xs : List (Option A)) (all : ∀ x, x ∈ xs)
    (eligible : A → Bool) (target : A → A → Bool) (expand : Bool) (x : Option A → Bool)
    (b : Option A) :
    project xs (guarded eligible target expand) x b = true ↔
      x none = true ∨ ∃ a, x (some a) = true ∧ eligible a = true ∧
      (expand = true ∨ ∃ z, b = some z ∧ target a z = true) := by
  rw [project,List.any_eq_true]
  constructor
  · rintro ⟨m,_,w⟩
    cases m with
    | none => exact .inl (Bool.and_eq_true_iff.mp w).1
    | some a =>
      right; refine ⟨a,?_⟩
      cases b <;> simpa [guarded] using w
  · rintro (h|⟨a,h,ok,u⟩)
    · exact ⟨none,all _,by simp [h,guarded]⟩
    · refine ⟨some a,all _,?_⟩
      rcases u with ex|⟨z,rfl,t⟩
      · cases b <;> simp [guarded,h,ok,ex]
      · simp [guarded,h,ok,t]

theorem exactPossible (i : Fin 3) : solve (d:=two) [] seed0 i true = true ↔ i=0 := by
  have alone : solve (d:=two) [] seed0 = seed0 := by
    have e := (least (d:=two) [] seed0).1
    simpa [funext_iff,flow,eq_comm] using e
  change solve (d:=two) [] seed0 i true = true ↔ _
  simp [alone,seed0]

end ScopeSix
