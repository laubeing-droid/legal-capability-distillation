import Std

namespace FiniteObservedBisim

abbrev Pair := Nat × Nat
abbrev Relation := List Pair
abbrev Test := Relation → Pair → Bool

def Sub (r s : Relation) : Prop := ∀ p ∈ r, p ∈ s
def Monotone (check : Test) : Prop :=
  ∀ r s, Sub r s → ∀ p, check r p = true → check s p = true

def prune (check : Test) (r : Relation) : Relation := r.filter (check r)

def iterate (check : Test) (r : Relation) : Nat → Relation
  | 0 => r
  | n+1 => prune check (iterate check r n)

def stable (check : Test) (r : Relation) : Prop := prune check r = r

def solve (check : Test) (r : Relation) : Relation := iterate check r (r.length+1)

theorem prune_subset (check : Test) (r : Relation) : Sub (prune check r) r :=
  fun p h => (List.mem_filter.mp h).1

theorem iterate_subset (check : Test) (r : Relation) (n : Nat) :
    Sub (iterate check r n) r := by
  induction n with
  | zero => exact fun _ h => h
  | succ n ih => exact fun p h => ih p (prune_subset _ _ p h)

theorem stable_iff (check : Test) (r : Relation) :
    stable check r ↔ ∀ p ∈ r, check r p = true :=
  List.filter_eq_self

theorem prune_shortens_unless_fixed (check : Test) (r : Relation)
    (h : ¬ stable check r) : (prune check r).length < r.length := by
  have hl := (List.filter_sublist (p := check r) (l := r)).length_le
  have hn : (prune check r).length ≠ r.length := fun he =>
    h ((stable_iff _ _).mpr (List.length_filter_eq_length_iff.mp he))
  exact Nat.lt_of_le_of_ne hl hn

theorem iterate_succ_start (check : Test) (r : Relation) (n : Nat) :
    iterate check r (n+1) = iterate check (prune check r) n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (prune check) ih

theorem stable_persists (check : Test) (r : Relation)
    (h : stable check r) (n : Nat) : iterate check r n = r := by
  induction n with
  | zero => rfl
  | succ n ih => simpa only [iterate,ih] using h

theorem length_bound_stability (check : Test) (r : Relation) (n : Nat)
    (h : r.length < n) : stable check (iterate check r n) := by
  induction n generalizing r with
  | zero => omega
  | succ n ih =>
      by_cases hs : stable check r
      · simpa only [stable_persists _ _ hs] using hs
      · rw [iterate_succ_start]
        exact ih _ (by have ht := prune_shortens_unless_fixed _ _ hs; omega)

theorem greatest_stable (check : Test) (r candidate : Relation) (n : Nat)
    (hm : Monotone check) (hs : stable check candidate) (hsub : Sub candidate r) :
    Sub candidate (iterate check r n) := by
  induction n with
  | zero => exact hsub
  | succ n ih =>
      intro p hp
      exact List.mem_filter.mpr ⟨ih _ hp, hm _ _ ih _ ((stable_iff _ _).mp hs p hp)⟩

theorem solve_exact (check : Test) (r : Relation) (hm : Monotone check) :
    stable check (solve check r) ∧ Sub (solve check r) r ∧
      ∀ c, stable check c → Sub c r → Sub c (solve check r) :=
  ⟨length_bound_stability _ _ _ (by omega),iterate_subset _ _ _,
    fun c hs hsub => greatest_stable _ _ _ _ hm hs hsub⟩

structure Protected where
  legalEffect : Nat
  evidence : List Nat
  refusal : Nat
  visibleOrigin : Option (Nat × Nat)
  deriving DecidableEq, Repr

structure Edge where
  src : Nat
  action : Nat
  dst : Nat
  deriving DecidableEq, Repr

structure System where
  states : List Nat
  observe : Nat → Protected
  permits : Nat → List Nat
  rawOrigin : Nat → Nat × Nat
  edges : List Edge

def initial (left right : List Nat) : Relation :=
  left.flatMap (fun p => right.map fun q => (p,q))

theorem mem_initial (left right : List Nat) (p : Pair) :
    p ∈ initial left right ↔ p.1 ∈ left ∧ p.2 ∈ right := by
  rcases p with ⟨a,b⟩
  simp [initial,List.mem_flatMap,List.mem_map]

def legal (g : System) (s : Nat) : List Edge :=
  g.edges.filter fun e => e.src == s && (g.permits s).contains e.action

theorem legal_iff (g : System) (s : Nat) (e : Edge) :
    e ∈ legal g s ↔ e ∈ g.edges ∧ e.src = s ∧ e.action ∈ g.permits s := by
  simp [legal,List.mem_filter,List.contains_iff_mem,and_assoc]

def samePermits (l r : List Nat) : Bool :=
  l.all r.contains && r.all l.contains

def observedEq (a b : System) (p : Pair) : Bool :=
  decide (a.observe p.1 = b.observe p.2) &&
    samePermits (a.permits p.1) (b.permits p.2)

def edgeMatch (a b : Edge) (r : Relation) : Bool :=
  a.action == b.action && r.contains (a.dst,b.dst)

def checkBisim (a b : System) (r : Relation) (p : Pair) : Bool :=
  observedEq a b p &&
    ((legal a p.1).all fun e => (legal b p.2).any fun f => edgeMatch e f r) &&
    ((legal b p.2).all fun f => (legal a p.1).any fun e => edgeMatch e f r)

def Bisim (a b : System) (r : Relation) : Prop :=
  ∀ p ∈ r,
    observedEq a b p = true ∧
    (∀ e ∈ legal a p.1, ∃ f ∈ legal b p.2, e.action = f.action ∧ (e.dst,f.dst) ∈ r) ∧
    (∀ f ∈ legal b p.2, ∃ e ∈ legal a p.1, e.action = f.action ∧ (e.dst,f.dst) ∈ r)

theorem check_bisim_iff (a b : System) (r : Relation) (p : Pair) :
    checkBisim a b r p = true ↔
    observedEq a b p = true ∧
    (∀ e ∈ legal a p.1, ∃ f ∈ legal b p.2, e.action = f.action ∧ (e.dst,f.dst) ∈ r) ∧
    (∀ f ∈ legal b p.2, ∃ e ∈ legal a p.1, e.action = f.action ∧ (e.dst,f.dst) ∈ r) := by
  simp [checkBisim,edgeMatch,List.all_eq_true,List.any_eq_true,List.contains_iff_mem,and_assoc]

theorem check_bisim_monotone (a b : System) : Monotone (checkBisim a b) := by
  intro r s hs p h
  obtain ⟨ho,h₁,h₂⟩ := (check_bisim_iff _ _ _ _).mp h
  apply (check_bisim_iff _ _ _ _).mpr
  refine ⟨ho,?_,?_⟩
  · intro e he
    obtain ⟨f,hf,hlabel,hpair⟩ := h₁ e he
    exact ⟨f,hf,hlabel,hs _ hpair⟩
  · intro f hf
    obtain ⟨e,he,hlabel,hpair⟩ := h₂ f hf
    exact ⟨e,he,hlabel,hs _ hpair⟩

theorem stable_bisim_iff (a b : System) (r : Relation) :
    stable (checkBisim a b) r ↔ Bisim a b r := by
  rw [stable_iff]
  exact ⟨fun h p hp => (check_bisim_iff _ _ _ _).mp (h p hp),
    fun h p hp => (check_bisim_iff _ _ _ _).mpr (h p hp)⟩

def maximum (a b : System) :=
  solve (checkBisim a b) (initial a.states b.states)

theorem maximum_bisimulation (a b : System) :
    Bisim a b (maximum a b) ∧
    Sub (maximum a b) (initial a.states b.states) ∧
    ∀ c, Bisim a b c → Sub c (initial a.states b.states) → Sub c (maximum a b) := by
  obtain ⟨hstable,hsub,hmax⟩ := solve_exact (checkBisim a b) (initial a.states b.states) (check_bisim_monotone _ _)
  exact ⟨(stable_bisim_iff _ _ _).mp hstable,hsub,
    fun c h hc => hmax c ((stable_bisim_iff _ _ _).mpr h) hc⟩

theorem protected_observations_preserved (a b : System) (p : Pair)
    (hp : p ∈ maximum a b) :
    a.observe p.1 = b.observe p.2 ∧
    (∀ i, i ∈ a.permits p.1 ↔ i ∈ b.permits p.2) := by
  have h := ((maximum_bisimulation a b).1 p hp).1
  obtain ⟨he,hperm⟩ : a.observe p.1 = b.observe p.2 ∧ samePermits (a.permits p.1) (b.permits p.2) = true := by
    simpa [observedEq] using h
  have h₁ : (∀ i ∈ a.permits p.1, i ∈ b.permits p.2) ∧
      (∀ i ∈ b.permits p.2, i ∈ a.permits p.1) := by
    simpa [samePermits,List.all_eq_true,List.contains_iff_mem] using hperm
  exact ⟨he,fun i => ⟨h₁.1 i,h₁.2 i⟩⟩

theorem exposed_successor_distinction (a b : System) (p : Pair) (e : Edge)
    (he : e ∈ legal a p.1)
    (hn : ∀ f ∈ legal b p.2, e.action = f.action →
      a.observe e.dst ≠ b.observe f.dst) : p ∉ maximum a b := by
  intro hp
  obtain ⟨f,hf,hact,hpair⟩ := ((maximum_bisimulation a b).1 p hp).2.1 e he
  exact hn f hf hact (protected_observations_preserved _ _ _ hpair).1

inductive Walk (g : System) : Nat → List Nat → Prop where
  | nil (s) : Walk g s []
  | cons (s : Nat) (e : Edge) (w : List Nat) (h : e ∈ legal g s)
      (next : Walk g e.dst w) : Walk g s (e.action :: w)

theorem related_walks (a b : System) (r : Relation) (hr : Bisim a b r)
    (p q : Nat) (hp : (p,q) ∈ r) (xs : List Nat) :
    Walk a p xs ↔ Walk b q xs := by
  induction xs generalizing p q with
  | nil => exact ⟨fun _ => Walk.nil _,fun _ => Walk.nil _⟩
  | cons x xs ih =>
      constructor
      · intro hw
        cases hw with
        | cons s e w hm hn =>
            obtain ⟨f,hf,he,hpair⟩ := (hr _ hp).2.1 e hm
            rw [he]
            exact Walk.cons _ f _ hf ((ih _ _ hpair).mp hn)
      · intro hw
        cases hw with
        | cons s f w hm hn =>
            obtain ⟨e,he,hl,hpair⟩ := (hr _ hp).2.2 f hm
            rw [← hl]
            exact Walk.cons _ e _ he ((ih _ _ hpair).mpr hn)

def demo (tag version : Nat) (exposed : Bool) (effect : Nat) : System :=
  ⟨[0],fun _ => ⟨effect,[],0,if exposed then some (tag,version) else none⟩,
    fun _ => [1],fun _ => (tag,version),[⟨0,1,0⟩]⟩

theorem hidden_origin_mergeable :
    (0,0) ∈ maximum (demo 1 1 false 0) (demo 2 7 false 0) := by decide

theorem protected_origin_distinguishes :
    (0,0) ∉ maximum (demo 1 1 true 0) (demo 2 7 true 0) := by decide

theorem same_walks_different_effect :
    (∀ xs, Walk (demo 1 1 false 0) 0 xs ↔ Walk (demo 1 1 false 1) 0 xs) ∧
    (0,0) ∉ maximum (demo 1 1 false 0) (demo 1 1 false 1) := by
  constructor
  · intro xs
    induction xs with
    | nil => exact ⟨fun _ => Walk.nil _,fun _ => Walk.nil _⟩
    | cons x xs ih =>
      constructor <;> intro h <;> cases h with
      | cons s e w hm hn =>
        have he : e = ⟨0,1,0⟩ := by
          have hm' := (legal_iff _ _ _).mp hm
          simpa [demo] using hm'.1
        subst e
        first
        | exact Walk.cons _ _ _ (by decide) (ih.mp hn)
        | exact Walk.cons _ _ _ (by decide) (ih.mpr hn)
  · decide

end FiniteObservedBisim
