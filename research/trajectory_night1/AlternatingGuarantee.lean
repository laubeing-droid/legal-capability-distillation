import FiniteObservedBisim

namespace AlternatingGuarantee
open FiniteObservedBisim

structure Move where
  action : Nat
  outcomes : List Nat
  deriving DecidableEq, Repr

structure Game where
  states : List Nat
  observation : Nat → Protected
  goal : Nat → Bool
  permitted : Nat → List Nat
  registered : Nat → List Move

def legalMoves (g : Game) (s : Nat) : List Move :=
  (g.registered s).filter fun a => (g.permitted s).contains a.action && !a.outcomes.isEmpty

def checkChoice (r : Relation) (actL actR : Move) : Bool :=
  (actL.action == actR.action) &&
    actR.outcomes.all (fun t => actL.outcomes.any fun s => r.contains (s,t))

-- Controller has some legal move; environment may choose any listed
-- outcome of that move. No legal move with zero outcomes is permitted.
def checkGame (l r : Game) (rel : Relation) (p : Pair) : Bool :=
  decide (l.observation p.1 = r.observation p.2 ∧ l.goal p.1 = r.goal p.2) &&
    (legalMoves l p.1).all (fun a => (legalMoves r p.2).any (fun b => checkChoice rel a b))

def Alternates (l r : Game) (rel : Relation) : Prop :=
  ∀ p ∈ rel, l.observation p.1 = r.observation p.2 ∧ l.goal p.1 = r.goal p.2 ∧
    ∀ a ∈ legalMoves l p.1, ∃ b ∈ legalMoves r p.2, a.action = b.action ∧
      ∀ t ∈ b.outcomes, ∃ s ∈ a.outcomes, (s,t) ∈ rel

theorem choice_iff (rel : Relation) (a b : Move) :
    checkChoice rel a b = true ↔
      a.action = b.action ∧ ∀ t ∈ b.outcomes, ∃ s ∈ a.outcomes, (s,t) ∈ rel := by
  simp [checkChoice,List.all_eq_true,List.any_eq_true]

theorem game_iff (l r : Game) (rel : Relation) (p : Pair) :
    checkGame l r rel p = true ↔ l.observation p.1 = r.observation p.2 ∧ l.goal p.1 = r.goal p.2 ∧
    ∀ a ∈ legalMoves l p.1, ∃ b ∈ legalMoves r p.2, a.action = b.action ∧
      ∀ t ∈ b.outcomes, ∃ s ∈ a.outcomes, (s,t) ∈ rel := by
  simp [checkGame,List.all_eq_true,List.any_eq_true,choice_iff,and_assoc]

theorem game_monotone (l r : Game) : Monotone (checkGame l r) := by
  intro x y hsub p h
  obtain ⟨ho,hg,hact⟩ := (game_iff _ _ _ _).mp h
  apply (game_iff _ _ _ _).mpr
  refine ⟨ho,hg,?_⟩
  intro a ha
  obtain ⟨b,hb,hlab,hresponse⟩ := hact a ha
  refine ⟨b,hb,hlab,?_⟩
  intro t ht
  obtain ⟨s,hs,hrel⟩ := hresponse t ht
  exact ⟨s,hs,hsub _ hrel⟩

theorem stable_alternating_iff (l r : Game) (rel : Relation) :
    stable (checkGame l r) rel ↔ Alternates l r rel := by
  rw [stable_iff]
  exact ⟨fun h p hp => (game_iff _ _ _ _).mp (h p hp),
    fun h p hp => (game_iff _ _ _ _).mpr (h p hp)⟩

def greatestSimulation (l r : Game) :=
  solve (checkGame l r) (initial l.states r.states)

theorem maximum_alternation (l r : Game) :
    Alternates l r (greatestSimulation l r) ∧
    ∀ R, Alternates l r R → Sub R (initial l.states r.states) → Sub R (greatestSimulation l r) := by
  obtain ⟨hs,_,hm⟩ := solve_exact (checkGame l r) (initial l.states r.states) (game_monotone _ _)
  exact ⟨(stable_alternating_iff _ _ _).mp hs,
    fun R h hsub => hm R ((stable_alternating_iff _ _ _).mpr h) hsub⟩

def wins (g : Game) : Nat → Nat → Bool
  | 0, s => g.goal s
  | n+1, s => g.goal s || (legalMoves g s).any (fun a =>
      a.outcomes.all (wins g n))

theorem win_succ_iff (g : Game) (n s : Nat) :
    wins g (n+1) s = true ↔ g.goal s = true ∨
      ∃ a ∈ legalMoves g s, ∀ t ∈ a.outcomes, wins g n t = true := by
  simp [wins,List.all_eq_true,List.any_eq_true]

theorem winning_preserved (l r : Game) (rel : Relation)
    (hrel : Alternates l r rel) (n : Nat) (p : Pair)
    (hp : p ∈ rel) (hw : wins l n p.1 = true) : wins r n p.2 = true := by
  induction n generalizing p with
  | zero =>
      change l.goal p.1 = true at hw
      exact (hrel p hp).2.1.symm.trans hw
  | succ n ih =>
      apply (win_succ_iff _ _ _).mpr
      obtain hg|⟨a,ha,hout⟩ := (win_succ_iff _ _ _).mp hw
      · exact Or.inl ((hrel p hp).2.1.symm.trans hg)
      · obtain ⟨b,hb,_,hmatch⟩ := (hrel p hp).2.2 a ha
        apply Or.inr
        refine ⟨b,hb,?_⟩
        intro t ht
        obtain ⟨s,hs,hpair⟩ := hmatch t ht
        exact ih _ hpair (hout _ hs)

theorem greatest_guarantee (l r : Game) (n : Nat) (p : Pair)
    (hp : p ∈ greatestSimulation l r)
    (hw : wins l n p.1 = true) : wins r n p.2 = true :=
  winning_preserved l r _ (maximum_alternation l r).1 n p hp hw

theorem both_directions_keep_guarantee (l r : Game) (n : Nat) (p q : Nat)
    (h₁ : (p,q) ∈ greatestSimulation l r) (h₂ : (q,p) ∈ greatestSimulation r l) :
    wins l n p = true ↔ wins r n q = true :=
  ⟨greatest_guarantee _ _ _ _ h₁,greatest_guarantee _ _ _ _ h₂⟩

def demo (bundled : Bool) : Game :=
  ⟨[0,1,2],fun s => ⟨s,[],0,none⟩,fun s => s == 1,
    fun s => if s = 0 then [7] else [],
    fun s => if s = 0 then
      if bundled then [⟨7,[1,2]⟩] else [⟨7,[1]⟩,⟨7,[2]⟩]
      else []⟩

def flattened (g : Game) (s : Nat) : List (Nat × Nat) :=
  (legalMoves g s).flatMap (fun a => a.outcomes.map fun t => (a.action,t))

theorem same_flattened_relation_different_guarantee :
    flattened (demo true) 0 = flattened (demo false) 0 ∧
    flattened (demo true) 1 = flattened (demo false) 1 ∧
    flattened (demo true) 2 = flattened (demo false) 2 ∧
    wins (demo false) 1 0 = true ∧ wins (demo true) 1 0 = false ∧
    (0,0) ∉ greatestSimulation (demo false) (demo true) := by decide

end AlternatingGuarantee
