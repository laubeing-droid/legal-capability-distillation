import Surface
import Bounded

namespace Shadow
open Flow EndToEnd LegalAnonymizer.Spec.DistillationBound
variable {X Z I O K : Type}

-- Executable given the already materialized models, the visible coordinate
-- and the legal list. No receipt, hidden world or new oracle call is used.
def chooseAt (models : I → Surface.Model) (j : Nat) : List I → Option I
  | [] => none
  | a :: rest => some (Rate.pick (fun t i => -Surface.eval (models i) t) j a rest)

def value (c : Surface.Setup I) (index : (X → Prop) → Nat) (s : X → Prop) (i : I) :=
  Surface.eval (Surface.extract c i) (index s)

variable [DecidableEq I] (q : Job X Z I O K) (c : Surface.Setup I)
  (index : (X → Prop) → Nat) (E : Int)

noncomputable def choose (s : X → Prop) :=
  chooseAt (Surface.extract c) (index s) (menu q s)

def Close := ∀ s, Reach q s → openFor q s → ∀ i, i ∈ menu q s →
    iabs (value c index s i - score q s i) ≤ E

def Margin := ∀ s, Reach q s → openFor q s → menu q s = [] ∨
  ∃ a, a ∈ menu q s ∧ ∀ b, b ∈ menu q s → b ≠ a →
    2*E < value c index s a - value c index s b

theorem optimal (s : X → Prop) :
    match choose q c index s with
    | none => menu q s = []
    | some a => a ∈ menu q s ∧ ∀ i, i ∈ menu q s →
        value c index s i ≤ value c index s a := by
  unfold choose
  cases h : menu q s with
  | nil => rfl
  | cons a rest =>
    have m := Rate.pickBest (fun t i => -Surface.eval (Surface.extract c i) t)
      (index s) a rest
    exact ⟨m.1,fun i hi => Int.le_of_neg_le_neg (m.2 i hi)⟩

theorem stable (near : Close q c index E) (separated : Margin q c index E)
    (s : X → Prop) (hs : Reach q s) :
    choose q c index s = select q s := by
  have old := selection q s
  cases h : select q s with
  | none =>
    rw [h] at old
    have empty : menu q s = [] := old
    rw [choose,empty,chooseAt]
  | some a =>
    rw [h] at old
    have ha : a ∈ menu q s := old.1
    have active := ((offered q s a).mp ha).1
    rcases separated s hs active with empty | ⟨b,hb,gap⟩
    · simp [empty] at ha
    have bound := near s hs active b hb
    have nn := Int.le_trans (iabs_nonneg _) bound
    have eq : a = b := by
      by_cases e : a = b
      · exact e
      have p := gap a ha e
      have u := (iabs_le_iff _ _).mp (near s hs active a ha)
      have v := (iabs_le_iff _ _).mp bound
      have low := old.2 b hb
      omega
    have now := optimal q c index s
    cases k : choose q c index s with
    | none =>
      rw [k] at now
      have empty : menu q s = [] := now
      simp [empty] at ha
    | some i =>
      rw [k] at now
      by_cases e : i = b
      · exact congrArg some (e.trans eq.symm)
      have p := gap i now.1 e
      have low := now.2 b hb
      omega

-- Identical transition support, fees, visible posterior updates and fuel.
-- Only the selector changes. The hidden witness remains proof-only.
inductive Route : Nat → (X → Prop) → X → History I O X → (X → Prop) → X → Prop where
  | stop {n s x} : n = 0 ∨ choose q c index s = none → Route n s x [] s x
  | send {n s x a o y t d z} : choose q c index s = some a → q.transfer x a o y →
      Route n (next q s a o) y t d z → Route (n+1) s x ((a,o,y)::t) d z

private theorem advance {s : X → Prop} {x y : X} {a : I} {o : O}
    (hs : Reach q s) (hx : s x) (pick : select q s = some a)
    (mv : q.transfer x a o y) : Reach q (next q s a o) ∧ next q s a o y := by
  have m := selection q s
  rw [pick] at m
  have legal := ((offered q s a).mp m.1).2.2
  have hy : next q s a o y := ⟨x,hx,mv⟩
  exact ⟨.advance hs legal ⟨y,hy⟩,hy⟩

theorem paths (near : Close q c index E) (separated : Margin q c index E)
    {n : Nat} {s d : X → Prop} {x z : X} {t : History I O X}
    (hs : Reach q s) (hx : s x) :
    Route q c index n s x t d z ↔ Path q n s x t d z := by
  constructor
  · intro run
    induction run with
    | @stop n s x halt =>
      rw [stable q c index E near separated s hs] at halt
      exact .stop halt
    | @send n s x a o y t d z pick mv _ ih =>
      rw [stable q c index E near separated s hs] at pick
      obtain ⟨hnext,hy⟩ := advance q hs hx pick mv
      exact .send pick mv (ih hnext hy)
  · intro run
    induction run with
    | @stop n s x halt =>
      exact .stop (by rw [stable q c index E near separated s hs]; exact halt)
    | @send n s x a o y t d z pick mv _ ih =>
      obtain ⟨hnext,hy⟩ := advance q hs hx pick mv
      exact .send ((stable q c index E near separated s hs).trans pick) mv (ih hnext hy)

theorem treeRoutes [DecidableEq O] (near : Close q c index E)
    (separated : Margin q c index E)
    {f : Total.Format X Z I O K} {fields : Assets.Manifest}
    {u : Interfaces.Task X K} {w : Evolution.Policy X} {x : X}
    (cert : Total.Realization f fields q u w x) (hx : q.start x)
    (t : History I O X) (d : X → Prop) (z : X) :
    (∃ m, (t,m,z) ∈ Total.tree f fields q w.fuel x ∧ Finite.view m = d) ↔
      Route q c index w.fuel q.start x t d z :=
  (cert.exactTree t d z).trans
    (paths q c index E near separated (.start ⟨x,hx⟩) hx).symm

end Shadow
