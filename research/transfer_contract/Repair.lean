import Journeys

namespace Repair
open Interpreter Flow EndToEnd Interfaces Evolution Journeys
variable {X Z I O K : Type} [DecidableEq I] [DecidableEq O]

-- Issued before a candidate is tested, by the owner of this task.
structure Mandate (X I : Type) where
  scope : List X → Bool
  writable : List X → I → Bool
  radius : Nat

structure Edit (I : Type) where
  head : I
  bias : Int

variable (f : Finite.Data X I O K) (g : Mandate X I) (e : Edit I)

def mutableAt (s : List X) :=
  g.scope s && g.writable s e.head && !(f.keep s e.head) &&
    decide (e.bias.natAbs ≤ g.radius)

def changed (s : List X) (i : I) : Int :=
  let old := Program.read (output (Finite.machine f) s i)
  if mutableAt f g e s && decide (i = e.head) then old + e.bias else old

abbrev Controller (X I : Type) := List X → Option I
def old := action (Finite.machine f)
def patch (s : List X) : Option I :=
  if mutableAt f g e s then
    match row (Finite.machine f) s with
    | [] => none
    | i::l => some (Rate.pick (fun (_ : Unit) j => -changed f g e s j) () i l)
  else old f s

theorem frame (s : List X) (i : I) (block : g.scope s = false ∨ i ≠ e.head ∨
    g.writable s i = false ∨ f.keep s i = true ∨ g.radius < e.bias.natAbs) :
    changed f g e s i = Program.read (output (Finite.machine f) s i) := by
  unfold changed
  dsimp only
  split
  · rename_i hit
    simp only [mutableAt,Bool.and_eq_true,Bool.not_eq_true',decide_eq_true_eq] at hit
    obtain ⟨⟨⟨⟨go,auth⟩,clear⟩,small⟩,rfl⟩ := hit
    simp [go,auth,clear,Nat.not_lt.mpr small] at block
  · rfl

theorem localOnly (s : List X) (no : mutableAt f g e s = false) :
    patch f g e s = old f s := by simp [patch,no]

-- Offline universal check. No call here executes a live operation.
def test (π : Controller X I) : Nat → List X → X → Bool
  | 0, s, _ => Finite.valid f s
  | n+1, s, x =>
    match π s with
    | none => Finite.valid f s
    | some i => decide (i ∈ moves f s) && !(f.env x i).isEmpty &&
        (f.env x i).all fun oy => test π n (Finite.advance f s i oy.1) oy.2

def traces (π : Controller X I) : Nat → List X → X → List (History I O X × List X × X)
  | 0, s, x => [([],s,x)]
  | n+1, s, x =>
    match π s with
    | none => [([],s,x)]
    | some i => (f.env x i).flatMap fun oy =>
        (traces π n (Finite.advance f s i oy.1) oy.2).map fun tail => ((i,oy.1,oy.2)::tail.1,tail.2)

theorem baseline (n : Nat) (s : List X) (x : X) :
    traces f (old f) n s x = walk (Finite.machine f) f.env n s x := by
  induction n generalizing s x with
  | zero => rfl
  | succ n ih =>
    rw [traces,walk]
    unfold old at ih ⊢
    cases a : action (Finite.machine f) s with
    | none => rfl
    | some i => simp only [ih] <;> rfl

def decideEdit (approval : Bool) (n : Nat) :=
  approval && !f.initial.isEmpty && f.initial.all (test f (patch f g e) n f.initial)

def released (approval : Bool) (n : Nat) :=
  if decideEdit f g e approval n then patch f g e else old f

theorem rollback (approval : Bool) (n : Nat) (denied : decideEdit f g e approval n = false) :
    released f g e approval n = old f := by simp [released,denied]

theorem veto (n : Nat) : released f g e false n = old f :=
  rollback f g e false n rfl

theorem feasible (π : Controller X I) (n : Nat) (s : List X) (x : X)
    (ok : test f π n s x = true) :
    (∃ r, r ∈ traces f π n s x) ∧
    ∀ r ∈ traces f π n s x, r ∈ collect f n s x := by
  induction n generalizing s x with
  | zero =>
    change Finite.valid f s = true at ok
    simp [traces,collect,ok]
  | succ n ih =>
    rw [test] at ok
    rw [traces,collect]
    cases sel : π s with
    | none =>
      rw [sel] at ok
      change Finite.valid f s = true at ok
      simp [ok]
    | some i =>
      rw [sel] at ok
      simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true',List.all_eq_true] at ok
      obtain ⟨⟨legal,nonempty⟩,sons⟩ := ok
      have no : Finite.valid f s ≠ true := by
        intro h
        simp [moves,Finite.machine,h] at legal
      rw [if_neg no]
      constructor
      · obtain ⟨y,mem⟩ : ∃ y, y ∈ f.env x i := by
          cases eq : f.env x i with
          | nil => simp [eq] at nonempty
          | cons y l => exact ⟨y,by simp⟩
        obtain ⟨u,hu⟩ := (ih _ _ (sons y mem)).1
        exact ⟨_,List.mem_flatMap.mpr ⟨y,mem,List.mem_map.mpr ⟨u,hu,rfl⟩⟩⟩
      · intro r m
        obtain ⟨y,my,v⟩ := List.mem_flatMap.mp m
        obtain ⟨u,mu,rfl⟩ := List.mem_map.mp v
        exact List.mem_flatMap.mpr ⟨i,legal,List.mem_flatMap.mpr ⟨y,my,
          List.mem_map.mpr ⟨u,(ih _ _ (sons y my)).2 u mu,rfl⟩⟩⟩

end Repair
