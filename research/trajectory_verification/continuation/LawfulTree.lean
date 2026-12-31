import Port18
import Inquiry15
import Choice20

namespace LawfulTree
open Frontier17

structure Terms where
  ids : List Nat
  grant : List Nat
  up : List Nat
  fee : Nat → Nat
  delay : Nat → Nat

inductive Plan where
  | finish (id : Nat)
  | ask (key : Nat) (yes no : Plan)
  deriving DecidableEq, Repr

def keys (a : Terms) := a.grant.filter (fun k => decide (k ∈ a.up))

-- Structural safety includes arms with no sample in the current table.
def Safe (a : Terms) : Nat → Plan → Prop
  | _, .finish i => i ∈ a.ids
  | 0, .ask .. => False
  | n+1, .ask k y z => k ∈ a.grant ∧ k ∈ a.up ∧ Safe a n y ∧ Safe a n z

def plans (a : Terms) : Nat → List Plan
  | 0 => a.ids.map .finish
  | n+1 =>
    let tail := plans a n
    a.ids.map .finish ++ (keys a).flatMap fun k =>
      tail.flatMap fun y => tail.map fun z => .ask k y z

theorem generates (a : Terms) (n : Nat) (p : Plan) :
    p ∈ plans a n ↔ Safe a n p := by
  induction n generalizing p with
  | zero => cases p <;> simp [plans,Safe]
  | succ n ih =>
    cases p <;> simp [plans,Safe,List.mem_flatMap,keys,ih]
    grind

private theorem flatCost {X Y : Type} (xs : List X) (f : X → List Y) (m : Nat)
    (all : ∀ x, (f x).length = m) :
    (xs.flatMap f).length = xs.length * m := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [ih,all,Nat.succ_mul,Nat.add_comm]

theorem catalogSize (a : Terms) (n : Nat) :
    (plans a (n+1)).length = a.ids.length +
      (keys a).length * ((plans a n).length * (plans a n).length) := by
  simp only [plans,List.length_append,List.length_map]
  congr 1
  apply flatCost
  intro k
  apply flatCost
  simp

abbrev Log := List (Nat × Bool)

def run (w : World) : Plan → Nat × Log
  | .finish i => (i,[])
  | .ask k y z =>
    let b := w k
    let r := if b then run w y else run w z
    (r.1,(k,b)::r.2)

-- No world access except the successive certified port calls.
def execute (a : Terms) (w : World) : Plan → Option (Nat × Log)
  | .finish i => if i ∈ a.ids then some (i,[]) else none
  | .ask k y z => do
    let [b] ← Witness18.observe (Port18.direct ⟨a.grant,a.up,[k]⟩) w | none
    let r ← if b then execute a w y else execute a w z
    return (r.1,(k,b)::r.2)

theorem replay (a : Terms) (n : Nat) (p : Plan) (ok : Safe a n p) (w : World) :
    execute a w p = some (run w p) ∧ (run w p).1 ∈ a.ids ∧
    (run w p).2.length ≤ n ∧
    ∀ e ∈ (run w p).2, e.1 ∈ a.grant ∧ e.1 ∈ a.up ∧ w e.1 = e.2 := by
  induction p generalizing n with
  | finish i =>
    have hi : i ∈ a.ids := by cases n <;> exact ok
    simp [execute,run,hi]
  | ask k y z iy iz =>
    cases n with
    | zero => exact False.elim ok
    | succ n =>
      obtain ⟨g,u,h,j⟩ := ok
      have r := iy n h
      have s := iz n j
      cases b : w k <;>
        simp [execute,run,Port18.observations,g,u,b,r.1,s.1,r.2.1,s.2.1,r.2.2.1,s.2.2.1]
      · simpa using s.2.2.2
      · simpa using r.2.2.2

theorem readOnly (p : Plan) (w v : World)
    (same : ∀ e ∈ (run w p).2, v e.1 = e.2) : run v p = run w p := by
  induction p with
  | finish i => rfl
  | ask k y z iy iz =>
    have b := same (k,w k) List.mem_cons_self
    change v k = w k at b
    simp only [run,List.forall_mem_cons] at same
    simp only [run,b]
    cases h : w k <;> simp only [h,Bool.false_eq_true,↓reduceIte] at same ⊢
    · rw [iz same.2]
    · rw [iy same.2]

def bill (price : Nat → Nat) : Log → Nat
  | [] => 0
  | (k,_)::xs => price k + bill price xs

def query (a : Terms) (k : Nat) : Inquiry15.Probe World :=
  ⟨fun w => w k, fun _ => (a.fee k : Rat), fun _ => Rat.natCast_nonneg⟩

def compile (a : Terms) : Plan → Inquiry15.Tree World Nat
  | .finish i => .stop i
  | .ask k y z => .ask (query a k) (compile a y) (compile a z)

theorem payment (a : Terms) (p : Plan) (w : World) :
    Inquiry15.play w (compile a p) = ((run w p).1,(bill a.fee (run w p).2 : Rat)) := by
  induction p with
  | finish => simp [Inquiry15.play,compile,run,bill]
  | ask k y z iy iz =>
    cases h : w k <;>
      simp [Inquiry15.play,compile,run,bill,query,h,iy,iz,Rat.natCast_add]

end LawfulTree
