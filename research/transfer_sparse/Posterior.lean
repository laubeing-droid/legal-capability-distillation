import Requests

namespace Posterior
open Interpreter

variable {X I O K : Type} [DecidableEq O]
variable (f : Finite.Data X I O K)

-- Charge all examined candidates, including returns that fail to match.
def scanned (s : List X) (a : I) := (s.map (fun x => (f.env x a).length)).sum

theorem perStep (s : List X) (a : I) (o : O) (fan : Nat)
    (cap : ∀ x i, (f.env x i).length ≤ fan) :
    (Finite.advance f s a o).length ≤ scanned f s a ∧
      scanned f s a ≤ s.length * fan := by
  induction s with
  | nil => simp [Finite.advance,scanned]
  | cons x s ih =>
    have left := ih.1
    have right := ih.2
    unfold Finite.advance at left ⊢
    unfold scanned at left right ⊢
    simp only [List.flatMap_cons,List.length_append,List.map_cons,List.sum_cons,
      List.length_map,List.length_cons,Nat.succ_mul]
    constructor
    · exact Nat.add_le_add (List.length_filter_le _ _) left
    · rw [Nat.add_comm (s.length*fan)]
      exact Nat.add_le_add (cap x a) right

-- One selected physical route may already have an exponentially large
-- posterior list. Bound this list separately from the number of leaves.
theorem terminal [DecidableEq I] (fan : Nat) (cap : ∀ x i, (f.env x i).length ≤ fan)
    (n : Nat) (s : List X) (x : X) (t : EndToEnd.History I O X) (u : List X) (y : X)
    (hit : (t,u,y) ∈ walk (Finite.machine f) f.env n s x) :
    u.length ≤ s.length * fan^t.length := by
  induction n generalizing s x t with
  | zero =>
    simp only [walk,List.mem_singleton,Prod.mk.injEq] at hit
    obtain ⟨rfl,rfl,rfl⟩ := hit
    simp
  | succ n ih =>
    rw [walk] at hit
    cases step : action (Finite.machine f) s with
    | none =>
      rw [step] at hit
      simp only [List.mem_singleton,Prod.mk.injEq] at hit
      obtain ⟨rfl,rfl,rfl⟩ := hit
      simp
    | some a =>
      rw [step] at hit
      obtain ⟨⟨o,z⟩,_,rest⟩ := List.mem_flatMap.mp hit
      obtain ⟨⟨tail,q,v⟩,mem,eq⟩ := List.mem_map.mp rest
      simp only [Prod.mk.injEq] at eq
      obtain ⟨rfl,rfl,rfl⟩ := eq
      have h := perStep f s a o fan cap
      have b := ih (Finite.advance f s a o) z tail mem
      rw [List.length_cons,Nat.pow_succ,Nat.mul_comm (fan^tail.length),← Nat.mul_assoc]
      exact Nat.le_trans b (Nat.mul_le_mul_right _ (Nat.le_trans h.1 h.2))

-- Both latent successors expose exactly the same receipt at every step.
-- The two functions need not agree. Their images may coalesce later.
def follow (a : I) (o : O) : Nat → List X → List X
  | 0, s => s
  | n+1, s => follow a o n (Finite.advance f s a o)

theorem doubling (a : I) (o : O) (u v : X → X)
    (pair : ∀ x, f.env x a = [(o,u x),(o,v x)]) (n : Nat) (s : List X) :
    (follow f a o n s).length = s.length * 2^n := by
  have two (r : List X) : (Finite.advance f r a o).length = r.length * 2 := by
    induction r with
    | nil => rfl
    | cons x l ih =>
      unfold Finite.advance at ih ⊢
      rw [List.flatMap_cons,List.length_append,ih,List.length_cons,pair x]
      simp [Nat.succ_mul,Nat.add_comm]
  induction n generalizing s with
  | zero => simp [follow]
  | succ n ih =>
    rw [follow,ih,two,Nat.pow_succ,Nat.mul_comm (2^n),Nat.mul_assoc]

end Posterior
