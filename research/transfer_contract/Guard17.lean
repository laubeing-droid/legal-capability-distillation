import Regression

namespace Guard17
open Repair Regression
variable {X I O K : Type} [DecidableEq I] [DecidableEq O]

structure Board (X I : Type) where
  fixed : Panel.Stamp
  mandate : Mandate X I
  primary : Nat
  metrics : List Nat
  items : Nat → List (List X × List (Option I))
  allowance : Nat

structure Receipt (I : Type) where
  stamp : Panel.Stamp
  active : Bool
  signed : Bool
  head : I
  bias : Int
  toll : Nat

variable (f : Finite.Data X I O K) (b : Board X I) (e : Edit I) (receipt : Receipt I)

def losses (π : Controller X I) (j : Nat) :=
  ((b.items j).filter (fun pair => decide (π pair.1 ∉ pair.2))).length

def measured (which : Bool) :=
  losses b (if which then patch f b.mandate e else old f)

def ok := Panel.renew b.fixed receipt.stamp receipt.active && receipt.signed &&
  decide (receipt.head = e.head ∧ receipt.bias = e.bias) &&
  decide (b.primary ∈ b.metrics ∧ b.metrics.Nodup) &&
  b.metrics.all (fun j => !(b.items j).isEmpty)

def review : Review :=
  { tests := b.metrics
    loss := ⟨measured f b e,measured f b e,measured f b e,b.primary,
      fun _ _ => ⟨Nat.le_refl _,Nat.le_refl _⟩⟩
    signed := ok b e receipt
    room := b.allowance
    toll := receipt.toll }

def adopt (n : Nat) := accepts f b.mandate e (review f b e receipt) n
def result (n : Nat) := released f b.mandate e (pass (review f b e receipt)) n

theorem denied (n : Nat) (h : adopt f b e receipt n = false) :
    result f b e receipt n = old f := rollback f b.mandate e _ _ h

theorem accepted (n : Nat) (yes : adopt f b e receipt n = true) :
    receipt.stamp = b.fixed ∧ receipt.active = true ∧ receipt.signed = true ∧
    receipt.head = e.head ∧ receipt.bias = e.bias ∧ receipt.toll ≤ b.allowance ∧
    b.primary ∈ b.metrics ∧ b.metrics.Nodup ∧
    losses b (result f b e receipt n) b.primary < losses b (old f) b.primary ∧
    ∀ j ∈ b.metrics, (b.items j).isEmpty = false ∧
      losses b (result f b e receipt n) j ≤ losses b (old f) j := by
  have passed := audit f b.mandate e (review f b e receipt) n yes
  have valid : ok b e receipt = true := passed.1
  simp only [ok,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.not_eq_true'] at valid
  obtain ⟨⟨⟨⟨renew,sign⟩,same⟩,sets⟩,all⟩ := valid
  obtain ⟨stamp,live⟩ := Panel.fresh.mp renew
  have replace : result f b e receipt n = patch f b.mandate e := by
    unfold result released
    exact if_pos yes
  rw [replace]
  exact ⟨stamp,live,sign,same.1,same.2,passed.2.1,sets.1,sets.2,passed.2.2.1,
    fun j m => ⟨all j m,passed.2.2.2 j m⟩⟩

theorem changedOnHoldout (n : Nat) (yes : adopt f b e receipt n = true) :
    ∃ r ∈ b.items b.primary, result f b e receipt n r.1 ≠ old f r.1 := by
  have strict := (accepted f b e receipt n yes).2.2.2.2.2.2.2.2.1
  apply Classical.byContradiction
  intro no
  have eq : ∀ l : List (List X × List (Option I)), (∀ r ∈ l, r ∈ b.items b.primary) →
      l.filter (fun r => decide (result f b e receipt n r.1 ∉ r.2)) =
      l.filter (fun r => decide (old f r.1 ∉ r.2)) := by
    intro l
    induction l with
    | nil => intro _; rfl
    | cons r l ih =>
      intro sub
      have same : result f b e receipt n r.1 = old f r.1 :=
        Classical.byContradiction (fun h => no ⟨r,sub r List.mem_cons_self,h⟩)
      rw [List.filter_cons,List.filter_cons,same,ih (fun v m => sub v (List.mem_cons_of_mem _ m))]
  unfold losses at strict
  rw [eq _ (fun _ h => h)] at strict
  exact (Nat.lt_irrefl _) strict

end Guard17
