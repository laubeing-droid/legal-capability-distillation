import FieldGate

namespace ValueCeiling
open Frontier17 LawfulTree RiskValue
open Inquiry15 (total)

def rows (c : Case) := (groups c).flatten

def same (ks : List Nat) (v w : World) := ∀ k ∈ ks, v k = w k

theorem unseen (a : Terms) (n : Nat) (p : Plan) (h : Safe a n p)
    (v w : World) (eq : same (keys a) v w) : run v p = run w p := by
  apply readOnly
  intro e m
  obtain ⟨g,u,b⟩ := (LawfulTree.replay a n p h w).2.2.2 e m
  exact (eq e.1 (List.mem_filter.mpr ⟨g,decide_eq_true u⟩)).trans b

-- The terminal command and its consequences are unchanged. Releasing
-- the time and money spent on questions can only relax this gate.
theorem terminalGate (c : Case) (p : Plan) (w : World) (h : gate c p w = true) :
    gate c (.finish (run w p).1) w = true := by
  simp only [gate,Choice20.within,run,bill,Nat.sub_zero,Nat.add_zero,Bool.and_eq_true,
    decide_eq_true_eq] at h ⊢
  exact ⟨⟨⟨h.1.1.1,⟨Nat.le_trans (Nat.le_add_right _ _) h.1.1.2.1,
    Nat.le_trans (Nat.le_add_right _ _) h.1.1.2.2⟩⟩,
    ⟨⟨⟨h.1.2.1.1.1, h.1.2.1.1.2.1, Nat.le_trans h.1.2.1.1.2.2.1 (Nat.sub_le _ _),
    Nat.le_trans h.1.2.1.1.2.2.2 (Nat.sub_le _ _)⟩,h.1.2.1.2⟩,h.1.2.2⟩⟩,h.2⟩

def eligible (c : Case) (xs : List World) :=
  c.terms.ids.filter fun i => xs.all (gate c (.finish i))

def high (f : Nat → Rat) (a : Nat) : List Nat → Rat
  | [] => f a
  | i::is => max (f i) (high f a is)

private theorem highBound (f : Nat → Rat) (a i : Nat) (is' : List Nat) (h : i ∈ is') :
    f i ≤ high f a is' := by
  induction is' with
  | nil => contradiction
  | cons j js ih =>
    rw [high,Rat.max_def]
    rcases List.mem_cons.mp h with h|h
    · subst i; split <;> grind
    · have := ih h; split <;> grind

def side (k : Nat) (b : Bool) (xs : List World) := xs.filter fun w => w k == b

private theorem splitTotal (k : Nat) (ws : List World) (f : World → Rat) :
    total ws f = total (side k true ws) f + total (side k false ws) f := by
  induction ws with
  | nil => simp [side,total]; decide +kernel
  | cons w ws ih =>
    simp [side] at ih
    unfold side
    cases h : w k <;> simp [total,h] <;> grind

-- Split both the scored group and the whole legality population.
-- A missing scored branch stops immediately. The leaf maximizes a
-- single fixed command's aggregate receipts, never row-wise winners.
def splitMax (c : Case) (base : Nat) : List Nat → List World → List World → Rat
  | _, [], _ => 0
  | [], w::ws, xs =>
    high (fun i => total (w::ws) (income c i)) base (eligible c xs)
  | k::ks, w::ws, xs =>
    splitMax c base ks (side k true (w::ws)) (side k true xs) +
    splitMax c base ks (side k false (w::ws)) (side k false xs)

def ceiling (c : Case) (base : Nat) (ws : List World) :=
  splitMax c base (keys c.terms) ws (rows c)

private theorem equalSum (ws : List World) (f g : World → Rat)
    (h : ∀ w ∈ ws, f w = g w) : total ws f = total ws g := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [total,total,h w List.mem_cons_self,ih (fun v m => h v (List.mem_cons_of_mem _ m))]

private theorem classes (c : Case) (base : Nat) (p : Plan) (ks : List Nat)
    (ws xs : List World) (sub : ws ⊆ xs)
    (ok : ∀ v ∈ xs, (run v p).1 ∈ c.terms.ids ∧ gate c p v = true)
    (eq : ∀ v ∈ xs, ∀ w ∈ xs, same ks v w → run v p = run w p) :
    total ws (fun w => income c (run w p).1 w) ≤ splitMax c base ks ws xs := by
  induction ks generalizing ws xs with
  | nil =>
    cases ws with
    | nil => exact Rat.le_refl
    | cons w ws =>
      have all (v) (m : v ∈ xs) := eq v m w (sub List.mem_cons_self) (by simp [same])
      have legal : (run w p).1 ∈ eligible c xs := by
        refine List.mem_filter.mpr ⟨(ok w (sub List.mem_cons_self)).1,List.all_eq_true.mpr ?_⟩
        intro v m
        rw [← all v m]
        exact terminalGate _ _ _ (ok v m).2
      have z := equalSum (w::ws) (fun v => income c (run v p).1 v)
        (income c (run w p).1) fun v m => by simp only [all v (sub m)]
      rw [z,splitMax]
      exact highBound (fun i => total (w::ws) (income c i)) base _ _ legal
  | cons k ks ih =>
    cases ws with
    | nil => exact Rat.le_refl
    | cons w ws =>
      have one (b : Bool) : total (side k b (w::ws)) (fun v => income c (run v p).1 v) ≤
          splitMax c base ks (side k b (w::ws)) (side k b xs) := by
        apply ih
        · intro v m
          obtain ⟨a,t⟩ := List.mem_filter.mp m
          exact List.mem_filter.mpr ⟨sub a,t⟩
        · intro v m
          exact ok v (List.mem_filter.mp m).1
        · intro v m z n rest
          obtain ⟨a,t⟩ := List.mem_filter.mp m
          obtain ⟨b,u⟩ := List.mem_filter.mp n
          exact eq v a z b (List.forall_mem_cons.mpr
            ⟨(beq_iff_eq.mp t).trans (beq_iff_eq.mp u).symm,rest⟩)
      rw [splitTotal k,splitMax]
      have l := one true
      have r := one false
      grind

theorem gross (c : Case) (base : Nat) (d : Nat) (p : Plan) (h : Allowed c d p)
    (ws : List World) (mem : ws ∈ groups c) :
    total ws (fun w => income c (run w p).1 w) ≤ ceiling c base ws := by
  refine classes _ _ _ _ _ _ (fun _ n => List.mem_flatten.mpr ⟨ws,mem,n⟩) ?_
    (fun v _ w _ => unseen _ _ _ h.1 v w)
  intro v m
  obtain ⟨xs,x,n⟩ := List.mem_flatten.mp m
  exact ⟨(LawfulTree.replay _ _ _ h.1 v).2.1,(h.2 xs x).2.1 v n⟩

end ValueCeiling
