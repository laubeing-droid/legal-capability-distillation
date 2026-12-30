import Regression
import Kernel17

namespace Costs17
open Interpreter

variable {X I O K : Type} [DecidableEq I] [DecidableEq O]
variable (f : Finite.Data X I O K)

-- A policy's complete test tree, before List.all short-circuiting.
-- The archive has a separate, generally larger branching factor.
def archive (s : List X) :=
  if Finite.valid f s then [] else Journeys.moves f s

def policy (π : Repair.Controller X I) (s : List X) :=
  (π s).toList

def trial (π : Repair.Controller X I) (s : List X) :=
  (policy π s).filter (fun i => decide (i ∈ Journeys.moves f s))

private theorem upper {α : Type} (l : List α) (g : α → Nat) (m : Nat)
    (h : ∀ u, g u ≤ m) : (l.map g).sum ≤ l.length*m := by
  induction l with
  | nil => simp
  | cons u l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (l.length*m)]
    exact Nat.add_le_add (h u) ih

-- A padded full legality scan, even at a stop. An empty env still has
-- a lookup. No successful leaf is required to incur this expense.
def here (s : List X) :=
  1 + s.length + (f.registers.map fun i =>
    1 + s.length + Posterior.scanned f s i).sum

def localCap (p fan m : Nat) := 1 + m + p*(1 + m + m*fan)

omit [DecidableEq I] [DecidableEq O] in
theorem scan (fan : Nat) (branch : ∀ x i, (f.env x i).length ≤ fan)
    (s : List X) (m : Nat) (h : s.length ≤ m) :
    here f s ≤ localCap f.registers.length fan m := by
  refine Nat.add_le_add (Nat.add_le_add_left h 1) (upper _ _ _ ?_)
  intro i
  refine Nat.add_le_add (Nat.add_le_add_left h 1) ?_
  exact Nat.le_trans (upper s (fun x => (f.env x i).length) fan (fun x => branch x i)) (Nat.mul_le_mul_right _ h)

-- Each archive edge pays for every inspected posterior alternative.
-- weights=false counts only entries (including all failed calls).
def ledger (plan : List X → List I) (weights : Bool) : Nat → List X → X → Nat
  | 0, s, _ => if weights then here f s else 1
  | n+1, s, x =>
    (if weights then here f s else 1) +
    ((plan s).map fun i => ((f.env x i).map fun oy =>
      (if weights then 1 + s.length + Posterior.scanned f s i else 0) +
      ledger plan weights n (Finite.advance f s i oy.1) oy.2).sum).sum

def reserve (p b fan : Nat) (weights : Bool) : Nat → Nat → Nat
  | 0, m => if weights then localCap p fan m else 1
  | n+1, m =>
    (if weights then localCap p fan m else 1) +
    b*(fan*((if weights then 1 + m + m*fan else 0) +
      reserve p b fan weights n (m*fan)))

theorem nodes (p b fan n m : Nat) :
    reserve p b fan false n m = Price.nodes (b*fan) n := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih => simp [reserve,Price.nodes,ih,Nat.mul_assoc]

omit [DecidableEq I] in
theorem bound (fan : Nat) (branch : ∀ x i, (f.env x i).length ≤ fan)
    (plan : List X → List I) (b : Nat) (size : ∀ s, (plan s).length ≤ b)
    (weights : Bool) (n : Nat) (s : List X) (x : X) (m : Nat) (h : s.length ≤ m) :
    ledger f plan weights n s x ≤ reserve f.registers.length b fan weights n m := by
  induction n generalizing m s x with
  | zero =>
    cases weights with
    | false => exact Nat.le_refl _
    | true => exact scan f fan branch s m h
  | succ n ih =>
    rw [ledger,reserve]
    refine Nat.add_le_add ?_ ?_
    · cases weights with
      | false => exact Nat.le_refl _
      | true => exact scan f fan branch s m h
    · refine Nat.le_trans (upper _ _ _ ?_) (Nat.mul_le_mul_right _ (size s))
      intro i
      refine Nat.le_trans (upper _ _ _ ?_) (Nat.mul_le_mul_right _ (branch x i))
      intro oy
      have z := Posterior.perStep f s i oy.1 fan branch
      have u := Nat.le_trans z.2 (Nat.mul_le_mul_right fan h)
      refine Nat.add_le_add ?_ (ih _ _ _ (Nat.le_trans z.1 u))
      cases weights with
      | false => exact Nat.le_refl _
      | true => exact Nat.add_le_add (Nat.add_le_add_left h 1) u

def projected (fan b n : Nat) (s : List X) :=
  reserve f.registers.length b fan true n s.length

def paid (fan b n : Nat) (s : List X) (x : X) (plan : List X → List I) : Prop :=
  ledger f plan false n s x ≤ Price.nodes (b*fan) n ∧
  ledger f plan true n s x ≤ projected f fan b n s

-- Charge a complete audit for every initial entry, even duplicates.
def tests (π : Repair.Controller X I) (n : Nat) :=
  (f.initial.map (ledger f (trial f π) true n f.initial)).sum

def Covered (fan n : Nat) (s : List X) (x : X) : Prop :=
  (Journeys.collect f n s x).length ≤ (max 1 (f.registers.length*fan))^n ∧
  paid f fan f.registers.length n s x (archive f) ∧
  ∀ π : Repair.Controller X I,
    paid f fan 1 n s x (policy π) ∧ paid f fan 1 n s x (trial f π) ∧
    tests f π n ≤ f.initial.length * projected f fan 1 n f.initial

theorem charge (fan : Nat) (branch : ∀ x i, (f.env x i).length ≤ fan)
    (n : Nat) (s : List X) (x : X) : Covered f fan n s x := by
  have basic (plan : List X → List I) (b : Nat) (size : ∀ s, (plan s).length ≤ b) :
      paid f fan b n s x plan := by
    have a := bound f fan branch plan b size false n s x s.length (Nat.le_refl _)
    rw [nodes] at a
    exact ⟨a,bound f fan branch plan b size true n s x s.length (Nat.le_refl _)⟩
  refine ⟨Journeys.count f fan branch n s x, basic _ _ ?_, ?_⟩
  · intro u
    unfold archive
    split
    · exact Nat.zero_le _
    · unfold Journeys.moves
      split
      · exact List.length_filter_le _ _
      · exact Nat.zero_le _
  · intro π
    have one (u : List X) : (policy π u).length ≤ 1 := by
      unfold policy
      cases π u <;> simp
    have ok (u : List X) : (trial f π u).length ≤ 1 :=
      Nat.le_trans (List.length_filter_le _ _) (one u)
    exact ⟨basic _ _ one,basic _ _ ok,upper _ _ _ (fun y =>
      bound f fan branch _ 1 ok true n f.initial y f.initial.length (Nat.le_refl _))⟩

-- One archive, one audit of a patch on every initial entry,
-- one old and one selected execution forest. A selected trace can
-- include a rollback. The choice is made once outside the recursion.
def actual (candidate chosen : Repair.Controller X I) (n : Nat) (x : X) :=
  ledger f (archive f) true n f.initial x + tests f candidate n +
  ledger f (policy (Repair.old f)) true n f.initial x +
  ledger f (policy chosen) true n f.initial x

def allot (fan n : Nat) :=
  projected f fan f.registers.length n f.initial +
  f.initial.length * projected f fan 1 n f.initial +
  projected f fan 1 n f.initial + projected f fan 1 n f.initial

theorem padded (fan n : Nat) (x : X) (h : Covered f fan n f.initial x)
    (candidate chosen : Repair.Controller X I) :
    actual f candidate chosen n x ≤ allot f fan n :=
  Nat.add_le_add (Nat.add_le_add (Nat.add_le_add h.2.1.2
    (h.2.2 candidate).2.2) (h.2.2 (Repair.old f)).1.2) (h.2.2 chosen).1.2

-- Separate rate inputs are required. None are inferred from one
-- accepted tool path or from an attention kernel's payload counter.
structure Rates where
  wordBits : Nat
  visitWork : Nat
  kernelCalls : Nat
  kernelPerCall : Nat
  assets : Nat
  review : Nat

def tariff (r : Rates) (n : Nat) :=
  (n+1)*(1+r.wordBits+r.visitWork+r.kernelCalls*r.kernelPerCall)

def gross (r : Rates) (n count : Nat) :=
  r.assets + r.review + count*tariff r n

def hold (r : Rates) (fan n : Nat) := gross r n (allot f fan n)

theorem fund (fan n : Nat) (x : X) (h : Covered f fan n f.initial x)
    (candidate chosen : Repair.Controller X I) (r : Rates)
    (prior limit : Nat) (room : prior + hold f r fan n ≤ limit) :
    prior + gross r n (actual f candidate chosen n x) ≤ limit := by
  exact Nat.le_trans (Nat.add_le_add_left
    (Nat.add_le_add_left (Nat.mul_le_mul_right (tariff r n)
      (padded f fan n x h candidate chosen)) (r.assets + r.review)) prior) room

-- Membership checks are the same as in the archive's collector.
theorem archiveStep (n : Nat) (s : List X) (x : X) :
    ledger f (archive f) false (n+1) s x =
    1 + if Finite.valid f s then 0 else
      ((Journeys.moves f s).map fun i => ((f.env x i).map fun oy =>
        ledger f (archive f) false n (Finite.advance f s i oy.1) oy.2).sum).sum := by
  rw [ledger]
  by_cases h : Finite.valid f s = true
  · simp [archive,h]
  · simp [archive,h]

end Costs17
