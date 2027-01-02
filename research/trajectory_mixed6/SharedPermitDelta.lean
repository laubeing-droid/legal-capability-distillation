import LivePermit
import Std

namespace SharedPermitDelta

inductive Side where | left | right
  deriving DecidableEq

structure Action where
  side : Side
  time : Nat
  id : Nat
  permit : LivePermit.Permit
  writes : List (Nat × Nat)
  retryCost : Nat

structure Scope where
  protectLeft : List Nat
  protectRight : List Nat
  permitLeft : List Nat
  permitRight : List Nat

def protect (sc : Scope) (k : Nat) : Prop :=
  k ∈ sc.protectLeft ∨ k ∈ sc.protectRight

def permit (sc : Scope) (k : Nat) : Prop :=
  k ∈ sc.permitLeft ∧ k ∈ sc.permitRight

def localReady (sc : Scope) (book : LivePermit.Authority) (s : LivePermit.State)
    (a : Action) : Prop :=
  s.now ≤ a.time ∧
    LivePermit.ready book {s with now := a.time} a.id a.permit ∧
    a.permit.action = a.writes.map Prod.fst ∧
    ∀ w ∈ a.writes, permit sc w.1 ∧ ¬ protect sc w.1

def commit (book : LivePermit.Authority) (s : LivePermit.State) (a : Action) : LivePermit.State :=
  LivePermit.step book {s with now := a.time} (.commit a.id a.permit)

def branchValid (sc : Scope) (book : LivePermit.Authority) (s : LivePermit.State) :
    List Action → Prop
  | [] => True
  | a::as => localReady sc book s a ∧ branchValid sc book (commit book s a) as

def branchRun (book : LivePermit.Authority) (s : LivePermit.State) : List Action → LivePermit.State
  | [] => s
  | a::as => branchRun book (commit book s a) as

def select (side : Side) (xs : List Action) : List Action :=
  xs.filter (fun a => decide (a.side = side))

def totalRepair (xs : List Action) : Nat :=
  (xs.map Action.retryCost).sum

def chronological (t : Nat) : List Action → Prop
  | [] => True
  | a::as => t ≤ a.time ∧ chronological a.time as

def edit (s : Nat → Nat) (w : Nat × Nat) : Nat → Nat :=
  fun k => if k = w.1 then w.2 else s k

def writeAll (s : Nat → Nat) : List (Nat×Nat) → Nat → Nat
  | [] => s
  | w::ws => writeAll (edit s w) ws

structure Joint where
  left : LivePermit.State
  right : LivePermit.State
  remaining : Nat
  now : Nat
  mem : Nat → Nat

structure Books where
  left : LivePermit.Authority
  right : LivePermit.Authority

def branchState (s : Joint) : Side → LivePermit.State
  | .left => s.left
  | .right => s.right

def branchBook (b : Books) : Side → LivePermit.Authority
  | .left => b.left
  | .right => b.right

def ready (sc : Scope) (b : Books) (s : Joint) (a : Action) : Prop :=
  s.now ≤ a.time ∧ a.retryCost ≤ s.remaining ∧
  localReady sc (branchBook b a.side) (branchState s a.side) a

def step (b : Books) (s : Joint) (a : Action) : Joint :=
  let localState := commit (branchBook b a.side) (branchState s a.side) a
  let common : Joint := {s with remaining := s.remaining-a.retryCost, now := a.time, mem := writeAll s.mem a.writes}
  match a.side with
  | .left => {common with left := localState}
  | .right => {common with right := localState}

def valid (sc : Scope) (b : Books) (s : Joint) : List Action → Prop
  | [] => True
  | a::as => ready sc b s a ∧ valid sc b (step b s a) as

def run (b : Books) (s : Joint) : List Action → Joint
  | [] => s
  | a::as => run b (step b s a) as

theorem authorized_exact_effects (sc : Scope) (b : Books) (s : Joint) (a : Action)
    (h : ready sc b s a) (w : Nat×Nat) (hw : w ∈ a.writes) :
    w.1 ∈ sc.permitLeft ∧ w.1 ∈ sc.permitRight ∧
    w.1 ∉ sc.protectLeft ∧ w.1 ∉ sc.protectRight ∧
    LivePermit.ready (branchBook b a.side) {branchState s a.side with now := a.time} a.id a.permit := by
  have hh := h.2.2.2.2.2 w hw
  exact ⟨hh.1.1,hh.1.2,fun hp => hh.2 (.inl hp),fun hp => hh.2 (.inr hp),h.2.2.2.1⟩

theorem write_protected (mem : Nat → Nat) (ws : List (Nat×Nat)) (k : Nat)
    (h : ∀ w ∈ ws, k ≠ w.1) : writeAll mem ws k = mem k := by
  induction ws generalizing mem with
  | nil => rfl
  | cons w ws ih =>
      have h1 := h w (by simp)
      have h2 : ∀ p ∈ ws, k ≠ p.1 := fun p hp => h p (by simp [hp])
      simp only [writeAll, ih _ h2, edit, if_neg h1]

theorem step_protected (sc : Scope) (b : Books) (s : Joint) (a : Action) (k : Nat)
    (h : ready sc b s a) (hp : protect sc k) :
    (step b s a).mem k = s.mem k := by
  have hd : ∀ w ∈ a.writes, k ≠ w.1 := by
    intro w hw eq
    have hi := h.2.2.2.2.2 w hw
    exact hi.2 (eq ▸ hp)
  cases hs : a.side <;> simp [step,hs,write_protected _ _ _ hd]

theorem whole_protected (sc : Scope) (b : Books) (s : Joint) (xs : List Action) (k : Nat)
    (h : valid sc b s xs) (hp : protect sc k) :
    (run b s xs).mem k = s.mem k := by
  induction xs generalizing s with
  | nil => rfl
  | cons a as ih =>
      exact (ih _ h.2).trans (step_protected sc b s a k h.1 hp)

theorem joint_budget_exact (sc : Scope) (b : Books) (s : Joint) (xs : List Action)
    (h : valid sc b s xs) :
    (run b s xs).remaining + totalRepair xs = s.remaining := by
  induction xs generalizing s with
  | nil => simp [run,totalRepair]
  | cons a as ih =>
      have hh := ih (step b s a) h.2
      have hb := h.1.2.1
      have he : (step b s a).remaining = s.remaining-a.retryCost := by
        cases hs : a.side <;> simp [step,hs]
      simp only [run,totalRepair,List.map_cons,List.sum_cons] at *
      rw [he] at hh
      omega

theorem shared_budget_no_refill (sc : Scope) (b : Books) (s : Joint) (xs : List Action)
    (h : valid sc b s xs) :
    totalRepair xs ≤ s.remaining := by
  have hh := joint_budget_exact sc b s xs h
  omega

theorem select_cons_self (a : Action) (as : List Action) (side : Side)
    (h : a.side = side) : select side (a::as) = a :: select side as := by
  simp [select,h]

theorem select_cons_other (a : Action) (as : List Action) (side : Side)
    (h : a.side ≠ side) : select side (a::as) = select side as := by
  simp [select,h]

theorem repair_split (xs : List Action) :
    totalRepair xs = totalRepair (select .left xs) + totalRepair (select .right xs) := by
  induction xs with
  | nil => rfl
  | cons a as ih =>
      cases hs : a.side <;> simp [select,totalRepair,hs] at * <;> omega

theorem branch_runs_exact (b : Books) (s : Joint) (xs : List Action) :
    (run b s xs).left = branchRun b.left s.left (select .left xs) ∧
    (run b s xs).right = branchRun b.right s.right (select .right xs) := by
  induction xs generalizing s with
  | nil => simp [run,branchRun,select]
  | cons a as ih =>
      have hi := ih (step b s a)
      cases hs : a.side <;>
        simpa [run,step,branchBook,branchState,select,branchRun,hs] using hi

theorem legal_interleaving_sufficient (sc : Scope) (b : Books) (s : Joint) (xs : List Action)
    (hL : branchValid sc b.left s.left (select .left xs))
    (hR : branchValid sc b.right s.right (select .right xs))
    (ht : chronological s.now xs) (hb : totalRepair xs ≤ s.remaining) :
    valid sc b s xs := by
  induction xs generalizing s with
  | nil => trivial
  | cons a as ih =>
      have hcost : a.retryCost + totalRepair as ≤ s.remaining := by
        simpa [totalRepair] using hb
      have ht' := ht.2
      have hnext : (step b s a).now = a.time := by
        cases hs : a.side <;> simp [step,hs]
      have hrem : (step b s a).remaining = s.remaining-a.retryCost := by
        cases hs : a.side <;> simp [step,hs]
      have hbudget : totalRepair as ≤ (step b s a).remaining := by rw [hrem]; omega
      have htime : chronological (step b s a).now as := by simpa [hnext] using ht'
      cases hs : a.side with
      | left =>
          have hLa : branchValid sc b.left s.left (a :: select .left as) := by
            simpa [select,hs] using hL
          have hRa : branchValid sc b.right s.right (select .right as) := by
            simpa [select,hs] using hR
          refine ⟨⟨ht.1,by omega,?_⟩,?_⟩
          · simpa [branchBook,branchState,hs] using hLa.1
          · apply ih _ _ _ htime hbudget
            · simpa [step,branchBook,branchState,hs] using hLa.2
            · simpa [step,hs] using hRa
      | right =>
          have hLa : branchValid sc b.left s.left (select .left as) := by
            simpa [select,hs] using hL
          have hRa : branchValid sc b.right s.right (a :: select .right as) := by
            simpa [select,hs] using hR
          refine ⟨⟨ht.1,by omega,?_⟩,?_⟩
          · simpa [branchBook,branchState,hs] using hRa.1
          · apply ih _ _ _ htime hbudget
            · simpa [step,hs] using hLa
            · simpa [step,branchBook,branchState,hs] using hRa.2

theorem each_branch_budget_joint (sc : Scope) (b : Books) (s : Joint) (xs : List Action)
    (h : valid sc b s xs) :
    totalRepair (select .left xs) + totalRepair (select .right xs) ≤ s.remaining := by
  rw [← repair_split]
  exact shared_budget_no_refill sc b s xs h

-- Old shared-authority counterexample specialized to same scope/time: two
-- individually live commits are NOT two independent authority states.
theorem shared_authority_conflict_reused (book : LivePermit.Authority) (s : LivePermit.State)
    (i j : Nat) (p q : LivePermit.Permit) (h1 : LivePermit.ready book s i p)
    (h2 : LivePermit.ready book s j q) :
    ¬ LivePermit.ready book (LivePermit.step book s (.commit i p)) j q := by
  exact LivePermit.contention book s i j p q h1 h2 []

instance (sc : Scope) (b : Books) (s : Joint) (a : Action) : Decidable (ready sc b s a) := by
  unfold ready localReady permit protect
  infer_instance

structure Outcome where
  st : Joint
  remainingActions : List Action

def checkedRun (sc : Scope) (b : Books) (s : Joint) : List Action → Outcome
  | [] => ⟨s,[]⟩
  | a::as => if ready sc b s a then checkedRun sc b (step b s a) as
    else ⟨s,a::as⟩

theorem checked_stops_before_invalid (sc : Scope) (b : Books) (s : Joint) (a : Action)
    (as : List Action) (h : ¬ ready sc b s a) :
    (checkedRun sc b s (a::as)).st = s ∧ (checkedRun sc b s (a::as)).remainingActions = a::as := by
  simp [checkedRun,h]

theorem legal_checked_finishes (sc : Scope) (b : Books) (s : Joint) (xs : List Action)
    (h : valid sc b s xs) :
    (checkedRun sc b s xs).st = run b s xs ∧
    (checkedRun sc b s xs).remainingActions = [] := by
  induction xs generalizing s with
  | nil => exact ⟨rfl,rfl⟩
  | cons a as ih =>
      simpa only [checkedRun,run,if_pos h.1] using ih (step b s a) h.2

theorem budget_block_is_not_reset (sc : Scope) (b : Books) (s : Joint) (a : Action)
    (as : List Action) (h : s.remaining < a.retryCost) :
    (checkedRun sc b s (a::as)).st = s := by
  apply (checked_stops_before_invalid sc b s a as ?_).1
  intro hh
  have hb := hh.2.1
  omega

end SharedPermitDelta
