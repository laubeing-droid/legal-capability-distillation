import Closure19

namespace TraceA
open GroupA19 Closure19

variable {S : Type}

structure Task (S : Type) where
  spec : TrueTaskSpec19 S Nat Int
  auth : List Nat
  menu : List Nat

abbrev Log := List (Nat × Int)

structure Sample (S : Type) where
  start : S
  events : Log

structure Row (S : Type) where
  state : S
  remaining : Nat
  act : Nat
  deriving DecidableEq

variable (q : Task S)

-- Replay the observed branch. No future receipt or terminal label is an input to a rule.
def accepted : S → Log → Bool
  | s, [] => q.spec.terminalGoal s
  | s, (a,r)::xs =>
    !q.spec.terminalGoal s && decide (a ∈ q.menu) && decide (a ∈ q.auth) &&
    q.spec.stepLegal s a && decide (r ∈ q.spec.admissibleReceipts) &&
    accepted (q.spec.transition s a r) xs

theorem audited (s : S) (xs : Log) (h : accepted q s xs = true) :
    ∃ t, replayTaskLog19 q.spec q.auth s xs = some t ∧ q.spec.terminalGoal t = true ∧
      ∀ ar ∈ xs, ar.1 ∈ q.menu ∧ ar.1 ∈ q.auth ∧ ar.2 ∈ q.spec.admissibleReceipts := by
  induction xs generalizing s with
  | nil => exact ⟨s,rfl,h,by simp⟩
  | cons ar xs ih =>
    obtain ⟨a,r⟩ := ar
    simp only [accepted,Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨_,m⟩,p⟩,l⟩,b⟩,tail⟩ := h
    obtain ⟨t,e,g,all⟩ := ih _ tail
    refine ⟨t,by simp [replayTaskLog19,p,l,e],g,?_⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl | hv
    · exact ⟨m,p,b⟩
    · exact all v hv

def steps : S → Log → List (Row S)
  | _, [] => []
  | s, (a,r)::xs => ⟨s,xs.length,a⟩ :: steps (q.spec.transition s a r) xs

def mine (db : List (Sample S)) : List (Row S) :=
  (db.filter fun d => accepted q d.start d.events).flatMap fun d => steps q d.start d.events

theorem origin (db : List (Sample S)) (x : Row S) :
    x ∈ mine q db ↔ ∃ d ∈ db, accepted q d.start d.events = true ∧
      x ∈ steps q d.start d.events := by
  simp only [mine,List.mem_flatMap,List.mem_filter,and_assoc]

theorem atSplit (s : S) (pre post : Log) (a : Nat) (r : Int) (u : S)
    (h : replayTaskLog19 q.spec q.auth s pre = some u) :
    (⟨u,post.length,a⟩ : Row S) ∈ steps q s (pre ++ (a,r)::post) := by
  induction pre generalizing s with
  | nil =>
    simp only [replayTaskLog19,Option.some.injEq] at h
    subst u
    exact List.mem_cons_self
  | cons v vs ih =>
    obtain ⟨b,w⟩ := v
    rw [replayTaskLog19] at h
    split at h
    · exact List.mem_cons_of_mem _ (ih _ h)
    · contradiction

-- Least positive relation, including every occurrence, without equating witnesses.
def Supports (db : List (Sample S)) (R : Row S → Prop) : Prop :=
  ∀ d ∈ db, accepted q d.start d.events = true → ∀ x ∈ steps q d.start d.events, R x

theorem least (db : List (Sample S)) (R : Row S → Prop) :
    Supports q db R ↔ ∀ x ∈ mine q db, R x := by
  constructor
  · intro h x hx
    obtain ⟨d,hd,ok,m⟩ := (origin q db x).mp hx
    exact h d hd ok x m
  · intro h d hd ok x m
    exact h x ((origin q db x).mpr ⟨d,hd,ok,m⟩)

theorem mineSize (db : List (Sample S)) :
    (mine q db).length ≤ (db.map fun d => d.events.length).sum := by
  have size : ∀ (s : S) (xs : Log), (steps q s xs).length = xs.length := by
    intro s xs
    induction xs generalizing s with
    | nil => rfl
    | cons ar xs ih => simp [steps,ih]
  induction db with
  | nil => exact Nat.le_refl _
  | cons d db ih =>
    unfold mine at *
    by_cases h : accepted q d.start d.events = true
    · simp [size] at ih
      simp [h,size]
      exact ih
    · simp only [List.filter_cons,h,List.map_cons,List.sum_cons]
      exact Nat.le_trans ih (Nat.le_add_left _ _)

-- Identifiability relative to independently established negative constraints.
def Fits {X : Type} (pos neg model : X → Prop) : Prop :=
  (∀ x, pos x → model x) ∧ (∀ x, neg x → ¬ model x)

theorem identifiable {X : Type} (pos neg : X → Prop)
    (clean : ∀ x, pos x → ¬ neg x) (x : X) :
    (∀ u v, Fits pos neg u → Fits pos neg v → (u x ↔ v x)) ↔ pos x ∨ neg x := by
  classical
  constructor
  · intro unique
    have lo : Fits pos neg pos := ⟨fun _ h => h,fun i n p => clean i p n⟩
    have hi : Fits pos neg (fun i => ¬ neg i) := ⟨clean,fun _ n h => h n⟩
    by_cases hn : neg x
    · exact Or.inr hn
    · exact Or.inl ((unique _ _ lo hi).mpr hn)
  · intro hx u v hu hv
    rcases hx with p | n
    · exact iff_of_true (hu.1 x p) (hv.1 x p)
    · exact iff_of_false (hu.2 x n) (hv.2 x n)

-- A lucky shortcut passes observed verification but fails a different admissible receipt.
def lucky : Task Bool :=
  ⟨⟨[0,1],fun s _ => !s,fun _ a r => decide (a = 1 ∨ r = 0),id⟩,[0,1],[0,1]⟩

theorem luckyNotRobust :
    accepted lucky false [(0,0)] = true ∧
    accepted lucky false [(0,1)] = false ∧
    stepActionViable19 lucky.spec lucky.auth lucky.menu 0 false 0 = false ∧
    stepActionViable19 lucky.spec lucky.auth lucky.menu 0 false 1 = true := by decide

end TraceA
