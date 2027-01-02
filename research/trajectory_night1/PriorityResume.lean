import Std

namespace PriorityResume

/-- Full-key id, frozen configuration and deterministic tie breaker. -/
structure Config where
  version : Nat
  priority : Nat → Nat
  goal : Nat → Bool
  depth : Nat → Nat
  children : Nat → List Nat
  limit : Nat

def before (c : Config) (x y : Nat) : Bool :=
  decide (c.priority x < c.priority y ∨ c.priority x = c.priority y ∧ x ≤ y)

theorem before_total (c : Config) (x y : Nat) :
    before c x y = true ∨ before c y x = true := by
  simp only [before, decide_eq_true_eq]
  omega

theorem before_trans (c : Config) {x y z : Nat}
    (h : before c x y = true) (g : before c y z = true) : before c x z = true := by
  simp only [before, decide_eq_true_eq] at *
  omega

theorem before_refl (c : Config) (x : Nat) : before c x x = true := by
  simp [before]

def select (c : Config) (x : Nat) : List Nat → Nat
  | [] => x
  | y :: ys =>
    let t := select c y ys
    if before c x t then x else t

theorem select_member (c : Config) (x : Nat) (xs : List Nat) :
    select c x xs ∈ x :: xs := by
  induction xs generalizing x with
  | nil => simp [select]
  | cons y ys ih =>
    simp only [select]
    split
    · simp
    · exact List.mem_cons_of_mem x (ih y)

theorem select_minimum (c : Config) (x : Nat) (xs : List Nat)
    (a : Nat) (ha : a ∈ x :: xs) : before c (select c x xs) a = true := by
  induction xs generalizing x a with
  | nil =>
    have he : a = x := by simpa using ha
    subst a
    exact before_refl c x
  | cons y ys ih =>
    generalize ht : select c y ys = t
    have hm (v : Nat) (hv : v ∈ y :: ys) : before c t v = true := by
      rw [← ht]
      exact ih y v hv
    have he : select c x (y :: ys) = (if before c x t then x else t) := by simp [select,ht]
    rw [he]
    cases hxt : before c x t
    · simp only [hxt,Bool.false_eq_true, ↓reduceIte]
      rcases List.mem_cons.mp ha with rfl | h
      · rcases before_total c a t with g | g
        · simp [hxt] at g
        · exact g
      · exact hm a h
    · simp only [hxt, ↓reduceIte]
      rcases List.mem_cons.mp ha with rfl | h
      · exact before_refl c a
      · exact before_trans c hxt (hm a h)

def active (q seen : List Nat) : List Nat := q.filter (fun x => !seen.contains x)

theorem active_iff (q seen : List Nat) (a : Nat) :
    a ∈ active q seen ↔ a ∈ q ∧ a ∉ seen := by
  simp [active]

structure State where
  queue : List Nat
  visited : List Nat
  spent : Nat
  deriving DecidableEq, Repr

inductive Outcome where
  | found (x : Nat) (state : State)
  | exhausted (state : State)
  | paused (state : State)
  deriving DecidableEq, Repr

def Outcome.state : Outcome → State
  | .found _ s => s
  | .exhausted s => s
  | .paused s => s

def normalized (s : State) : State := {s with queue := active s.queue s.visited}

def advance (c : Config) (a : Nat) (q : List Nat) (s : State) : State :=
  let seen := a :: s.visited
  let next := q.erase a ++ (if c.depth a < c.limit then c.children a else [])
  {queue := active next seen, visited := seen, spent := s.spent + 1}

def run (c : Config) : Nat → State → Outcome
  | 0,s =>
    let t := normalized s
    if t.queue.isEmpty then .exhausted t else .paused t
  | k+1,s =>
    let t := normalized s
    match t.queue with
    | [] => .exhausted t
    | x :: xs =>
      let a := select c x xs
      if c.goal a then
        .found a {queue := active (t.queue.erase a) (a :: s.visited),
                  visited := a :: s.visited, spent := s.spent+1}
      else run c k (advance c a t.queue s)

def resume (c : Config) (fuel : Nat) : Outcome → Outcome
  | .paused s => run c fuel s
  | .exhausted s => .exhausted s
  | .found a s => .found a s

theorem active_idempotent (q seen : List Nat) :
    active (active q seen) seen = active q seen := by
  simp [active,List.filter_filter]

theorem normalized_idempotent (s : State) : normalized (normalized s) = normalized s := by
  cases s
  simp [normalized,active_idempotent]

theorem advance_normalized (c : Config) (a : Nat) (q : List Nat) (s : State) :
    advance c a q (normalized s) = advance c a q s := rfl

theorem run_normalized (c : Config) (n : Nat) (s : State) :
    run c n (normalized s) = run c n s := by
  cases n with
  | zero => simp [run,normalized_idempotent]
  | succ k =>
    simp only [run,normalized_idempotent,advance_normalized]
    cases h : (normalized s).queue <;> rfl

theorem run_split (c : Config) (a b : Nat) (s : State) :
    resume c b (run c a s) = run c (a+b) s := by
  induction a generalizing s with
  | zero =>
    simp only [run,Nat.zero_add]
    cases he : (normalized s).queue with
    | nil =>
      simp [he,resume]
      cases b <;> simp [run,he]
    | cons x xs =>
      simp only [he,List.isEmpty_cons,Bool.false_eq_true,↓reduceIte,resume]
      exact run_normalized c b s
  | succ a ih =>
    have h : a+1+b = (a+b)+1 := by omega
    rw [h]
    simp only [run]
    cases he : (normalized s).queue with
    | nil => simp [he,resume]
    | cons x xs =>
      simp only [he]
      split
      · rfl
      · exact ih _

/-- A paused queue contains precisely as-yet uninspected keys, and is nonempty. -/
theorem paused_nonempty_fresh (c : Config) (n : Nat) (s t : State)
    (h : run c n s = .paused t) :
    t.queue ≠ [] ∧ ∀ a ∈ t.queue, a ∉ t.visited := by
  induction n generalizing s with
  | zero =>
    simp only [run] at h
    split at h
    · cases h
    · rename_i hn
      cases h
      constructor
      · cases he : (normalized s).queue <;> simp_all
      · intro a ha
        exact ((active_iff s.queue s.visited a).mp ha).2
  | succ k ih =>
    simp only [run] at h
    cases he : (normalized s).queue with
    | nil => simp [he] at h
    | cons x xs =>
      simp only [he] at h
      split at h
      · cases h
      · exact ih _ h

theorem advance_visited (c : Config) (a : Nat) (q : List Nat) (s : State) :
    (advance c a q s).visited = a :: s.visited ∧ (advance c a q s).spent = s.spent + 1 := by
  simp [advance]

/-- One successful reconstruction is identity on the logical keys;
all missing or different recovered keys are rejected. -/
def decodeAll (decode : Nat → Option Nat) : List Nat → Option (List Nat)
  | [] => some []
  | h :: hs => do
    let a ← decode h
    let as ← decodeAll decode hs
    pure (a :: as)

theorem decode_encode (enc : Nat → Nat) (dec : Nat → Option Nat)
    (roundtrip : ∀ a, dec (enc a) = some a) (as : List Nat) :
    decodeAll dec (as.map enc) = some as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [decodeAll,roundtrip,ih]

structure Checkpoint where
  version : Nat
  state : State
  deriving DecidableEq

def checkedRestore (c : Config) (ck : Checkpoint) (dec : Nat → Option Nat)
    (handles : List Nat) (seen : List Nat) (spent : Nat) : Option State :=
  if c.version ≠ ck.version then none else
  match decodeAll dec handles with
  | none => none
  | some q =>
    let actual : State := ⟨q,seen,spent⟩
    if actual = ck.state then some actual else none

theorem restore_exact (c : Config) (ck : Checkpoint) (dec : Nat → Option Nat)
    (handles seen : List Nat) (spent : Nat) (s : State) :
    checkedRestore c ck dec handles seen spent = some s ↔
    c.version = ck.version ∧ decodeAll dec handles = some ck.state.queue ∧
    seen = ck.state.visited ∧ spent = ck.state.spent ∧ s = ck.state := by
  cases ck with
  | mk v t =>
    cases t with
    | mk q0 vs0 n0 =>
      by_cases hv : c.version = v
      · by_cases hd : decodeAll dec handles = some q0
        · simp [checkedRestore,hv,hd,eq_comm]
          grind
        · cases hdec : decodeAll dec handles <;> simp_all [checkedRestore]
      · simp [checkedRestore,hv]

theorem restore_roundtrip (c : Config) (ck : Checkpoint) (enc : Nat → Nat) (dec : Nat → Option Nat)
    (hv : c.version = ck.version) (rt : ∀ a, dec (enc a) = some a) :
    checkedRestore c ck dec (ck.state.queue.map enc) ck.state.visited ck.state.spent = some ck.state := by
  exact (restore_exact c ck dec _ _ _ _).mpr ⟨hv,decode_encode enc dec rt _,rfl,rfl,rfl⟩

theorem restored_split (c : Config) (a b : Nat) (s t u : State)
    (h : run c a s = .paused t) (ck : Checkpoint) (dec : Nat → Option Nat)
    (hs : ck.state = t) (handles seen : List Nat) (spent : Nat)
    (hr : checkedRestore c ck dec handles seen spent = some u) :
    run c b u = run c (a+b) s := by
  have he := (restore_exact c ck dec handles seen spent u).mp hr
  have ht : u = t := he.2.2.2.2.trans hs
  subst u
  have eq := run_split c a b s
  rw [h] at eq
  exact eq

end PriorityResume
