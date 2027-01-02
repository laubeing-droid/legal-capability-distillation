import Init
namespace LivePermit
structure Permit where
  host : Nat
  action : List Nat
  generation : Nat
  start : Nat
  expiry : Nat
  deriving DecidableEq

structure State where
  owner : Option Nat
  generation : Nat
  now : Nat
  barred : List Nat

abbrev Authority := Nat → Option Permit
variable (book : Authority)
def ready (s : State) (id : Nat) (p : Permit) :=
  book id = some p ∧ id ∉ s.barred ∧ s.owner = some p.host ∧
  s.generation = p.generation ∧ p.start ≤ s.now ∧ s.now ≤ p.expiry

instance (s : State) (id : Nat) (p : Permit) : Decidable (ready book s id p) := by
  unfold ready; infer_instance

inductive Op
  | take (host : Nat)
  | leave (host : Nat)
  | revoke (id : Nat)
  | wait (dt : Nat)
  | commit (id : Nat) (p : Permit)

def step (s : State) : Op → State
  | .take h =>
    if s.owner = none then {s with owner := some h, generation := s.generation+1} else s
  | .leave h =>
    if s.owner = some h then {s with owner := none, generation := s.generation+1} else s
  | .revoke i => {s with barred := i::s.barred}
  | .wait d => {s with now := s.now+d}
  | .commit i p => if ready book s i p then
      {s with barred := i::s.barred, generation := s.generation+1} else s

def run (s : State) (xs : List Op) := xs.foldl (step book) s

theorem order (s : State) (e : Op) :
    let t := step book s e
    s.generation ≤ t.generation ∧ s.now ≤ t.now ∧ s.barred ⊆ t.barred ∧
      (t.generation = s.generation → t.owner = s.owner) := by
  cases e <;> simp only [step] <;> (try split) <;> simp

theorem throughout (s : State) (xs : List Op) :
    let t := run book s xs
    s.generation ≤ t.generation ∧ s.now ≤ t.now ∧ s.barred ⊆ t.barred ∧
      (t.generation = s.generation → t.owner = s.owner) := by
  induction xs generalizing s with
  | nil => simp [run]
  | cons a xs ih =>
    obtain ⟨p,q,r,u⟩ := order book s a
    obtain ⟨x,y,z,v⟩ := ih (step book s a)
    exact ⟨Nat.le_trans p x,Nat.le_trans q y,r.trans z,fun eq =>
      (v (by change (run book (step book s a) xs).generation = _ at eq; omega)).trans
      (u (by change (run book (step book s a) xs).generation = _ at eq; omega))⟩

-- Every intermediate state is still authorized if both endpoint checks pass.
theorem interval (s : State) (xs ys : List Op) (id : Nat) (p : Permit)
    (first : ready book s id p) (last : ready book (run book s (xs++ys)) id p) :
    ready book (run book s xs) id p := by
  have eq : run book s (xs++ys) = run book (run book s xs) ys := List.foldl_append
  rw [eq] at last
  obtain ⟨a,b,_,d⟩ := throughout book s xs
  obtain ⟨u,v,w,_⟩ := throughout book (run book s xs) ys
  obtain ⟨k,_,own,g,t,_⟩ := first
  obtain ⟨_,live,_,h,_,time⟩ := last
  exact ⟨k,fun m => live (w m),(d (by omega)).trans own,by omega,by omega,by omega⟩

theorem blocked (s : State) (xs : List Op) (id : Nat) (p : Permit) (h : id ∈ s.barred) :
    step book (run book s xs) (.commit id p) = run book s xs := by
  have k := (throughout book s xs).2.2.1 h
  simp [step,ready,k]

theorem once (s : State) (xs : List Op) (id : Nat) (p q : Permit)
    (h : ready book s id p) :
    let t := run book (step book s (.commit id p)) xs
    step book t (.commit id q) = t := by
  exact blocked book _ _ _ _ (by simp [step,h])

theorem release (s : State) (xs : List Op) (id : Nat) (p : Permit)
    (h : ready book s id p) :
    ¬ready book (run book s (.leave p.host :: xs)) id p := by
  have own := h.2.2.1
  have g := h.2.2.2.1
  have t := (throughout book (step book s (.leave p.host)) xs).1
  intro k
  have b := k.2.2.2.1
  simp [run,step,own] at t b
  omega

def initial : State := ⟨some 2,8,0,[]⟩
def stamp : Permit := ⟨2,[7,9],8,0,5⟩
def register : Authority := fun i => if i=1 then some stamp else none

theorem reusedOwner :
    let t := run register initial [.leave 2,.take 3,.leave 3,.take 2]
    ready register initial 1 stamp ∧ t.owner = initial.owner ∧ t.generation = 12 ∧
      ¬ready register t 1 stamp ∧
      ¬ready register (step register initial (.revoke 1)) 1 stamp := by decide +kernel

theorem contention (s : State) (i j : Nat) (p q : Permit)
    (first : ready book s i p) (other : ready book s j q) (xs : List Op) :
    ¬ready book (run book (step book s (.commit i p)) xs) j q := by
  intro h
  have v := (throughout book (step book s (.commit i p)) xs).1
  have a := h.2.2.2.1
  have b := other.2.2.2.1
  simp only [step,if_pos first] at v a
  omega

theorem twoWriters :
    let a : Authority := fun _ => some stamp
    ready a initial 1 stamp ∧ ready a initial 2 stamp ∧
      (step a initial (.commit 1 stamp)).barred ≠ (step a initial (.commit 2 stamp)).barred := by
  decide +kernel

end LivePermit
