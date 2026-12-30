import Std

/- Finite support, natural masses, exact comparison by cross multiplication.
   A world indexes a coupled pair of external tapes. No tape is supplied to
   the policy. State includes all disclosed history, clock and legal budget. -/
namespace Trajectory

variable {Ω S A R T B V : Type}

structure Run (Ω S A R : Type) where
  initial : Ω → S
  legal : S → A → Prop
  choose : S → A
  lawful : ∀ s, legal s (choose s)
  receipt : Ω → Nat → S → A → R
  update : S → A → R → S
  accepted : S → Bool

def state (p : Run Ω S A R) (w : Ω) : Nat → S
  | 0 => p.initial w
  | t+1 =>
    let s := state p w t
    p.update s (p.choose s) (p.receipt w t s (p.choose s))

def ticket (p : Run Ω S A R) (w : Ω) (t : Nat) : R :=
  p.receipt w t (state p w t) (p.choose (state p w t))

/-- Equal observed receipts before t suffice. The receipt at t is not an input. -/
theorem samePrefix (p : Run Ω S A R) (w v : Ω) (n : Nat)
    (start : p.initial w = p.initial v)
    (past : ∀ t, t < n → ticket p w t = ticket p v t) :
    state p w n = state p v n ∧
    p.choose (state p w n) = p.choose (state p v n) ∧
    p.legal (state p w n) (p.choose (state p w n)) := by
  have eq : state p w n = state p v n := by
    induction n with
    | zero => exact start
    | succ t ih =>
      have prev := ih (fun k hk => past k (Nat.lt_succ_of_lt hk))
      change p.update (state p w t) (p.choose (state p w t)) (ticket p w t) =
        p.update (state p v t) (p.choose (state p v t)) (ticket p v t)
      rw [prev, past t (Nat.lt_succ_self t)]
  exact ⟨eq, congrArg p.choose eq, p.lawful _⟩

/-- A factorization criterion for a table of successful plans. Each cell
    may allow several actions. One choice has to work for every hidden
    continuation still compatible with the observed local history. -/
theorem commonPlan (seen : Ω → Nat → S) (allowed : Ω → Nat → A → Prop)
    (leg : S → A → Prop) (active : Ω → Nat → Prop) :
    (∃ act : S → A, (∀ s, leg s (act s)) ∧
      ∀ w t, active w t → allowed w t (act (seen w t))) ↔
    (∀ s, ∃ a, leg s a ∧
      ∀ w t, active w t → seen w t = s → allowed w t a) := by
  constructor
  · rintro ⟨act, legal, ok⟩ s
    refine ⟨act s, legal s, ?_⟩
    intro w t mem e
    rw [← e]
    exact ok w t mem
  · intro h
    exact ⟨fun s => Classical.choose (h s),
      fun s => (Classical.choose_spec (h s)).1,
      fun w t mem => (Classical.choose_spec (h (seen w t))).2 w t mem rfl⟩

/-- The action guessing the unseen ticket works in hindsight on every tape,
    but no fixed guess works on both tapes with the same initial view. -/
theorem unseenBit :
    (∀ w : Bool, ∃ a : Bool, a = w) ∧
    ¬ (∃ act : Unit → Bool, ∀ w : Bool, act () = w) := by
  refine ⟨fun w => ⟨w, rfl⟩, ?_⟩
  rintro ⟨act, wins⟩
  have impossible : false = true := (wins false).symm.trans (wins true)
  cases impossible

/-- Two accepted routes per tape. The common route remains legal even
    when the recorded, ticket-specific route cannot be chosen in advance. -/
theorem alternateRoutes (first : Option Bool) :
    (∀ w : Bool, first = none ∨ first = some w) ↔ first = none := by
  constructor
  · intro h
    rcases h false with ok | a
    · exact ok
    rcases h true with ok | b
    · exact ok
    have impossible : some false = some true := a.symm.trans b
    cases impossible
  · intro ok w
    exact Or.inl ok

def mass (weight : Ω → Nat) (event : Ω → Bool) : List Ω → Nat
  | [] => 0
  | w :: ws => (if event w then weight w else 0) + mass weight event ws

/-- A failed match can never be restored by later observations. -/
def kept (matchAt : Nat → Ω → Bool) : Nat → Ω → Bool
  | 0, w => matchAt 0 w
  | t+1, w => kept matchAt t w && matchAt (t+1) w

def lost (matchAt : Nat → Ω → Bool) (t : Nat) (w : Ω) : Bool :=
  kept matchAt t w && !(matchAt (t+1) w)

def full (_ : Ω) : Bool := true

theorem splitMass (wt : Ω → Nat) (m : Nat → Ω → Bool) (t : Nat) (ws : List Ω) :
    mass wt (kept m (t+1)) ws + mass wt (lost m t) ws = mass wt (kept m t) ws := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [mass, mass, mass]
    have localSplit : (if kept m (t+1) w then wt w else 0) +
        (if lost m t w then wt w else 0) = (if kept m t w then wt w else 0) := by
      cases a : kept m t w <;> cases b : m (t+1) w <;> simp [kept, lost, a, b]
    omega

def product (scale : Nat) (bad : Nat → Nat) : Nat → Nat
  | 0 => 1
  | t+1 => product scale bad t * (scale - bad t)

/-- A local conditional cap is tested on the *surviving* mass. At zero
    surviving mass no division or arbitrary conditional law is required. -/
theorem survival (wt : Ω → Nat) (m : Nat → Ω → Bool) (ws : List Ω)
    (scale : Nat) (bad : Nat → Nat) (n : Nat)
    (start : ∀ w, m 0 w = true)
    (caps : ∀ t, t < n → bad t ≤ scale ∧
      mass wt (lost m t) ws * scale ≤ mass wt (kept m t) ws * bad t) :
    mass wt full ws * product scale bad n ≤ mass wt (kept m n) ws * scale^n := by
  induction n with
  | zero =>
    have same : kept m 0 = full := funext start
    rw [same]
    simp [product]
  | succ t ih =>
    have prev := ih (fun i hi => caps i (Nat.lt_succ_of_lt hi))
    obtain ⟨limit, localCap⟩ := caps t (Nat.lt_succ_self t)
    have balance := congrArg (fun k : Nat => k * scale) (splitMass wt m t ws)
    change (mass wt (kept m (t+1)) ws + mass wt (lost m t) ws) * scale =
      mass wt (kept m t) ws * scale at balance
    rw [Nat.add_mul] at balance
    have step : mass wt (kept m t) ws * (scale - bad t) ≤
        mass wt (kept m (t+1)) ws * scale := by
      rw [Nat.mul_sub]
      omega
    calc
      mass wt full ws * product scale bad (t+1) =
          mass wt full ws * product scale bad t * (scale - bad t) := by
            rw [product, Nat.mul_assoc]
      _ ≤ mass wt (kept m t) ws * scale^t * (scale - bad t) :=
        Nat.mul_le_mul_right _ prev
      _ = mass wt (kept m t) ws * (scale - bad t) * scale^t := by
        rw [Nat.mul_assoc, Nat.mul_comm (scale^t), ← Nat.mul_assoc]
      _ ≤ mass wt (kept m (t+1)) ws * scale * scale^t :=
        Nat.mul_le_mul_right _ step
      _ = mass wt (kept m (t+1)) ws * scale^(t+1) := by
        rw [Nat.pow_succ, Nat.mul_assoc, Nat.mul_comm scale (scale^t)]

/-- No equality of teacher/candidate actions or accepted paths is needed.
    Rejecting both, or repairing a teacher failure, cannot hurt this bound. -/
theorem terminal (wt : Ω → Nat) (ws : List Ω) (m : Nat → Ω → Bool)
    (n : Nat) (teacher candidate : Ω → Bool)
    (sound : ∀ w, m n w = true → candidate w = true → teacher w = true) :
    mass wt candidate ws + mass wt (kept m n) ws ≤
      mass wt teacher ws + mass wt full ws := by
  induction ws with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    have finalMatch : kept m n w = true → m n w = true := by
      cases n with
      | zero => exact fun h => h
      | succ t =>
        intro h
        cases e : m (t+1) w <;> simp [kept, e] at h ⊢
    have atom : (if candidate w then wt w else 0) + (if kept m n w then wt w else 0)
        ≤ (if teacher w then wt w else 0) + wt w := by
      cases a : candidate w
      · cases b : kept m n w <;> cases c : teacher w <;> simp
      · cases b : kept m n w
        · simp <;> omega
        · rw [sound w (finalMatch b) a]
          simp
    rw [mass, mass, mass, mass]
    have yes : (if full w then wt w else 0) = wt w := rfl
    omega

def aligned (p : Run Ω S A R) (q : Run Ω T B V) (rel : Nat → S → T → Bool)
    (t : Nat) (w : Ω) : Bool := rel t (state p w t) (state q w t)

def failure (p : Run Ω S A R) (n : Nat) (w : Ω) : Bool :=
  !(p.accepted (state p w n))

/-- World masses are shared by two separately executable strategies.
    The initial/terminal relation and local mismatch bounds are obligations.
    Dividing by total * scale^n yields the one-sided product bound. -/
theorem coupledRisk (p : Run Ω S A R) (q : Run Ω T B V)
    (rel : Nat → S → T → Bool) (wt : Ω → Nat) (ws : List Ω)
    (scale : Nat) (bad : Nat → Nat) (n : Nat)
    (_scalePos : 0 < scale) (_massPos : 0 < mass wt full ws)
    (start : ∀ w, aligned p q rel 0 w = true)
    (sound : ∀ s t, rel n s t = true → q.accepted t = false → p.accepted s = false)
    (caps : ∀ t, t < n → bad t ≤ scale ∧
      mass wt (lost (aligned p q rel) t) ws * scale ≤
      mass wt (kept (aligned p q rel) t) ws * bad t) :
    mass wt (failure q n) ws * scale^n +
      mass wt full ws * product scale bad n ≤
      (mass wt (failure p n) ws + mass wt full ws) * scale^n := by
  have transfer := terminal wt ws (aligned p q rel) n (failure p n) (failure q n)
    (by
      intro w hm hq
      change rel n (state p w n) (state q w n) = true at hm
      have badQ : q.accepted (state q w n) = false := by
        cases e : q.accepted (state q w n) <;> simp [failure, e] at hq ⊢
      have badP := sound _ _ hm badQ
      simp [failure, badP])
  have lower := survival wt (aligned p q rel) ws scale bad n start caps
  have bound := Nat.mul_le_mul_right (scale^n) transfer
  rw [Nat.add_mul] at bound
  omega

end Trajectory
