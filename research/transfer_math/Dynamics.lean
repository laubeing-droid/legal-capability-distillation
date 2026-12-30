import Trajectory

namespace Dynamics
open Trajectory
variable {X A O S B R T C V : Type}

/-- Hidden states may contain histories. A single visible observation may
    stand for many successor states, including distinct legal outcomes. -/
structure World (X A O : Type) where
  permitted : X → A → Prop
  move : X → A → O → X → Prop
  done : X → Prop
  defaultAct : A

def enabled (m : World X A O) (x : X) (a : A) : Prop :=
  m.permitted x a ∧ ∃ o y, m.move x a o y

def post (m : World X A O) (D : X → Prop) (a : A) (o : O) : X → Prop :=
  fun y => ∃ x, D x ∧ m.move x a o y

def visible (m : World X A O) : Protocol (X → Prop) A O where
  legal D a := ∀ x, D x → enabled m x a
  possible D a o := ∃ y, post m D a o y
  update := post m
  goal D := ∀ x, D x → m.done x
  fallback _ := m.defaultAct

/-- Only the posterior set, never the hidden state, is passed to the policy. -/
def robust (m : World X A O) (π : Nat → (X → Prop) → A) : Nat → (X → Prop) → X → Prop
  | 0, _, x => m.done x
  | n+1, D, x =>
    enabled m x (π n D) ∧
    ∀ o y, m.move x (π n D) o y → robust m π n (post m D (π n D) o) y

theorem informationState (m : World X A O) (π : Nat → (X → Prop) → A)
    (n : Nat) (D : X → Prop) (live : ∃ x, D x) :
    succeeds (visible m) π n D ↔ ∀ x, D x → robust m π n D x := by
  induction n generalizing D with
  | zero => exact Iff.rfl
  | succ n ih =>
    rw [succeeds]
    constructor
    · rintro ⟨law, _, next⟩ x dx
      rw [robust]
      refine ⟨law x dx, ?_⟩
      intro o y step
      have mem : post m D (π n D) o y := ⟨x, dx, step⟩
      have possible : ∃ z, post m D (π n D) o z := ⟨y, mem⟩
      exact (ih _ possible).mp (next o possible) y mem
    · intro all
      have safe (x : X) (dx : D x) : enabled m x (π n D) ∧
          ∀ o y, m.move x (π n D) o y → robust m π n (post m D (π n D) o) y := by
        have h := all x dx
        rw [robust] at h
        exact h
      obtain ⟨x, dx⟩ := live
      obtain ⟨o,y,mv⟩ := (safe x dx).1.2
      refine ⟨fun z dz => (safe z dz).1, ⟨o,y,x,dx,mv⟩, ?_⟩
      intro r hr
      apply (ih (post m D (π n D) r) hr).mpr
      rintro z ⟨w,dw,step⟩
      exact (safe w dw).2 r z step

/-- Arbitrary, and possibly different, state, observation and action types.
    This demands a local alternating comparison, with no horizon in sight. -/
def Live (p : Protocol X A O) (x : X) (a : A) : Prop :=
  p.legal x a ∧ ∃ r, p.possible x a r

structure Bridge (p : Protocol X A O) (q : Protocol S B R) (E : X → S → Prop) : Prop where
  terminal : ∀ x s, E x s → p.goal x → q.goal s
  step : ∀ x s, E x s → ∀ a, Live p x a →
    ∃ b, Live q s b ∧ ∀ r, q.possible s b r →
      ∃ o, p.possible x a o ∧ E (p.update x a o) (q.update s b r)

/-- The middle action is selected before either response. -/
theorem compose {p : Protocol X A O} {q : Protocol S B R} {t : Protocol T C V}
    {E : X → S → Prop} {F : S → T → Prop} (h : Bridge p q E) (k : Bridge q t F) :
    Bridge p t (fun x z => ∃ y, E x y ∧ F y z) := by
  constructor
  · rintro x z ⟨y,xy,yz⟩ done
    exact k.terminal y z yz (h.terminal x y xy done)
  · rintro x z ⟨y,xy,yz⟩ a ha
    obtain ⟨b,hb,first⟩ := h.step x y xy a ha
    obtain ⟨c,hc,second⟩ := k.step y z yz b hb
    refine ⟨c,hc,?_⟩
    intro v hv
    obtain ⟨r,hr,nextYZ⟩ := second v hv
    obtain ⟨o,ho,nextXY⟩ := first r hr
    exact ⟨o,ho,q.update y b r,nextXY,nextYZ⟩

theorem transport {p : Protocol X A O} {q : Protocol S B R} {E : X → S → Prop}
    (h : Bridge p q E) (n : Nat) (x : X) (s : S) (rel : E x s)
    (before : viable p n x) : viable q n s := by
  induction n generalizing x s with
  | zero => exact h.terminal x s rel before
  | succ n ih =>
    rw [viable] at before ⊢
    obtain ⟨a,ok,nonempty,next⟩ := before
    obtain ⟨b,⟨law,supp⟩,matchStep⟩ := h.step x s rel a ⟨ok,nonempty⟩
    refine ⟨b,law,supp,?_⟩
    intro r hr
    obtain ⟨o,ho,after⟩ := matchStep r hr
    exact ih _ _ after (next o ho)

def First (p : Protocol X A O) (n : Nat) (x : X) (a : A) : Prop :=
  Live p x a ∧ ∀ o, p.possible x a o → viable p n (p.update x a o)

/-- Image of every successful source first choice. No uniqueness or
    equality of successful paths is required. -/
theorem everyRoute {p : Protocol X A O} {q : Protocol S B R} {E : X → S → Prop}
    (h : Bridge p q E) (n : Nat) (x : X) (s : S) (rel : E x s)
    (a : A) (ok : First p n x a) :
    ∃ b, First q n s b ∧ ∀ r, q.possible s b r →
      ∃ o, p.possible x a o ∧ E (p.update x a o) (q.update s b r) := by
  obtain ⟨b,law,after⟩ := h.step x s rel a ok.1
  refine ⟨b,⟨law,?_⟩,after⟩
  intro r hr
  obtain ⟨o,ho,next⟩ := after r hr
  exact transport h n _ _ next (ok.2 o ho)

def narrow (D F : X → Prop) : Prop := (∃ x, F x) ∧ ∀ x, F x → D x

/-- Every fine observation in the real support has a coarse image on
    the same hidden transition. No invertibility or statistical equality. -/
theorem sensor (p : World X A O) (q : World X A R) (read : R → O)
    (endRule : ∀ x, p.done x → q.done x)
    (permit : ∀ x a, enabled p x a → enabled q x a)
    (refineObs : ∀ x a r y, q.move x a r y → p.move x a (read r) y) :
    Bridge (visible p) (visible q) narrow := by
  constructor
  · rintro D F ⟨_,sub⟩ goal x fx
    exact endRule x (goal x (sub x fx))
  · rintro D F ⟨⟨x,fx⟩,sub⟩ a ⟨law,_⟩
    have safe (y : X) (fy : F y) : enabled q y a :=
      permit y a (law y (sub y fy))
    obtain ⟨r,z,mv⟩ := (safe x fx).2
    refine ⟨a,⟨safe,⟨r,z,x,fx,mv⟩⟩,?_⟩
    intro v hv
    have incl : ∀ y, post q F a v y → post p D a (read v) y := by
      rintro y ⟨w,fw,step⟩
      exact ⟨w,sub w fw,refineObs w a v y step⟩
    obtain ⟨y,mem⟩ := hv
    exact ⟨read v,⟨y,incl y mem⟩,⟨y,mem⟩,incl⟩

/-- The one target selector receives neither the source state nor any future
    response. Arbitrarily many observations, modalities and hidden states. -/
theorem onlineTransfer {p : Protocol S B R} {q : World X A O}
    {E : S → (X → Prop) → Prop} (h : Bridge p (visible q) E) :
    ∃ π : Nat → (X → Prop) → A, ∀ n s D, E s D → (∃ x, D x) → viable p n s →
      ∀ x, D x → robust q π n D x := by
  obtain ⟨π,all⟩ := onlineRoutes (visible q)
  refine ⟨π,?_⟩
  intro n s D sd live viableP
  exact (informationState q π n D live).mp ((all n D).mp (transport h n s D sd viableP))

/-- The goal can be retained by a lawful stutter. -/
def Absorbs (p : Protocol X A O) : Prop :=
  ∀ x, p.goal x → ∃ a, Live p x a ∧ ∀ o, p.possible x a o → p.goal (p.update x a o)

def Basin (p : Protocol X A O) (x : X) : Prop := ∃ n, viable p n x

def Advance (p : Protocol X A O) (W : X → Prop) (x : X) : Prop :=
  p.goal x ∨ ∃ a, Live p x a ∧ ∀ o, p.possible x a o → W (p.update x a o)

theorem delay {p : Protocol X A O} (absorb : Absorbs p) (n : Nat) (x : X)
    (ok : viable p n x) : viable p (n+1) x := by
  induction n generalizing x with
  | zero =>
    obtain ⟨a,⟨law,r⟩,step⟩ := absorb x ok
    rw [viable]
    exact ⟨a,law,r,step⟩
  | succ n ih =>
    rw [viable] at ok
    rw [viable]
    obtain ⟨a,law,r,step⟩ := ok
    exact ⟨a,law,r,fun o ho => ih _ (step o ho)⟩

private theorem longer {p : Protocol X A O} (absorb : Absorbs p) (x : X) (n k : Nat)
    (le : n ≤ k) (ok : viable p n x) : viable p k x := by
  induction k with
  | zero =>
    have z : n = 0 := by omega
    rw [← z]
    exact ok
  | succ k ih =>
    by_cases b : n ≤ k
    · exact delay absorb k x (ih b)
    · have z : n = k+1 := by omega
      rw [← z]
      exact ok

private theorem uniform {p : Protocol X A O} (absorb : Absorbs p) (xs : List X)
    (mem : ∀ x, x ∈ xs → Basin p x) :
    ∃ n, ∀ x, x ∈ xs → viable p n x := by
  induction xs with
  | nil => exact ⟨0,by simp⟩
  | cons x xs ih =>
    obtain ⟨n,win⟩ := mem x (by simp)
    obtain ⟨k,rest⟩ := ih (fun y hy => mem y (List.mem_cons_of_mem _ hy))
    refine ⟨n+k,?_⟩
    intro y hy
    rcases List.mem_cons.mp hy with eq | inside
    · subst y
      exact longer absorb x n (n+k) (by omega) win
    · exact longer absorb y k (n+k) (by omega) (rest y inside)

/-- Only successor images need finite covers, not the action sets, raw
    observation alphabets or global state space. -/
def Branches (p : Protocol X A O) : Prop :=
  ∀ x a, Live p x a → ∃ xs : List X,
    ∀ y, y ∈ xs ↔ ∃ r, p.possible x a r ∧ p.update x a r = y

theorem basinFixed {p : Protocol X A O} (absorb : Absorbs p) (finite : Branches p)
    (x : X) : Basin p x ↔ Advance p (Basin p) x := by
  constructor
  · rintro ⟨n,ok⟩
    cases n with
    | zero => exact Or.inl ok
    | succ n =>
      rw [viable] at ok
      obtain ⟨a,law,r,next⟩ := ok
      exact Or.inr ⟨a,⟨law,r⟩,fun o ho => ⟨n,next o ho⟩⟩
  · rintro (done | ⟨a,live,next⟩)
    · exact ⟨0,done⟩
    · obtain ⟨xs,mem⟩ := finite x a live
      have each : ∀ y, y ∈ xs → Basin p y := by
        intro y hy
        obtain ⟨o,ho,eq⟩ := (mem y).mp hy
        rw [← eq]
        exact next o ho
      obtain ⟨n,bound⟩ := uniform absorb xs each
      refine ⟨n+1,?_⟩
      rw [viable]
      exact ⟨a,live.1,live.2,fun o ho => bound _ ((mem _).mpr ⟨o,ho,rfl⟩)⟩

theorem basinLeast (p : Protocol X A O) (W : X → Prop)
    (closed : ∀ x, Advance p W x → W x) (x : X) (ok : Basin p x) : W x := by
  obtain ⟨n,w⟩ := ok
  induction n generalizing x with
  | zero => exact closed x (Or.inl w)
  | succ n ih =>
    rw [viable] at w
    obtain ⟨a,law,r,next⟩ := w
    exact closed x (Or.inr ⟨a,⟨law,r⟩,fun o ho => ih _ (next o ho)⟩)

/-- Local safety of one target command relative to a specified source command.
    No success predicate and no value-to-go occur in this definition. -/
def backs (p : Protocol X A O) (q : Protocol S B R) (E : X → S → Prop)
    (x : X) (s : S) (a : A) (b : B) : Prop :=
  Live q s b ∧ ∀ r, q.possible s b r →
    ∃ o, p.possible x a o ∧ E (p.update x a o) (q.update s b r)

/-- Certification of the *given* selector. Every locally incompatible
    action must be dominated with sufficient slack on the observation fibre.
    Distinct compatible maximizers may be used on different observations. -/
theorem fixedSelector (p : Protocol X A O) (q : Protocol S B R) (E : X → S → Prop)
    (teacher : Nat → X → A) (student : Nat → S → B)
    (reference : Nat → X → B → Int) (score : Nat → S → B → Int)
    (err slack : Int)
    (terminal : ∀ x s, E x s → p.goal x → q.goal s)
    (legal : ∀ k s, q.legal s (student k s))
    (greedy : ∀ k s b, q.legal s b → score k s b ≤ score k s (student k s) + slack)
    (precision : ∀ k x s, E x s → ∀ b, q.legal s b →
      reference k x b - err ≤ score k s b ∧ score k s b ≤ reference k x b + err)
    (separation : ∀ k x s, E x s → Live p x (teacher k x) →
      ∀ b, q.legal s b → ¬ backs p q E x s (teacher k x) b →
        ∃ d, q.legal s d ∧ reference k x b + 2*err + slack < reference k x d)
    (n : Nat) (x : X) (s : S) (related : E x s)
    (source : succeeds p teacher n x) : succeeds q student n s := by
  induction n generalizing x s with
  | zero => exact terminal x s related source
  | succ n ih =>
    rw [succeeds] at source
    obtain ⟨law,supp,next⟩ := source
    have link : backs p q E x s (teacher n x) (student n s) := by
      apply Classical.byContradiction
      intro bad
      obtain ⟨d,hd,margin⟩ := separation n x s related ⟨law,supp⟩ _ (legal n s) bad
      have upper := (precision n x s related _ (legal n s)).2
      have lower := (precision n x s related d hd).1
      have approx := greedy n s d hd
      omega
    rw [succeeds]
    refine ⟨link.1.1,link.1.2,?_⟩
    intro r hr
    obtain ⟨o,ho,step⟩ := link.2 r hr
    exact ih _ _ step (next o ho)

/-- Universal continuation tests characterize exactly when the local bridge
    step is necessary. For one specified business goal it can be too strong. -/
def Pre (p : Protocol X A O) (U : X → Prop) (x : X) : Prop :=
  ∃ a, Live p x a ∧ ∀ o, p.possible x a o → U (p.update x a o)

def image (E : X → S → Prop) (U : X → Prop) : S → Prop :=
  fun s => ∃ x, U x ∧ E x s

theorem testComplete (p : Protocol X A O) (q : Protocol S B R) (E : X → S → Prop) :
    Bridge p q E ↔
    (∀ x s, E x s → p.goal x → q.goal s) ∧
    ∀ U x s, E x s → Pre p U x → Pre q (image E U) s := by
  constructor
  · intro h
    refine ⟨h.terminal,?_⟩
    rintro U x s rel ⟨a,law,next⟩
    obtain ⟨b,ok,after⟩ := h.step x s rel a law
    refine ⟨b,ok,?_⟩
    intro r hr
    obtain ⟨o,ho,step⟩ := after r hr
    exact ⟨p.update x a o,next o ho,step⟩
  · rintro ⟨terminal,tests⟩
    refine ⟨terminal,?_⟩
    intro x s rel a law
    let U := fun y => ∃ o, p.possible x a o ∧ p.update x a o = y
    have src : Pre p U x := ⟨a,law,fun o ho => ⟨o,ho,rfl⟩⟩
    obtain ⟨b,ok,after⟩ := tests U x s rel src
    refine ⟨b,ok,?_⟩
    intro r hr
    obtain ⟨y,mem,step⟩ := after r hr
    obtain ⟨o,ho,eq⟩ := mem
    exact ⟨o,ho,by rw [eq]; exact step⟩

end Dynamics
