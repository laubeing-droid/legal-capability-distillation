import TraceA

namespace TransferA
open TraceA Closure19 GroupA19

variable {S : Type} (q : TraceA.Task S)

-- The old exact-depth recurrence has no terminal short-circuit. Budget semantics needs one.
def win : Nat → S → Bool
  | 0, s => q.spec.terminalGoal s
  | n+1, s => q.spec.terminalGoal s || q.menu.any fun a =>
    decide (a ∈ q.auth) && !q.spec.admissibleReceipts.isEmpty &&
    q.spec.stepLegal s a && q.spec.admissibleReceipts.all fun r =>
      win n (q.spec.transition s a r)

def safe (n : Nat) (s : S) (a : Nat) :=
  decide (a ∈ q.auth) && !q.spec.admissibleReceipts.isEmpty &&
    q.spec.stepLegal s a && q.spec.admissibleReceipts.all fun r =>
      win q n (q.spec.transition s a r)

theorem bellman (n : Nat) (s : S) :
    win q (n+1) s = true ↔ q.spec.terminalGoal s = true ∨
      ∃ a ∈ q.menu, safe q n s a = true := by
  simp only [win,Bool.or_eq_true,List.any_eq_true,safe]

theorem localStep (n : Nat) (s : S) (a : Nat) :
    safe q n s a = true ↔
      ((a ∈ q.auth ∧ (!q.spec.admissibleReceipts.isEmpty) = true) ∧
        q.spec.stepLegal s a = true) ∧
      ∀ r ∈ q.spec.admissibleReceipts, win q n (q.spec.transition s a r) = true := by
  simp only [safe,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]

theorem extendsExact (n : Nat) (s : S)
    (h : canCompleteInSteps19 q.spec q.auth q.menu n s = true) :
    win q n s = true := by
  induction n generalizing s with
  | zero => exact h
  | succ n ih =>
    rw [canCompleteInSteps19,List.any_eq_true] at h
    obtain ⟨a,m,v⟩ := h
    simp only [Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at v
    exact (bellman q n s).mpr (.inr ⟨a,m,(localStep q n s a).mpr
      ⟨v.1,fun r b => ih _ (v.2 r b)⟩⟩)

theorem slack (n : Nat) (s : S) (h : win q n s = true) : win q (n+1) s = true := by
  induction n generalizing s with
  | zero => exact (bellman q 0 s).mpr (.inl h)
  | succ n ih =>
    apply (bellman q (n+1) s).mpr
    rcases (bellman q n s).mp h with g | ⟨a,m,v⟩
    · exact .inl g
    · obtain ⟨p,t⟩ := (localStep q n s a).mp v
      exact .inr ⟨a,m,(localStep q (n+1) s a).mpr ⟨p,fun r b => ih _ (t r b)⟩⟩

theorem earlyStop :
    canCompleteInSteps19 lucky.spec lucky.auth lucky.menu 2 false = false ∧
    win lucky 2 false = true := by decide

-- One-step obligations, independent of reachability, scores, demonstrations and winning sets.
structure Simulation (rel : S → S → Bool) : Prop where
  terminal : ∀ x y, rel x y = true → q.spec.terminalGoal x = true → q.spec.terminalGoal y = true
  legal : ∀ x y, rel x y = true → ∀ a ∈ q.menu, a ∈ q.auth →
    q.spec.stepLegal x a = true → q.spec.stepLegal y a = true
  evolve : ∀ x y, rel x y = true → ∀ a ∈ q.menu, a ∈ q.auth →
    q.spec.stepLegal x a = true → ∀ r ∈ q.spec.admissibleReceipts,
      rel (q.spec.transition x a r) (q.spec.transition y a r) = true

variable {q} {rel : S → S → Bool}

theorem transport (sim : Simulation q rel) (n : Nat) (x y : S) (xy : rel x y = true) :
    win q n x = true → win q n y = true := by
  induction n generalizing x y with
  | zero => exact sim.terminal x y xy
  | succ n ih =>
    intro h
    rcases (bellman q n x).mp h with g | ⟨a,m,s⟩
    · exact (bellman q n y).mpr (.inl (sim.terminal x y xy g))
    obtain ⟨⟨p,l⟩,next⟩ := (localStep q n x a).mp s
    refine (bellman q n y).mpr (.inr ⟨a,m,(localStep q n y a).mpr
      ⟨⟨p,sim.legal x y xy a m p.1 l⟩,?_⟩⟩)
    exact fun r b => ih _ _ (sim.evolve x y xy a m p.1 l r b) (next r b)

theorem transfer (sim : Simulation q rel) {n a : Nat} {x y : S}
    (xy : rel x y = true) (m : a ∈ q.menu) (h : safe q n x a = true) :
    safe q n y a = true := by
  obtain ⟨⟨p,l⟩,next⟩ := (localStep q n x a).mp h
  exact (localStep q n y a).mpr ⟨⟨p,sim.legal x y xy a m p.1 l⟩,
    fun r b => transport sim n _ _ (sim.evolve x y xy a m p.1 l r b) (next r b)⟩

def cache (q : TraceA.Task S) (db : List (Sample S)) :=
  (mine q db).filter fun x => decide (x.act ∈ q.menu) && safe q x.remaining x.state x.act

def hits (bank : List (Row S)) (rel : S → S → Bool) (n : Nat) (s : S) :=
  (bank.filter fun x => decide (x.remaining = n) && rel x.state s).map Row.act

def Valid (q : TraceA.Task S) (bank : List (Row S)) : Prop :=
  ∀ x ∈ bank, x.act ∈ q.menu ∧ safe q x.remaining x.state x.act = true

theorem certified (q : TraceA.Task S) (db : List (Sample S)) : Valid q (cache q db) := by
  intro x m
  simpa only [Bool.and_eq_true,decide_eq_true_eq] using (List.mem_filter.mp m).2

theorem traced (db : List (Sample S)) (n : Nat) (s : S) (a : Nat) :
    a ∈ hits (cache q db) rel n s ↔
      ∃ d ∈ db, accepted q d.start d.events = true ∧
        ∃ x ∈ steps q d.start d.events, x.act ∈ q.menu ∧
          safe q x.remaining x.state x.act = true ∧ x.remaining = n ∧
          rel x.state s = true ∧ x.act = a := by
  constructor
  · intro h
    obtain ⟨x,m,e⟩ := List.mem_map.mp h
    simp only [cache,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at m
    obtain ⟨d,b,u,w⟩ := (origin q db x).mp m.1.1
    exact ⟨d,b,u,x,w,m.1.2.1,m.1.2.2,m.2.1,m.2.2,e⟩
  · rintro ⟨d,b,u,x,w,m,p,j,t,e⟩
    refine List.mem_map.mpr ⟨x,?_,e⟩
    simp only [cache,List.mem_filter,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨(origin q db x).mpr ⟨d,b,u,w⟩,m,p⟩,j,t⟩

theorem reusable {bank : List (Row S)} (sim : Simulation q rel) (ok : Valid q bank)
    {n a : Nat} {s : S} (h : a ∈ hits bank rel n s) :
    a ∈ q.menu ∧ safe q n s a = true := by
  obtain ⟨x,m,rfl⟩ := List.mem_map.mp h
  simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at m
  obtain ⟨p,v⟩ := ok x m.1
  rw [← m.2.1]
  exact ⟨p,transfer sim m.2.2 p v⟩

-- A nonempty hit set needs no score. A miss tries the model once, then an independent search.
inductive Route where
  | rule | model | search
  deriving DecidableEq

def choose (q : TraceA.Task S) (bank : List (Row S)) (rel : S → S → Bool)
    (n : Nat) (s : S) (guess : Option Nat) : Option (Route × Nat) :=
  match hits bank rel n s with
  | a::_ => some (.rule,a)
  | [] =>
    if let some a := guess.filter (fun a => decide (a ∈ q.menu) && safe q n s a) then
      some (.model,a)
    else
      (q.menu.find? (safe q n s)).map fun a => (.search,a)

theorem choice {bank : List (Row S)} (sim : Simulation q rel) (ok : Valid q bank)
    (n : Nat) (s : S) (guess : Option Nat) :
    match choose q bank rel n s guess with
    | none => q.spec.terminalGoal s ≠ true → win q (n+1) s ≠ true
    | some (_,a) => a ∈ q.menu ∧ safe q n s a = true := by
  unfold choose
  cases e : hits bank rel n s with
  | cons a tail =>
    exact reusable sim ok (n := n) (s := s) (a := a) (by rw [e]; exact List.mem_cons_self)
  | nil =>
    cases eq : guess.filter (fun a => decide (a ∈ q.menu) && safe q n s a) with
    | some a =>
      have u := (Option.filter_eq_some_iff.mp eq).2
      simp only [Bool.and_eq_true,decide_eq_true_eq] at u
      exact u
    | none =>
      cases z : q.menu.find? (safe q n s) with
      | none =>
        intro noGoal w
        obtain ⟨a,m,p⟩ := ((bellman q n s).mp w).resolve_left noGoal
        exact List.find?_eq_none.mp z a m p
      | some a => exact ⟨List.mem_of_find?_eq_some z,List.find?_some z⟩

-- Compressing a decision interface cannot collapse mutually incompatible obligations.
theorem capacity {m bits : Nat} (codes : Fin m → Fin (2^bits)) (states : Fin m → S)
    (n : Nat) (decode : Fin (2^bits) → Nat)
    (works : ∀ i, decode (codes i) ∈ q.menu ∧ safe q n (states i) (decode (codes i)) = true)
    (apart : ∀ i j, i ≠ j → ∀ a ∈ q.menu, safe q n (states i) a = true →
      safe q n (states j) a ≠ true) : m ≤ 2^bits := by
  apply GroupB19.finiteInjectionBound19 codes
  intro i j e
  apply Classical.byContradiction
  intro ne
  exact apart i j ne _ (works i).1 (works i).2 (by rw [e]; exact (works j).2)

-- Two distinct decisions can tie, but a nonviable winner cannot enter under this gap.
theorem scoreGate (q : TraceA.Task S) (n : Nat) (s : S) (mu obs : Nat → Int) (rad : Nat → Nat)
    (gap : ∀ b ∈ q.menu, safe q n s b ≠ true →
      ∃ a ∈ q.menu, safe q n s a = true ∧ (rad a : Int) + rad b < mu a - mu b)
    (err : ∀ u ∈ q.menu, LegalAnonymizer.Spec.DistillationBound.iabs (obs u - mu u) ≤ (rad u : Int))
    (a : Nat) (ma : a ∈ q.menu) (top : ∀ u ∈ q.menu, obs u ≤ obs a) :
    safe q n s a = true := by
  let vs := q.menu.filter (safe q n s)
  have sub : ∀ x ∈ vs, x ∈ q.menu := fun _ h => (List.mem_filter.mp h).1
  have robust := (viableSet_margin_iff19 q.menu vs sub mu rad).mpr
  have g : ∀ b ∈ q.menu, b ∉ vs → ∃ a ∈ vs, (rad a : Int) + rad b < mu a - mu b := by
    intro b mb nb
    obtain ⟨u,m,p,d⟩ := gap b mb (fun h => nb (List.mem_filter.mpr ⟨mb,h⟩))
    exact ⟨u,List.mem_filter.mpr ⟨m,p⟩,d⟩
  exact (List.mem_filter.mp (robust g obs err a ma top)).2

end TransferA

namespace TransferA
open TraceA
variable {S : Type} (q : TraceA.Task S) (rel : S → S → Bool)

-- Exhaustive *one-step* checker for a declared finite abstraction, not a sampled guarantee.
def testSim (domain : List S) :=
  domain.all fun x => domain.all fun y =>
    !rel x y || ((!q.spec.terminalGoal x || q.spec.terminalGoal y) &&
      q.menu.all fun a =>
        !(decide (a ∈ q.auth) && q.spec.stepLegal x a) ||
        (q.spec.stepLegal y a && q.spec.admissibleReceipts.all fun r =>
          rel (q.spec.transition x a r) (q.spec.transition y a r)))

theorem tested (domain : List S) (full : ∀ x, x ∈ domain) :
    testSim q rel domain = true ↔ Simulation q rel := by
  simp only [testSim,List.all_eq_true,Bool.or_eq_true,Bool.and_eq_true,
    Bool.not_eq_true']
  constructor
  · intro h
    have atPair := fun x y => h x (full x) y (full y)
    constructor
    · intro x y hxy g
      have c := atPair x y
      simp [hxy,g] at c
      exact c.1
    · intro x y hxy a m au l
      have c := atPair x y
      simp only [hxy,Bool.true_eq_false,false_or] at c
      have e := c.2 a m
      simp [au,l] at e
      exact e.1
    · intro x y hxy a m au l r b
      have c := atPair x y
      simp only [hxy,Bool.true_eq_false,false_or] at c
      have e := c.2 a m
      simp [au,l] at e
      exact e.2 r b
  · intro sim x _ y _
    by_cases e : rel x y = true
    · right
      constructor
      · by_cases g : q.spec.terminalGoal x = true
        · exact .inr (sim.terminal x y e g)
        · exact .inl (Bool.eq_false_iff.mpr g)
      · intro a m
        by_cases ok : a ∈ q.auth ∧ q.spec.stepLegal x a = true
        · exact .inr ⟨sim.legal x y e a m ok.1 ok.2,sim.evolve x y e a m ok.1 ok.2⟩
        · left
          apply Bool.eq_false_iff.mpr
          intro bad
          simp only [Bool.and_eq_true,decide_eq_true_eq] at bad
          exact ok bad
    · exact .inl (Bool.eq_false_iff.mpr e)

end TransferA

namespace TransferA
open TraceA
variable {S : Type} (q : TraceA.Task S)

-- A strategy picks one action BEFORE the reply; the continuation may depend on that reply.
inductive Plan : Nat → S → Prop where
  | stop {n s} : q.spec.terminalGoal s = true → Plan n s
  | ask {n s a} : a ∈ q.menu → a ∈ q.auth → q.spec.stepLegal s a = true →
      (!q.spec.admissibleReceipts.isEmpty) = true →
      (∀ r ∈ q.spec.admissibleReceipts, Plan n (q.spec.transition s a r)) → Plan (n+1) s

theorem exactPlan (n : Nat) (s : S) : win q n s = true ↔ Plan q n s := by
  constructor
  · induction n generalizing s with
    | zero => exact fun h => .stop h
    | succ n ih =>
      intro h
      rcases (bellman q n s).mp h with g | ⟨a,m,v⟩
      · exact .stop g
      · obtain ⟨⟨au,l⟩,t⟩ := (localStep q n s a).mp v
        exact .ask m au.1 l au.2 (fun r b => ih _ (t r b))
  · intro plan
    induction plan with
    | @stop n s g =>
      cases n with
      | zero => exact g
      | succ n => exact (bellman q n s).mpr (.inl g)
    | @ask n s a m au l live _ ih =>
      exact (bellman q n s).mpr (.inr ⟨a,m,(localStep q n s a).mpr ⟨⟨⟨au,live⟩,l⟩,ih⟩⟩)

-- If no policy is offered on an open state, even a branching plan is impossible in the stated game.
theorem noPlan {bank : List (Row S)} {rel : S → S → Bool} (sim : Simulation q rel)
    (ok : Valid q bank) (n : Nat) (s : S) (guess : Option Nat)
    (g : q.spec.terminalGoal s ≠ true) (h : choose q bank rel n s guess = none) :
    ¬ Plan q (n+1) s := by
  have v := choice sim ok n s guess
  rw [h] at v
  exact fun p => v g ((exactPlan q _ _).mpr p)

-- Full expansion charges one vertex per state call, even when identical states recur.
def volume : Nat → Nat
  | 0 => 1
  | n+1 => 1 + (q.menu.length * q.spec.admissibleReceipts.length) * volume n

theorem volumeBound (n : Nat) :
    let b := q.menu.length * q.spec.admissibleReceipts.length
    b ^ n ≤ volume q n ∧ volume q n ≤ (1 + b) ^ n := by
  let b := q.menu.length * q.spec.admissibleReceipts.length
  induction n with
  | zero => exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  | succ n ih =>
    change b ^ (n+1) ≤ 1 + b * volume q n ∧ 1 + b * volume q n ≤ (1+b) ^ (n+1)
    rw [Nat.pow_succ,Nat.pow_succ,Nat.mul_comm (b ^ n),Nat.mul_comm ((1+b) ^ n),Nat.add_mul,
      Nat.one_mul]
    exact ⟨Nat.le_trans (Nat.mul_le_mul_left b ih.1) (Nat.le_add_left _ _),
      Nat.add_le_add (Nat.one_le_pow n _ (by omega)) (Nat.mul_le_mul_left b ih.2)⟩

end TransferA
