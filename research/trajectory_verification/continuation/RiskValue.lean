import LawfulTree

namespace RiskValue
open LawfulTree Frontier17

abbrev Key := Nat × List Nat
abbrev Order := List Nat × List (Nat × Nat × Key × List Key × Option Key)

def key (e : Repair78.Entry) : Key := (e.tool,e.scope)

def order (x : Choice20.Route) : Order :=
  (x.path,x.work.map fun e =>
    (e.slot,e.cap,key e.first,e.retries.map key,e.back.map key))

def finished : List Repair78.Entry → Bool
  | [] => false
  | [e] => decide (e.status = .ok)
  | e::y::ys => decide (e.status ≠ .ok) && finished (y::ys)

theorem terminal (xs : List Repair78.Entry) (h : finished xs = true) :
    ∃ pre e, xs = pre ++ [e] ∧ e.status = .ok ∧ ∀ y ∈ pre, y.status ≠ .ok := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    cases xs with
    | nil => exact ⟨[],x,rfl,of_decide_eq_true h,by simp⟩
    | cons y ys =>
      simp only [finished,Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨pre,e,r,v,f⟩ := ih h.2
      exact ⟨x::pre,e,congrArg (x :: ·) r,v,List.forall_mem_cons.mpr ⟨h.1,f⟩⟩

-- Each nonempty list is a population with equal mass per row.
-- Repetition is multiplicity. The policy cannot read the population index.
structure Case where
  terms : Terms
  first : List World
  others : List (List World)
  edges : Graph
  facts : Premises
  stage : Nat
  command : Nat → Order
  route : Nat → World → Choice20.Route
  time : Nat
  budget : Nat
  damage : Nat → World → Nat
  exposure : Nat → Nat
  limit : Rat
  retryMax : Nat := 0
  backMax : Nat := 0

def groups (c : Case) := c.first :: c.others

def checked (c : Case) (e : Repair78.Episode) : Bool :=
  decide (e.first.status = .ok → e.retries = [] ∧ e.back = none) &&
  decide (e.retries.length ≤ e.cap) &&
  e.retries.all (fun a => decide (a.paid ≤ c.retryMax)) &&
  e.back.toList.all (fun a => decide (a.paid ≤ c.backMax)) &&
  finished (Repair78.calls e)

theorem accepted (c : Case) (e : Repair78.Episode) :
    checked c e = true ↔ Repair78.budget c.retryMax c.backMax e ∧
      finished (Repair78.calls e) = true := by
  simp [checked,Repair78.budget,List.all_eq_true,and_assoc]
  grind

set_option synthInstance.maxSize 1024 in
def gate (c : Case) (p : Plan) (w : World) :=
  let r := run w p
  let x := c.route r.1 w
  let t := bill c.terms.delay r.2
  let f := bill c.terms.fee r.2
  x.work.all (checked c) && decide (order x = c.command r.1 ∧ x.gaps = []) &&
    decide (x.delay + t ≤ c.time ∧ Choice20.charge x + f ≤ c.budget) &&
    Choice20.within (c.time - t) (c.budget - f) x &&
    truth c.edges c.facts w c.stage r.1

def income (c : Case) (i : Nat) (w : World) : Rat :=
  let x := c.route i w
  (x.lo : Rat) - (Choice20.charge x : Rat)

def loss (c : Case) (p : Plan) (w : World) : Rat :=
  let r := run w p
  ((c.damage r.1 w + bill c.exposure r.2 : Nat) : Rat)

def risk (c : Case) (p : Plan) (ws : List World) :=
  Inquiry15.total ws (loss c p) * (ws.length : Rat)⁻¹

def score (c : Case) (p : Plan) (ws : List World) :=
  Inquiry15.net ws (income c) (compile c.terms p) * (ws.length : Rat)⁻¹

theorem accounting (c : Case) (p : Plan) (ws : List World) :
    score c p ws =
      (Inquiry15.total ws (fun w => income c (run w p).1 w) -
       Inquiry15.total ws (fun w => (bill c.terms.fee (run w p).2 : Rat))) *
        (ws.length : Rat)⁻¹ := by
  simp only [score,Inquiry15.net,payment]

def screen (c : Case) (p : Plan) :=
  (groups c).all fun ws =>
    !ws.isEmpty && ws.all (gate c p) && decide (risk c p ws ≤ c.limit)

def pool (c : Case) (d : Nat) := (plans c.terms d).filter (screen c)

def Allowed (c : Case) (d : Nat) (p : Plan) : Prop :=
  Safe c.terms d p ∧ ∀ ws ∈ groups c, ws ≠ [] ∧
    (∀ w ∈ ws, gate c p w = true) ∧ risk c p ws ≤ c.limit

theorem exactPool (c : Case) (d : Nat) (p : Plan) :
    p ∈ pool c d ↔ Allowed c d p := by
  simp only [Allowed,pool,List.mem_filter,generates,screen,List.all_eq_true,Bool.and_eq_true,
    Bool.not_eq_true',← Bool.not_eq_true,List.isEmpty_iff,decide_eq_true_eq]
  grind

theorem emptyReject (c : Case) (d : Nat) (empty : [] ∈ groups c) : pool c d = [] := by
  cases h : pool c d with
  | nil => rfl
  | cons p ps =>
    have m : p ∈ pool c d := by rw [h]; exact List.mem_cons_self
    exact False.elim ((((exactPool _ _ _).mp m).2 [] empty).1 rfl)

def acts (p : Plan) (ws : List World) := ws.map fun w => (run w p).1

theorem witnessed (c : Case) (d : Nat) (p : Plan) (ok : Allowed c d p)
    (ws : List World) (h : ws ∈ groups c) :
    verify c.edges c.facts c.stage c.terms.ids ws (acts p ws) = true ∧
    ∀ w ∈ ws, execute c.terms w p = some (run w p) ∧
      order (c.route (run w p).1 w) = c.command (run w p).1 ∧
      (c.route (run w p).1 w).gaps = [] ∧
      Choice20.within (c.time - bill c.terms.delay (run w p).2)
        (c.budget - bill c.terms.fee (run w p).2) (c.route (run w p).1 w) = true ∧
      Choice20.charge (c.route (run w p).1 w) + bill c.terms.fee (run w p).2 ≤ c.budget ∧
      (c.route (run w p).1 w).delay + bill c.terms.delay (run w p).2 ≤ c.time := by
  have evidence := (ok.2 ws h).2.1
  simp only [gate,Bool.and_eq_true,decide_eq_true_eq] at evidence
  constructor
  · clear h
    induction ws with
    | nil => rfl
    | cons w ws ih =>
      have f := (LawfulTree.replay _ _ p ok.1 w).2.1
      have v := (evidence w List.mem_cons_self).2
      have tail := ih fun x m => evidence x (List.mem_cons_of_mem _ m)
      simp [acts] at tail
      simp [verify,acts,f,v,tail]
  · intro w m
    have g := (evidence w m).1
    exact ⟨(LawfulTree.replay _ _ p ok.1 w).1,g.1.1.2.1,g.1.1.2.2,g.2,g.1.2.2,g.1.2.1⟩

theorem episodes (c : Case) (d : Nat) (p : Plan) (ok : Allowed c d p)
    (ws : List World) (h : ws ∈ groups c) (w : World) (m : w ∈ ws) :
    ∀ e ∈ (c.route (run w p).1 w).work, Repair78.budget c.retryMax c.backMax e ∧
      ∃ pre a, Repair78.calls e = pre ++ [a] ∧ a.status = .ok ∧ ∀ y ∈ pre, y.status ≠ .ok := by
  have g := (ok.2 ws h).2.1 w m
  simp only [gate,Bool.and_eq_true,List.all_eq_true,accepted] at g
  intro e me
  obtain ⟨b,t⟩ := g.1.1.1.1 e me
  exact ⟨b,terminal _ t⟩

def floorOf {X : Type} (f : X → Rat) (x : X) : List X → Rat
  | [] => f x
  | y::ys => min (f x) (floorOf f y ys)

theorem floorSpec {X : Type} (f : X → Rat) (x : X) (xs : List X) :
    (∀ y ∈ x::xs, floorOf f x xs ≤ f y) ∧ ∃ y ∈ x::xs, floorOf f x xs = f y := by
  induction xs generalizing x with
  | nil => simp [floorOf]
  | cons y ys ih =>
    obtain ⟨lb,z,m,e⟩ := ih y
    rw [floorOf,Rat.min_def]
    split
    · rename_i h
      exact ⟨fun w mw => (List.mem_cons.mp mw).elim (fun eq => eq ▸ Rat.le_refl)
        (fun q => Rat.le_trans h (lb _ q)),x,List.mem_cons_self,rfl⟩
    · rename_i h
      refine ⟨?_,z,List.mem_cons_of_mem _ m,e⟩
      intro w mw
      rcases List.mem_cons.mp mw with rfl|q
      · grind
      · exact lb _ q

def worst (c : Case) (p : Plan) := floorOf (score c p) c.first c.others

-- Preserve every tied plan. This finite reference procedure charges
-- repeated comparisons. It makes no claim of efficient synthesis.
def offer (c : Case) (d : Nat) :=
  let ps := pool c d
  ps.filter fun p => ps.all fun q => decide (worst c q ≤ worst c p)

theorem advised (c : Case) (d : Nat) (p : Plan) :
    p ∈ offer c d ↔ Allowed c d p ∧
      ∀ q, Allowed c d q → ∀ ws ∈ groups c, ∃ vs ∈ groups c, score c q vs ≤ score c p ws := by
  simp only [offer,List.mem_filter,List.all_eq_true,decide_eq_true_eq,exactPool]
  have spec (q : Plan) :
      (∀ w ∈ groups c, worst c q ≤ score c q w) ∧ ∃ w ∈ groups c, worst c q = score c q w :=
    floorSpec _ _ _
  constructor
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro q ok ws m
    obtain ⟨v,h,e⟩ := (spec q).2
    exact ⟨v,h,e ▸ Rat.le_trans (b q ok) ((spec p).1 _ m)⟩
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    intro q ok
    obtain ⟨w,h,e⟩ := (spec p).2
    obtain ⟨v,m,u⟩ := b q ok w h
    rw [e]
    exact Rat.le_trans ((spec q).1 v m) u

theorem optimum (c : Case) (d : Nat) (p : Plan) :
    p ∈ offer c d ↔ Allowed c d p ∧ ∀ q, Allowed c d q → worst c q ≤ worst c p := by
  simp only [offer,List.mem_filter,List.all_eq_true,decide_eq_true_eq,exactPool]

private theorem existsTop (f : Plan → Rat) (ps : List Plan) (ne : ps ≠ []) :
    ∃ p ∈ ps, ∀ q ∈ ps, f q ≤ f p := by
  cases ps with
  | nil => contradiction
  | cons x xs =>
    obtain ⟨a,y,m,e⟩ := floorSpec (fun p => -f p) x xs
    refine ⟨y,m,?_⟩
    intro q h
    have b := a q h
    grind

theorem failure (c : Case) (d : Nat) :
    offer c d = [] ↔ ∀ p, ¬ Allowed c d p := by
  constructor
  · intro e p ok
    have ne : pool c d ≠ [] := by
      have m := (exactPool _ _ _).mpr ok
      intro he
      rw [he] at m
      contradiction
    obtain ⟨q,h,z⟩ := existsTop (worst c) _ ne
    have m := (optimum c d q).mpr ⟨(exactPool _ _ _).mp h,fun x hx =>
      z _ ((exactPool _ _ _).mpr hx)⟩
    rw [e] at m
    contradiction
  · intro bad
    cases e : offer c d with
    | nil => rfl
    | cons p ps =>
      have h : p ∈ offer c d := by rw [e]; exact List.mem_cons_self
      exact False.elim (bad p ((optimum _ _ _).mp h).1)

end RiskValue
