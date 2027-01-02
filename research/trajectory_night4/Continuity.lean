import BookWrite
namespace Continuity
open FieldWitness BookWrite Bridges3 SeparateDates CohortGate
-- A checkpoint uses cumulative payments BEFORE a single upfront reserve.
-- Nonfungible protections are durable IDs (a separate ID per instance).
structure Point where
  floor : Account
  held : Account

def due (p : Point) : Account :=
  ⟨p.floor.amount - p.held.amount,p.floor.rights.filter fun i => i ∉ p.held.rights⟩

def merge (a b : Account) : Account :=
  ⟨max a.amount b.amount,a.rights ++ b.rights⟩

def reserve : List Point → Account
  | [] => ⟨0,[]⟩
  | p :: ps => merge (due p) (reserve ps)

theorem leastOne (p : Point) (r : Account) :
    above (due p) r ↔ above p.floor (plus p.held r) := by
  simp only [above,due,plus,List.mem_filter,decide_eq_true_eq,List.mem_append]
  constructor
  · rintro ⟨h,u⟩
    exact ⟨by omega,fun i m => by by_cases h : i ∈ p.held.rights;exact Or.inl h;exact Or.inr (u i ⟨m,h⟩)⟩
  · rintro ⟨h,u⟩
    exact ⟨by omega,fun i m => (u i m.1).resolve_left m.2⟩

theorem universal (a b r : Account) :
    above (merge a b) r ↔ above a r ∧ above b r := by
  simp only [above,merge,Nat.max_le,List.mem_append]
  grind

theorem least (ps : List Point) (r : Account) :
    above (reserve ps) r ↔ ∀ p ∈ ps, above p.floor (plus p.held r) := by
  induction ps with
  | nil => simp [above,reserve]
  | cons p ps ih => rw [reserve,universal,leastOne,ih,List.forall_mem_cons]

-- Allows arbitrary state resets and qualification transitions, no additivity.
variable {S E : Type}
def timeline (step : S → E → S) (obs : S → Point) (s : S) : List E → List Point
  | [] => [obs s]
  | e :: es => obs s :: timeline step obs (step s e) es

theorem visits (f : S → E → S) (g : S → Point) (s : S) (es : List E) (p : Point) :
    p ∈ timeline f g s es ↔ ∃ u v, es = u ++ v ∧ p = g (u.foldl f s) := by
  induction es generalizing s with
  | nil => simp [timeline]
  | cons e es ih =>
    rw [timeline,List.mem_cons,ih]
    constructor
    · rintro (h | ⟨u,v,h,z⟩)
      · exact ⟨[],e::es,rfl,h⟩
      · exact ⟨e::u,v,by simp [h],z⟩
    · rintro ⟨_|⟨x,u⟩,v,h,z⟩
      · exact .inl z
      · simp only [List.cons_append,List.cons.injEq] at h
        exact .inr ⟨u,v,h.2,by rw [h.1];exact z⟩

theorem everyCut (f : S → E → S) (g : S → Point) (s : S) (es : List E) (r : Account) :
    above (reserve (timeline f g s es)) r ↔ ∀ u v, es = u ++ v →
      let p := g (u.foldl f s)
      above p.floor (plus p.held r) := by
  rw [least]
  constructor
  · intro h u v e
    exact h _ ((visits _ _ _ _ _).mpr ⟨u,v,e,rfl⟩)
  · intro h p hp
    obtain ⟨u,v,e,rfl⟩ := (visits _ _ _ _ _).mp hp
    exact h u v e

theorem reamend (xs ys : List Point) (r : Account) :
    above (reserve (xs++ys)) r ↔ above (merge (reserve xs) (reserve ys)) r := by
  simp only [universal,least,List.mem_append]
  grind

def enough (a b : Account) := decide (a.amount ≤ b.amount ∧ a.rights ⊆ b.rights)
theorem check (a b : Account) : enough a b = true ↔ above a b := by
  simp only [enough,decide_eq_true_eq,above]
  exact and_congr_right fun _ => ⟨fun h _ m => h m,fun h {_} m => h _ m⟩

-- The old statutory bridge must be usable on its own. An extra reserve may
-- secure later promises but cannot make an unlawful withdrawal lawful.
variable {m n : Nat}
def authorize (b : Book n m) (i : Fin n) (j : Fin m) (ks : List Nat)
    (d : Dates) (t : Nat) (k : Choice) (f : S → E → S) (g : S → Point)
    (es : List E) (r : Account) (init : Account → S) :=
  (settleAt (column b j) ks (b i j) d t k).bind fun z =>
    if enough (reserve (timeline f g (init z) es)) r then some z else none

theorem joint (b : Book n m) (i : Fin n) (j : Fin m) (ks : List Nat)
    (d : Dates) (t : Nat) (k : Choice) (f : S → E → S) (g : S → Point)
    (es : List E) (r : Account) (init : Account → S) (z : Account) :
    authorize b i j ks d t k f g es r init = some z ↔
     settleAt (column b j) ks (b i j) d t k = some z ∧
     accept b (edit b j (patch ks)) j = true ∧ d.published+d.lead ≤ d.cut ∧
     (d.entry < d.cut ∨ d.cut+d.lag < d.entry) ∧
     ∀ u v, es = u ++ v → let p := g (u.foldl f (init z));
                           above p.floor (plus p.held r) := by
  rw [←everyCut,←check,sameScreen]
  unfold authorize
  cases h : settleAt (column b j) ks (b i j) d t k with
  | none => simp
  | some a =>
    obtain ⟨_,lead,band'⟩ := combined _ _ _ _ _ _ _ h
    have side : d.entry < d.cut ∨ d.cut+d.lag < d.entry := band'.imp And.left And.left
    have pass : screen (column b j) ks = true := by
      unfold settleAt at h
      split at h
      next e => exact ((Bool.and_eq_true _ _).mp e).1
      next => contradiction
    simp only [Option.bind,pass,lead,side,true_and,Option.some.injEq]
    split <;> grind

def state (s : Nat) : Point := ⟨⟨8,[17]⟩,if s = 1 then ⟨4,[]⟩ else ⟨8,[17]⟩⟩
theorem reset :
    let xs := timeline (fun a (_ : Unit) => a+1) state 0 [(),()]
    reserve xs = ⟨4,[17]⟩ ∧ enough (reserve xs) ⟨4,[17]⟩ = true ∧
    enough (reserve [state 2]) ⟨0,[]⟩ = true ∧
    ∀ n, enough (reserve xs) ⟨n,[]⟩ = false := by
  dsimp only
  refine ⟨by decide,by decide,by decide,?_⟩
  intro n
  simp [enough,show reserve (timeline (fun a (_ : Unit) => a+1) state 0 [(),()]) =
    ⟨4,[17]⟩ by decide]
end Continuity
