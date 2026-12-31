import Route9

namespace Admission18
open Route9

-- Signed clauses are immutable for the session. Matching identifiers
-- in an unadmitted source do not change a clause or supply facts.
structure Clause where
  version : Version
  required : List Nat
  exceptions : List Nat
  deriving DecidableEq

structure Snapshot where
  session : Session
  day : Nat
  clauses : List Clause
  facts : Nat → Option Bool

inductive Post where
  | suggest (c : Clause)
  | discard (v : Version)
  | allege (key : Nat) (answer : Bool)
  | clock (t : Nat)

structure Desk where
  verified : Snapshot
  hints : List Clause
  claims : List (Nat × Bool)
  proposedDay : Option Nat

def ingest (d : Desk) : Post → Desk
  | .suggest c => {d with hints := c::d.hints}
  | .discard v => {d with hints := d.hints.filter (fun c => c.version != v)}
  | .allege k b => {d with claims := (k,b)::d.claims}
  | .clock t => {d with proposedDay := some t}

def screen (s : Snapshot) := route s.session (s.clauses.map Clause.version) s.day

def gate (s : Snapshot) (c : Clause) :=
  c.required.all (fun k => s.facts k == some true) &&
  c.exceptions.all (fun k => s.facts k == some false)

-- No fallback to a lower rank when a selected version is blocked.
def advance (s : Snapshot) : Option Clause := do
  let v ← screen s
  let c ← s.clauses.find? (fun c => c.version == v)
  if gate s c then return c else none

theorem accepted (s : Snapshot) (c : Clause) (released : advance s = some c) :
    c ∈ s.clauses ∧ eligible s.session s.day c.version = true ∧
    maxima s.session (s.clauses.map Clause.version) s.day = [c.version] ∧
    (∀ k ∈ c.required, s.facts k = some true) ∧
    (∀ k ∈ c.exceptions, s.facts k = some false) := by
  cases a : screen s with
  | none => simp [advance,a] at released
  | some v =>
    cases b : s.clauses.find? (fun c => c.version == v) with
    | none => simp [advance,a,b] at released
    | some u =>
      by_cases chk : gate s u = true
      · have eq : u = c := by simpa [advance,a,b,chk] using released
        subst u
        have fs := List.find?_some b
        have f : c.version = v := beq_iff_eq.mp fs
        subst v
        have orig := source _ _ _ _ a
        refine ⟨List.mem_of_find?_eq_some b,orig.2.1,(selected _ _ _ _).mp a,?_⟩
        simpa [gate,List.all_eq_true] using chk
      · simp [advance,a,b,chk] at released

theorem expiry (s : Snapshot) (c : Clause) (ok : advance s = some c) :
    c.version.start ≤ s.day ∧ s.day < c.version.stop ∧
      c.version.published ≤ s.session.cutoff ∧ c.version ∈ s.session.permitted := by
  have e := (accepted _ _ ok).2.1
  simp only [eligible,decide_eq_true_eq] at e
  exact ⟨e.2.2.2.2.2.1,e.2.2.2.2.2.2,e.2.2.1,e.2.2.2.2.1⟩

theorem isolate (d : Desk) (events : List Post) :
    (events.foldl ingest d).verified = d.verified ∧
    advance (events.foldl ingest d).verified = advance d.verified := by
  induction events generalizing d with
  | nil => exact ⟨rfl,rfl⟩
  | cons e es ih =>
    have step : (ingest d e).verified = d.verified := by cases e <;> rfl
    simp only [List.foldl_cons,(ih (ingest d e)).1,step,true_and]

private def clause : Clause := ⟨⟨1,1,1,1,1,2,7,1⟩,[0],[1]⟩
private def peer : Clause := {clause with version := {clause.version with id := 2}}
private def base : Snapshot :=
  ⟨⟨1,1,6,[(1,1),(1,2)],[clause.version,peer.version]⟩,3,[clause],fun _ => none⟩
private def known : Snapshot := {base with facts := fun k => some (k == 0)}

theorem separated :
    screen base = screen known ∧ screen base = some clause.version ∧
    advance base = none ∧ advance known = some clause ∧
    advance {known with facts := fun _ => some true} = none ∧
    advance {known with facts := fun k => if k = 0 then some true else none} = none ∧
    advance {known with day := 7} = none ∧
    advance {known with clauses := [clause,peer]} = none ∧
    advance {known with clauses := [{clause with required := [1]}]} = none := by
  decide +kernel

-- Even a permitted version record cannot authenticate a substituted
-- clause body. A caller must bind the entire verified snapshot.
theorem swap :
    let altered := {clause with exceptions := []}
    let disputed := {known with facts := fun _ => some true}
    let d : Desk := ⟨disputed,[],[],none⟩
    advance (ingest d (.suggest altered)).verified = none ∧
    advance {disputed with clauses := [altered]} = some altered := by
  decide +kernel

end Admission18
