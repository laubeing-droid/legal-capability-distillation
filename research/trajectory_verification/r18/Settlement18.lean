import Shared18
import Pragmatic18

namespace Settlement18
open Shared18

-- All fields denote frozen identifiers in the same evidence domain.
structure Scope where
  matter : Nat
  input : Nat
  obligations : Nat
  environment : Nat
  permissions : Nat
  axis : Nat
  deriving DecidableEq

structure Attempt where
  id : Nat
  cluster : Nat
  cost : Nat
  verifiedCoverage : Bool
  deriving DecidableEq

structure Receipt where
  scope : Scope
  tries : List Attempt
  extra : Nat
  admission : Bool

def successes (xs : List Attempt) :=
  (xs.filter Attempt.verifiedCoverage).map Attempt.cluster

def billed (ys : List Attempt) := (ys.map Attempt.cost).sum

-- No forecast parameter. The work table is a separate validated
-- baseline. Per-attempt coverage and overhead require host evidence.
def delta (rows : List UnitWork) (r : Receipt) : Int :=
  (benefit rows (successes r.tries) : Int) - billed r.tries - r.extra

def audit (scope : Scope) (rows : List UnitWork) (expected : Plan)
    (obs : Option Receipt) : Option Int := do
  let r ← obs
  if r.admission ∧ r.scope = scope ∧ r.tries.map Attempt.cluster = expected ∧
      (r.tries.map Attempt.id).Nodup ∧ (rows.map UnitWork.ticket).Nodup
  then return delta rows r
  else none

theorem scopeBound (scope : Scope) (rows : List UnitWork) (expected : Plan)
    (obs : Option Receipt) (v : Int) (h : audit scope rows expected obs = some v) :
    ∃ r, obs = some r ∧ r.admission = true ∧ r.scope = scope ∧
      r.tries.map Attempt.cluster = expected ∧ (r.tries.map Attempt.id).Nodup ∧
      (rows.map UnitWork.ticket).Nodup ∧ v = delta rows r := by
  cases obs with
  | none => simp [audit] at h
  | some r =>
    refine ⟨r,rfl,?_⟩
    simp [audit] at h
    grind

theorem marginal (rows : List UnitWork) (r : Receipt) (more : List Attempt) (total : Nat) :
    delta rows {r with tries := r.tries ++ more, extra := total} - delta rows r =
      (novel rows (successes r.tries) (successes more) : Int) - billed more -
      ((total : Int) - r.extra) := by
  have e : successes (r.tries ++ more) = successes r.tries ++ successes more := by
    simp [successes]
  simp only [delta,e,(accounts rows (successes r.tries) (successes more)).1,
    billed,List.map_append,List.sum_append,Int.natCast_add]
  omega

theorem failed (rows : List UnitWork) (r : Receipt) (a : Attempt)
    (bad : a.verifiedCoverage = false) :
    delta rows {r with tries := r.tries ++ [a]} = delta rows r - a.cost := by
  have e : successes (r.tries ++ [a]) = successes r.tries := by
    simp [successes,bad]
  simp [delta,e,billed]
  omega

theorem strict (rows : List UnitWork) (r : Receipt) :
    0 < delta rows r ↔ billed r.tries + r.extra < benefit rows (successes r.tries) := by
  unfold delta
  omega

theorem exampleRun :
    let s : Scope := ⟨0,1,2,3,4,5⟩
    let xs : List UnitWork := [⟨7,[0,1],10⟩]
    let a : Attempt := ⟨17,0,6,true⟩
    let b : Attempt := ⟨18,1,6,true⟩
    let r : Receipt := ⟨s,[a,b],0,true⟩
    audit s xs [0,1] (some r) = some (-2) ∧
    audit s xs [0] (some {r with tries := [a]}) = some 4 ∧
    audit s xs [0] (some {r with tries := [{a with verifiedCoverage := false}]}) = some (-6) ∧
    audit s xs [1] (some r) = none ∧
    audit s xs [0,0] (some {r with tries := [a,a]}) = none ∧
    audit {s with axis := 0} xs [0,1] (some r) = none ∧
    audit s (xs++xs) [0,1] (some r) = none ∧
    audit s xs [0,1] none = none := by decide +kernel

-- Dispatch-time view. This assumes event time is observed receipt time
-- in a complete prefix, never a backdated document's stated time.
open Pragmatic18

def prefixAt (c : Check) (xs : List Turn) := xs.filter fun e => decide (e.time ≤ c.now)

def dispatch (a : Capability) (w : Window) (xs : List Turn) (c : Check) :=
  gated a w (prefixAt c xs) c

theorem future (a : Capability) (w : Window) (xs ys : List Turn) (c : Check)
    (after : ∀ y ∈ ys, c.now < y.time) :
    dispatch a w (xs ++ ys) c = dispatch a w xs c := by
  have z : prefixAt c ys = [] := by
    simpa [prefixAt,List.filter_eq_nil_iff] using after
  unfold dispatch
  have h : prefixAt c (xs ++ ys) = prefixAt c xs ++ prefixAt c ys := by
    simp [prefixAt]
  rw [h,z,List.append_nil]

theorem dispatchGuard (a : Capability) (w : Window) (xs : List Turn) (c : Check)
    (s : Protocol11.Service) (x : Protocol11.State)
    (ok : dispatch a w xs c s x ≠ x) :
    a.authentic = true ∧ a.owner = w.bound ∧ c.bound = a.owner ∧
    during a c.now ∧ ∀ e ∈ xs, e.time ≤ c.now → e.who = a.owner ∧ during a e.time := by
  obtain ⟨_,u,v,z,_,_,_,_,d,h⟩ := stronger a w (prefixAt c xs) c s x ok
  refine ⟨u,v,z,d,?_⟩
  intro e m le
  have b := h e (List.mem_filter.mpr ⟨m,decide_eq_true le⟩)
  exact ⟨b.1,b.2.1⟩

end Settlement18
