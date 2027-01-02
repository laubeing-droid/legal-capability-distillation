import CohortGate
namespace SeparateDates
open CohortGate Bridges3

-- Distinct dates. lag is the width of the unresolved interval for new
-- entrants. It is not evidence of how early a notice was published.
structure Dates where
  entry : Nat
  cut : Nat
  expires : Nat
  published : Nat
  lag : Nat
  lead : Nat
  exitMinimum : Nat
  allowed : Bool

def classOf (d : Dates) := band d.entry d.cut d.lag

def vested (d : Dates) (r : Nat → Account) := span r d.entry (d.cut-d.entry)

def normalize (d : Dates) (r : Nat → Account) : Period :=
  ⟨d.entry,d.cut,d.expires,d.cut-d.published,d.lead,
    max (vested d r).amount d.exitMinimum,d.allowed⟩

def timely (d : Dates) (t : Nat) : Choice → Bool
  | .leave _ _ => decide (t = d.cut)
  | _ => true

def eval (d : Dates) (r s : Nat → Account) (t : Nat) (k : Choice) :=
  if d.published ≤ d.cut ∧ timely d t k = true then quote (normalize d r) r s t k else none

def ifExit (d : Dates) (r : Nat → Account) : Choice → Prop
  | .leave q ids => d.allowed = true ∧ (vested d r).amount ≤ q ∧
      d.exitMinimum ≤ q ∧ ∀ x ∈ (vested d r).rights, x ∈ ids
  | _ => True

theorem exactDates (d : Dates) (r s : Nat → Account) (t : Nat) (k : Choice) :
    (∃ z, eval d r s t k = some z) ↔ classOf d = .prior ∧ d.cut < d.expires ∧
      d.cut ≤ t ∧ t ≤ d.expires ∧ d.published + d.lead ≤ d.cut ∧ timely d t k = true ∧ ifExit d r k := by
  have hx : exitGuard (normalize d r) r k ↔ ifExit d r k := by
    cases k <;> simp [exitGuard,ifExit,normalize,vested,Nat.max_le,and_assoc]
  unfold eval classOf
  rw [(branches _ _ _).1]
  by_cases h : d.published ≤ d.cut ∧ timely d t k = true
  · simp only [if_pos h,available,hx]
    have he : d.lead ≤ d.cut - d.published ↔ d.published + d.lead ≤ d.cut := by omega
    simp [normalize, vested, he, h.2, Nat.le_max_left]
  · simp only [if_neg h, reduceCtorEq, exists_false, false_iff]
    rintro ⟨_,_,_,_,onTime,yes,_⟩
    exact h ⟨by omega,yes⟩

theorem datedProtection (d : Dates) (r s : Nat → Account) (t : Nat)
    (k : Choice) (z : Account) (h : eval d r s t k = some z) :
    above (vested d r) z ∧
    (k = .keep → z = span r d.entry (t-d.entry)) ∧
    (k = .seal → z = span (fun i => if i ≤ d.cut then r i else s i) d.entry (t-d.entry)) := by
  unfold eval at h
  split at h
  · have a := (accepted _ _ _ _ _ _ h).2.2.2.2.2.1
    exact ⟨a,fun eq => priorCycle _ _ _ _ _ (eq ▸ h),fun eq => sealedCycle _ _ _ _ _ (eq ▸ h)⟩
  · contradiction

theorem disjointClocks (d : Dates) (r s : Nat → Account) (t lag : Nat) (k : Choice) :
    eval {d with lag := lag} r s t k = eval d r s t k ∧
    (∀ u, classOf {d with published := u} = classOf d) := ⟨rfl,fun _ => rfl⟩

theorem examples :
    let d : Dates := ⟨0,1,2,1,9,1,3,true⟩
    let a := {d with published := 0}
    let r : Nat → Account := fun _ => ⟨8,[7]⟩
    eval d r r 1 .keep = none ∧
    eval a r r 1 .keep = some ⟨8,[7]⟩ ∧
    eval a r r 1 (.leave 3 [7]) = none ∧
    eval a r r 1 (.leave 8 [7]) = some ⟨8,[7]⟩ ∧
    eval a r r 2 (.leave 8 [7]) = none ∧
    eval a r r 1 (.leave 100 []) = none ∧
    eval {a with lead := 0, published := 2} r r 1 .keep = none ∧
    classOf {a with entry := 10} = .unresolved ∧
    classOf {a with entry := 11} = .later := by decide

end SeparateDates
