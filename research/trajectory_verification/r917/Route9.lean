import Probe34

namespace Route9

structure Version where
  id : Nat
  family : Nat
  scope : Nat
  issuer : Nat
  published : Nat
  start : Nat
  stop : Nat
  level : Nat
  deriving DecidableEq

structure Session where
  scope : Nat
  family : Nat
  cutoff : Nat
  verified : List (Nat × Nat)
  permitted : List Version

-- Approval of the exact version and separate verification by issuer
-- are external inputs. The numeric ordering is only a total preorder.
def eligible (s : Session) (t : Nat) (v : Version) :=
  decide (v.family = s.family ∧ v.scope = s.scope ∧ v.published ≤ s.cutoff ∧
    (v.issuer,v.id) ∈ s.verified ∧ v ∈ s.permitted ∧ v.start ≤ t ∧ t < v.stop)

def maxima (s : Session) (pack : List Version) (t : Nat) :=
  let xs := pack.filter (eligible s t)
  xs.filter fun v => xs.all (fun u => decide (u.level ≤ v.level))

def route (s : Session) (pack : List Version) (t : Nat) : Option Version :=
  match maxima s pack t with
  | [v] => some v
  | _ => none

theorem selected (s : Session) (pack : List Version) (t : Nat) (v : Version) :
    route s pack t = some v ↔ maxima s pack t = [v] := by
  unfold route
  cases maxima s pack t with
  | nil => simp
  | cons x xs => cases xs <;> simp

theorem source (s : Session) (pack : List Version) (t : Nat) (v : Version)
    (ok : route s pack t = some v) :
    v ∈ pack ∧ eligible s t v = true ∧
    ∀ u ∈ pack, eligible s t u = true → u.level ≤ v.level := by
  have h : v ∈ maxima s pack t := by simp [(selected _ _ _ _).mp ok]
  simp [maxima,List.all_eq_true] at h
  exact ⟨h.1,h.2.2,fun i hi e => (h.2.1 i hi).resolve_left (by simp [e])⟩

def endpoints (pack : List Version) := pack.flatMap (fun v => [v.start,v.stop])

theorem segment (s : Session) (pack : List Version) (a t b : Nat)
    (lo : a ≤ t) (hi : t < b)
    (gap : ∀ k ∈ endpoints pack, k ≤ a ∨ b ≤ k) :
    route s pack t = route s pack a := by
  have eq : pack.filter (eligible s t) = pack.filter (eligible s a) := by
    apply List.filter_congr
    intro v hv
    have l := gap v.start (List.mem_flatMap.mpr ⟨v,hv,by simp⟩)
    have r := gap v.stop (List.mem_flatMap.mpr ⟨v,hv,by simp⟩)
    have e : v.start ≤ t ↔ v.start ≤ a := by omega
    have f : t < v.stop ↔ a < v.stop := by omega
    simp [eligible,e,f]
  simp [route,maxima,eq]

private def a : Version := ⟨1,1,1,1,6,2,7,1⟩
private def b : Version := {a with id := 2}
private def fixed : Session := ⟨1,1,6,[(1,1),(1,2)],[a,b]⟩

theorem clocks :
    route fixed [a] 2 = some a ∧ route fixed [a] 7 = none ∧
    route fixed [a] 1 = none ∧ route fixed [a,b] 6 = none ∧
    route {fixed with cutoff := 2} [a] 2 = none ∧
    route {fixed with permitted := []} [a] 6 = none ∧
    route {fixed with verified := [(2,1)]} [a] 6 = none ∧
    min 10 (8+8) < min 10 8 + min 10 8 := by decide +kernel

-- Clock probing. Only the authorized separating observations count.
def version (cut : Nat) (clock : Nat → Nat → Nat) (i z : Nat) :=
  decide (cut ≤ clock z i)

theorem separation (cut : Nat) (clock : Nat → Nat → Nat) (cs probes : List Nat)
    (target : Nat) :
    (∀ i ∈ cs, (∀ z ∈ probes, version cut clock i z = version cut clock target z) → i = target)
    ↔ ∀ i ∈ cs, i ≠ target → ∃ z ∈ probes,
      version cut clock i z ≠ version cut clock target z := by
  grind

theorem flat :
    let f := version 5 (fun z _ => z)
    (∀ z, f 1 z = f 2 z) ∧ (∀ z i j : Nat, i ≤ j → (fun x _ => x) z i ≤ (fun x _ => x) z j) := by
  exact ⟨fun _ => rfl,fun _ _ _ _ => Nat.le_refl _⟩

inductive Mechanism where
  | disputed | undercut | rebut
  deriving DecidableEq
inductive Observation where
  | review | noSupport | positive | negative
  deriving DecidableEq

-- The first fact stays in the request. Independent second support,
-- strict priority and perfect observation are part of this small model.
def observe (m : Mechanism) (second : Bool) :=
  if m = .disputed then Observation.review
  else if m = .rebut then .negative
  else if second then .positive else .noSupport

def classify (x y : Observation) : Option Mechanism :=
  [Mechanism.disputed,.undercut,.rebut].find? (fun m =>
    decide (observe m false = x ∧ observe m true = y))

theorem identified (m : Mechanism) :
    classify (observe m false) (observe m true) = some m := by cases m <;> rfl

theorem alreadySeparated (m n : Mechanism) :
    observe m false = observe n false → m = n := by
  cases m <;> cases n <;> decide

theorem coarseFailure :
    (∀ z, (observe .disputed z == Observation.positive) =
      (observe .rebut z == Observation.positive)) ∧
    classify .negative .positive = none ∧ classify .review .negative = none := by
  exact ⟨fun _ => rfl,rfl,rfl⟩

end Route9
