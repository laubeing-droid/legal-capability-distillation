import Envelope34
import Schedule34
import Identify34
import Scale34

namespace Boundary34
open Envelope34 Cell18

-- A singleton computed on a malformed box can be vacuous. Require an
-- actual point and check it before presenting any numerical certificate.
def inside : List Box → List Int → Bool
  | [],[] => true
  | b::bs, x::xs => decide (b.lo ≤ x ∧ x ≤ b.hi) && inside bs xs
  | _,_ => false

theorem insideIff (bs : List Box) (xs : List Int) : inside bs xs = true ↔ Covers bs xs := by
  induction bs generalizing xs with
  | nil =>
    cases xs with
    | nil => exact ⟨fun _ => ⟨rfl,by simp⟩,fun _ => rfl⟩
    | cons x xs => simp [inside,Covers]
  | cons b bs ih =>
    cases xs with
    | nil => simp [inside,Covers]
    | cons x xs =>
      simp only [inside,Bool.and_eq_true,decide_eq_true_eq,ih]
      constructor
      · rintro ⟨hx,hl,h⟩
        refine ⟨by simp [hl],?_⟩
        intro i a ha
        cases i with
        | zero =>
          have e : b = a := Option.some.inj ha
          exact ⟨x,rfl,e ▸ (show b.covers x from hx)⟩
        | succ j => exact h j a ha
      · rintro ⟨hl,h⟩
        obtain ⟨z,hz,hc⟩ := h 0 b rfl
        have ez : x = z := Option.some.inj hz
        exact ⟨ez ▸ hc, Nat.succ.inj hl,fun i a ha => h (i+1) a ha⟩

def witnessed (g : Net) (bs : List Box) (port : Nat) (xs : List Int) :=
  if inside bs xs then certify g bs port else none

theorem notVacuous (g : Net) (bs : List Box) (port : Nat) (xs : List Int) (v : Int)
    (h : witnessed g bs port xs = some v) :
    Covers bs xs ∧ (∃ ys, run g xs = some ys ∧ ys[port]? = some v) ∧
    ∀ zs, Covers bs zs → ∃ out, run g zs = some out ∧ out[port]? = some v := by
  unfold witnessed at h
  split at h
  · rename_i e
    have c := (insideIff _ _).mp e
    exact ⟨c, constantAt g bs port v h xs c,constantAt g bs port v h⟩
  · contradiction

theorem emptyBox :
    let g : Net := [⟨0,0,.scale 0⟩]
    let bs : List Box := [⟨1,0⟩]
    certify g bs 0 = some 0 ∧ ∀ xs, witnessed g bs 0 xs = none := by
  refine ⟨rfl,?_⟩
  intro xs
  cases xs with
  | nil => rfl
  | cons x xs =>
    have bad : ¬(1 ≤ x ∧ x ≤ 0) := by omega
    simp [witnessed,inside,bad]

theorem scaledWitness (d : Int) (lo : 10 ≤ d) (hi : d ≤ 15) :
    witnessed Scale34.reduced Scale34.enclosure 0 [d,100,0] = some 0 ∧
    Scale34.view Scale34.raw 100 d = some 0 := by
  have h : inside Scale34.enclosure [d,100,0] = true := by
    simp [inside,Scale34.enclosure,lo,hi]
  exact ⟨by rw [witnessed,if_pos h]; exact Scale34.localEvidence.2.2.2,
    (Scale34.delivered d lo hi).1⟩

-- Uniform product on (x,y). Outcomes are independent, but y's charge
-- depends on x even when y is asked first. Only executed queries are billed.
def costY (x : Bool) := if x then 1 else 5
def cost (xFirst x y : Bool) :=
  if xFirst then 2 + (if x then 0 else costY x)
  else costY x + (if y then 0 else 2)

def four (f : Bool → Bool → Nat) :=
  f false false + f false true + f true false + f true true

def bx : Schedule34.Block := ⟨0,1/2,2,by decide +kernel,by decide +kernel,by decide +kernel⟩
def bySlot : Schedule34.Block := ⟨1,1/2,3,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem dependentPrice :
    four (fun x _ => costY x) = 4 * 3 ∧
    Schedule34.prior .any bx bySlot = true ∧
    four (cost true) = 18 ∧ four (cost false) = 16 ∧
    four (cost false) < four (cost true) := by
  decide +kernel

-- Even when the trial law is unchanged it need not preserve case-level decisions.
theorem equalRate :
    four (fun x _ => if x then 1 else 0) = four (fun x _ => if !x then 1 else 0) ∧
    ∀ x : Bool, x ≠ !x := by
  decide

-- Exact fit on the anchor and the separating probe cannot test library membership.
theorem absent :
    let outside (i : Int) := max 15 (min 31 i)
    let model := Identify34.value (Identify34.d,Identify34.direct)
    outside 15 = model (Identify34.day 15) ∧
    outside 31 = model (Identify34.day 31) ∧
    outside 14 ≠ model (Identify34.day 14) := by
  decide

end Boundary34
