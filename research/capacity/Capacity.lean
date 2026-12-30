import AnonMathVerify.DistillationBound

/- Independent research extension. No change to the imported library.
   Distances, scores and costs are in common exact integer units in each statement.
   A finite type here indexes a witness or a code, never all legal facts. -/
namespace Capacity
open LegalAnonymizer.Spec.DistillationBound

/-- The side channel includes every input still readable by the suffix. -/
structure Cut (X Side Code Target : Type) where
  domain : X → Prop
  side : X → Side
  encode : X → Code
  goal : X → Target
  readout : Side → Code → Target
  dist : Target → Target → Int
  viaCenter : ∀ a b z, dist a b ≤ dist a z + dist b z
  radius : X → Int
  nonneg : ∀ x, domain x → 0 ≤ radius x
  fits : ∀ x, domain x → dist (goal x) (readout (side x) (encode x)) ≤ radius x

variable {X Side Code Target : Type}

/-- Variable tolerances, identical bypass. No conclusion for unequal side data. -/
theorem separates (c : Cut X Side Code Target) (x y : X)
    (hx : c.domain x) (hy : c.domain y) (hs : c.side x = c.side y)
    (gap : c.radius x + c.radius y < c.dist (c.goal x) (c.goal y)) :
    c.encode x ≠ c.encode y := by
  intro he
  have a := c.fits x hx
  rw [hs, he] at a
  have b := c.fits y hy
  have t := c.viaCenter (c.goal x) (c.goal y) (c.readout (c.side y) (c.encode y))
  omega

/-- Remove the last point in the domain and its image in the codomain.
    This elementary counting step avoids a dependency on Mathlib. -/
private theorem finiteCount (m n : Nat) (f : Fin m → Fin n)
    (inj : ∀ i j, f i = f j → i = j) : m ≤ n := by
  induction m generalizing n with
  | zero => exact Nat.zero_le _
  | succ m ih =>
    cases n with
    | zero => exact Fin.elim0 (f ⟨m, Nat.lt_succ_self m⟩)
    | succ n =>
      let up : Fin m → Fin (m+1) := fun i => ⟨i.val, Nat.lt_succ_of_lt i.isLt⟩
      let last : Fin (m+1) := ⟨m, Nat.lt_succ_self m⟩
      let v : Fin m → Nat := fun i => (f (up i)).val
      let p := (f last).val
      have missing (i : Fin m) : v i ≠ p := by
        intro h
        have e : up i = last := inj (up i) last (Fin.ext h)
        have hv := congrArg Fin.val e
        have eq : i.val = m := hv
        exact (Nat.ne_of_lt i.isLt) eq
      let shrink : Nat → Nat := fun t => if t < p then t else t-1
      have bound (i : Fin m) : shrink (v i) < n := by
        have hi : v i < n+1 := (f (up i)).isLt
        have hp : p < n+1 := (f last).isLt
        have ne := missing i
        unfold shrink
        split <;> omega
      let g : Fin m → Fin n := fun i => ⟨shrink (v i), bound i⟩
      have gi : ∀ i j, g i = g j → i = j := by
        intro i j h
        have eq : shrink (v i) = shrink (v j) := congrArg Fin.val h
        have ni := missing i
        have nj := missing j
        have ve : v i = v j := by
          unfold shrink at eq
          split at eq <;> split at eq <;> omega
        have e : up i = up j := inj (up i) (up j) (Fin.ext ve)
        have hv := congrArg Fin.val e
        exact Fin.ext hv
      exact Nat.succ_le_succ (ih n g gi)

/-- Only pairs in the same side-information fiber are compared. -/
theorem packing (c : Cut X Side Code Target) (m n : Nat)
    (w : Fin m → X) (valid : ∀ i, c.domain (w i))
    (sideEq : ∀ i j, c.side (w i) = c.side (w j))
    (apart : ∀ i j, i ≠ j →
      c.radius (w i) + c.radius (w j) < c.dist (c.goal (w i)) (c.goal (w j)))
    (store : Code → Fin n)
    (faithful : ∀ i j, store (c.encode (w i)) = store (c.encode (w j)) →
      c.encode (w i) = c.encode (w j)) : m ≤ n := by
  apply finiteCount m n (fun i => store (c.encode (w i)))
  intro i j same
  by_cases h : i = j
  · exact h
  · exact False.elim (separates c _ _ (valid i) (valid j)
      (sideEq i j) (apart i j h) (faithful i j same))

/-- Give k by a power-of-two bracket; no real logarithm or rounding. -/
theorem bitFloor {m b k : Nat} (capacity : m ≤ 2^b)
    (minimal : ∀ j : Nat, j < k → 2^j < m) : k ≤ b := by
  by_cases h : b < k
  · have bad := minimal b h
    omega
  · omega

/-- A final label remains uniquely optimal under a *pairwise*
    certificate. Paths, including their legality constraints, form the type P. -/
theorem stableWinner {P : Type} (s t : P → Int) (winner : P)
    (budget : P → Int)
    (drift : ∀ p, p ≠ winner →
      (t p - s p) - (t winner - s winner) ≤ budget p)
    (gap : ∀ p, p ≠ winner → budget p < s winner - s p) :
    ∀ p, p ≠ winner → t p < t winner := by
  intro p hp
  have h := drift p hp
  have g := gap p hp
  omega

/-- Forward bound for any number of layers. The caller must separately
    justify each local inequality on the actual reachable domain. -/
def propagate (L localErr : Nat → Int) (initial : Int) : Nat → Int
  | 0 => initial
  | n+1 => L n * propagate L localErr initial n + localErr n

theorem chain (e L localErr : Nat → Int) (initial : Int)
    (start : e 0 ≤ initial) (pos : ∀ n, 0 ≤ L n)
    (step : ∀ n, e (n+1) ≤ L n * e n + localErr n) :
    ∀ n, e n ≤ propagate L localErr initial n := by
  intro n
  induction n with
  | zero => exact start
  | succ n ih =>
    have le := Int.mul_le_mul_of_nonneg_left ih (pos n)
    have h := step n
    rw [propagate]
    omega

/-- Refines T4-5. Common payoff slopes cancel in an action comparison. -/
def slope (r : Bool → Bool → Int) (a : Bool) := r a true - r a false

theorem pairedRegret (S p teacher q E eps D : Int)
    (r : Bool → Bool → Int) (a : Bool)
    (hd : 0 ≤ D) (hq : iabs (q - teacher) ≤ E)
    (ht : iabs (teacher - p) ≤ eps)
    (sensitivity : iabs (slope r a - slope r (greedyAction S q r)) ≤ D) :
    predictedValueScaled S p r a ≤
      predictedValueScaled S p r (greedyAction S q r) + D * (E + eps) := by
  have err : iabs (p - q) ≤ E + eps := by
    rw [iabs_sub_comm]
    exact distillation_pointwise_triangle q teacher p E eps hq ht
  have aux (b : Bool) : predictedValueScaled S p r b - predictedValueScaled S q r b =
      (p - q) * slope r b := by
    unfold predictedValueScaled expBernScaled slope
    simp only [Int.mul_sub, Int.sub_mul]
    omega
  have bound := (iabs_le_iff _ _).mp (iabs_mul_le hd err sensitivity)
  have h := bound.2
  rw [Int.mul_sub] at h
  have left := aux a
  have right := aux (greedyAction S q r)
  have choose := greedyAction_maximizes S q r a
  omega

/-- T4-7 with a noisy second source and an explicit mixing/fit residual.
    No divisibility assumption for the student output q. -/
theorem imperfectMix (w g t y p q residual : Int) (hw : 0 ≤ w) (hg : 0 ≤ g)
    (fit : iabs ((w+g)*q - (w*t + g*y)) ≤ residual) :
    iabs ((w+g)*q - (w+g)*p) ≤
      residual + w * iabs (t-p) + g * iabs (y-p) := by
  have a := iabs_triangle ((w+g)*q) (w*t+g*y) ((w+g)*p)
  have b := iabs_triangle (w*t+g*y) (w*p+g*y) ((w+g)*p)
  have l : w*t+g*y - (w*p+g*y) = w*(t-p) := by rw [Int.mul_sub]; omega
  have r : w*p+g*y - (w+g)*p = g*(y-p) := by rw [Int.add_mul, Int.mul_sub]; omega
  have ew : iabs w = w := by unfold iabs; exact if_pos hw
  have eg : iabs g = g := by unfold iabs; exact if_pos hg
  rw [l, r, iabs_mul, iabs_mul, ew, eg] at b
  omega

end Capacity
