import Contracts
import Capacity

namespace Reach
open LegalAnonymizer.Spec.DistillationBound

/-- Use the existing packing argument once a functional injection is known.
    The auxiliary cut just reads back a finite symbol in exact integer units. -/
theorem count {m n : Nat} (f : Fin m → Fin n)
    (inj : ∀ i j, f i = f j → i = j) : m ≤ n := by
  let c : Capacity.Cut (Fin n) Unit (Fin n) Int :=
    { domain := fun _ => True
      side := fun _ => ()
      encode := id
      goal := fun i => (i.val : Int)
      readout := fun _ i => (i.val : Int)
      dist := fun a b => iabs (a - b)
      viaCenter := by
        intro a b z
        have t := iabs_triangle a z b
        rw [iabs_sub_comm z b] at t
        exact t
      radius := fun _ => 0
      nonneg := by intros; exact Int.le_refl 0
      fits := by
        intro i _
        simp [id, iabs] }
  refine Capacity.packing c m n f (fun _ => True.intro)
    (fun _ _ => rfl) ?_ id (fun _ _ h => h)
  intro i j ne
  change (0 : Int) + 0 < iabs ((↑(f i).val : Int) - ↑(f j).val)
  have diff : (f i).val ≠ (f j).val := fun h => ne (inj i j (Fin.ext h))
  unfold iabs
  split <;> omega

/-- One shared side fibre, possibly different distinguishing continuations
    for every pair. The decoder sees the code *and* that same continuation. -/
theorem futureBits {X U S : Type} {m b k : Nat}
    (valid : X → Prop) (can : X → U → Prop) (side : X → S)
    (code : X → Fin (2^b)) (q : X → U → Int)
    (decode : S → Fin (2^b) → U → Int) (eps : X → U → Int)
    (fit : ∀ x u, valid x → can x u →
      q x u - eps x u ≤ decode (side x) (code x) u ∧
      decode (side x) (code x) u ≤ q x u + eps x u)
    (w : Fin m → X) (inside : ∀ i, valid (w i))
    (same : ∀ i j, side (w i) = side (w j))
    (separated : ∀ i j, i ≠ j → ∃ u, can (w i) u ∧ can (w j) u ∧
      (q (w i) u + eps (w i) u < q (w j) u - eps (w j) u ∨
       q (w j) u + eps (w j) u < q (w i) u - eps (w i) u))
    (bracket : ∀ j, j < k → 2^j < m) : m ≤ 2^b ∧ k ≤ b := by
  have inj : ∀ i j, code (w i) = code (w j) → i = j := by
    intro i j h
    by_cases eq : i = j
    · exact eq
    obtain ⟨u, hi, hj, gap⟩ := separated i j eq
    have a := fit (w i) u (inside i) hi
    have d := fit (w j) u (inside j) hj
    rw [same i j, h] at a
    omega
  have p := count (fun i => code (w i)) inj
  exact ⟨p, Capacity.bitFloor p bracket⟩

end Reach
