import NineSampling

namespace NineBand
open Lean.Grind Std ProperFibres ConditionalBits NineSampling
open scoped Classical

variable {K X : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Semiring.natCast
variable (P : Law X K)

theorem markMono {A B : Prop} (ab : A → B) : (mark A : K) ≤ mark B := by
  dsimp only [mark]
  split <;> split <;> grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem binaryMark (A : X → Prop) : binary (fun x => (mark (A x) : K)) := by
  intro x
  dsimp only [mark]
  split <;> simp

/-- The two frequencies use the same m held-out cases. Independence of
    their two events on a case is not required. -/
theorem conditional (m : Nat) (hm : 0 < m) (miss tail : X → K)
    (f : binary miss) (g : binary tail) {b e a δ η : K}
    (trueBound : avg P miss ≤ b + avg P tail)
    (he : 0 < e) (ha : 0 < a) (pe : 1 ≤ 4*((m:K)*e*e*δ)) (pa : 1 ≤ 4*((m:K)*a*a*η)) :
    draws P m (fun u => mark (rate m miss u > b + rate m tail u + e + a)) ≤ δ + η := by
  let A := fun u => outside (rate m miss u) (avg P miss) e
  let B := fun u => outside (rate m tail u) (avg P tail) a
  have c := NineSampling.union P m A B
  have bnd := OrderedAdd.add_le_add (confidence P m hm miss f he pe) (confidence P m hm tail g ha pa)
  apply le_trans _ (le_trans c bnd)
  apply monotone
  intro u
  apply markMono
  unfold A B outside
  grind

/-- Independent validation is sampled after training. The bound for a
    fixed policy is applied inside the expectation over training samples. -/
theorem joint (n m : Nat) (hm : 0 < m) (miss : List X → X → K) (tail : X → K)
    (f : ∀ d, binary (miss d)) (g : binary tail) {b e a δ η γ : K}
    (train : draws P n (fun d => mark (avg P (miss d) > b + avg P tail)) ≤ γ)
    (he : 0 < e) (ha : 0 < a) (pe : 1 ≤ 4*((m:K)*e*e*δ)) (pa : 1 ≤ 4*((m:K)*a*a*η)) :
    draws P n (fun d => draws P m (fun u =>
      mark (rate m (miss d) u > b + rate m tail u + e + a))) ≤ γ + (δ + η) := by
  let T := fun d => avg P (miss d) > b + avg P tail
  let A := fun d u => rate m (miss d) u > b + rate m tail u + e + a
  have pt (d : List X) : draws P m (fun u => mark (A d u)) ≤ mark (T d) + (δ+η) := by
    by_cases bad : T d
    · have bound : draws P m (fun u => mark (A d u)) ≤ 1 := by
        have h := monotone P m (fun u => mark (A d u)) (fun _ => 1)
          (fun _ => by dsimp only [mark]; split <;> grind)
        rwa [fixed] at h
      have pos := OrderedRing.pos_natCast_of_pos (R:=K) m hm
      have pd := OrderedRing.mul_pos (OrderedRing.mul_pos pos he) he
      have Ph := OrderedRing.mul_pos (OrderedRing.mul_pos pos ha) ha
      have dn : 0 ≤ δ := by
        apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pd).mp
        grind
      have en : 0 ≤ η := by
        apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left Ph).mp
        grind
      rw [show (mark (T d) : K) = 1 by exact if_pos bad]
      grind
    · have ok : avg P (miss d) ≤ b + avg P tail := LinearOrder.le_of_not_lt bad
      rw [show (mark (T d) : K) = 0 by exact if_neg bad,AddCommMonoid.zero_add]
      exact conditional P m hm _ _ (f d) g ok he ha pe pa
  have h := monotone P n _ _ pt
  rw [plus,fixed] at h
  exact le_trans h (OrderedAdd.add_le_add train (le_refl _))

end NineBand
