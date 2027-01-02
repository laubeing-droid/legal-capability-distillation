import ConditionalBits

namespace NineSampling
open Lean.Grind Std ProperFibres ConditionalBits
open scoped Classical

variable {K X Y : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Semiring.natCast

/-- Ordered samples with replacement, integrated by independent draws. -/
def draws (P : Law X K) : Nat → (List X → K) → K
  | 0, f => f []
  | n+1, f => avg P (fun x => draws P n (fun xs => f (x::xs)))

noncomputable def mark (A : Prop) : K := if A then 1 else 0

def rate (n : Nat) (f : X → K) (xs : List X) : K := total xs f / (n:K)

def binary (f : X → K) := ∀ x, f x = 0 ∨ f x = 1

def outside (a b e : K) := a > b+e ∨ b > a+e

variable (P : Law X K)

theorem avgLE (f g : X → K) (h : ∀ x, f x ≤ g x) : avg P f ≤ avg P g := by
  apply (ProperFibres.compare _ _ _ _).1
  intro x hx
  exact OrderedRing.mul_le_mul_of_nonneg_left (h x) (le_of_lt (P.pos x hx))

theorem monotone (n : Nat) (f g : List X → K) (h : ∀ xs, f xs ≤ g xs) :
    draws P n f ≤ draws P n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    rw [draws,draws]
    exact avgLE P _ _ (fun x => ih _ _ (fun xs => h (x::xs)))

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem linear (n : Nat) (f g : List X → K) (a b : K) :
    draws P n (fun xs => a*f xs + b*g xs) = a*draws P n f + b*draws P n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih =>
    rw [draws,draws,draws]
    have eq := combine P (fun x => draws P n (fun xs => f (x::xs)))
      (fun x => draws P n (fun xs => g (x::xs))) a b
    rw [←eq]
    apply congrArg (avg P)
    funext x
    exact ih _ _

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem fixed (n : Nat) (a : K) : draws P n (fun _ => a) = a := by
  induction n with
  | zero => rfl
  | succ n ih => rw [draws]; simp only [ih,constant]

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem times (n : Nat) (f : List X → K) (a : K) :
    draws P n (fun xs => a*f xs) = a*draws P n f := by
  simpa only [Semiring.zero_mul,Semiring.add_zero] using linear P n f f a 0

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem plus (n : Nat) (f g : List X → K) :
    draws P n (fun xs => f xs + g xs) = draws P n f + draws P n g := by
  simpa only [Semiring.one_mul] using linear P n f g 1 1

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem moment (n : Nat) (f : X → K) (hf : binary f) (s : K) :
    draws P n (fun xs => (s + total xs f - (n:K)*avg P f)*(s + total xs f - (n:K)*avg P f))
      = s*s + (n:K)*avg P f*(1-avg P f) := by
  induction n generalizing s with
  | zero =>
    simp only [draws, total, List.map_nil,List.sum_nil,Semiring.natCast_zero]
    grind
  | succ n ih =>
    let p := avg P f
    let c := (s-p)*(s-p) + (n:K)*p*(1-p)
    let a := 1 + s+s-p-p
    rw [draws,Semiring.natCast_succ]
    have pt (x : X) :
        draws P n (fun xs => (s + total (x::xs) f - ((n:K)+1)*p)*
          (s + total (x::xs) f - ((n:K)+1)*p)) = a*f x + 1*c := by
      have id (xs : List X) : s + total (x::xs) f - ((n:K)+1)*p =
          (s + f x - p) + total xs f - (n:K)*p := by
        simp only [total,List.map_cons,List.sum_cons]
        grind
      simp only [id]
      unfold p
      rw [ih]
      unfold a c p
      cases hf x <;> grind
    have key := combine P f (fun _ => c) a 1
    rw [constant] at key
    have h := congrArg (avg P) (funext pt)
    rw [key] at h
    rw [h]
    unfold a c p
    grind

private theorem squareNonneg (x : K) : 0 ≤ x*x := by
  cases le_total (a:=0) (b:=x) with
  | inl h => exact OrderedRing.mul_nonneg h h
  | inr h =>
    have := OrderedRing.mul_nonneg (show 0 ≤ -x by grind) (show 0 ≤ -x by grind)
    grind

private theorem deviation {a b e : K} (he : 0 ≤ e) :
    e*e*mark (outside a b e) ≤ (a-b)*(a-b) := by
  unfold mark
  split
  · next bad =>
      cases bad with
      | inl h =>
        have := OrderedRing.mul_pos (show 0 < a-b-e by grind) (show 0 < a-b+e by grind)
        grind
      | inr h =>
        have := OrderedRing.mul_pos (show 0 < b-a-e by grind) (show 0 < b-a+e by grind)
        grind
  · rw [Semiring.mul_zero]
    exact squareNonneg _

theorem chebyshev (n : Nat) (hn : 0 < n) (f : X → K) (hf : binary f)
    (e : K) (he : 0 ≤ e) :
    (n:K)*e*e*draws P n (fun xs => mark (outside (rate n f xs) (avg P f) e))
       ≤ avg P f*(1-avg P f) := by
  have pos := OrderedRing.pos_natCast_of_pos (R:=K) n hn
  let A := fun xs => (mark (outside (rate n f xs) (avg P f) e) : K)
  let V := fun xs => (0 + total xs f - (n:K)*avg P f)*(0 + total xs f - (n:K)*avg P f)
  have pt (xs : List X) : ((n:K)*((n:K)*e*e))*A xs ≤ V xs := by
    have est := deviation (a:=rate n f xs) (b:=avg P f) he
    have b := OrderedRing.mul_le_mul_of_nonneg_left est (le_of_lt (OrderedRing.mul_pos pos pos))
    have eq : rate n f xs * (n:K) = total xs f := Field.div_mul_cancel (Preorder.ne_of_gt pos)
    unfold V A
    rw [←eq]
    grind
  have bound := monotone P n _ _ pt
  rw [times] at bound
  unfold V at bound
  rw [moment P n f hf 0] at bound
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left pos).mp
  change (n:K)*((n:K)*e*e*draws P n A) ≤ _
  grind

/-- Both tails, including estimation of the long-tail probability itself. -/
theorem confidence (n : Nat) (hn : 0 < n) (f : X → K) (hf : binary f)
    {e δ : K} (he : 0 < e) (budget : 1 ≤ 4*((n:K)*e*e*δ)) :
    draws P n (fun xs => mark (outside (rate n f xs) (avg P f) e)) ≤ δ := by
  have pos := OrderedRing.pos_natCast_of_pos (R:=K) n hn
  have a := chebyshev P n hn f hf e (le_of_lt he)
  have b := squareNonneg (1-2*avg P f)
  apply (Field.IsOrdered.mul_le_mul_iff_of_pos_left
    (OrderedRing.mul_pos (OrderedRing.mul_pos pos he) he)).mp
  grind

theorem union (n : Nat) (A B : List X → Prop) :
    draws P n (fun u => mark (A u ∨ B u)) ≤
      draws P n (fun u => mark (A u)) + draws P n (fun u => mark (B u)) := by
  rw [←plus]
  apply monotone
  intro u
  unfold mark
  split <;> split <;> split <;> grind

theorem anyEvent (n : Nat) (menu : List Y) (A : Y → List X → Prop)
    (δ : Y → K) (control : ∀ i ∈ menu, draws P n (fun u => mark (A i u)) ≤ δ i) :
    draws P n (fun u => mark (∃ i ∈ menu, A i u)) ≤ total menu δ := by
  induction menu with
  | nil =>
    simp only [List.not_mem_nil, false_and, exists_false, mark, if_neg, not_false_eq_true,
      fixed, total,List.map_nil,List.sum_nil]
    exact le_refl _
  | cons i ys ih =>
    have b := union P n (A i) (fun u => ∃ j ∈ ys, A j u)
    have x := control i (by simp)
    have y := ih (fun j m => control j (List.mem_cons_of_mem _ m))
    have eq (u : List X) : (∃ j ∈ i::ys, A j u) ↔ A i u ∨ ∃ j ∈ ys, A j u := by
      constructor
      · rintro ⟨j,hj,a⟩
        rcases List.mem_cons.mp hj with h|h
        · subst j; exact Or.inl a
        · exact Or.inr ⟨j,h,a⟩
      · rintro (a|⟨j,hj,a⟩)
        · exact ⟨i,by simp,a⟩
        · exact ⟨j,List.mem_cons_of_mem _ hj,a⟩
    simp only [eq]
    change _ ≤ δ i + total ys δ
    exact le_trans b (OrderedAdd.add_le_add x y)

/-- A selector may inspect the test sample. Pay for every predeclared look. -/
theorem selected (n : Nat) (menu : List Y) (A : Y → List X → Prop)
    (choose : List X → Y) (inMenu : ∀ u, choose u ∈ menu)
    (δ : Y → K) (control : ∀ i ∈ menu, draws P n (fun u => mark (A i u)) ≤ δ i) :
    draws P n (fun u => mark (A (choose u) u)) ≤ total menu δ := by
  refine le_trans (monotone P n _ _ ?_) (anyEvent P n menu A δ control)
  intro u
  unfold mark
  by_cases h : A (choose u) u
  · have e : ∃ i ∈ menu, A i u := ⟨_,inMenu u,h⟩
    rw [if_pos h,if_pos e]
    exact le_refl _
  · rw [if_neg h]
    split <;> grind

end NineSampling
