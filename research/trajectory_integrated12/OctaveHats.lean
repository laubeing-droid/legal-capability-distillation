import Init

namespace OctaveHats

def node (a : Rat) (j : Nat) := a * 2^j

-- Equality at an interior node selects the cell to its left.
def index (z a : Rat) : Nat → Nat
  | 0 => 0
  | n+1 => if z ≤ 2*a then 0 else index z (2*a) n + 1

theorem next (a : Rat) (j : Nat) :
    node a (j+1) = node (2*a) j ∧ node a (j+1) = 2 * node a j := by
  unfold node
  rw [Rat.pow_succ]
  grind

theorem positive {a : Rat} (ha : 0 < a) (i : Nat) : 0 < node a i :=
  Rat.mul_pos ha (Rat.pow_pos (by decide))

theorem monotone {a : Rat} (ha : 0 < a) {i j : Nat} (h : i ≤ j) :
    node a i ≤ node a j := by
  induction j with
  | zero => have e : i = 0 := by omega
            rw [e]
            exact Rat.le_refl
  | succ j ih =>
    by_cases m : i = j+1
    · rw [m]; exact Rat.le_refl
    have := ih (by omega)
    have p := positive ha j
    rw [(next a j).2]
    grind

theorem located (z a : Rat) (n : Nat) (lo : a ≤ z) (hi : z ≤ node a (n+1)) :
    let j := index z a n
    j ≤ n ∧ node a j ≤ z ∧ z ≤ 2 * node a j := by
  induction n generalizing a with
  | zero =>
    simp [node,index] at hi ⊢
    grind
  | succ n ih =>
    dsimp only
    rw [index]
    split
    · simp [node]; grind
    · rw [(next _ _).1] at hi
      have t := ih (2*a) (by grind) hi
      dsimp only at t
      rw [(next _ _).1]
      exact ⟨Nat.succ_le_succ t.1,t.2⟩

-- The fuel is only a termination limit. Evaluation stops on the first hit.
def fuel (q : Rat) := q.ceil.toNat

theorem covered (q : Rat) : q ≤ (2:Rat)^(fuel q) := by
  have h (n : Nat) : (n:Rat)+1 ≤ (2:Rat)^n := by
    induction n with
    | zero => simp; grind
    | succ n ih =>
      rw [Rat.pow_succ,Rat.natCast_add]
      have t := Rat.natCast_nonneg (a:=n)
      have e : ((1:Nat):Rat) = 1 := rfl
      grind
  have cp : q ≤ (q.ceil:Rat) := Rat.le_ceil
  have cx : (q.ceil:Rat) ≤ ((q.ceil.toNat:Int):Rat) :=
    Rat.intCast_le_intCast.mpr (by omega)
  have es : ((q.ceil.toNat:Int):Rat) = (fuel q:Rat) := by rfl
  rw [es] at cx
  have := h (fuel q)
  grind

def anchor (q : Rat) := node 1 (index q 1 (fuel q))
theorem bracket {q : Rat} (h : 1 ≤ q) : anchor q ≤ q ∧ q ≤ 2 * anchor q := by
  apply (located q 1 (fuel q) h ?_).2
  have t := covered q
  rw [(next 1 _).2]
  unfold node
  grind

def base (σ : Rat) := if 1 ≤ σ then anchor σ else (2 * anchor σ⁻¹)⁻¹

theorem dyadic {σ : Rat} (h : 0 < σ) :
    (∃ j : Nat, base σ = (2:Rat)^j ∨ base σ = ((2:Rat)^j)⁻¹) ∧
    0 < base σ ∧ base σ ≤ σ ∧ σ ≤ 2 * base σ := by
  unfold base
  split
  next le =>
    refine ⟨⟨_,Or.inl (Rat.one_mul (2^index σ 1 (fuel σ)))⟩,positive (by decide) _,bracket le⟩
  next lt =>
    have l := Rat.inv_pos.mpr h
    have t : 1 ≤ σ⁻¹ := by
      have eq := Rat.mul_inv_cancel _ (show σ ≠ 0 by grind)
      apply Rat.le_of_mul_le_mul_left _ h
      grind
    have a : 0 < anchor σ⁻¹ := positive (by decide) _
    have p : 0 < 2 * anchor σ⁻¹ := by grind
    have v := Rat.inv_pos.mpr p
    have eq := Rat.mul_inv_cancel _ (show σ ≠ 0 by grind)
    have e := Rat.mul_inv_cancel _ (show 2 * anchor σ⁻¹ ≠ 0 by grind)
    obtain ⟨lo,hi⟩ := bracket t
    refine ⟨⟨index σ⁻¹ 1 (fuel σ⁻¹) + 1,Or.inr ?_⟩,v,?_,?_⟩
    · unfold anchor node
      rw [Rat.pow_succ,Rat.one_mul,Rat.mul_comm]
    · apply Rat.le_of_mul_le_mul_left _ p
      have r := Rat.mul_le_mul_of_nonneg_left hi (Rat.le_of_lt h)
      grind
    · apply Rat.le_of_mul_le_mul_left _ p
      have r := Rat.mul_le_mul_of_nonneg_left lo (Rat.le_of_lt h)
      grind

def lastIndex (a B : Rat) := index B a (fuel (B/a))

theorem span {a B : Rat} (ha : 0 < a) (hb : a ≤ B) :
    node a (lastIndex a B) ≤ B ∧ B ≤ 2 * node a (lastIndex a B) := by
  apply (located B a (fuel (B/a)) hb ?_).2
  have t := Rat.mul_le_mul_of_nonneg_right (covered (B/a)) (Rat.le_of_lt ha)
  rw [Rat.div_mul_cancel (show a ≠ 0 by grind)] at t
  rw [(next _ _).2]
  unfold node
  grind

def select (σ B z : Rat) := index z (base σ) (lastIndex (base σ) B)

theorem hit {σ B z : Rat} (h : 0 < σ) (lo : σ ≤ z) (hi : z ≤ B) :
    let a := base σ
    let j := select σ B z
    j ≤ lastIndex a B ∧ σ ≤ 2 * node a j ∧ node a j ≤ z ∧ z ≤ 2 * node a j := by
  obtain ⟨_,p,l,u⟩ := dyadic h
  have endpt := (span p (show base σ ≤ B by grind)).2
  have top : z ≤ node (base σ) (lastIndex (base σ) B+1) := by
    rw [(next _ _).2]; grind
  have t := located z (base σ) (lastIndex (base σ) B) (by grind) top
  have m := monotone p (Nat.zero_le (select σ B z))
  simp only [show node (base σ) 0 = base σ by simp [node]] at m
  exact ⟨t.1,by grind,t.2⟩

def relu (x : Rat) := if x ≤ 0 then 0 else x
def hat (a z : Rat) :=
  let t := z/a
  relu (2*t-1) - 3 * relu (t-1) + relu (t-2)

theorem hinges {a z : Rat} (p : 0 < a) (lo : a ≤ z) (hi : z ≤ 2*a) :
    0 ≤ hat a z ∧ 0 ≤ hat (2*a) z ∧ hat a z + hat (2*a) z = 1 := by
  have h : 0 < 2*a := by grind
  have l : ¬ z/a < 1 := by rw [Rat.div_lt_iff p]; grind
  have u : ¬ 2 < z/a := by rw [Rat.lt_div_iff p]; grind
  have eq : z/a = 2*(z/(2*a)) := by
    have m := Rat.div_mul_cancel (a:=z) (b:=a) (by grind)
    have n := Rat.div_mul_cancel (a:=z) (b:=2*a) (by grind)
    apply Rat.le_antisymm
    · apply Rat.le_of_mul_le_mul_right _ p; grind
    · apply Rat.le_of_mul_le_mul_right _ p; grind
  unfold hat relu
  grind

theorem inactive {a z : Rat} (p : 0 < a) (off : z ≤ a/2 ∨ 2*a ≤ z) :
    hat a z = 0 := by
  have gap : z/a ≤ 1/2 ∨ 2 ≤ z/a := by
    rcases off with h|h
    · left; have : ¬ 1/2 < z/a := by rw [Rat.lt_div_iff p]; grind
      grind
    · right; have : ¬ z/a < 2 := by rw [Rat.div_lt_iff p]; grind
      grind
  unfold hat relu
  grind

theorem sparse {a z : Rat} {j : Nat} (p : 0 < a)
    (lo : node a j ≤ z) (hi : z ≤ 2 * node a j) (i : Nat) (left : i ≠ j)
    (right : i ≠ j+1) : hat (node a i) z = 0 := by
  apply inactive (positive p i)
  by_cases h : i < j
  · have e := monotone p (show i+1 ≤ j by omega)
    rw [(next a i).2] at e
    right; grind
  · have e := monotone p (show j+1+1 ≤ i by omega)
    rw [(next a (j+1)).2,(next a j).2] at e
    left; grind

end OctaveHats
