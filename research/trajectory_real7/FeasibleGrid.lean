import Std

namespace FeasibleGrid

/-! Finite rational list sums and rational lengths. -/

def rsum {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | x :: xs => f x + rsum f xs

@[simp] theorem rsum_nil {α : Type} (f : α → Rat) : rsum f [] = 0 := rfl

@[simp] theorem rsum_cons {α : Type} (f : α → Rat) (x : α) (xs : List α) :
    rsum f (x :: xs) = f x + rsum f xs := rfl

def rlength {α : Type} : List α → Rat
  | [] => 0
  | _ :: xs => rlength xs + 1

@[simp] theorem rlength_nil {α : Type} : rlength ([] : List α) = 0 := rfl

@[simp] theorem rlength_cons {α : Type} (x : α) (xs : List α) :
    rlength (x :: xs) = rlength xs + 1 := rfl

theorem rsum_congr {α : Type} (f g : α → Rat) :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → rsum f l = rsum g l
  | [], _ => rfl
  | x :: xs, h => by
      have hx : f x = g x := h x (by simp)
      have htail : ∀ y ∈ xs, f y = g y := by
        intro y hy
        exact h y (by simp [hy])
      change f x + rsum f xs = g x + rsum g xs
      rw [hx, rsum_congr f g xs htail]

theorem rsum_nonneg {α : Type} (f : α → Rat) :
    ∀ (l : List α), (∀ x ∈ l, 0 ≤ f x) → 0 ≤ rsum f l
  | [], _ => by
      show (0 : Rat) ≤ 0
      exact Rat.le_refl
  | x :: xs, h => by
      have hx : 0 ≤ f x := h x (by simp)
      have htail : ∀ y ∈ xs, 0 ≤ f y := by
        intro y hy
        exact h y (by simp [hy])
      change 0 ≤ f x + rsum f xs
      exact Rat.add_nonneg hx (rsum_nonneg f xs htail)

theorem rat_add_le_add {a b c d : Rat} (hab : a ≤ b) (hcd : c ≤ d) :
    a + c ≤ b + d := by
  have h1 : 0 ≤ b - a := (Rat.le_iff_sub_nonneg _ _).mp hab
  have h2 : 0 ≤ d - c := (Rat.le_iff_sub_nonneg _ _).mp hcd
  have hsum : 0 ≤ (b - a) + (d - c) := Rat.add_nonneg h1 h2
  have hdiff : (b - a) + (d - c) = (b + d) - (a + c) := by grind
  rw [hdiff] at hsum
  exact (Rat.le_iff_sub_nonneg _ _).mpr hsum

theorem rsum_le {α : Type} (f g : α → Rat) :
    ∀ (l : List α), (∀ x ∈ l, f x ≤ g x) → rsum f l ≤ rsum g l
  | [], _ => by
      show (0 : Rat) ≤ 0
      exact Rat.le_refl
  | x :: xs, h => by
      have hx : f x ≤ g x := h x (by simp)
      have htail : ∀ y ∈ xs, f y ≤ g y := by
        intro y hy
        exact h y (by simp [hy])
      change f x + rsum f xs ≤ g x + rsum g xs
      exact rat_add_le_add hx (rsum_le f g xs htail)

theorem rsum_sub {α : Type} (f g : α → Rat) :
    ∀ (l : List α), rsum (fun x => f x - g x) l = rsum f l - rsum g l
  | [] => by
      change (0 : Rat) = 0 - 0
      grind
  | x :: xs => by
      change (f x - g x) + rsum (fun y => f y - g y) xs =
        (f x + rsum f xs) - (g x + rsum g xs)
      rw [rsum_sub f g xs]
      grind

theorem rsum_mul_const {α : Type} (f : α → Rat) (c : Rat) :
    ∀ (l : List α), rsum (fun x => f x * c) l = rsum f l * c
  | [] => by
      change (0 : Rat) = 0 * c
      grind
  | x :: xs => by
      change f x * c + rsum (fun y => f y * c) xs =
        (f x + rsum f xs) * c
      rw [rsum_mul_const f c xs]
      grind

theorem rsum_const {α : Type} (c : Rat) :
    ∀ (l : List α), rsum (fun _ : α => c) l = rlength l * c
  | [] => by
      change (0 : Rat) = 0 * c
      grind
  | _ :: xs => by
      change c + rsum (fun _ : α => c) xs = (rlength xs + 1) * c
      rw [rsum_const c xs]
      grind

/-! Order helpers over Rat. -/

theorem rat_mul_le_mul_right_of_nonneg {a b c : Rat}
    (hc : 0 ≤ c) (hab : a ≤ b) : a * c ≤ b * c := by
  have hba : 0 ≤ b - a := (Rat.le_iff_sub_nonneg _ _).mp hab
  have hmul : 0 ≤ (b - a) * c := Rat.mul_nonneg hba hc
  have hdiff : (b - a) * c = b * c - a * c := by grind
  rw [hdiff] at hmul
  exact (Rat.le_iff_sub_nonneg _ _).mpr hmul

theorem rat_mul_le_mul_left_of_nonneg {a b c : Rat}
    (hc : 0 ≤ c) (hab : a ≤ b) : c * a ≤ c * b := by
  have hba : 0 ≤ b - a := (Rat.le_iff_sub_nonneg _ _).mp hab
  have hmul : 0 ≤ c * (b - a) := Rat.mul_nonneg hc hba
  have hdiff : c * (b - a) = c * b - c * a := by grind
  rw [hdiff] at hmul
  exact (Rat.le_iff_sub_nonneg _ _).mpr hmul

/-! Grid rounding of a nonnegative rational. -/

def gridPoint (x : Rat) (m : Nat) : Rat :=
  ((Rat.floor (x * (m : Rat)) : Int) : Rat) * (m : Rat)⁻¹

theorem mul_den_cancel (a : Rat) (m : Nat) (hm : (0 : Rat) < (m : Rat)) :
    (a * (m : Rat)) * (m : Rat)⁻¹ = a := by
  have hmne : (m : Rat) ≠ 0 := Rat.ne_of_gt hm
  calc
    (a * (m : Rat)) * (m : Rat)⁻¹ = a * ((m : Rat) * (m : Rat)⁻¹) := by grind
    _ = a * 1 := by rw [Rat.mul_inv_cancel _ hmne]
    _ = a := by grind

theorem inv_den_pos (m : Nat) (hm : (0 : Rat) < (m : Rat)) :
    (0 : Rat) < (m : Rat)⁻¹ := by
  rw [Rat.inv_pos]
  exact hm

theorem inv_den_nonneg (m : Nat) (hm : (0 : Rat) < (m : Rat)) :
    0 ≤ (m : Rat)⁻¹ := Rat.le_of_lt (inv_den_pos m hm)

theorem gridPoint_le (x : Rat) (m : Nat) (hm : (0 : Rat) < (m : Rat)) :
    gridPoint x m ≤ x := by
  have hinv : 0 ≤ (m : Rat)⁻¹ := inv_den_nonneg m hm
  have hfloor : ((Rat.floor (x * (m : Rat)) : Int) : Rat) ≤ x * (m : Rat) :=
    Rat.floor_le (x * (m : Rat))
  have hmul := rat_mul_le_mul_right_of_nonneg hinv hfloor
  calc
    gridPoint x m = ((Rat.floor (x * (m : Rat)) : Int) : Rat) * (m : Rat)⁻¹ := rfl
    _ ≤ (x * (m : Rat)) * (m : Rat)⁻¹ := hmul
    _ = x := mul_den_cancel x m hm

theorem gridPoint_le_add_inv (x : Rat) (m : Nat) (hm : (0 : Rat) < (m : Rat)) :
    x ≤ gridPoint x m + (m : Rat)⁻¹ := by
  have hinv : 0 ≤ (m : Rat)⁻¹ := inv_den_nonneg m hm
  have hlt : x * (m : Rat) <
      ((Rat.floor (x * (m : Rat)) : Int) : Rat) + 1 := by
    simpa only [Rat.intCast_add, Rat.intCast_one] using Rat.lt_floor_add_one (x * (m : Rat))
  have hle : x * (m : Rat) ≤
      ((Rat.floor (x * (m : Rat)) : Int) : Rat) + 1 := Rat.le_of_lt hlt
  have hmul := rat_mul_le_mul_right_of_nonneg hinv hle
  calc
    x = (x * (m : Rat)) * (m : Rat)⁻¹ := (mul_den_cancel x m hm).symm
    _ ≤ (((Rat.floor (x * (m : Rat)) : Int) : Rat) + 1) * (m : Rat)⁻¹ := hmul
    _ = gridPoint x m + (m : Rat)⁻¹ := by
        unfold gridPoint
        grind

theorem gridPoint_nonneg (x : Rat) (m : Nat) (hm : (0 : Rat) < (m : Rat))
    (hx : 0 ≤ x) : 0 ≤ gridPoint x m := by
  unfold gridPoint
  have hxm : 0 ≤ x * (m : Rat) := Rat.mul_nonneg hx (Rat.le_of_lt hm)
  have hz_int : (0 : Int) ≤ Rat.floor (x * (m : Rat)) := by
    exact Rat.le_floor_iff.mpr hxm
  have hz_rat : (0 : Rat) ≤ ((Rat.floor (x * (m : Rat)) : Int) : Rat) := by
    rw [Rat.intCast_nonneg]
    exact hz_int
  have hinv : 0 ≤ (m : Rat)⁻¹ := inv_den_nonneg m hm
  exact Rat.mul_nonneg hz_rat hinv

/-! One input row, with an already selected minimum-loss allowed output. -/

structure InputRow where
  weight : Rat
  hWeight : 0 ≤ weight
  selected : Nat
  others : List Nat
  hSelectedNotMem : selected ∉ others
  hOthersNodup : others.Nodup
  p : Nat → Rat
  hPnonneg : ∀ o, 0 ≤ p o
  hPoutside : ∀ o, o ≠ selected → o ∉ others → p o = 0
  hPsum : p selected + rsum p others = 1
  loss : Nat → Rat
  hLossNonneg : ∀ o, o = selected ∨ o ∈ others → 0 ≤ loss o
  hMin : ∀ o ∈ others, loss selected ≤ loss o

def rowGrid (R : InputRow) (m : Nat) : Nat → Rat :=
  fun o => gridPoint (R.p o) m

def rowQ (R : InputRow) (m : Nat) : Nat → Rat :=
  fun o =>
    if o = R.selected then
      1 - rsum (rowGrid R m) R.others
    else if o ∈ R.others then
      rowGrid R m o
    else
      0

theorem rowQ_selected (R : InputRow) (m : Nat) :
    rowQ R m R.selected = 1 - rsum (rowGrid R m) R.others := by
  simp [rowQ]

theorem rowQ_others (R : InputRow) (m : Nat) {o : Nat} (ho : o ∈ R.others) :
    rowQ R m o = rowGrid R m o := by
  have hne : o ≠ R.selected := by
    intro h
    apply R.hSelectedNotMem
    rw [← h]
    exact ho
  simp [rowQ, hne, ho]

theorem rowQ_outside (R : InputRow) (m : Nat) {o : Nat}
    (ho : o ∉ R.selected :: R.others) : rowQ R m o = 0 := by
  have hne : o ≠ R.selected := by
    intro h
    apply ho
    simp [h]
  have hnot : o ∉ R.others := by
    intro hmem
    apply ho
    simp [hmem]
  simp [rowQ, hne, hnot]

theorem rowQ_support_permitted (R : InputRow) (m : Nat) {o : Nat}
    (h : rowQ R m o ≠ 0) : o ∈ R.selected :: R.others := by
  by_cases hmem : o ∈ R.selected :: R.others
  · exact hmem
  · exact False.elim (h (rowQ_outside R m hmem))

theorem rowQ_selected_sub (R : InputRow) (m : Nat) :
    rowQ R m R.selected - R.p R.selected =
      rsum (fun o => R.p o - rowGrid R m o) R.others := by
  rw [rowQ_selected]
  calc
    (1 - rsum (rowGrid R m) R.others) - R.p R.selected
        = (R.p R.selected + rsum R.p R.others -
            rsum (rowGrid R m) R.others) - R.p R.selected := by
          rw [R.hPsum]
    _ = rsum R.p R.others - rsum (rowGrid R m) R.others := by grind
    _ = rsum (fun o => R.p o - rowGrid R m o) R.others := by
          exact (rsum_sub (α := Nat) R.p (rowGrid R m) R.others).symm

theorem rowQ_selected_nonneg (R : InputRow) (m : Nat)
    (hm : (0 : Rat) < (m : Rat)) : 0 ≤ rowQ R m R.selected := by
  have hD_nonneg : 0 ≤ rsum (fun o => R.p o - rowGrid R m o) R.others := by
    exact rsum_nonneg (α := Nat) (fun o => R.p o - rowGrid R m o) R.others
      (fun o _ho => (Rat.le_iff_sub_nonneg _ _).mp (gridPoint_le (R.p o) m hm))
  have hsub := rowQ_selected_sub R m
  have hq : rowQ R m R.selected = R.p R.selected +
      rsum (fun o => R.p o - rowGrid R m o) R.others := by
    rw [← hsub]
    grind
  rw [hq]
  exact Rat.add_nonneg (R.hPnonneg R.selected) hD_nonneg

theorem rowQ_nonneg_on_allowed (R : InputRow) (m : Nat)
    (hm : (0 : Rat) < (m : Rat)) {o : Nat}
    (ho : o ∈ R.selected :: R.others) : 0 ≤ rowQ R m o := by
  rcases List.mem_cons.mp ho with h | hmem
  · subst o
    exact rowQ_selected_nonneg R m hm
  · rw [rowQ_others R m hmem]
    exact gridPoint_nonneg (R.p o) m hm (R.hPnonneg o)

theorem rowQ_support (R : InputRow) (m : Nat)
    (hm : (0 : Rat) < (m : Rat)) :
    (∀ o ∈ R.selected :: R.others, 0 ≤ rowQ R m o) ∧
    (∀ o, o ∉ R.selected :: R.others → rowQ R m o = 0) := by
  constructor
  · intro o ho
    exact rowQ_nonneg_on_allowed R m hm ho
  · intro o ho
    exact rowQ_outside R m ho

theorem rowQ_normalized (R : InputRow) (m : Nat) :
    rsum (fun o => rowQ R m o) (R.selected :: R.others) = 1 := by
  change rowQ R m R.selected +
    rsum (fun o => rowQ R m o) R.others = 1
  have hothers : rsum (fun o => rowQ R m o) R.others =
      rsum (rowGrid R m) R.others := by
    exact rsum_congr (α := Nat) (fun o => rowQ R m o) (rowGrid R m) R.others
      (fun o ho => rowQ_others R m ho)
  rw [hothers, rowQ_selected]
  grind

/-! Expected loss. -/

def rowExpectedP (R : InputRow) : Rat :=
  R.p R.selected * R.loss R.selected +
    rsum (fun o => R.p o * R.loss o) R.others

def rowExpectedQ (R : InputRow) (m : Nat) : Rat :=
  rowQ R m R.selected * R.loss R.selected +
    rsum (fun o => rowQ R m o * R.loss o) R.others

theorem row_expected_loss_nonincrease (R : InputRow) (m : Nat)
    (hm : (0 : Rat) < (m : Rat)) :
    rowExpectedQ R m ≤ rowExpectedP R := by
  let d : Nat → Rat := fun o => R.p o - rowGrid R m o
  let D : Rat := rsum d R.others
  have hD_eq : rowQ R m R.selected - R.p R.selected = D :=
    rowQ_selected_sub R m
  have hqsel : rowQ R m R.selected = R.p R.selected + D := by
    rw [← hD_eq]
    grind
  have hQsum :
      rsum (fun o => rowQ R m o * R.loss o) R.others =
      rsum (fun o => rowGrid R m o * R.loss o) R.others := by
    exact rsum_congr (α := Nat)
      (fun o => rowQ R m o * R.loss o)
      (fun o => rowGrid R m o * R.loss o)
      R.others
      (fun o ho => by
        change rowQ R m o * R.loss o = rowGrid R m o * R.loss o
        rw [rowQ_others R m ho])
  have hPminusQ :
      rsum (fun o => R.p o * R.loss o) R.others -
      rsum (fun o => rowGrid R m o * R.loss o) R.others =
      rsum (fun o => d o * R.loss o) R.others := by
    have hsub := rsum_sub (α := Nat)
      (fun o : Nat => R.p o * R.loss o)
      (fun o : Nat => rowGrid R m o * R.loss o)
      R.others
    rw [← hsub]
    apply rsum_congr
    intro o _ho
    change R.p o * R.loss o - rowGrid R m o * R.loss o =
      (R.p o - rowGrid R m o) * R.loss o
    grind
  have hDmul : D * R.loss R.selected =
      rsum (fun o => d o * R.loss R.selected) R.others := by
    exact (rsum_mul_const (α := Nat) d (R.loss R.selected) R.others).symm
  have hdiffEq : rowExpectedP R - rowExpectedQ R m =
      rsum (fun o => d o * (R.loss o - R.loss R.selected)) R.others := by
    unfold rowExpectedP rowExpectedQ
    rw [hQsum, hqsel]
    have h1 :
        (R.p R.selected * R.loss R.selected +
          rsum (fun o => R.p o * R.loss o) R.others) -
        ((R.p R.selected + D) * R.loss R.selected +
          rsum (fun o => rowGrid R m o * R.loss o) R.others)
        = (rsum (fun o => R.p o * R.loss o) R.others -
           rsum (fun o => rowGrid R m o * R.loss o) R.others) -
          D * R.loss R.selected := by grind
    rw [h1, hPminusQ, hDmul]
    have hsub2 := rsum_sub (α := Nat)
      (fun o : Nat => d o * R.loss o)
      (fun o : Nat => d o * R.loss R.selected)
      R.others
    rw [← hsub2]
    apply rsum_congr
    intro o _ho
    grind
  have hdiff_nonneg : 0 ≤ rowExpectedP R - rowExpectedQ R m := by
    rw [hdiffEq]
    apply rsum_nonneg
    intro o ho
    have hd : 0 ≤ d o := by
      change 0 ≤ R.p o - rowGrid R m o
      exact (Rat.le_iff_sub_nonneg _ _).mp (gridPoint_le (R.p o) m hm)
    have hl : 0 ≤ R.loss o - R.loss R.selected :=
      (Rat.le_iff_sub_nonneg _ _).mp (R.hMin o ho)
    exact Rat.mul_nonneg hd hl
  exact (Rat.le_iff_sub_nonneg _ _).mpr hdiff_nonneg

/-! Rowwise L1 bound. -/

def qabs (x : Rat) : Rat := if 0 ≤ x then x else -x

theorem qabs_of_nonneg {x : Rat} (h : 0 ≤ x) : qabs x = x := by
  unfold qabs
  rw [if_pos h]

theorem qabs_of_nonpos {x : Rat} (h : x ≤ 0) : qabs x = -x := by
  unfold qabs
  by_cases hx : x = 0
  · subst x
    have h0 : (0 : Rat) ≤ 0 := by decide
    rw [if_pos h0]
    grind
  · have hxneg : x < 0 := Rat.lt_of_le_of_ne h hx
    have hnot : ¬ (0 : Rat) ≤ x := Rat.not_le.mpr hxneg
    rw [if_neg hnot]

theorem qabs_neg_of_nonneg {d : Rat} (h : 0 ≤ d) : qabs (-d) = d := by
  have hnegle : -d ≤ 0 := by grind
  rw [qabs_of_nonpos hnegle]
  grind

def rowL1 (R : InputRow) (m : Nat) : Rat :=
  qabs (rowQ R m R.selected - R.p R.selected) +
    rsum (fun o => qabs (rowQ R m o - R.p o)) R.others

theorem rowL1_eq_twice (R : InputRow) (m : Nat)
    (hm : (0 : Rat) < (m : Rat)) :
    rowL1 R m =
      2 * rsum (fun o => R.p o - rowGrid R m o) R.others := by
  unfold rowL1
  have hDnonneg : 0 ≤ rsum (fun o => R.p o - rowGrid R m o) R.others := by
    exact rsum_nonneg (α := Nat) (fun o => R.p o - rowGrid R m o) R.others
      (fun o _ho => (Rat.le_iff_sub_nonneg _ _).mp (gridPoint_le (R.p o) m hm))
  have hsel : rowQ R m R.selected - R.p R.selected =
      rsum (fun o => R.p o - rowGrid R m o) R.others :=
    rowQ_selected_sub R m
  have hselabs : qabs (rowQ R m R.selected - R.p R.selected) =
      rsum (fun o => R.p o - rowGrid R m o) R.others := by
    rw [hsel]
    exact qabs_of_nonneg hDnonneg
  have hothers : rsum (fun o => qabs (rowQ R m o - R.p o)) R.others =
      rsum (fun o => R.p o - rowGrid R m o) R.others := by
    apply rsum_congr
    intro o ho
    rw [rowQ_others R m ho]
    have hd : 0 ≤ R.p o - rowGrid R m o :=
      (Rat.le_iff_sub_nonneg _ _).mp (gridPoint_le (R.p o) m hm)
    have hrew : rowGrid R m o - R.p o =
        -(R.p o - rowGrid R m o) := by grind
    rw [hrew]
    exact qabs_neg_of_nonneg hd
  rw [hselabs, hothers]
  grind

theorem row_l1_bound_mul (R : InputRow) (m : Nat)
    (hm : (0 : Rat) < (m : Rat)) :
    rowL1 R m ≤ (2 : Rat) * rlength R.others * (m : Rat)⁻¹ := by
  rw [rowL1_eq_twice R m hm]
  have hDle :
      rsum (fun o => R.p o - rowGrid R m o) R.others ≤
      rsum (fun _ : Nat => (m : Rat)⁻¹) R.others := by
    refine rsum_le (α := Nat)
      (fun o => R.p o - rowGrid R m o)
      (fun _ : Nat => (m : Rat)⁻¹) R.others ?_
    intro o _ho
    have hle : R.p o ≤ rowGrid R m o + (m : Rat)⁻¹ :=
      gridPoint_le_add_inv (R.p o) m hm
    have h0 : (0 : Rat) ≤
        (rowGrid R m o + (m : Rat)⁻¹) - R.p o :=
      (Rat.le_iff_sub_nonneg _ _).mp hle
    have heq : (rowGrid R m o + (m : Rat)⁻¹) - R.p o =
        (m : Rat)⁻¹ - (R.p o - rowGrid R m o) := by grind
    rw [heq] at h0
    exact (Rat.le_iff_sub_nonneg _ _).mpr h0
  have hDle' :
      rsum (fun o => R.p o - rowGrid R m o) R.others ≤
      rlength R.others * (m : Rat)⁻¹ := by
    have hconst := rsum_const (α := Nat) ((m : Rat)⁻¹) R.others
    rw [← hconst]
    exact hDle
  have htwo_nonneg : 0 ≤ (2 : Rat) := by decide
  have hmul := rat_mul_le_mul_left_of_nonneg htwo_nonneg hDle'
  calc
    (2 : Rat) * rsum (fun o => R.p o - rowGrid R m o) R.others
        ≤ (2 : Rat) * (rlength R.others * (m : Rat)⁻¹) := hmul
    _ = (2 : Rat) * rlength R.others * (m : Rat)⁻¹ := by grind

theorem row_l1_bound (R : InputRow) (m : Nat)
    (hm : (0 : Rat) < (m : Rat)) :
    rowL1 R m ≤ ((2 : Rat) * rlength R.others) / (m : Rat) := by
  rw [Rat.div_def]
  exact row_l1_bound_mul R m hm

/-! Finite collection of rows and the global distribution-weighted expectation. -/

structure Problem where
  m : Nat
  hm : (0 : Rat) < (m : Rat)
  rows : List InputRow

def totalExpectedP (P : Problem) : Rat :=
  rsum (fun R : InputRow => R.weight * rowExpectedP R) P.rows

def totalExpectedQ (P : Problem) : Rat :=
  rsum (fun R : InputRow => R.weight * rowExpectedQ R P.m) P.rows

theorem all_rows_normalized (P : Problem) :
    ∀ R ∈ P.rows,
      rsum (fun o => rowQ R P.m o) (R.selected :: R.others) = 1 := by
  intro R _hR
  exact rowQ_normalized R P.m

theorem all_rows_support (P : Problem) :
    ∀ R ∈ P.rows,
      (∀ o ∈ R.selected :: R.others, 0 ≤ rowQ R P.m o) ∧
      (∀ o, o ∉ R.selected :: R.others → rowQ R P.m o = 0) := by
  intro R _hR
  exact rowQ_support R P.m P.hm

theorem expected_loss_nonincrease (P : Problem) :
    totalExpectedQ P ≤ totalExpectedP P := by
  unfold totalExpectedQ totalExpectedP
  refine rsum_le (α := InputRow)
    (fun R => R.weight * rowExpectedQ R P.m)
    (fun R => R.weight * rowExpectedP R)
    P.rows ?_
  intro R _hR
  exact rat_mul_le_mul_left_of_nonneg R.hWeight
    (row_expected_loss_nonincrease R P.m P.hm)

/-! Existence of a minimum-loss allowed output for a nonempty list. -/

theorem exists_min_output (loss : Nat → Rat) :
    ∀ (l : List Nat), l ≠ [] →
      ∃ s ∈ l, ∀ o ∈ l, loss s ≤ loss o
  | [], h => absurd rfl h
  | x :: xs, _ => by
      by_cases hxs : xs = []
      · subst xs
        refine ⟨x, by simp, ?_⟩
        intro o ho
        simp at ho
        rw [ho]
        exact Rat.le_refl
      · have ih := exists_min_output loss xs hxs
        rcases ih with ⟨y, hy, hmin⟩
        rcases Rat.le_total (a := loss y) (b := loss x) with hle | hxle
        · refine ⟨y, by simp [hy], ?_⟩
          intro o ho
          rcases List.mem_cons.mp ho with rfl | hox
          · exact hle
          · exact hmin o hox
        · refine ⟨x, by simp, ?_⟩
          intro o ho
          rcases List.mem_cons.mp ho with rfl | hox
          · exact Rat.le_refl
          · exact Rat.le_trans hxle (hmin o hox)

/-! Counterexample: sending the leftover to an arbitrary non-selected output
    can break the tight L1 budget. -/

def counterP (o : Nat) : Rat := if o = 0 then 1 else 0

def counterLoss (o : Nat) : Rat := if o = 0 then 0 else 1

def badQ (o : Nat) : Rat := if o = 1 then 1 else 0

def counterRow : InputRow where
  weight := 1
  hWeight := by
    show (0 : Rat) ≤ 1
    decide
  selected := 0
  others := [1]
  hSelectedNotMem := by simp
  hOthersNodup := by simp
  p := counterP
  hPnonneg := by
    intro o
    by_cases h : o = 0
    · have hp : counterP o = 1 := by simp [counterP, h]
      rw [hp]
      decide
    · have hp : counterP o = 0 := by simp [counterP, h]
      rw [hp]
      decide
  hPoutside := by
    intro o h0 _hnot
    have hp : counterP o = 0 := by simp [counterP, h0]
    exact hp
  hPsum := by
    show counterP 0 + (counterP 1 + 0) = 1
    have h0 : counterP 0 = 1 := by simp [counterP]
    have h1 : counterP 1 = 0 := by simp [counterP]
    rw [h0, h1]
    grind
  loss := counterLoss
  hLossNonneg := by
    intro o ho
    rcases ho with h | hmem
    · subst o
      show (0 : Rat) ≤ (0 : Rat)
      decide
    · have h1 : o = 1 := by simpa using hmem
      subst o
      show (0 : Rat) ≤ (1 : Rat)
      decide
  hMin := by
    intro o ho
    have h1 : o = 1 := by simpa using ho
    subst o
    show (0 : Rat) ≤ (1 : Rat)
    decide

def counterBadL1 : Rat :=
  rsum (fun o : Nat => qabs (badQ o - counterP o)) [0, 1]

theorem arbitrary_repair_counterexample :
    rsum (fun o : Nat => badQ o) [0, 1] = 1 ∧
    (∀ o ∈ [0, 1], 0 ≤ badQ o) ∧
    counterBadL1 > (2 : Rat) * rlength counterRow.others * (2 : Rat)⁻¹ := by
  have hb0 : badQ 0 = 0 := rfl
  have hb1 : badQ 1 = 1 := rfl
  have hp0 : counterP 0 = 1 := rfl
  have hp1 : counterP 1 = 0 := rfl
  refine ⟨?_, ?_, ?_⟩
  · change badQ 0 + (badQ 1 + 0) = (1 : Rat)
    rw [hb0, hb1]
    grind
  · intro o ho
    have hcases : o = 0 ∨ o = 1 := by simpa using ho
    rcases hcases with h | h
    · subst o
      change (0 : Rat) ≤ badQ 0
      rw [hb0]
      decide
    · subst o
      change (0 : Rat) ≤ badQ 1
      rw [hb1]
      decide
  · have ht0 : qabs (badQ 0 - counterP 0) = (1 : Rat) := by
      rw [hb0, hp0]
      have hneg : (0 : Rat) - 1 = -(1 : Rat) := by grind
      rw [hneg]
      exact qabs_neg_of_nonneg (by decide : (0 : Rat) ≤ 1)
    have ht1 : qabs (badQ 1 - counterP 1) = (1 : Rat) := by
      rw [hb1, hp1]
      have hone : (1 : Rat) - 0 = (1 : Rat) := by grind
      rw [hone]
      exact qabs_of_nonneg (by decide : (0 : Rat) ≤ 1)
    have hval : counterBadL1 = (2 : Rat) := by
      unfold counterBadL1
      change qabs (badQ 0 - counterP 0) +
        (qabs (badQ 1 - counterP 1) + 0) = (2 : Rat)
      rw [ht0, ht1]
      grind
    have hrl : rlength counterRow.others = (1 : Rat) := by
      have hothers : counterRow.others = [1] := rfl
      rw [hothers]
      simp [rlength] <;> grind
    have htwo : (2 : Rat) * (2 : Rat)⁻¹ = 1 := by
      exact Rat.mul_inv_cancel _ (by decide : (2 : Rat) ≠ 0)
    have hbudget :
        (2 : Rat) * rlength counterRow.others * (2 : Rat)⁻¹ = 1 := by
      rw [hrl]
      calc
        (2 : Rat) * 1 * (2 : Rat)⁻¹ = (2 : Rat) * (2 : Rat)⁻¹ := by grind
        _ = 1 := htwo
    rw [hval, hbudget]
    decide

end FeasibleGrid
