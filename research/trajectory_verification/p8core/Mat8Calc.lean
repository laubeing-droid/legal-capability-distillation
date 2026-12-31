import Init

namespace Mat8Calc

abbrev Vec (n : Nat) := Fin n → Rat
abbrev Mat (m n : Nat) := Fin m → Vec n

def total {α : Type} (f : α → Rat) : List α → Rat
  | [] => 0
  | i::is => f i + total f is

variable {m n r : Nat}

def mv (A : Mat m n) (x : Vec n) : Vec m :=
  fun i => total (fun j => A i j * x j) (List.finRange n)

def mm (A : Mat m r) (B : Mat r n) : Mat m n :=
  fun i j => total (fun k => A i k * B k j) (List.finRange r)

def minus (x y : Vec n) : Vec n := fun j => x j - y j
def delta (A B : Mat m n) : Mat m n := fun i => minus (A i) (B i)
def box (x : Vec n) (b : Rat) := ∀ i, (x i).abs ≤ b
def rows (A : Mat m n) (b : Rat) :=
  ∀ i, total (fun j => (A i j).abs) (List.finRange n) ≤ b

theorem absPlus (a b : Rat) : (a+b).abs ≤ a.abs+b.abs := by
  simp only [Rat.abs]
  split <;> split <;> split <;> grind

theorem absTimes (a b : Rat) : (a*b).abs = a.abs*b.abs := by
  have h : (a.abs*b.abs).abs = a.abs*b.abs :=
    Rat.abs_of_nonneg (Rat.mul_nonneg Rat.abs_nonneg Rat.abs_nonneg)
  rw [← h]
  cases Rat.le_total (a := 0) (b := a) with
  | inl u =>
    rw [Rat.abs_of_nonneg u]
    cases Rat.le_total (a := 0) (b := b) with
    | inl v => rw [Rat.abs_of_nonneg v]
    | inr v => rw [Rat.abs_of_nonpos v,Rat.mul_neg,Rat.abs_neg]
  | inr u =>
    rw [Rat.abs_of_nonpos u,Rat.neg_mul,Rat.abs_neg]
    cases Rat.le_total (a := 0) (b := b) with
    | inl v => rw [Rat.abs_of_nonneg v]
    | inr v => rw [Rat.abs_of_nonpos v,Rat.mul_neg,Rat.abs_neg]

private theorem scaleLeft {α : Type} (a : Rat) (f : α → Rat) (xs : List α) :
    a * total f xs = total (fun i => a*f i) xs := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih => rw [total,total,Rat.mul_add,ih]

private theorem scaleRight {α : Type} (a : Rat) (f : α → Rat) (xs : List α) :
    total f xs * a = total (fun i => f i*a) xs := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih => rw [total,total,Rat.add_mul,ih]

private theorem switch {α β : Type} (f : α → β → Rat) (xs : List α) (ys : List β) :
    total (fun i => total (f i) ys) xs =
    total (fun j => total (fun i => f i j) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons j ys ih => simpa only [total,Rat.zero_add] using ih
  | cons i xs ih =>
    rw [total,ih]
    clear ih
    induction ys with
    | nil => simp only [total,Rat.zero_add]
    | cons j ys hy =>
      simp only [total] at hy ⊢
      grind

theorem product (A : Mat m r) (B : Mat r n) (x : Vec n) :
    mv A (mv B x) = mv (mm A B) x := by
  funext i
  simp only [mv,mm,scaleLeft,scaleRight,Rat.mul_assoc]
  exact switch (fun k j => A i k * (B k j * x j)) _ _

private theorem subTotal {α : Type} (f g : α → Rat) (xs : List α) :
    total (fun i => f i - g i) xs = total f xs - total g xs := by
  induction xs with
  | nil => simp only [total]; grind
  | cons i xs ih => simp only [total,ih]; grind

private theorem timesSub (x y z : Rat) : x*(y-z) = x*y-x*z := by grind
private theorem subTimes (x y z : Rat) : (x-y)*z = x*z-y*z := by grind

theorem move (A : Mat m n) (x y : Vec n) :
    mv A (minus x y) = minus (mv A x) (mv A y) := by
  funext i
  simp only [mv,minus,timesSub,subTotal]

theorem perturb (A B : Mat m n) (x : Vec n) :
    mv (delta A B) x = minus (mv A x) (mv B x) := by
  funext i
  simp only [mv,delta,minus,subTimes,subTotal]

private theorem triangle (a x : Vec n) (s : List (Fin n)) {b : Rat} (h : box x b) :
    (total (fun j => a j * x j) s).abs ≤ total (fun j => (a j).abs) s * b := by
  induction s with
  | nil => simp [total]
  | cons i s ih =>
    simp only [total,Rat.add_mul]
    apply Rat.le_trans (absPlus _ _)
    rw [absTimes]
    have z := Rat.mul_le_mul_of_nonneg_left (h i) (Rat.abs_nonneg (x := a i))
    grind

theorem action (A : Mat m n) (x : Vec n) {b k : Rat} (h : rows A k)
    (u : box x b) (nonneg : 0 ≤ b) : box (mv A x) (k*b) :=
  fun i => Rat.le_trans (triangle (A i) x (List.finRange n) u)
    (Rat.mul_le_mul_of_nonneg_right (h i) nonneg)

-- Split the residual in input space before charging any norms.
theorem splitDefect (W C : Mat m n) (P : Mat n n) (x y : Vec n) (i : Fin m) :
    mv W x i - mv C y i =
      mv C (minus x y) i + (mv (mm (delta W C) P) x i +
        mv (delta W C) (minus x (mv P x)) i) := by
  rw [← product,move,move,perturb,perturb]
  simp only [minus]
  grind

end Mat8Calc
