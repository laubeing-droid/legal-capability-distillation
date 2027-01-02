import Std

namespace SparseLoadBudget

-- Rational vectors, row-sparse rows, and dense matrices as row lists.
abbrev Vec := List Rat
abbrev SparseRow := List (Nat × Rat)
abbrev Matrix := List Vec

def qabs (a : Rat) : Rat :=
  if 0 ≤ a then a else -a

def vget : Vec → Nat → Rat
  | [], _ => 0
  | a :: _, 0 => a
  | _ :: as, j + 1 => vget as j

def vdot : Vec → Vec → Rat
  | [], _ => 0
  | _, [] => 0
  | a :: as, b :: bs => a * b + vdot as bs

def sumRat : List Rat → Rat
  | [] => 0
  | x :: xs => x + sumRat xs

-- Pointwise box condition: qabs (x i) <= caps i, with matching lengths.
def BoxOK : Vec → Vec → Prop
  | [], [] => True
  | [], _ :: _ => False
  | _ :: _, [] => False
  | b :: bs, x :: xs => qabs x ≤ b ∧ BoxOK bs xs

-- Sparse row semantics: every stored entry contributes one multiplication.
-- Repeated columns are simply added together; they are never merged.
def sparseRowSum (row : SparseRow) (x : Vec) : Rat :=
  sumRat (row.map (fun entry => entry.2 * vget x entry.1))

def matVec (A : Matrix) (x : Vec) : Vec :=
  A.map (fun row => vdot row x)

-- Row computation: first form V x, then S_row x + U_row (V x).
def computeRow (s : SparseRow) (uRow : Vec) (V : Matrix) (x : Vec) : Rat :=
  let y := matVec V x
  sparseRowSum s x + vdot uRow y

-- Full algorithm: V x is computed once and shared by all rows.
def combineRows (x y : Vec) : List SparseRow → Matrix → Vec
  | [], _ => []
  | _, [] => []
  | s :: ss, u :: us =>
      (sparseRowSum s x + vdot u y) :: combineRows x y ss us

def computeApprox (S : List SparseRow) (U : Matrix) (V : Matrix) (x : Vec) : Vec :=
  let y := matVec V x
  combineRows x y S U

-- The specified row of W x = (S + U V + E) x.
def exactWRow (s : SparseRow) (uRow : Vec) (V : Matrix)
    (eRow : Vec) (x : Vec) : Rat :=
  computeRow s uRow V x + vdot eRow x

def rowError (s : SparseRow) (uRow : Vec) (V : Matrix)
    (eRow : Vec) (x : Vec) : Rat :=
  qabs (computeRow s uRow V x - exactWRow s uRow V eRow x)

-- Input attaining the triangle-inequality bound, coordinate by coordinate.
def attainInput : Vec → Vec → Vec
  | [], _ => []
  | _, [] => []
  | e :: es, b :: bs =>
      (if 0 ≤ e then b else -b) :: attainInput es bs

-- Multiplication accounting.
def totalRowLengths : Matrix → Nat
  | [] => 0
  | row :: rows => row.length + totalRowLengths rows

def totalSparseEntries : List SparseRow → Nat
  | [] => 0
  | row :: rows => row.length + totalSparseEntries rows

-- For one specified row: all terms of V x, all entries of S_row, and U_row (V x).
def rowMulCount (s : SparseRow) (uRow : Vec) (V : Matrix) : Nat :=
  totalRowLengths V + s.length + uRow.length

-- For all rows: V x once, all sparse entries, then all rows of U (V x).
def fullMulCount (S : List SparseRow) (U : Matrix) (V : Matrix) : Nat :=
  totalRowLengths V + totalSparseEntries S + totalRowLengths U

def indices : Nat → List Nat
  | 0 => []
  | n + 1 => 0 :: (indices n).map (fun i => i + 1)

def identitySparse (n : Nat) : List SparseRow :=
  (indices n).map (fun i => [(i, (1 : Rat))])

def zeroU (n : Nat) : Matrix :=
  (indices n).map (fun _ => ([] : Vec))

def zeros : Nat → Vec
  | 0 => []
  | n + 1 => (0 : Rat) :: zeros n

def zeroE (n : Nat) : Matrix :=
  (indices n).map (fun _ => zeros n)

theorem computeApprox_cons_row (s : SparseRow) (ss : List SparseRow)
    (u : Vec) (us : Matrix) (V : Matrix) (x : Vec) :
    computeApprox (s :: ss) (u :: us) V x =
      computeRow s u V x :: combineRows x (matVec V x) ss us := by
  rfl

theorem qabs_of_nonneg (a : Rat) (h : 0 ≤ a) : qabs a = a := by
  simp [qabs, h]

theorem qabs_of_nonpos (a : Rat) (h : a ≤ 0) : qabs a = -a := by
  by_cases h0 : 0 ≤ a
  · have hz : a = 0 := by grind
    rw [hz]
    simp [qabs]
  · simp [qabs, h0]

theorem qabs_nonneg (a : Rat) : 0 ≤ qabs a := by
  by_cases h : 0 ≤ a
  · rw [qabs_of_nonneg a h]
    exact h
  · have hq : qabs a = -a := qabs_of_nonpos a (by grind)
    rw [hq]
    grind

theorem qabs_neg (a : Rat) : qabs (-a) = qabs a := by
  by_cases h : 0 ≤ a
  · rw [qabs_of_nonpos (-a) (by grind), qabs_of_nonneg a h]
    simp
  · rw [qabs_of_nonneg (-a) (by grind), qabs_of_nonpos a (by grind)]

theorem rat_mul_nonneg {a b : Rat} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ a * b := by
  first
  | exact Rat.mul_nonneg ha hb
  | exact Rat.mul_nonneg a b ha hb
  | exact mul_nonneg ha hb
  | exact mul_nonneg a b ha hb

theorem qabs_mul (a b : Rat) : qabs (a * b) = qabs a * qabs b := by
  by_cases ha : 0 ≤ a
  · by_cases hb : 0 ≤ b
    · have hab : 0 ≤ a * b := rat_mul_nonneg ha hb
      rw [qabs_of_nonneg (a * b) hab, qabs_of_nonneg a ha,
        qabs_of_nonneg b hb]
    · have hb0 : b ≤ 0 := by grind
      have hna : 0 ≤ -b := by grind
      have hp : 0 ≤ a * (-b) := rat_mul_nonneg ha hna
      have hEq : a * (-b) = -(a * b) := by grind
      have hneg : 0 ≤ -(a * b) := by
        rw [hEq] at hp
        exact hp
      have hab0 : a * b ≤ 0 := by grind
      rw [qabs_of_nonpos (a * b) hab0, qabs_of_nonneg a ha,
        qabs_of_nonpos b hb0]
      grind
  · have ha0 : a ≤ 0 := by grind
    by_cases hb : 0 ≤ b
    · have hna : 0 ≤ -a := by grind
      have hp : 0 ≤ (-a) * b := rat_mul_nonneg hna hb
      have hEq : (-a) * b = -(a * b) := by grind
      have hneg : 0 ≤ -(a * b) := by
        rw [hEq] at hp
        exact hp
      have hab0 : a * b ≤ 0 := by grind
      rw [qabs_of_nonpos (a * b) hab0, qabs_of_nonpos a ha0,
        qabs_of_nonneg b hb]
      grind
    · have hb0 : b ≤ 0 := by grind
      have hna : 0 ≤ -a := by grind
      have hnb : 0 ≤ -b := by grind
      have hp : 0 ≤ (-a) * (-b) := rat_mul_nonneg hna hnb
      have hEq : (-a) * (-b) = a * b := by grind
      have hab : 0 ≤ a * b := by
        rw [hEq] at hp
        exact hp
      rw [qabs_of_nonneg (a * b) hab, qabs_of_nonpos a ha0,
        qabs_of_nonpos b hb0]
      grind

theorem qabs_add_le (a b : Rat) : qabs (a + b) ≤ qabs a + qabs b := by
  unfold qabs
  by_cases ha : 0 ≤ a <;> by_cases hb : 0 ≤ b <;>
    by_cases hab : 0 ≤ a + b
  all_goals simp [ha, hb, hab]
  all_goals grind

theorem qabs_sumRat_le (xs : List Rat) :
    qabs (sumRat xs) ≤ sumRat (xs.map qabs) := by
  induction xs with
  | nil => simp [sumRat, qabs]
  | cons x xs ih =>
      change qabs (x + sumRat xs) ≤ qabs x + sumRat (xs.map qabs)
      have htri := qabs_add_le x (sumRat xs)
      grind

theorem rat_mul_le_mul_of_nonneg_left (a b c : Rat)
    (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hba : 0 ≤ b - a := by grind
  have hprod : 0 ≤ c * (b - a) := rat_mul_nonneg hc hba
  have hdiff : c * (b - a) = c * b - c * a := by grind
  rw [hdiff] at hprod
  grind

theorem qabs_mul_le_bound (e x b : Rat) (hx : qabs x ≤ b) :
    qabs (e * x) ≤ qabs e * b := by
  rw [qabs_mul]
  exact rat_mul_le_mul_of_nonneg_left (qabs x) b (qabs e) hx (qabs_nonneg e)

theorem abs_dot_le_weightedAbs (e : Vec) :
    ∀ (b x : Vec), b.length = e.length → BoxOK b x →
      qabs (vdot e x) ≤ vdot (e.map qabs) b := by
  induction e with
  | nil =>
      intro b x hlen hbox
      cases b with
      | nil =>
          cases x with
          | nil => simp [vdot, qabs]
          | cons x0 xs => simp [BoxOK] at hbox
      | cons b0 bs => simp at hlen
  | cons e0 es ih =>
      intro b x hlen hbox
      cases b with
      | nil => simp at hlen
      | cons b0 bs =>
          cases x with
          | nil => simp [BoxOK] at hbox
          | cons x0 xs =>
              simp only [BoxOK] at hbox
              rcases hbox with ⟨hx0, hboxRest⟩
              have hlen' : bs.length = es.length := by
                have htmp : bs.length + 1 = es.length + 1 := by
                  simpa using hlen
                omega
              have hterm := qabs_mul_le_bound e0 x0 b0 hx0
              have htri := qabs_add_le (e0 * x0) (vdot es xs)
              have hrec := ih bs xs hlen' hboxRest
              change qabs (e0 * x0 + vdot es xs)
                  ≤ qabs e0 * b0 + vdot (es.map qabs) bs
              grind

theorem weightedAbs_nonneg (e : Vec) :
    ∀ (b : Vec), (∀ z ∈ b, 0 ≤ z) →
      0 ≤ vdot (e.map qabs) b := by
  induction e with
  | nil =>
      intro b hb
      simp [vdot]
  | cons e0 es ih =>
      intro b hb
      cases b with
      | nil => simp [vdot]
      | cons b0 bs =>
          change 0 ≤ qabs e0 * b0 + vdot (es.map qabs) bs
          have hb0 : 0 ≤ b0 := hb b0 (by simp)
          have hrest : ∀ z ∈ bs, 0 ≤ z := by
            intro z hz
            exact hb z (by simp [hz])
          have ht : 0 ≤ qabs e0 * b0 :=
            rat_mul_nonneg (qabs_nonneg e0) hb0
          have hr := ih bs hrest
          grind

theorem mul_attain (e b : Rat) :
    e * (if 0 ≤ e then b else -b) = qabs e * b := by
  by_cases he : 0 ≤ e
  · rw [qabs_of_nonneg e he]
    simp [he]
  · rw [qabs_of_nonpos e (by grind)]
    have hif : (if 0 ≤ e then b else -b) = -b := by simp [he]
    rw [hif]
    grind

theorem qabs_attainInput (e b : Rat) (hb : 0 ≤ b) :
    qabs (if 0 ≤ e then b else -b) = b := by
  by_cases he : 0 ≤ e
  · have hif : (if 0 ≤ e then b else -b) = b := by simp [he]
    rw [hif, qabs_of_nonneg b hb]
  · have hif : (if 0 ≤ e then b else -b) = -b := by simp [he]
    rw [hif, qabs_neg, qabs_of_nonneg b hb]

theorem attainInput_boxOK (e : Vec) :
    ∀ (b : Vec), e.length = b.length → (∀ z ∈ b, 0 ≤ z) →
      BoxOK b (attainInput e b) := by
  induction e with
  | nil =>
      intro b hlen hb
      cases b with
      | nil => simp [BoxOK, attainInput]
      | cons b0 bs => simp at hlen
  | cons e0 es ih =>
      intro b hlen hb
      cases b with
      | nil => simp at hlen
      | cons b0 bs =>
          have hlen' : es.length = bs.length := by
            have htmp : es.length + 1 = bs.length + 1 := by
              simpa using hlen
            omega
          have hb0 : 0 ≤ b0 := hb b0 (by simp)
          have hrest : ∀ z ∈ bs, 0 ≤ z := by
            intro z hz
            exact hb z (by simp [hz])
          have hrec := ih bs hlen' hrest
          change qabs (if 0 ≤ e0 then b0 else -b0) ≤ b0 ∧
              BoxOK bs (attainInput es bs)
          constructor
          · rw [qabs_attainInput e0 b0 hb0]
            grind
          · exact hrec

theorem vdot_attainInput (e : Vec) :
    ∀ (b : Vec), vdot e (attainInput e b) = vdot (e.map qabs) b := by
  induction e with
  | nil =>
      intro b
      cases b with
      | nil => simp [vdot]
      | cons b0 bs => simp [vdot]
  | cons e0 es ih =>
      intro b
      cases b with
      | nil => simp [attainInput, vdot]
      | cons b0 bs =>
          change e0 * (if 0 ≤ e0 then b0 else -b0) +
              vdot es (attainInput es bs)
            = qabs e0 * b0 + vdot (es.map qabs) bs
          rw [mul_attain e0 b0]
          rw [ih bs]

theorem attainInput_spec (e b : Vec)
    (hlen : e.length = b.length)
    (hb : ∀ z ∈ b, 0 ≤ z) :
    BoxOK b (attainInput e b) ∧
      qabs (vdot e (attainInput e b)) = vdot (e.map qabs) b := by
  constructor
  · exact attainInput_boxOK e b hlen hb
  · rw [vdot_attainInput e b]
    exact qabs_of_nonneg (vdot (e.map qabs) b)
      (weightedAbs_nonneg e b hb)

theorem max_abs_dot_eq_weightedAbs (e b : Vec)
    (hlen : e.length = b.length)
    (hb : ∀ z ∈ b, 0 ≤ z) :
    (∀ x, BoxOK b x → qabs (vdot e x) ≤ vdot (e.map qabs) b) ∧
    (∃ x, BoxOK b x ∧ qabs (vdot e x) = vdot (e.map qabs) b) := by
  constructor
  · intro x hx
    exact abs_dot_le_weightedAbs e b x hlen.symm hx
  · refine ⟨attainInput e b, ?_, ?_⟩
    · exact attainInput_boxOK e b hlen hb
    · rw [vdot_attainInput e b]
      exact qabs_of_nonneg (vdot (e.map qabs) b)
        (weightedAbs_nonneg e b hb)

theorem rowError_eq_abs_dot (s : SparseRow) (uRow : Vec) (V : Matrix)
    (eRow : Vec) (x : Vec) :
    rowError s uRow V eRow x = qabs (vdot eRow x) := by
  unfold rowError exactWRow
  have hsub : computeRow s uRow V x -
      (computeRow s uRow V x + vdot eRow x) = - vdot eRow x := by
    grind
  rw [hsub, qabs_neg]

theorem max_row_error_eq (s : SparseRow) (uRow : Vec) (V : Matrix)
    (eRow caps : Vec)
    (hlen : eRow.length = caps.length)
    (hcaps : ∀ z ∈ caps, 0 ≤ z) :
    (∀ x, BoxOK caps x →
      rowError s uRow V eRow x ≤ vdot (eRow.map qabs) caps) ∧
    (∃ x, BoxOK caps x ∧
      rowError s uRow V eRow x = vdot (eRow.map qabs) caps) := by
  have hmax := max_abs_dot_eq_weightedAbs eRow caps hlen hcaps
  constructor
  · intro x hx
    rw [rowError_eq_abs_dot]
    exact hmax.1 x hx
  · rcases hmax.2 with ⟨x, hx, heq⟩
    refine ⟨x, hx, ?_⟩
    rw [rowError_eq_abs_dot]
    exact heq

theorem sparseRowSum_dup (s : SparseRow) (col : Nat) (a b : Rat) (x : Vec) :
    sparseRowSum ((col, a) :: (col, b) :: s) x =
      (a + b) * vget x col + sparseRowSum s x := by
  unfold sparseRowSum
  simp only [List.map_cons, sumRat]
  grind

theorem rowMulCount_dup (s : SparseRow) (col : Nat) (a b : Rat)
    (uRow : Vec) (V : Matrix) :
    rowMulCount ((col, a) :: (col, b) :: s) uRow V =
      rowMulCount s uRow V + 2 := by
  unfold rowMulCount
  simp only [List.length_cons]
  omega

theorem totalRowLengths_eq_length_mul (V : Matrix) (m : Nat) :
    (∀ row ∈ V, row.length = m) → totalRowLengths V = V.length * m := by
  induction V with
  | nil =>
      intro hrows
      simp [totalRowLengths]
  | cons row rows ih =>
      intro hrows
      have hrow : row.length = m := hrows row (by simp)
      have hrest : ∀ q ∈ rows, q.length = m := by
        intro q hq
        exact hrows q (by simp [hq])
      have ih' := ih hrest
      change row.length + totalRowLengths rows = (rows.length + 1) * m
      rw [hrow, ih']
      rw [Nat.add_mul]
      omega

theorem rowMulCount_eq (s : SparseRow) (uRow : Vec) (V : Matrix)
    (r m : Nat)
    (hVlen : V.length = r)
    (hVrows : ∀ row ∈ V, row.length = m)
    (hUlen : uRow.length = r) :
    rowMulCount s uRow V = r * m + s.length + r := by
  unfold rowMulCount
  have hsum := totalRowLengths_eq_length_mul V m hVrows
  rw [hsum, hVlen, hUlen]

theorem fullMulCount_eq (S : List SparseRow) (U : Matrix) (V : Matrix)
    (n r m : Nat)
    (hUlen : U.length = n)
    (hUrows : ∀ row ∈ U, row.length = r)
    (hVlen : V.length = r)
    (hVrows : ∀ row ∈ V, row.length = m) :
    fullMulCount S U V = r * m + totalSparseEntries S + n * r := by
  unfold fullMulCount
  have hVsum := totalRowLengths_eq_length_mul V m hVrows
  have hUsum := totalRowLengths_eq_length_mul U r hUrows
  rw [hVsum, hUsum, hVlen, hUlen]

theorem map_map_nat (f : Nat → Nat) (g : Nat → Rat) (l : List Nat) :
    (l.map f).map g = l.map (fun i => g (f i)) := by
  induction l with
  | nil => rfl
  | cons a as ih => simp [ih]

theorem indices_length (n : Nat) : (indices n).length = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [indices, ih]

theorem map_vget_indices (n : Nat) :
    ∀ (x : Vec), x.length = n →
      (indices n).map (fun i => vget x i) = x := by
  induction n with
  | zero =>
      intro x hx
      cases x with
      | nil => rfl
      | cons a as => simp at hx
  | succ n ih =>
      intro x hx
      cases x with
      | nil => simp at hx
      | cons a as =>
          have hx' : as.length = n := by
            have htmp : as.length + 1 = n + 1 := by
              simpa using hx
            omega
          simp only [indices, List.map_cons, vget]
          rw [map_map_nat (fun i => i + 1)
            (fun i => vget (a :: as) i) (indices n)]
          have hcomp :
              (fun i => vget (a :: as) (i + 1)) =
                (fun i => vget as i) := by
            funext i
            rfl
          rw [hcomp, ih as hx']

theorem combineRows_identity_indices (l : List Nat) :
    ∀ (x : Vec),
      combineRows x []
        (l.map (fun i => [(i, (1 : Rat))]))
        (l.map (fun _ => ([] : Vec)))
      = l.map (fun i => vget x i) := by
  induction l with
  | nil =>
      intro x
      rfl
  | cons i is ih =>
      intro x
      change (sparseRowSum [(i, (1 : Rat))] x + vdot [] []) ::
          combineRows x []
            (is.map (fun i => [(i, (1 : Rat))]))
            (is.map (fun _ => ([] : Vec)))
        = vget x i :: is.map (fun i => vget x i)
      rw [ih x]
      simp [sparseRowSum, sumRat, vdot] <;> grind

theorem computeApprox_identity (n : Nat) (x : Vec) (hx : x.length = n) :
    computeApprox (identitySparse n) (zeroU n) [] x = x := by
  unfold computeApprox identitySparse zeroU
  change combineRows x []
      ((indices n).map (fun i => [(i, (1 : Rat))]))
      ((indices n).map (fun _ => ([] : Vec))) = x
  rw [combineRows_identity_indices (indices n) x]
  exact map_vget_indices n x hx

theorem identitySparse_length (n : Nat) :
    (identitySparse n).length = n := by
  unfold identitySparse
  simp [indices_length]

theorem identitySparse_rows_single (n : Nat) :
    ∀ row ∈ identitySparse n, row.length = 1 := by
  unfold identitySparse
  have hsingle : ∀ (l : List Nat),
      ∀ row ∈ l.map (fun i => [(i, (1 : Rat))]), row.length = 1 := by
    intro l
    induction l with
    | nil =>
        intro row hrow
        simp at hrow
    | cons i is ih =>
        intro row hrow
        simp only [List.map_cons, List.mem_cons] at hrow
        rcases hrow with hEq | hTail
        · rw [hEq]
          rfl
        · exact ih row hTail
  exact hsingle (indices n)

theorem vdot_zeros_left (n : Nat) :
    ∀ (x : Vec), vdot (zeros n) x = 0 := by
  induction n with
  | zero =>
      intro x
      simp [zeros, vdot]
  | succ n ih =>
      intro x
      cases x with
      | nil => rfl
      | cons a as =>
          change (0 : Rat) * a + vdot (zeros n) as = 0
          rw [ih as]
          grind

theorem identity_row_cost_one (n : Nat) (row : SparseRow)
    (hrow : row ∈ identitySparse n) :
    rowMulCount row [] [] = 1 := by
  have hlen := identitySparse_rows_single n row hrow
  simp [rowMulCount, totalRowLengths, hlen]

theorem identity_example_full_rank (n : Nat) :
    (identitySparse n).length = n ∧
    (∀ row ∈ identitySparse n, row.length = 1) ∧
    (∀ x, x.length = n →
      computeApprox (identitySparse n) (zeroU n) [] x = x) ∧
    (∀ y, y.length = n →
      ∃ x, x.length = n ∧
        computeApprox (identitySparse n) (zeroU n) [] x = y) := by
  refine ⟨identitySparse_length n, identitySparse_rows_single n, ?_, ?_⟩
  · intro x hx
    exact computeApprox_identity n x hx
  · intro y hy
    exact ⟨y, hy, computeApprox_identity n y hy⟩

end SparseLoadBudget
