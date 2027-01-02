import Std

/-!
# AdditiveGridResidual

非空有限矩形有理数表：行数 `rows`、列数 `cols` 的 Nat 下标矩形，表值
`T : Nat → Nat → Rat`；矩形非空由基准下标的合法性 `i0 < rows`、`j0 < cols` 保证。
候选表限定为加性表（`Additive`：可写成行常数加列常数）。取定基准行 `i0`、
基准列 `j0`，与基准行列逐项相符的候选表为
`fitTable T i0 j0 i j = T i j0 + T i0 j - T i0 j0`。

主要结论：
* `fitTable_matches_row`、`fitTable_matches_col`、`fitTable_additive`：候选表是加性表，
  且在基准行、基准列上与 `T` 逐项相符。
* `fitTable_residual`：候选表的逐格有符号残差恰为四角交叉差
  `crossDiff T i0 j0 i j = T i j - T i j0 - T i0 j + T i0 j0`。
* `exact_additive_iff`：存在与 `T` 在矩形上完全一致的加性表，当且仅当所有四角交叉差为零。
* `lower_bound`：记 `M = maxCross T i0 j0 rows cols`（各格交叉差绝对值的最大值），
  则任何加性表的最大绝对误差满足 `M ≤ 4 * errMax`，即误差至少为 `M/4`。
* `fitTable_errMax_eq`、`fitTable_errMax_le`：构造表的最大绝对误差恰为 `M`，故不超过 `M`。
* `demo_maxCross`、`demo_best_additive`、`demo_errMax`、`demo_tight`、`demo_lower_bound`、
  `demo_not_exact`：二行二列表 `[[0,1],[1,0]]` 的 `M = 2`；常数 `1/2` 的加性表误差恰为
  `1/2 = M/4`，且任何加性表误差至少 `1/2`：下界可达；该表不存在完全准确的加性表。

适用条件：表用 Nat 下标的有界矩形表示，只有 `i < rows ∧ j < cols` 处的值参与结论；
`lower_bound`、`exact_additive_iff` 要求基准下标合法（同时保证矩形非空）。
全程 Std，无 Mathlib；有理数线性事实用 `grind`，有限例用核心 `decide`。
-/

namespace AdditiveGridResidual

/-! 有理数绝对值工具 -/

/-- 自备有理数绝对值。 -/
def qabs (x : Rat) : Rat := if x < 0 then -x else x

theorem qabs_nonneg (x : Rat) : 0 ≤ qabs x := by
  simp only [qabs]
  split <;> grind

theorem qabs_neg (x : Rat) : qabs (-x) = qabs x := by
  simp only [qabs]
  split <;> split <;> grind

theorem qabs_triangle (a b : Rat) : qabs (a + b) ≤ qabs a + qabs b := by
  simp only [qabs]
  split <;> split <;> split <;> grind

theorem qabs_four (a b c d : Rat) :
    qabs (a - b - c + d) ≤ qabs a + qabs b + qabs c + qabs d := by
  have e : a - b - c + d = a + -b + -c + d := by grind
  rw [e]
  have h1 : qabs (a + -b + -c + d) ≤ qabs (a + -b + -c) + qabs d := qabs_triangle _ _
  have h2 : qabs (a + -b + -c) ≤ qabs (a + -b) + qabs (-c) := qabs_triangle _ _
  have h3 : qabs (a + -b) ≤ qabs a + qabs (-b) := qabs_triangle _ _
  rw [qabs_neg c] at h2
  rw [qabs_neg b] at h3
  grind

/-! 有限枚举列表 -/

/-- 依次枚举 `v 0, …, v (n-1)`。 -/
def colVals (v : Nat → Rat) : Nat → List Rat
  | 0 => []
  | n + 1 => v n :: colVals v n

theorem colVals_zero (v : Nat → Rat) : colVals v 0 = [] := rfl

theorem colVals_succ (v : Nat → Rat) (n : Nat) : colVals v (n + 1) = v n :: colVals v n := rfl

theorem mem_colVals (v : Nat → Rat) : ∀ n k : Nat, k < n → v k ∈ colVals v n := by
  intro n
  induction n with
  | zero => intro k hk; exact absurd hk (Nat.not_lt_zero k)
  | succ m ih =>
    intro k hk
    rw [colVals_succ]
    rcases Nat.lt_or_ge k m with hlt | hge
    · exact List.mem_cons.mpr (Or.inr (ih k hlt))
    · have heq : k = m := by omega
      rw [heq]
      exact List.mem_cons.mpr (Or.inl rfl)

theorem colVals_inv (v : Nat → Rat) :
    ∀ n : Nat, ∀ x : Rat, x ∈ colVals v n → ∃ k, k < n ∧ v k = x := by
  intro n
  induction n with
  | zero =>
    intro x hx
    rw [colVals_zero] at hx
    cases hx
  | succ m ih =>
    intro x hx
    rw [colVals_succ] at hx
    rcases List.mem_cons.mp hx with heq | hm
    · rw [heq]
      exact ⟨m, Nat.lt_succ_self m, rfl⟩
    · obtain ⟨k, hk, hvk⟩ := ih x hm
      exact ⟨k, Nat.lt_succ_of_lt hk, hvk⟩

theorem colVals_congr (v w : Nat → Rat) (n : Nat) (h : ∀ k, v k = w k) :
    colVals v n = colVals w n := by
  induction n with
  | zero => rfl
  | succ m ih => rw [colVals_succ, colVals_succ, h m, ih]

/-- 按行从 `m-1` 到 `0` 拼接各行的全部列值。 -/
def gridValsAux (F : Nat → Nat → Rat) (cols : Nat) : Nat → List Rat
  | 0 => []
  | m + 1 => colVals (F m) cols ++ gridValsAux F cols m

theorem gridValsAux_zero (F : Nat → Nat → Rat) (cols : Nat) :
    gridValsAux F cols 0 = [] := rfl

theorem gridValsAux_succ (F : Nat → Nat → Rat) (cols m : Nat) :
    gridValsAux F cols (m + 1) = colVals (F m) cols ++ gridValsAux F cols m := rfl

theorem mem_gridValsAux (F : Nat → Nat → Rat) (cols : Nat) :
    ∀ m i j : Nat, i < m → j < cols → F i j ∈ gridValsAux F cols m := by
  intro m
  induction m with
  | zero => intro i j hi _; exact absurd hi (Nat.not_lt_zero i)
  | succ m ih =>
    intro i j hi hj
    rw [gridValsAux_succ, List.mem_append]
    rcases Nat.lt_or_ge i m with hlt | hge
    · exact Or.inr (ih i j hlt hj)
    · have heq : i = m := by omega
      rw [heq]
      exact Or.inl (mem_colVals (F m) cols j hj)

theorem gridValsAux_inv (F : Nat → Nat → Rat) (cols : Nat) :
    ∀ m : Nat, ∀ x : Rat, x ∈ gridValsAux F cols m →
      ∃ i j, i < m ∧ j < cols ∧ F i j = x := by
  intro m
  induction m with
  | zero =>
    intro x hx
    rw [gridValsAux_zero] at hx
    cases hx
  | succ m ih =>
    intro x hx
    rw [gridValsAux_succ] at hx
    rcases List.mem_append.mp hx with h1 | h2
    · obtain ⟨j, hj, hvj⟩ := colVals_inv (F m) cols x h1
      exact ⟨m, j, Nat.lt_succ_self m, hj, hvj⟩
    · obtain ⟨i, j, hi, hj, hv⟩ := ih x h2
      exact ⟨i, j, Nat.lt_succ_of_lt hi, hj, hv⟩

theorem gridValsAux_congr (F G : Nat → Nat → Rat) (cols : Nat) (h : ∀ i j, F i j = G i j) :
    ∀ m : Nat, gridValsAux F cols m = gridValsAux G cols m := by
  intro m
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [gridValsAux_succ, gridValsAux_succ,
      colVals_congr (F m) (G m) cols (fun k => h m k), ih]

/-- 矩形 `rows × cols` 上 `F` 的全部值。 -/
def gridVals (F : Nat → Nat → Rat) (rows cols : Nat) : List Rat :=
  gridValsAux F cols rows

theorem mem_gridVals (F : Nat → Nat → Rat) (rows cols i j : Nat)
    (hi : i < rows) (hj : j < cols) : F i j ∈ gridVals F rows cols :=
  mem_gridValsAux F cols rows i j hi hj

theorem gridVals_inv (F : Nat → Nat → Rat) (rows cols : Nat) (x : Rat)
    (h : x ∈ gridVals F rows cols) : ∃ i j, i < rows ∧ j < cols ∧ F i j = x :=
  gridValsAux_inv F cols rows x h

theorem gridVals_congr (F G : Nat → Nat → Rat) (rows cols : Nat)
    (h : ∀ i j, F i j = G i j) : gridVals F rows cols = gridVals G rows cols :=
  gridValsAux_congr F G cols h rows

/-! 最大值工具 -/

/-- 两元素最大值。 -/
def max2 (a b : Rat) : Rat := if a ≤ b then b else a

theorem max2_def (a b : Rat) : max2 a b = if a ≤ b then b else a := rfl

theorem le_max2_left (a b : Rat) : a ≤ max2 a b := by
  rw [max2_def]
  split
  · assumption
  · grind

theorem le_max2_right (a b : Rat) : b ≤ max2 a b := by
  rw [max2_def]
  split
  · grind
  · grind

theorem le_max2_of_le_right (a b x : Rat) (h : x ≤ b) : x ≤ max2 a b := by
  rw [max2_def]
  split
  · assumption
  · grind

theorem max2_le (a b B : Rat) (ha : a ≤ B) (hb : b ≤ B) : max2 a b ≤ B := by
  rw [max2_def]
  split
  · assumption
  · assumption

/-- 列表最大值（空表约定为 0；使用处另行保证非负下界）。 -/
def listMax : List Rat → Rat
  | [] => 0
  | x :: xs => max2 x (listMax xs)

theorem listMax_nil : listMax [] = 0 := rfl

theorem listMax_cons (x : Rat) (xs : List Rat) :
    listMax (x :: xs) = max2 x (listMax xs) := rfl

theorem mem_listMax_le (l : List Rat) (x : Rat) (h : x ∈ l) : x ≤ listMax l := by
  cases l with
  | nil => cases h
  | cons y t =>
    rcases List.mem_cons.mp h with heq | hm
    · rw [heq]
      exact le_max2_left y (listMax t)
    · exact le_max2_of_le_right y (listMax t) x (mem_listMax_le t x hm)

theorem listMax_le_of_forall_le (l : List Rat) (B : Rat) (hB : 0 ≤ B)
    (h : ∀ x ∈ l, x ≤ B) : listMax l ≤ B := by
  cases l with
  | nil => rw [listMax_nil]; exact hB
  | cons y t =>
    rw [listMax_cons]
    exact max2_le y (listMax t) B
      (h y (List.mem_cons.mpr (Or.inl rfl)))
      (listMax_le_of_forall_le t B hB fun x hx => h x (List.mem_cons.mpr (Or.inr hx)))

theorem listMax_nonneg (l : List Rat) (h : ∀ x ∈ l, 0 ≤ x) : 0 ≤ listMax l :=
  by
    cases l with
    | nil => simp [listMax]
    | cons x xs =>
      have hx := h x (List.mem_cons.mpr (Or.inl rfl))
      rw [listMax_cons]
      have hmax := le_max2_left x (listMax xs)
      grind

/-! 加性表、四角交叉差与基准候选表 -/

/-- 加性表：可写成行常数加列常数。 -/
abbrev Additive (A : Nat → Nat → Rat) : Prop :=
  ∃ f g : Nat → Rat, ∀ i j, A i j = f i + g j

/-- 四角交叉差。 -/
abbrev crossDiff (T : Nat → Nat → Rat) (i0 j0 i j : Nat) : Rat :=
  T i j - T i j0 - T i0 j + T i0 j0

/-- 基准候选表：与基准行 `i0`、基准列 `j0` 逐项相符。 -/
abbrev fitTable (T : Nat → Nat → Rat) (i0 j0 : Nat) : Nat → Nat → Rat :=
  fun i j => T i j0 + T i0 j - T i0 j0

theorem fitTable_matches_row (T : Nat → Nat → Rat) (i0 j0 k : Nat) :
    fitTable T i0 j0 i0 k = T i0 k := by
  show T i0 j0 + T i0 k - T i0 j0 = T i0 k
  grind

theorem fitTable_matches_col (T : Nat → Nat → Rat) (i0 j0 k : Nat) :
    fitTable T i0 j0 k j0 = T k j0 := by
  show T k j0 + T i0 j0 - T i0 j0 = T k j0
  grind

theorem fitTable_additive (T : Nat → Nat → Rat) (i0 j0 : Nat) :
    Additive (fitTable T i0 j0) :=
  ⟨fun i => T i j0, fun j => T i0 j - T i0 j0, fun i j => by
    show T i j0 + T i0 j - T i0 j0 = T i j0 + (T i0 j - T i0 j0)
    grind⟩

theorem fitTable_residual (T : Nat → Nat → Rat) (i0 j0 i j : Nat) :
    T i j - fitTable T i0 j0 i j = crossDiff T i0 j0 i j := by
  show T i j - (T i j0 + T i0 j - T i0 j0) = T i j - T i j0 - T i0 j + T i0 j0
  grind

theorem additive_crossDiff_zero (A : Nat → Nat → Rat) (hA : Additive A) (i0 j0 i j : Nat) :
    crossDiff A i0 j0 i j = 0 := by
  obtain ⟨f, g, h⟩ := hA
  show A i j - A i j0 - A i0 j + A i0 j0 = 0
  rw [h i j, h i j0, h i0 j, h i0 j0]
  grind

theorem crossDiff_sub_additive (T A : Nat → Nat → Rat) (hA : Additive A) (i0 j0 i j : Nat) :
    crossDiff (fun i j => T i j - A i j) i0 j0 i j = crossDiff T i0 j0 i j := by
  obtain ⟨f, g, h⟩ := hA
  show (T i j - A i j) - (T i j0 - A i j0) - (T i0 j - A i0 j)
      + (T i0 j0 - A i0 j0) = T i j - T i j0 - T i0 j + T i0 j0
  rw [h i j, h i j0, h i0 j, h i0 j0]
  grind

/-! 交叉差列表、误差列表与两个最大值 -/

/-- 全部四角交叉差（有符号）。 -/
def crossList (T : Nat → Nat → Rat) (i0 j0 rows cols : Nat) : List Rat :=
  gridVals (fun i j => crossDiff T i0 j0 i j) rows cols

/-- 全部逐格误差 `T i j - A i j`。 -/
def errList (T A : Nat → Nat → Rat) (rows cols : Nat) : List Rat :=
  gridVals (fun i j => T i j - A i j) rows cols

/-- `M`：各格基准交叉差绝对值的最大值。 -/
def maxCross (T : Nat → Nat → Rat) (i0 j0 rows cols : Nat) : Rat :=
  listMax ((crossList T i0 j0 rows cols).map qabs)

/-- 加性表 `A` 对 `T` 的最大绝对误差。 -/
def errMax (T A : Nat → Nat → Rat) (rows cols : Nat) : Rat :=
  listMax ((errList T A rows cols).map qabs)

theorem maxCross_def (T : Nat → Nat → Rat) (i0 j0 rows cols : Nat) :
    maxCross T i0 j0 rows cols =
      listMax ((crossList T i0 j0 rows cols).map qabs) := rfl

theorem errMax_def (T A : Nat → Nat → Rat) (rows cols : Nat) :
    errMax T A rows cols =
      listMax ((errList T A rows cols).map qabs) := rfl

theorem maxCross_nonneg (T : Nat → Nat → Rat) (i0 j0 rows cols : Nat) :
    0 ≤ maxCross T i0 j0 rows cols := by
  rw [maxCross_def]
  apply listMax_nonneg
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact qabs_nonneg y

theorem errMax_nonneg (T A : Nat → Nat → Rat) (rows cols : Nat) :
    0 ≤ errMax T A rows cols := by
  rw [errMax_def]
  apply listMax_nonneg
  intro x hx
  obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
  exact qabs_nonneg y

theorem maxCross_ge_entry (T : Nat → Nat → Rat) (i0 j0 rows cols i j : Nat)
    (hi : i < rows) (hj : j < cols) :
    qabs (crossDiff T i0 j0 i j) ≤ maxCross T i0 j0 rows cols := by
  rw [maxCross_def]
  exact mem_listMax_le _ _
    (List.mem_map.mpr
      ⟨crossDiff T i0 j0 i j,
        mem_gridVals (fun i j => crossDiff T i0 j0 i j) rows cols i j hi hj, rfl⟩)

theorem errMax_ge_entry (T A : Nat → Nat → Rat) (rows cols i j : Nat)
    (hi : i < rows) (hj : j < cols) :
    qabs (T i j - A i j) ≤ errMax T A rows cols := by
  rw [errMax_def]
  exact mem_listMax_le _ _
    (List.mem_map.mpr
      ⟨T i j - A i j, mem_gridVals (fun i j => T i j - A i j) rows cols i j hi hj, rfl⟩)

theorem maxCross_le_of_forall (T : Nat → Nat → Rat) (i0 j0 rows cols : Nat) (B : Rat)
    (hB : 0 ≤ B) (h : ∀ i j, i < rows → j < cols → qabs (crossDiff T i0 j0 i j) ≤ B) :
    maxCross T i0 j0 rows cols ≤ B := by
  rw [maxCross_def]
  apply listMax_le_of_forall_le _ B hB
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, j, hi, hj, rfl⟩ := gridVals_inv _ rows cols y hy
  exact h i j hi hj

theorem errMax_le_of_forall (T A : Nat → Nat → Rat) (rows cols : Nat) (B : Rat)
    (hB : 0 ≤ B) (h : ∀ i j, i < rows → j < cols → qabs (T i j - A i j) ≤ B) :
    errMax T A rows cols ≤ B := by
  rw [errMax_def]
  apply listMax_le_of_forall_le _ B hB
  intro x hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.mp hx
  obtain ⟨i, j, hi, hj, rfl⟩ := gridVals_inv _ rows cols y hy
  exact h i j hi hj

/-! 主要结论 -/

/-- 关键逐格估计：任一格交叉差的绝对值不超过 `4 * errMax`。 -/
theorem errMax_four_le (T A : Nat → Nat → Rat) (rows cols i0 j0 i j : Nat)
    (hi0 : i0 < rows) (hj0 : j0 < cols) (hi : i < rows) (hj : j < cols)
    (hA : Additive A) :
    qabs (crossDiff T i0 j0 i j) ≤ 4 * errMax T A rows cols := by
  have key : crossDiff T i0 j0 i j
      = (T i j - A i j) - (T i j0 - A i j0) - (T i0 j - A i0 j)
        + (T i0 j0 - A i0 j0) := by
    have hsub := crossDiff_sub_additive T A hA i0 j0 i j
    exact hsub.symm
  have b1 := errMax_ge_entry T A rows cols i j hi hj
  have b2 := errMax_ge_entry T A rows cols i j0 hi hj0
  have b3 := errMax_ge_entry T A rows cols i0 j hi0 hj
  have b4 := errMax_ge_entry T A rows cols i0 j0 hi0 hj0
  calc qabs (crossDiff T i0 j0 i j)
      = qabs ((T i j - A i j) - (T i j0 - A i j0) - (T i0 j - A i0 j)
          + (T i0 j0 - A i0 j0)) := by rw [key]
    _ ≤ qabs (T i j - A i j) + qabs (T i j0 - A i j0)
        + qabs (T i0 j - A i0 j) + qabs (T i0 j0 - A i0 j0) :=
        qabs_four (T i j - A i j) (T i j0 - A i j0) (T i0 j - A i0 j)
          (T i0 j0 - A i0 j0)
    _ ≤ 4 * errMax T A rows cols := by grind

/-- 下界：任何加性表的最大绝对误差至少为 `M/4`（表述为 `M ≤ 4 * errMax`）。 -/
theorem lower_bound (T : Nat → Nat → Rat) (rows cols i0 j0 : Nat)
    (hi0 : i0 < rows) (hj0 : j0 < cols) (A : Nat → Nat → Rat) (hA : Additive A) :
    maxCross T i0 j0 rows cols ≤ 4 * errMax T A rows cols := by
  apply maxCross_le_of_forall T i0 j0 rows cols (4 * errMax T A rows cols)
  · have hne := errMax_nonneg T A rows cols
    grind
  · intro i j hi hj
    exact errMax_four_le T A rows cols i0 j0 i j hi0 hj0 hi hj hA

/-- 完全准确的加性表存在 当且仅当 所有四角交叉差为零。 -/
theorem exact_additive_iff (T : Nat → Nat → Rat) (rows cols i0 j0 : Nat)
    (hi0 : i0 < rows) (hj0 : j0 < cols) :
    (∃ A : Nat → Nat → Rat, Additive A ∧ ∀ i j, i < rows → j < cols → A i j = T i j)
      ↔ ∀ i j, i < rows → j < cols → crossDiff T i0 j0 i j = 0 := by
  constructor
  · rintro ⟨A, hA, hT⟩ i j hi hj
    have h4 : crossDiff T i0 j0 i j = crossDiff A i0 j0 i j := by
      show T i j - T i j0 - T i0 j + T i0 j0 = A i j - A i j0 - A i0 j + A i0 j0
      rw [(hT i j hi hj).symm, (hT i j0 hi hj0).symm, (hT i0 j hi0 hj).symm,
        (hT i0 j0 hi0 hj0).symm]
    rw [h4]
    exact additive_crossDiff_zero A hA i0 j0 i j
  · intro hall
    refine ⟨fitTable T i0 j0, fitTable_additive T i0 j0, ?_⟩
    intro i j hi hj
    have hres := fitTable_residual T i0 j0 i j
    rw [hall i j hi hj] at hres
    grind

theorem errList_fit_cross (T : Nat → Nat → Rat) (rows cols i0 j0 : Nat) :
    errList T (fitTable T i0 j0) rows cols = crossList T i0 j0 rows cols := by
  show gridVals (fun i j => T i j - fitTable T i0 j0 i j) rows cols
      = gridVals (fun i j => crossDiff T i0 j0 i j) rows cols
  exact gridVals_congr _ _ _ _ fun i j => fitTable_residual T i0 j0 i j

/-- 构造表的最大绝对误差恰为 `M`。 -/
theorem fitTable_errMax_eq (T : Nat → Nat → Rat) (rows cols i0 j0 : Nat) :
    errMax T (fitTable T i0 j0) rows cols = maxCross T i0 j0 rows cols := by
  rw [errMax_def, maxCross_def, errList_fit_cross]

theorem fitTable_errMax_le (T : Nat → Nat → Rat) (rows cols i0 j0 : Nat) :
    errMax T (fitTable T i0 j0) rows cols ≤ maxCross T i0 j0 rows cols := by
  rw [fitTable_errMax_eq]
  grind

/-! 二行二列紧例 -/

/-- 演示表 `[[0, 1], [1, 0]]`。 -/
def demoTable : Nat → Nat → Rat :=
  fun i j => if i = 0 then (if j = 0 then 0 else 1) else (if j = 0 then 1 else 0)

/-- 达到下界的加性表：常数 `1/2`。 -/
def demoBest : Nat → Nat → Rat := fun _ _ => 1 / 2

theorem demo_maxCross : maxCross demoTable 0 0 2 2 = 2 := by decide +kernel

theorem demo_best_additive : Additive demoBest :=
  ⟨fun _ => 1 / 2, fun _ => 0, fun i j => by change (1/2 : Rat) = 1/2 + 0; grind⟩

theorem demo_errMax : errMax demoTable demoBest 2 2 = 1 / 2 := by decide +kernel

/-- 下界可达：`4 * (1/2) = 2 = M`。 -/
theorem demo_tight : 4 * errMax demoTable demoBest 2 2 = maxCross demoTable 0 0 2 2 := by
  rw [demo_errMax, demo_maxCross]
  decide +kernel

theorem demo_lower_bound (A : Nat → Nat → Rat) (hA : Additive A) :
    (1 / 2 : Rat) ≤ errMax demoTable A 2 2 := by
  have hb := lower_bound demoTable 2 2 0 0 (by decide) (by decide) A hA
  rw [demo_maxCross] at hb
  have hq : (4 : Rat) * (1 / 2) = 2 := by decide +kernel
  grind

theorem demo_not_exact :
    ¬ ∃ A : Nat → Nat → Rat, Additive A ∧ ∀ i j, i < 2 → j < 2 → A i j = demoTable i j := by
  rintro ⟨A, hA, hT⟩
  have hcrit := (exact_additive_iff demoTable 2 2 0 0 (by decide) (by decide)).mp ⟨A, hA, hT⟩
  have h11 := hcrit 1 1 (by decide) (by decide)
  have hx : crossDiff demoTable 0 0 1 1 = -2 := by decide +kernel
  rw [hx] at h11
  exact absurd h11 (by decide)

end AdditiveGridResidual
