import Std

/-!
# ChordMeshBound

n+1 个等距有理数样本 y₀..yₙ（n ≥ 1），内部二阶差分绝对值 ≤ K。
证明样本与两端点连线之差 |y i − chord i| ≤ K·i(n−i)/2，
并给出每个位置同时达到上界的构造，以及无二阶差分约束时的反例。

样本以公共分母表示：y i = z i / d（d > 0），K = k / d。
所有不等式先在 Int 内"去分母"证明（主定理 chordBound），
最后经 ratBound 回到 Rat 比较。连线值 chordVal 为 Rat 实现。
-/

namespace ChordMeshBound

/-! ### 自备整数绝对值 -/

/-- 整数绝对值。 -/
def absZ (x : Int) : Int := if 0 ≤ x then x else -x

theorem absZ_eq_self {x : Int} (h : 0 ≤ x) : absZ x = x := by
  simp [absZ, h]

theorem absZ_eq_neg {x : Int} (h : x < 0) : absZ x = -x := by
  simp [absZ, show ¬(0 ≤ x) by omega]

theorem absZ_le_intro {x b : Int} (h1 : x ≤ b) (h2 : -x ≤ b) : absZ x ≤ b := by
  by_cases hx : 0 ≤ x
  · rw [absZ_eq_self hx]; exact h1
  · rw [absZ_eq_neg (by omega)]; exact h2

theorem absZ_le_mp {x b : Int} (h : absZ x ≤ b) : x ≤ b ∧ -x ≤ b := by
  by_cases hx : 0 ≤ x
  · rw [absZ_eq_self hx] at h
    exact ⟨h, by omega⟩
  · rw [absZ_eq_neg (by omega)] at h
    exact ⟨by omega, h⟩

/-! ### 自备最小值工具 -/

/-- 整数二元最小值。 -/
def zmin (a b : Int) : Int := if a ≤ b then a else b

theorem zmin_le_left (a b : Int) : zmin a b ≤ a := by
  unfold zmin; split <;> omega

theorem zmin_le_right (a b : Int) : zmin a b ≤ b := by
  unfold zmin; split <;> omega

theorem zmin_eq_left {a b : Int} (h : a ≤ b) : zmin a b = a := by
  unfold zmin; rw [if_pos h]

theorem zmin_eq_right {a b : Int} (h : ¬(a ≤ b)) : zmin a b = b := by
  unfold zmin; rw [if_neg h]

/-- minOver h k = min { h 0, …, h k }。 -/
def minOver (h : Nat → Int) : Nat → Int
  | 0 => h 0
  | k + 1 => zmin (minOver h k) (h (k + 1))

theorem minOver_zero (h : Nat → Int) : minOver h 0 = h 0 := rfl

theorem minOver_succ (h : Nat → Int) (k : Nat) :
    minOver h (k + 1) = zmin (minOver h k) (h (k + 1)) := rfl

theorem minOver_le (h : Nat → Int) (k : Nat) : ∀ k', k' ≤ k → minOver h k ≤ h k' := by
  intro k'
  induction k with
  | zero =>
    intro hk0
    have h0 : k' = 0 := by omega
    subst h0
    rw [minOver_zero]
    exact Int.le_refl _
  | succ k ih =>
    intro hkk'
    rcases Nat.eq_or_lt_of_le hkk' with heq | hlt
    · rw [heq, minOver_succ]
      exact zmin_le_right _ _
    · rw [minOver_succ]
      exact Int.le_trans (zmin_le_left _ _) (ih (by omega))

theorem exists_minOver_eq (h : Nat → Int) (k : Nat) :
    ∃ r, r ≤ k ∧ minOver h k = h r := by
  induction k with
  | zero => exact ⟨0, Nat.zero_le _, minOver_zero h⟩
  | succ k ih =>
    obtain ⟨r, hrk, hreq⟩ := ih
    rw [minOver_succ]
    by_cases hc : minOver h k ≤ h (k + 1)
    · refine ⟨r, by omega, ?_⟩
      rw [zmin_eq_left hc, hreq]
    · refine ⟨k + 1, by omega, ?_⟩
      rw [zmin_eq_right hc]

/-! ### 离散凹函数的最小值传播 -/

/-- 离散凹（Δ²h ≤ 0）时，内点达到全局最小值 μ 则把 μ 传播到左边所有点。 -/
theorem minPropLeft (h : Nat → Int) (n : Nat) (μ : Int)
    (hstep : ∀ j, 1 ≤ j → j < n → h (j + 1) - 2 * h j + h (j - 1) ≤ 0)
    (hge : ∀ i, i ≤ n → μ ≤ h i)
    (m : Nat) (hm1 : 1 ≤ m) (hmn : m < n) (hmv : h m = μ) :
    ∀ k, k ≤ m → h k = μ := by
  have _ := hm1
  intro k hk
  have gen : ∀ d t, t + d = m → h t = μ := by
    intro d
    induction d with
    | zero =>
      intro t heq
      have htm : t = m := by omega
      rw [htm]; exact hmv
    | succ d ih =>
      intro t heq
      have hj : h (t + 1) = μ := by
        rcases Nat.eq_zero_or_pos d with hd0 | hdp
        · have ht1 : t + 1 = m := by omega
          rw [ht1]; exact hmv
        · exact ih (t + 1) (by omega)
      have hs := hstep (t + 1) (by omega) (by omega)
      rw [hj] at hs
      have hsub : t + 1 - 1 = t := by omega
      have hadd : t + 1 + 1 = t + 2 := by omega
      rw [hsub, hadd] at hs
      have g2 : μ ≤ h (t + 2) := hge (t + 2) (by omega)
      have gk : μ ≤ h t := hge t (by omega)
      have hku : h t ≤ μ := by omega
      exact Int.le_antisymm hku gk
  exact gen (m - k) k (by omega)

/-- 离散凹（Δ²h ≤ 0）时，内点达到全局最小值 μ 则把 μ 传播到右边所有点。 -/
theorem minPropRight (h : Nat → Int) (n : Nat) (μ : Int)
    (hstep : ∀ j, 1 ≤ j → j < n → h (j + 1) - 2 * h j + h (j - 1) ≤ 0)
    (hge : ∀ i, i ≤ n → μ ≤ h i)
    (m : Nat) (hm1 : 1 ≤ m) (hmn : m < n) (hmv : h m = μ) :
    ∀ k, m ≤ k → k ≤ n → h k = μ := by
  intro k hkm hkn
  have _ := hmn
  have gen : ∀ d t, m + d = t → t ≤ n → h t = μ := by
    intro d
    induction d with
    | zero =>
      intro t heq _
      have htm : t = m := by omega
      rw [htm]; exact hmv
    | succ d ih =>
      intro t heq ht
      obtain ⟨s, hst⟩ : ∃ s, s + 1 = t := ⟨t - 1, by omega⟩
      have hj : h s = μ := ih s (by omega) (by omega)
      have hs := hstep s (by omega) (by omega)
      rw [hst] at hs
      rw [hj] at hs
      have g1 : μ ≤ h (s - 1) := hge (s - 1) (by omega)
      have gk : μ ≤ h t := hge t ht
      have hku : h t ≤ μ := by omega
      exact Int.le_antisymm hku gk
  exact gen (k - m) k (by omega) hkn

/-- 核心引理：两端为 0、内部 Δ²h ≤ 0 的序列处处非负
    （离散凹函数在零边界下位于弦上方）。 -/
theorem concave_nonneg (n : Nat) (h : Nat → Int) (h0 : h 0 = 0) (hn : h n = 0)
    (hstep : ∀ j, 1 ≤ j → j < n → h (j + 1) - 2 * h j + h (j - 1) ≤ 0)
    (i : Nat) (hi : i ≤ n) : 0 ≤ h i := by
  have hge := minOver_le h n
  obtain ⟨r, hrn, hreq⟩ := exists_minOver_eq h n
  have hmu : h r = minOver h n := hreq.symm
  rcases Nat.lt_or_ge r 1 with hr0 | hr1
  · have hr0' : r = 0 := by omega
    rw [hr0'] at hmu
    rw [h0] at hmu
    have hb := hge i hi
    omega
  · rcases Nat.lt_or_ge r n with hrn2 | hrn3
    · have hl := minPropLeft h n (minOver h n) hstep hge r hr1 hrn2 hmu
      have hl0 := hl 0 (Nat.zero_le r)
      rw [h0] at hl0
      have hz : minOver h n = 0 := hl0.symm
      have hb := hge i hi
      omega
    · have hrn3' : r = n := by omega
      rw [hrn3'] at hmu
      rw [hn] at hmu
      have hb := hge i hi
      omega

/-! ### 上界函数 Q n i = i·(n−i) -/

/-- Q n i = i·(n−i)；分母2允许奇数分子，故题中 i(n−i)/2 = Q n i / 2。 -/
def Q (n i : Nat) : Int := (i : Int) * ((n : Int) - (i : Int))

theorem Q_zero (n : Nat) : Q n 0 = 0 := by simp [Q]

theorem Q_last (n : Nat) : Q n n = 0 := by simp [Q]

theorem Q_nonneg (n i : Nat) (hi : i ≤ n) : 0 ≤ Q n i :=
  Int.mul_nonneg (by omega) (by omega)

theorem Q_succ_sub (n i : Nat) : Q n (i + 1) - Q n i = (n : Int) - 1 - 2 * (i : Int) := by
  simp only [Q, Int.natCast_add, Int.natCast_one]
  grind

theorem Q_second (n j : Nat) (hj1 : 1 ≤ j) (hjn : j < n) :
    Q n (j + 1) - 2 * Q n j + Q n (j - 1) = -2 := by
  have _ := hjn
  have e1 := Q_succ_sub n j
  have e2 := Q_succ_sub n (j - 1)
  have hj2 : j - 1 + 1 = j := by omega
  rw [hj2] at e2
  have hrw : Q n (j + 1) - 2 * Q n j + Q n (j - 1)
      = (Q n (j + 1) - Q n j) - (Q n j - Q n (j - 1)) := by omega
  rw [hrw, e1, e2]
  omega

/-! ### 乘法单调性（自备，避免名称依赖） -/

/-- 正数乘保序（左乘）。 -/
theorem zMulLeMulLeft {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := by
  have hp : 0 ≤ c * (b - a) := Int.mul_nonneg hc (by omega)
  rw [Int.mul_sub] at hp
  omega

/-- 正数乘保序（右乘）。 -/
theorem zMulLeMulRight {a b c : Int} (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := by
  have hp : 0 ≤ (b - a) * c := Int.mul_nonneg (by omega) hc
  rw [Int.sub_mul] at hp
  omega

/-! ### 与连线的（去分母）偏差 -/

/-- 偏差 dev n z i = n·z i − (n−i)·z 0 − i·z n；
    满足 y i − 连线值 = dev i / (d·n)。 -/
def dev (n : Nat) (z : Nat → Int) (i : Nat) : Int :=
  (n : Int) * z i - ((n - i : Nat) : Int) * z 0 - (i : Int) * z n

theorem dev_zero (n : Nat) (z : Nat → Int) : dev n z 0 = 0 := by
  simp only [dev]
  have hN : ((n - 0 : Nat) : Int) = (n : Int) := by omega
  have h0 : ((0 : Nat) : Int) = 0 := by omega
  rw [hN, h0, Int.zero_mul]
  omega

theorem dev_last (n : Nat) (z : Nat → Int) : dev n z n = 0 := by
  simp only [dev]
  have hN : ((n - n : Nat) : Int) = 0 := by omega
  rw [hN, Int.zero_mul]
  omega

/-- 偏差的二阶差分 = n ×（样本的二阶差分）：与线性端点项无关。 -/
theorem dev_second (n : Nat) (z : Nat → Int) (j : Nat) (hj1 : 1 ≤ j) (hjn : j < n) :
    dev n z (j + 1) - 2 * dev n z j + dev n z (j - 1)
        = (n : Int) * (z (j + 1) - 2 * z j + z (j - 1)) := by
  have hN1 : ((n - (j + 1) : Nat) : Int) = ((n - j : Nat) : Int) - 1 := by omega
  have hN2 : ((n - (j - 1) : Nat) : Int) = ((n - j : Nat) : Int) + 1 := by omega
  have hjc : ((j - 1 : Nat) : Int) = (j : Int) - 1 := by omega
  have hjp : ((j + 1 : Nat) : Int) = (j : Int) + 1 := by omega
  simp only [dev, hN1, hN2, hjc, hjp]
  grind

/-- 二阶差分假设转移到偏差：|Δ²dev| ≤ n·k。 -/
theorem dev_second_bnd (n : Nat) (z : Nat → Int) (k : Int)
    (h2nd : ∀ j, 1 ≤ j → j < n → absZ (z (j + 1) - 2 * z j + z (j - 1)) ≤ k)
    (j : Nat) (hj1 : 1 ≤ j) (hjn : j < n) :
    -((n : Int) * k) ≤ dev n z (j + 1) - 2 * dev n z j + dev n z (j - 1)
      ∧ dev n z (j + 1) - 2 * dev n z j + dev n z (j - 1) ≤ (n : Int) * k := by
  have hds := dev_second n z j hj1 hjn
  obtain ⟨c1, c2⟩ := absZ_le_mp (h2nd j hj1 hjn)
  have hnPos : 0 ≤ (n : Int) := by omega
  have hu := zMulLeMulLeft c1 hnPos
  have hln := zMulLeMulLeft c2 hnPos
  rw [Int.mul_neg] at hln
  rw [hds]
  constructor
  · omega
  · exact hu

/-! ### 主界 -/

/-- 上侧：2·dev i ≤ n·k·Q i。构造 v t = n·k·Q t − 2·dev t（离散凹、零边界）。 -/
theorem chord_upper (n : Nat) (z : Nat → Int) (k : Int) (hk : 0 ≤ k)
    (h2nd : ∀ j, 1 ≤ j → j < n → absZ (z (j + 1) - 2 * z j + z (j - 1)) ≤ k)
    (i : Nat) (hi : i ≤ n) : 2 * dev n z i ≤ (n : Int) * k * Q n i := by
  have _ := hk
  have v0 : (n : Int) * k * Q n 0 - 2 * dev n z 0 = 0 := by
    simp only [Q_zero, dev_zero, Int.mul_zero, Int.sub_zero]
  have vn : (n : Int) * k * Q n n - 2 * dev n z n = 0 := by
    simp only [Q_last, dev_last, Int.mul_zero, Int.sub_zero]
  have vstep : ∀ j, 1 ≤ j → j < n →
      ((n : Int) * k * Q n (j + 1) - 2 * dev n z (j + 1))
        - 2 * ((n : Int) * k * Q n j - 2 * dev n z j)
        + ((n : Int) * k * Q n (j - 1) - 2 * dev n z (j - 1)) ≤ 0 := by
    intro j hj1 hjn
    have hv2 :
        ((n : Int) * k * Q n (j + 1) - 2 * dev n z (j + 1))
          - 2 * ((n : Int) * k * Q n j - 2 * dev n z j)
          + ((n : Int) * k * Q n (j - 1) - 2 * dev n z (j - 1))
          = (n : Int) * k * (Q n (j + 1) - 2 * Q n j + Q n (j - 1))
            - 2 * (dev n z (j + 1) - 2 * dev n z j + dev n z (j - 1)) := by
      grind
    have hQ2 := Q_second n j hj1 hjn
    have hdB := (dev_second_bnd n z k h2nd j hj1 hjn).1
    rw [hv2, hQ2]
    grind
  have hv := concave_nonneg n (fun t => (n : Int) * k * Q n t - 2 * dev n z t) v0 vn vstep i hi
  change 0 ≤ (n : Int) * k * Q n i - 2 * dev n z i at hv
  omega

/-- 下侧：−2·dev i ≤ n·k·Q i。构造 v t = n·k·Q t + 2·dev t。 -/
theorem chord_lower (n : Nat) (z : Nat → Int) (k : Int) (hk : 0 ≤ k)
    (h2nd : ∀ j, 1 ≤ j → j < n → absZ (z (j + 1) - 2 * z j + z (j - 1)) ≤ k)
    (i : Nat) (hi : i ≤ n) : -2 * dev n z i ≤ (n : Int) * k * Q n i := by
  have _ := hk
  have v0 : (n : Int) * k * Q n 0 + 2 * dev n z 0 = 0 := by
    simp only [Q_zero, dev_zero, Int.mul_zero, Int.add_zero]
  have vn : (n : Int) * k * Q n n + 2 * dev n z n = 0 := by
    simp only [Q_last, dev_last, Int.mul_zero, Int.add_zero]
  have vstep : ∀ j, 1 ≤ j → j < n →
      ((n : Int) * k * Q n (j + 1) + 2 * dev n z (j + 1))
        - 2 * ((n : Int) * k * Q n j + 2 * dev n z j)
        + ((n : Int) * k * Q n (j - 1) + 2 * dev n z (j - 1)) ≤ 0 := by
    intro j hj1 hjn
    have hv2 :
        ((n : Int) * k * Q n (j + 1) + 2 * dev n z (j + 1))
          - 2 * ((n : Int) * k * Q n j + 2 * dev n z j)
          + ((n : Int) * k * Q n (j - 1) + 2 * dev n z (j - 1))
          = (n : Int) * k * (Q n (j + 1) - 2 * Q n j + Q n (j - 1))
            + 2 * (dev n z (j + 1) - 2 * dev n z j + dev n z (j - 1)) := by
      grind
    have hQ2 := Q_second n j hj1 hjn
    have hdB := (dev_second_bnd n z k h2nd j hj1 hjn).2
    rw [hv2, hQ2]
    grind
  have hv := concave_nonneg n (fun t => (n : Int) * k * Q n t + 2 * dev n z t) v0 vn vstep i hi
  change 0 ≤ (n : Int) * k * Q n i + 2 * dev n z i at hv
  omega

/-- 主定理（去分母形式）：2·|dev n z i| ≤ n·k·Q i。
    即 |y i − 连线值| ≤ K·i(n−i)/2，其中 y t = z t / d，K = k / d。 -/
theorem chordBound (n : Nat) (z : Nat → Int) (k : Int) (hk : 0 ≤ k)
    (h2nd : ∀ j, 1 ≤ j → j < n → absZ (z (j + 1) - 2 * z j + z (j - 1)) ≤ k)
    (i : Nat) (hi : i ≤ n) : 2 * absZ (dev n z i) ≤ (n : Int) * k * Q n i := by
  by_cases hD : 0 ≤ dev n z i
  · rw [absZ_eq_self hD]
    exact chord_upper n z k hk h2nd i hi
  · have hDneg : dev n z i < 0 := by omega
    rw [absZ_eq_neg hDneg]
    have := chord_lower n z k hk h2nd i hi
    omega

/-! ### 上界的可达性构造 -/

/-- 达到上界的序列：z i = k·Q i（端点均为 0）。
    除以公分母 2d 后即 y i = K·i(n−i)/2（K = k/d），每个位置同时达到上界。 -/
def sharpSeq (n : Nat) (k : Int) : Nat → Int := fun t => k * Q n t

theorem sharp_endpoints (n : Nat) (k : Int) :
    sharpSeq n k 0 = 0 ∧ sharpSeq n k n = 0 := by
  constructor
  · simp only [sharpSeq, Q_zero, Int.mul_zero]
  · simp only [sharpSeq, Q_last, Int.mul_zero]

theorem sharp_second (n : Nat) (k : Int) (hk : 0 ≤ k) (j : Nat) (hj1 : 1 ≤ j) (hjn : j < n) :
    absZ (sharpSeq n k (j + 1) - 2 * sharpSeq n k j + sharpSeq n k (j - 1)) ≤ 2 * k := by
  have hfac : sharpSeq n k (j + 1) - 2 * sharpSeq n k j + sharpSeq n k (j - 1)
      = k * (Q n (j + 1) - 2 * Q n j + Q n (j - 1)) := by
    simp only [sharpSeq]
    grind
  rw [hfac, Q_second n j hj1 hjn]
  exact absZ_le_intro (by grind) (by grind)

theorem sharp_attain_at (n : Nat) (k : Int) (hk : 0 ≤ k) (i : Nat) (hi : i ≤ n) :
    2 * absZ (dev n (sharpSeq n k) i) = (n : Int) * (2 * k) * Q n i := by
  have hd : dev n (sharpSeq n k) i = (n : Int) * (k * Q n i) := by
    simp only [dev, sharpSeq]
    simp [Q_zero, Q_last]
  rw [hd]
  have hpos : 0 ≤ (n : Int) * (k * Q n i) :=
    Int.mul_nonneg (by omega) (Int.mul_nonneg hk (Q_nonneg n i hi))
  rw [absZ_eq_self hpos]
  grind

/-- 上界构造的完整陈述：序列满足二阶差分界 2k，且在每个位置 i 处
    2·|dev| = n·(2k)·Q i 恰好取等（即误差同时达到上界 K·i(n−i)/2）。 -/
theorem sharp_attains (n : Nat) (k : Int) (hk : 0 ≤ k) :
    (∀ j, 1 ≤ j → j < n →
        absZ (sharpSeq n k (j + 1) - 2 * sharpSeq n k j + sharpSeq n k (j - 1)) ≤ 2 * k)
      ∧ ∀ i, i ≤ n → 2 * absZ (dev n (sharpSeq n k) i) = (n : Int) * (2 * k) * Q n i := by
  exact ⟨fun j hj1 hjn => sharp_second n k hk j hj1 hjn,
         fun i hi => sharp_attain_at n k hk i hi⟩

/-! ### 连线值的 Rat 实现 -/

/-- 连线分子：y 0 + (y n − y 0)·(i/n) 的去分母分子 (n−i)·z 0 + i·z n。 -/
def chordNum (n : Nat) (z : Nat → Int) (i : Nat) : Int :=
  ((n - i : Nat) : Int) * z 0 + (i : Int) * z n

/-- 两端点连线在整数位置 i 的取值：((n−i)·z 0 + i·z n) / (d·n)，
    即 y 0 + (y n − y 0)·(i/n) 的 Rat 值。 -/
def chordVal (d n : Nat) (z : Nat → Int) (i : Nat) : Rat := mkRat (chordNum n z i) (d * n)

/-- Rat 形式主界：|dev|/(d·n) ≤ (n·k·Q)/(2·d·n)。
    两边同乘正数 2·d·n 后即为 chordBound；
    而 |y i − chordVal i| = |dev|/(d·n)、K·i(n−i)/2 = (k/d)·Q/2 = (n·k·Q)/(2·d·n)，
    故此即 |y i − 连线值| ≤ K·i(n−i)/2 的 Rat 陈述。 -/
theorem ratBound (d n : Nat) (z : Nat → Int) (k : Int) (hd : 0 < d) (hn1 : 1 ≤ n) (hk : 0 ≤ k)
    (h2nd : ∀ j, 1 ≤ j → j < n → absZ (z (j + 1) - 2 * z j + z (j - 1)) ≤ k)
    (i : Nat) (hi : i ≤ n) :
    mkRat (absZ (dev n z i)) (d * n) ≤ mkRat ((n : Int) * k * Q n i) (2 * d * n) := by
  have hcb := chordBound n z k hk h2nd i hi
  have hdn : 0 < d * n := Nat.mul_pos hd hn1
  have h2dn : 0 < 2 * d * n := Nat.mul_pos (Nat.mul_pos (by omega) hd) hn1
  have hdni : 0 < ((d * n : Nat) : Int) := by omega
  have h2dni : 0 < ((2 * d * n : Nat) : Int) := by omega
  have hs := zMulLeMulRight hcb (show 0 ≤ ((d * n : Nat) : Int) by omega)
  rw [← Rat.divInt_ofNat, ← Rat.divInt_ofNat, Rat.le_iff_sub_nonneg,
    Rat.divInt_sub_divInt _ _ (by omega) (by omega)]
  apply (Rat.divInt_nonneg_iff_of_pos_right (Int.mul_pos h2dni hdni)).mpr
  have hc : ((2 * d * n : Nat) : Int) = 2 * ((d * n : Nat) : Int) := by grind
  rw [hc]
  grind

/-! ### 无二阶差分约束时的反例（n ≥ 2，端点相同） -/

/-- 尖峰序列：端点为 0，仅位置 1 取 c。 -/
def spike (c : Int) : Nat → Int := fun t => if t = 1 then c else 0

/-- 两条端点相同、内部不同的序列（n ≥ 2 时 n ≠ 1）：
    连线值相同（只依赖端点），但内部偏差不同——端点不能决定内部误差。 -/
theorem counterPair (d n : Nat) (c : Int) (hn1 : 2 ≤ n) :
    spike c 0 = spike (c + 1) 0 ∧ spike c n = spike (c + 1) n
      ∧ chordVal d n (spike c) 1 = chordVal d n (spike (c + 1)) 1
      ∧ dev n (spike c) 1 ≠ dev n (spike (c + 1)) 1 := by
  have hn2 : ¬(n = 1) := by omega
  have hs0 : spike c 0 = 0 := by simp [spike]
  have hs1 : spike c 1 = c := by simp [spike]
  have hs0' : spike (c + 1) 0 = 0 := by simp [spike]
  have hs1' : spike (c + 1) 1 = c + 1 := by simp [spike]
  have hsn : spike c n = 0 := by simp [spike, hn2]
  have hsn' : spike (c + 1) n = 0 := by simp [spike, hn2]
  refine ⟨hs0.trans hs0'.symm, hsn.trans hsn'.symm, ?_, ?_⟩
  · unfold chordVal chordNum
    rw [hs0, hsn, hs0', hsn']
  · unfold dev
    rw [hs1, hs1', hs0, hsn, hs0', hsn']
    have hm : ((n : Int)) * (c + 1) = ((n : Int)) * c + ((n : Int)) := by
      rw [Int.mul_add, Int.mul_one]
    simp only [Int.mul_zero, Int.sub_zero]
    omega

/-- 仅凭端点（端点恒为 0）不存在任何内部误差上界：对任意 B 都有
    端点相同的序列使去分母误差 2·|dev| > B。 -/
theorem counterUnbounded (n : Nat) (hn1 : 2 ≤ n) (B : Int) :
    ∃ u : Nat → Int, u 0 = 0 ∧ u n = 0 ∧ B < 2 * absZ (dev n u 1) := by
  let c : Int := if 0 ≤ B then B + 1 else 1
  have hc : 0 < c := by simp [c]; split <;> omega
  have hBc : B < c := by simp [c]; split <;> omega
  have hn2 : ¬(n = 1) := by omega
  refine ⟨spike c, by simp [spike], by simp [spike,hn2], ?_⟩
  have hd : dev n (spike c) 1 = (n : Int) * c := by simp [dev, spike,hn2]
  rw [hd, absZ_eq_self (Int.mul_nonneg (by omega) (by omega))]
  have hm := Int.mul_le_mul_of_nonneg_right (show (1 : Int) ≤ (n : Int) by omega) (show 0 ≤ c by omega)
  rw [Int.one_mul] at hm
  omega

/-- Any finite rational sample family has one positive common denominator. -/
theorem finite_common_den (y : Nat → Rat) (n : Nat) :
    ∃ d : Nat, 0 < d ∧ ∃ z : Nat → Int, ∀ i, i ≤ n → mkRat (z i) d = y i := by
  induction n with
  | zero =>
    refine ⟨(y 0).den, Nat.pos_of_ne_zero (y 0).den_nz, fun _ => (y 0).num, ?_⟩
    intro i hi
    have he : i = 0 := by omega
    subst i
    exact Rat.mkRat_self _
  | succ n ih =>
    obtain ⟨d,hd,z,hz⟩ := ih
    let e := (y (n+1)).den
    have he : 0 < e := Nat.pos_of_ne_zero (y (n+1)).den_nz
    refine ⟨e*d, Nat.mul_pos he hd, fun i => if i ≤ n then (e:Int)*z i else (d:Int)*(y i).num, ?_⟩
    intro i hi
    by_cases h : i ≤ n
    · simp only [if_pos h]
      rw [Rat.mkRat_mul_left (Nat.ne_of_gt he)]
      exact hz i h
    · simp only [if_neg h]
      have hii : i = n+1 := by omega
      subst i
      rw [Nat.mul_comm e d, Rat.mkRat_mul_left (Nat.ne_of_gt hd)]
      exact Rat.mkRat_self _

/-- Include the given rational curvature bound in the same common denominator. -/
theorem finite_common_den_K (y : Nat → Rat) (n : Nat) (K : Rat) :
    ∃ d : Nat, 0 < d ∧ ∃ (z : Nat → Int) (k : Int),
      mkRat k d = K ∧ ∀ i, i ≤ n → mkRat (z i) d = y i := by
  obtain ⟨d,hd,z,hz⟩ := finite_common_den y n
  have hK : 0 < K.den := Nat.pos_of_ne_zero K.den_nz
  refine ⟨K.den*d, Nat.mul_pos hK hd, fun i => (K.den:Int)*z i, (d:Int)*K.num, ?_, ?_⟩
  · rw [Nat.mul_comm K.den d, Rat.mkRat_mul_left (Nat.ne_of_gt hd)]
    exact Rat.mkRat_self _
  · intro i hi
    rw [Rat.mkRat_mul_left (Nat.ne_of_gt hK)]
    exact hz i hi

/-- Exact rational subtraction, not just a comment: the scaled dev is the actual chord deviation. -/
theorem sample_chord_difference (d n : Nat) (z : Nat → Int) (i : Nat)
    (hd : 0 < d) (hn : 0 < n) :
    mkRat (z i) d - chordVal d n z i = mkRat (dev n z i) (d*n) := by
  have hdn : 0 < d*n := Nat.mul_pos hd hn
  have hdi : (d:Int) ≠ 0 := by omega
  have hdni : ((d*n:Nat):Int) ≠ 0 := by omega
  unfold chordVal
  simp only [← Rat.divInt_ofNat]
  rw [Rat.divInt_sub_divInt _ _ hdi hdni]
  apply (Rat.divInt_eq_divInt_iff (Int.mul_ne_zero hdi hdni) hdni).mpr
  simp only [dev, chordNum, Int.natCast_mul]
  grind


/-! ### Native rational bridge for arbitrary finite samples

The original integer kernel and common-denominator theorem above are unchanged.
These lemmas transport the actual Rat curvature, chord and error inequalities
through that common denominator, and give actual Rat witnesses.
-/

def ratAbs (r : Rat) : Rat := if 0 ≤ r then r else -r

def nativeChord (n : Nat) (y : Nat → Rat) (i : Nat) : Rat :=
  mkRat ((n-i : Nat) : Int) n * y 0 + mkRat (i : Int) n * y n

def nativeSecond (y : Nat → Rat) (j : Nat) : Rat :=
  y (j+1) - 2 * y j + y (j-1)

def nativeBound (n : Nat) (K : Rat) (i : Nat) : Rat :=
  K * (i : Rat) * ((n-i : Nat) : Rat) / 2

private theorem ratCast_eq_mkRat (a : Int) : (a : Rat) = mkRat a 1 :=
  (Rat.mkRat_self (a : Rat)).symm

private theorem mkRat_nonneg_same {d : Nat} (hd : 0 < d) (a : Int) :
    (0 : Rat) ≤ mkRat a d ↔ 0 ≤ a := by
  rw [← Rat.divInt_ofNat]
  exact Rat.divInt_nonneg_iff_of_pos_right (by omega)

private theorem mkRat_add_same {d : Nat} (hd : 0 < d) (a b : Int) :
    mkRat a d + mkRat b d = mkRat (a+b) d := by
  rw [Rat.mkRat_add_mkRat _ _ (Nat.ne_of_gt hd) (Nat.ne_of_gt hd),
    ← Int.add_mul, Rat.mkRat_mul_right (Nat.ne_of_gt hd)]

private theorem mkRat_sub_same {d : Nat} (hd : 0 < d) (a b : Int) :
    mkRat a d - mkRat b d = mkRat (a-b) d := by
  rw [Rat.sub_eq_add_neg, Rat.neg_mkRat, mkRat_add_same hd, ← Int.sub_eq_add_neg]

private theorem mkRat_mul_cast_left (a b : Int) (d : Nat) :
    (a : Rat) * mkRat b d = mkRat (a*b) d := by
  rw [ratCast_eq_mkRat a, Rat.mkRat_mul_mkRat, Nat.one_mul]

/-- Clearing one positive denominator reflects as well as preserves order. -/
theorem mkRat_le_same_iff {d : Nat} (hd : 0 < d) (a b : Int) :
    mkRat a d ≤ mkRat b d ↔ a ≤ b := by
  rw [Rat.le_iff_sub_nonneg, mkRat_sub_same hd, mkRat_nonneg_same hd]
  omega

/-- Absolute values commute with any positive common denominator. -/
theorem ratAbs_mkRat {d : Nat} (hd : 0 < d) (a : Int) :
    ratAbs (mkRat a d) = mkRat (absZ a) d := by
  unfold ratAbs absZ
  by_cases ha : 0 ≤ a
  · simp only [if_pos ha, if_pos ((mkRat_nonneg_same hd a).mpr ha)]
  · have hna : ¬ (0 : Rat) ≤ mkRat a d := fun h => ha ((mkRat_nonneg_same hd a).mp h)
    simp only [if_neg ha, if_neg hna, Rat.neg_mkRat]

/-- The barycentric implementation is the actual affine interpolation formula. -/
theorem nativeChord_eq_formula (n : Nat) (y : Nat → Rat) (i : Nat) (hi : i ≤ n) :
    nativeChord n y i =
    (((n : Rat)-(i : Rat))*y 0 + (i : Rat)*y n)/(n : Rat) := by
  have hsub : ((n-i : Nat) : Rat) = (n : Rat) - (i : Rat) := by
    have h : n-i+i=n := Nat.sub_add_cancel hi
    have h' := congrArg (fun x : Nat => (x : Rat)) h
    simp only [Rat.natCast_add] at h'
    grind
  unfold nativeChord
  simp only [Rat.mkRat_eq_div, Rat.intCast_natCast, hsub]
  simp only [Rat.div_def]
  grind

/-- Scaling all three actual adjacent rational values gives their true second difference. -/
theorem nativeSecond_scaled (d n : Nat) (z : Nat → Int) (y : Nat → Rat) (hd : 0 < d)
    (hy : ∀ i, i ≤ n → mkRat (z i) d = y i)
    (j : Nat) (hj1 : 1 ≤ j) (hjn : j < n) :
    nativeSecond y j = mkRat (z (j+1)-2*z j+z (j-1)) d := by
  have hjp : j+1 ≤ n := by omega
  have hj : j ≤ n := by omega
  have hjm : j-1 ≤ n := by omega
  unfold nativeSecond
  rw [← hy (j+1) hjp, ← hy j hj, ← hy (j-1) hjm]
  change mkRat (z (j+1)) d - ((2 : Int) : Rat)*mkRat (z j) d
      + mkRat (z (j-1)) d = _
  rw [mkRat_mul_cast_left, mkRat_sub_same hd, mkRat_add_same hd]

/-- The native curvature inequality is equivalent to the cleared integer one. -/
theorem nativeCurvature_scaled_iff (d n : Nat) (z : Nat → Int) (k : Int)
    (y : Nat → Rat) (K : Rat) (hd : 0 < d)
    (hK : mkRat k d = K) (hy : ∀ i, i ≤ n → mkRat (z i) d = y i)
    (j : Nat) (hj1 : 1 ≤ j) (hjn : j < n) :
    ratAbs (nativeSecond y j) ≤ K ↔ absZ (z (j+1)-2*z j+z (j-1)) ≤ k := by
  rw [nativeSecond_scaled d n z y hd hy j hj1 hjn,
    ratAbs_mkRat hd, ← hK, mkRat_le_same_iff hd]

/-- The rational interpolation agrees exactly with the existing integer-denominator implementation. -/
theorem nativeChord_scaled (d n : Nat) (z : Nat → Int) (y : Nat → Rat)
    (hd : 0 < d) (hn : 0 < n) (hy : ∀ i, i ≤ n → mkRat (z i) d = y i)
    (i : Nat) : nativeChord n y i = chordVal d n z i := by
  unfold nativeChord chordVal chordNum
  rw [← hy 0 (Nat.zero_le n), ← hy n (Nat.le_refl n),
    Rat.mkRat_mul_mkRat, Rat.mkRat_mul_mkRat, mkRat_add_same (Nat.mul_pos hn hd)]
  rw [Nat.mul_comm n d]

/-- Algebra for the native right side; the two denominator factors may be odd. -/
theorem nativeBound_scaled (d n : Nat) (k : Int) (i : Nat) (hi : i ≤ n) :
    nativeBound n (mkRat k d) i = mkRat (k * Q n i) (2*d) := by
  have hsub : ((n-i : Nat) : Int) = (n : Int)-(i : Int) := by omega
  have hc1 : (i : Rat) = mkRat (i : Int) 1 := ratCast_eq_mkRat (i : Int)
  have hc2 : ((n-i : Nat) : Rat) = mkRat ((n-i : Nat) : Int) 1 :=
    ratCast_eq_mkRat ((n-i : Nat) : Int)
  have hhalf : (1 : Rat)/2 = mkRat 1 2 := (Rat.mkRat_eq_div 1 2).symm
  have he : (2 : Rat)⁻¹ = mkRat 1 2 := by
    simpa only [Rat.div_def, Rat.one_mul] using hhalf
  unfold nativeBound
  rw [Rat.div_def, hc1, hc2, he]
  simp only [Rat.mkRat_mul_mkRat, Nat.mul_one, Int.mul_one]
  have hnum : k * (i : Int) * ((n-i : Nat) : Int) = k * Q n i := by
    rw [hsub, Q, Int.mul_assoc]
  rw [hnum, Nat.mul_comm d 2]

/-- The denominator-cleared right side in ratBound is precisely the native right side. -/
theorem nativeBound_scaled_full (d n : Nat) (k : Int) (i : Nat) (hi : i ≤ n) (hn : 0 < n) :
    nativeBound n (mkRat k d) i = mkRat ((n : Int)*k*Q n i) (2*d*n) := by
  rw [nativeBound_scaled d n k i hi]
  have hm : (n : Int)*k*Q n i = (k*Q n i)*(n : Int) := by grind
  rw [hm, Rat.mkRat_mul_right (Nat.ne_of_gt hn)]

/-- The standard mathematical right-hand expression, with rational subtraction. -/
theorem nativeBound_eq_formula (n i : Nat) (K : Rat) (hi : i ≤ n) :
    nativeBound n K i = K*(i : Rat)*((n : Rat)-(i : Rat))/2 := by
  have h : n-i+i=n := Nat.sub_add_cancel hi
  have h' := congrArg (fun x : Nat => (x : Rat)) h
  simp only [Rat.natCast_add] at h'
  have hsub : ((n-i : Nat) : Rat) = (n : Rat) - (i : Rat) := by grind
  simp [nativeBound, hsub]

/-- Full original upper bound, for arbitrary native rational samples and arbitrary K. -/
theorem nativeChordBound (n : Nat) (y : Nat → Rat) (K : Rat)
    (hn : 1 ≤ n) (hK : 0 ≤ K)
    (h2nd : ∀ j, 1 ≤ j → j < n → ratAbs (nativeSecond y j) ≤ K)
    (i : Nat) (hi : i ≤ n) :
    ratAbs (y i-nativeChord n y i) ≤ nativeBound n K i := by
  obtain ⟨d,hd,z,k,hk,hy⟩ := finite_common_den_K y n K
  have hkn : 0 ≤ k := (mkRat_nonneg_same hd k).mp (hk.symm ▸ hK)
  have hz2nd : ∀ j, 1 ≤ j → j < n → absZ (z (j+1)-2*z j+z (j-1)) ≤ k := by
    intro j hj hjn
    exact (nativeCurvature_scaled_iff d n z k y K hd hk hy j hj hjn).mp (h2nd j hj hjn)
  have hdn := nativeChord_scaled d n z y hd hn hy i
  rw [hdn, ← hy i hi, sample_chord_difference d n z i hd hn,
    ratAbs_mkRat (Nat.mul_pos hd hn), ← hk, nativeBound_scaled_full d n k i hi hn]
  exact ratBound d n z k hd hn hkn hz2nd i hi

/-- Form written exactly as a bound on the true Rat sample minus the affine interpolation. -/
theorem nativeChordBound_formula (n : Nat) (y : Nat → Rat) (K : Rat)
    (hn : 1 ≤ n) (hK : 0 ≤ K)
    (h2nd : ∀ j, 1 ≤ j → j < n → ratAbs (y (j+1)-2*y j+y (j-1)) ≤ K)
    (i : Nat) (hi : i ≤ n) :
    ratAbs (y i - (((n : Rat)-(i : Rat))*y 0 + (i : Rat)*y n)/(n : Rat))
      ≤ K*(i : Rat)*((n : Rat)-(i : Rat))/2 := by
  rw [← nativeChord_eq_formula n y i hi, ← nativeBound_eq_formula n i K hi]
  exact nativeChordBound n y K hn hK h2nd i hi

/-- Zero endpoints imply a zero interpolant everywhere. -/
theorem nativeChord_zero_endpoints (n : Nat) (y : Nat → Rat)
    (h0 : y 0 = 0) (hn : y n = 0) (i : Nat) : nativeChord n y i = 0 := by
  simp [nativeChord, h0, hn, Rat.add_zero]

/-- A single native rational sequence attains the bound at every legal position at once. -/
theorem nativeSharpAttains (n : Nat) (K : Rat) (hn : 1 ≤ n) (hK : 0 ≤ K) :
    ∃ y : Nat → Rat,
      y 0 = 0 ∧ y n = 0 ∧
      (∀ j, 1 ≤ j → j < n → ratAbs (nativeSecond y j) ≤ K) ∧
      ∀ i, i ≤ n → ratAbs (y i - nativeChord n y i) = nativeBound n K i := by
  have _ := hn
  let d : Nat := K.den
  let k : Int := K.num
  have hd : 0 < d := Nat.pos_of_ne_zero K.den_nz
  have hk : 0 ≤ k := Rat.num_nonneg.mpr hK
  have hrep : mkRat k d = K := Rat.mkRat_self K
  have hd2 : 0 < 2*d := Nat.mul_pos (by omega) hd
  let y : Nat → Rat := fun i => mkRat (sharpSeq n k i) (2*d)
  have hy : ∀ i, i ≤ n → mkRat (sharpSeq n k i) (2*d) = y i := by
    intro i _; rfl
  have h0 : y 0 = 0 := by simp [y, (sharp_endpoints n k).1]
  have hn0 : y n = 0 := by simp [y, (sharp_endpoints n k).2]
  have hrep2 : mkRat (2*k) (2*d) = K := by
    exact (Rat.mkRat_mul_left (a := 2) (n := k) (d := d) (by decide)).trans hrep
  refine ⟨y,h0,hn0,?_,?_⟩
  · intro j hj hjn
    exact (nativeCurvature_scaled_iff (2*d) n (sharpSeq n k) (2*k) y K hd2 hrep2 hy j hj hjn).mpr
      (sharp_second n k hk j hj hjn)
  · intro i hi
    rw [nativeChord_zero_endpoints n y h0 hn0 i]
    -- Normalize subtraction by zero without opening the rational representation.
    have hnonneg : 0 ≤ sharpSeq n k i := Int.mul_nonneg hk (Q_nonneg n i hi)
    have ha := ratAbs_mkRat hd2 (sharpSeq n k i)
    rw [absZ_eq_self hnonneg] at ha
    have hsubzero : y i - 0 = y i := by grind
    change ratAbs (y i - 0) = _
    rw [hsubzero, ← hy i hi, ha, ← hrep, nativeBound_scaled d n k i hi]
    rfl

/-- Actual Rat sequences with identical endpoints and arbitrarily large invisible interior error. -/
theorem nativeCounterUnbounded (n : Nat) (hn : 2 ≤ n) (B : Rat) :
    ∃ u v : Nat → Rat,
      u 0 = 0 ∧ u n = 0 ∧ v 0 = 0 ∧ v n = 0 ∧
      nativeChord n u 1 = nativeChord n v 1 ∧
      ratAbs (u 1-nativeChord n u 1) = 0 ∧
      B < ratAbs (v 1-nativeChord n v 1) ∧
      u 1 ≠ v 1 := by
  let M : Rat := if 0 ≤ B then B+1 else 1
  have hMpos : 0 < M := by
    unfold M; split <;> grind
  have hMB : B < M := by
    unfold M; split <;> grind
  let u : Nat → Rat := fun _ => 0
  let v : Nat → Rat := fun i => if i=1 then M else 0
  have hu0 : u 0 = 0 := rfl
  have hun : u n = 0 := rfl
  have hv0 : v 0 = 0 := by simp [v]
  have hn1 : n ≠ 1 := by omega
  have hvn : v n = 0 := by simp [v, hn1]
  have hv1 : v 1 = M := by simp [v]
  have hcu := nativeChord_zero_endpoints n u hu0 hun 1
  have hcv := nativeChord_zero_endpoints n v hv0 hvn 1
  refine ⟨u,v,hu0,hun,hv0,hvn,hcu.trans hcv.symm,?_,?_,?_⟩
  · rw [hcu]
    change ratAbs ((0 : Rat)-0) = 0
    simp [Rat.sub_self, ratAbs]
  · rw [hcv, hv1]
    have hs : M - 0 = M := by grind
    rw [hs]
    simpa only [ratAbs, if_pos (Rat.le_of_lt hMpos)] using hMB
  · rw [hv1]
    change (0 : Rat) ≠ M
    exact Rat.ne_of_lt hMpos

end ChordMeshBound
