import Std

/-!
# B-151 RatioSeriesTail

对 1 ≤ x ≤ 2 的有理数 x，置 t = (x-1)/(x+1)，Sₙ = 2·∑_{j<n} t^(2j+1)/(2j+1)。
证明 0 ≤ t ≤ 1/3；任意 m ≥ n 有 0 ≤ Sₘ - Sₙ ≤ 2·t^(2n+1)/((2n+1)·(1-t²))；
区间 [Sₙ, Sₙ + Bₙ]（Bₙ = 2·t^(2n+1)/((2n+1)·(1-t²))）包围一切后续部分和，
且增加一项所得区间包含于旧区间；并核 x = 1、x = 2、n = 0。
全程只用有限项和的尾段估计，不引入任何实数/对数等式。
-/

namespace RatioSeriesTail

/-! ### 定义 -/

/-- t = (x-1)/(x+1)。 -/
def tOf (x : Rat) : Rat := (x - 1) / (x + 1)

/-- 自带幂 powQ t k = t^k（对 Nat 结构递归）。 -/
def powQ (t : Rat) : Nat → Rat
  | 0 => 1
  | k+1 => powQ t k * t

/-- 自然数嵌入 natQ k = k。 -/
def natQ : Nat → Rat
  | 0 => 0
  | k+1 => natQ k + 1

/-- 第 j 项 2·t^(2j+1)/(2j+1)。 -/
def term (t : Rat) (j : Nat) : Rat := 2 * powQ t (2*j+1) / natQ (2*j+1)

/-- 部分和 Sₙ = ∑_{j<n} term t j。 -/
def sSum (t : Rat) : Nat → Rat
  | 0 => 0
  | n+1 => sSum t n + term t n

/-- 尾段包围宽度 Bₙ = 2·t^(2n+1)/((2n+1)·(1-t²))。 -/
def tailB (t : Rat) (n : Nat) : Rat :=
  2 * powQ t (2*n+1) / (natQ (2*n+1) * (1 - t * t))

/-- 剩余和 rest t n k = ∑_{i<k} term t (n+i)。 -/
def rest (t : Rat) (n : Nat) : Nat → Rat
  | 0 => 0
  | k+1 => rest t n k + term t (n+k)

/-- 有限几何和 gSum q k = ∑_{i<k} q^i。 -/
def gSum (q : Rat) : Nat → Rat
  | 0 => 0
  | k+1 => gSum q k + powQ q k

/-! ### 方程引理（全部 rfl） -/

theorem tOf_eq (x : Rat) : tOf x = (x - 1) / (x + 1) := rfl

theorem powQ_zero (t : Rat) : powQ t 0 = 1 := rfl

theorem powQ_succ (t : Rat) (k : Nat) : powQ t (k+1) = powQ t k * t := rfl

theorem natQ_succ (k : Nat) : natQ (k+1) = natQ k + 1 := rfl

theorem term_eq (t : Rat) (j : Nat) : term t j = 2 * powQ t (2*j+1) / natQ (2*j+1) := rfl

theorem sSum_succ (t : Rat) (n : Nat) : sSum t (n+1) = sSum t n + term t n := rfl

theorem tailB_eq (t : Rat) (n : Nat) :
    tailB t n = 2 * powQ t (2*n+1) / (natQ (2*n+1) * (1 - t * t)) := rfl

theorem rest_zero (t : Rat) (n : Nat) : rest t n 0 = 0 := rfl

theorem rest_succ (t : Rat) (n k : Nat) : rest t n (k+1) = rest t n k + term t (n+k) := rfl

theorem gSum_zero (q : Rat) : gSum q 0 = 0 := rfl

theorem gSum_succ (q : Rat) (k : Nat) : gSum q (k+1) = gSum q k + powQ q k := rfl

/-! ### 有序算术微型工具箱 -/

theorem qle_refl (a : Rat) : a ≤ a := by grind

theorem qle_trans (a b c : Rat) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by grind

theorem qle_of_lt (a b : Rat) (h : a < b) : a ≤ b := by grind

theorem qsubNN_of_le (a b : Rat) (h : b ≤ a) : 0 ≤ a - b := by grind

theorem qle_of_subNN (a b : Rat) (h : 0 ≤ a - b) : b ≤ a := by grind

theorem qmul_nn (a b : Rat) (h1 : 0 ≤ a) (h2 : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg h1 h2

theorem qdiv_nn (a b : Rat) (h1 : 0 ≤ a) (h2 : 0 ≤ b) : 0 ≤ a / b := by
  rw [Rat.div_def]
  apply Rat.mul_nonneg h1
  rcases Rat.le_iff_lt_or_eq.mp h2 with h | h
  · exact Rat.le_of_lt (Rat.inv_pos.mpr h)
  · rw [← h, Rat.inv_zero]; decide

theorem qmul_pos (a b : Rat) (h1 : 0 < a) (h2 : 0 < b) : 0 < a * b := Rat.mul_pos h1 h2

theorem qadd_nn (a b : Rat) (h1 : 0 ≤ a) (h2 : 0 ≤ b) : 0 ≤ a + b := by grind

theorem qadd_mono (a b c d : Rat) (h1 : a ≤ b) (h2 : c ≤ d) : a + c ≤ b + d := by grind

theorem qadd_le_r (c a b : Rat) (h : a ≤ b) : c + a ≤ c + b := qadd_mono _ _ _ _ (qle_refl c) h

theorem qadd_le_add (a b : Rat) (h : 0 ≤ b) : a ≤ a + b := by grind

theorem qmul_mono_left (c a b : Rat) (h : a ≤ b) (hc : 0 ≤ c) : c * a ≤ c * b := Rat.mul_le_mul_of_nonneg_left h hc

theorem qmul_mono_right (a b c : Rat) (h : a ≤ b) (hc : 0 ≤ c) : a * c ≤ b * c := Rat.mul_le_mul_of_nonneg_right h hc

/-! ### 除法转换工具箱 -/

theorem qle_div1 (X Y W : Rat) (hW : 0 < W) (h : X * W ≤ Y) : X ≤ Y / W := by
  apply Rat.le_of_mul_le_mul_right _ hW
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hW)]
  exact h

theorem qdiv_mul_le (P Q D : Rat) (hQD : Q ≤ D) (hD : 0 < D) (hP : 0 ≤ P) :
    (P / D) * Q ≤ P := by
  have h := Rat.mul_le_mul_of_nonneg_left hQD (qdiv_nn P D hP (Rat.le_of_lt hD))
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hD)] at h
  exact h

theorem qle_of_mul_le (X Y D : Rat) (hD : 0 < D) (h : X * D ≤ Y * D) : X ≤ Y := Rat.le_of_mul_le_mul_right h hD

/-! ### powQ 与 natQ 的引理 -/

theorem powQ_nn (t : Rat) (h : 0 ≤ t) : ∀ k, 0 ≤ powQ t k := by
  intro k
  induction k with
  | zero => rw [powQ_zero]; decide
  | succ k ih => rw [powQ_succ]; exact qmul_nn _ _ ih h

theorem powQ_add (t : Rat) (a : Nat) : ∀ b, powQ t (a+b) = powQ t a * powQ t b := by
  intro b
  induction b with
  | zero => rw [Nat.add_zero, powQ_zero]; grind
  | succ b ih =>
    have e : a + (b+1) = a+b+1 := by omega
    rw [e, powQ_succ, ih, powQ_succ]
    grind

theorem powQ_one (t : Rat) : powQ t 1 = t := by
  show powQ t (0+1) = t
  rw [powQ_succ, powQ_zero]
  grind

theorem powQ_two (t : Rat) : powQ t 2 = t * t := by
  have e : (2:Nat) = 1 + 1 := rfl
  rw [e, powQ_add, powQ_one]

theorem powQ_sq (t : Rat) : ∀ i, powQ (t*t) i = powQ t (2*i) := by
  intro i
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [powQ_succ, ih]
    have e : 2*(i+1) = 2*i+1+1 := by omega
    rw [e, powQ_succ, powQ_succ]
    grind

theorem powQ_zero_mul (k : Nat) : powQ (0:Rat) (k+1) = 0 := by
  rw [powQ_succ]
  grind

theorem natQ_nn (k : Nat) : 0 ≤ natQ k := by
  induction k with
  | zero => decide
  | succ k ih => rw [natQ_succ]; exact qadd_nn _ _ ih (by decide)

theorem natQ_succ_pos (k : Nat) : 0 < natQ (k+1) := by
  have h := natQ_nn k
  rw [natQ_succ]
  grind

theorem natQ_pos' (k : Nat) : 0 < natQ (2*k+1) := natQ_succ_pos (2*k)

theorem natQ_mono (a b : Nat) (h : a ≤ b) : natQ a ≤ natQ b := by
  obtain ⟨k, hk⟩ : ∃ k, b = a + k := ⟨b - a, by omega⟩
  subst hk
  clear h
  induction k with
  | zero => rw [Nat.add_zero]; exact qle_refl _
  | succ k ih =>
    have e : a + (k+1) = a+k+1 := by omega
    rw [e, natQ_succ]
    exact qle_trans _ _ _ ih (by grind)

/-! ### t² ≤ 1 与 1 - t² > 0 -/

theorem qq_le_one (t : Rat) (h1 : 0 ≤ t) (h2 : t ≤ 1/3) : t * t ≤ 1 := by
  have h3 : t * t ≤ 1/3 * t := qmul_mono_right t (1/3) t h2 h1
  have h4 : 1/3 * t ≤ 1/3 * (1/3) := qmul_mono_left (1/3) t (1/3) h2 (by grind)
  have h5 : (1:Rat)/3 * (1/3) ≤ 1 := by grind
  exact qle_trans _ _ _ (qle_trans _ _ _ h3 h4) h5

theorem oneSub_pos (t : Rat) (h1 : 0 ≤ t) (h2 : t ≤ 1/3) : 0 < 1 - t * t := by
  have h3 : t * t ≤ 1/3 * t := qmul_mono_right t (1/3) t h2 h1
  have h4 : 1/3 * t ≤ 1/3 * (1/3) := qmul_mono_left (1/3) t (1/3) h2 (by grind)
  have h5 : (1:Rat)/3 * (1/3) < 1 := by grind
  grind

/-! ### 几何和恒等式与项估计 -/

theorem gSum_mul (q : Rat) (k : Nat) : gSum q k * (1 - q) = 1 - powQ q k := by
  induction k with
  | zero => rw [gSum_zero, powQ_zero]; grind
  | succ k ih =>
    rw [gSum_succ, powQ_succ]
    have hexpand :
        (gSum q k + powQ q k) * (1 - q)
          = gSum q k * (1 - q) + powQ q k * (1 - q) := by grind
    rw [hexpand, ih]
    grind

theorem term_nn (t : Rat) (h : 0 ≤ t) (j : Nat) : 0 ≤ term t j := by
  rw [term_eq]
  exact qdiv_nn _ _ (qmul_nn _ _ (by decide : 0 ≤ (2:Rat)) (powQ_nn t h (2*j+1))) (natQ_nn (2*j+1))

theorem term_zero (j : Nat) : term (0:Rat) j = 0 := by
  calc term (0:Rat) j = 2 * powQ (0:Rat) (2*j+1) / natQ (2*j+1) := rfl
    _ = 2 * 0 / natQ (2*j+1) := by rw [powQ_zero_mul]
    _ = 0 := by grind

theorem term_le (t : Rat) (h : 0 ≤ t) (n i : Nat) :
    term t (n+i) ≤ 2 * (powQ t (2*n+1) * powQ (t*t) i) / natQ (2*n+1) := by
  have hsplit : powQ t (2*(n+i)+1) = powQ t (2*n+1) * powQ (t*t) i := by
    have e1 : 2*(n+i)+1 = (2*n+1) + 2*i := by omega
    rw [e1, powQ_add, ← powQ_sq]
  have hQle : natQ (2*n+1) ≤ natQ (2*(n+i)+1) := natQ_mono _ _ (by omega)
  have hP : 0 ≤ 2 * (powQ t (2*n+1) * powQ (t*t) i) :=
    qmul_nn _ _ (by decide : 0 ≤ (2:Rat))
      (qmul_nn _ _ (powQ_nn t h (2*n+1)) (powQ_nn (t*t) (qmul_nn _ _ h h) i))
  have hc : term t (n+i) * natQ (2*n+1) ≤ 2 * (powQ t (2*n+1) * powQ (t*t) i) := by
    rw [term_eq, hsplit]
    exact qdiv_mul_le _ _ _ hQle (natQ_pos' _) hP
  exact qle_div1 _ _ _ (natQ_pos' n) hc

/-! ### 剩余和的估计 -/

theorem rest_nn (t : Rat) (h : 0 ≤ t) : ∀ (n k : Nat), 0 ≤ rest t n k := by
  intro n k
  induction k with
  | zero => rw [rest_zero]; decide
  | succ k ih => rw [rest_succ]; exact qadd_nn _ _ ih (term_nn t h (n+k))

theorem rest_le_CgSum (t : Rat) (h : 0 ≤ t) (n : Nat) : ∀ k,
    rest t n k ≤ 2 * powQ t (2*n+1) / natQ (2*n+1) * gSum (t*t) k := by
  intro k
  induction k with
  | zero => rw [rest_zero, gSum_zero]; grind
  | succ k ih =>
    have hterm := term_le t h n k
    have heq : 2 * (powQ t (2*n+1) * powQ (t*t) k) / natQ (2*n+1)
        = 2 * powQ t (2*n+1) / natQ (2*n+1) * powQ (t*t) k := by grind
    have h2 : term t (n+k) ≤ 2 * powQ t (2*n+1) / natQ (2*n+1) * powQ (t*t) k := by
      rw [← heq]; exact hterm
    calc rest t n (k+1) = rest t n k + term t (n+k) := rfl
      _ ≤ 2 * powQ t (2*n+1) / natQ (2*n+1) * gSum (t*t) k + term t (n+k) :=
          qadd_mono _ _ _ _ ih (qle_refl _)
      _ ≤ 2 * powQ t (2*n+1) / natQ (2*n+1) * gSum (t*t) k
            + (2 * powQ t (2*n+1) / natQ (2*n+1) * powQ (t*t) k) := qadd_le_r _ _ _ h2
      _ = 2 * powQ t (2*n+1) / natQ (2*n+1) * (gSum (t*t) k + powQ (t*t) k) := by grind
      _ = 2 * powQ t (2*n+1) / natQ (2*n+1) * gSum (t*t) (k+1) := by rw [gSum_succ]

theorem rest_le (t : Rat) (h1 : 0 ≤ t) (h2 : t ≤ 1/3) (n k : Nat) : rest t n k ≤ tailB t n := by
  have hWpos : 0 < 1 - t * t := oneSub_pos t h1 h2
  have hQpos : 0 < natQ (2*n+1) := natQ_pos' n
  have hQne := Rat.ne_of_gt hQpos
  have hWne := Rat.ne_of_gt hWpos
  have hC : 0 ≤ 2 * powQ t (2*n+1) / natQ (2*n+1) :=
    qdiv_nn _ _ (qmul_nn _ _ (by decide : 0 ≤ (2:Rat)) (powQ_nn t h1 (2*n+1))) (qle_of_lt _ _ hQpos)
  have hGW : gSum (t*t) k ≤ 1 / (1 - t*t) := by
    have hGI : gSum (t*t) k * (1 - t*t) ≤ 1 := by
      rw [gSum_mul]
      have hp := powQ_nn (t*t) (qmul_nn _ _ h1 h1) k
      grind
    exact qle_div1 _ _ _ hWpos hGI
  have hStep : 2 * powQ t (2*n+1) / natQ (2*n+1) * gSum (t*t) k
      ≤ 2 * powQ t (2*n+1) / natQ (2*n+1) * (1 / (1 - t*t)) :=
    qmul_mono_left _ _ _ hGW hC
  have hId : 2 * powQ t (2*n+1) / natQ (2*n+1) * (1 / (1 - t*t)) = tailB t n := by
    grind [tailB_eq]
  have hRest := rest_le_CgSum t h1 n k
  calc rest t n k ≤ 2 * powQ t (2*n+1) / natQ (2*n+1) * gSum (t*t) k := hRest
    _ ≤ 2 * powQ t (2*n+1) / natQ (2*n+1) * (1 / (1 - t*t)) := hStep
    _ = tailB t n := hId

/-! ### 部分和分解与尾段定理 -/

theorem sSum_add (t : Rat) (n : Nat) : ∀ k, sSum t (n+k) = sSum t n + rest t n k := by
  intro k
  induction k with
  | zero => rw [Nat.add_zero, rest_zero]; grind
  | succ k ih =>
    have e : n + (k+1) = n+k+1 := by omega
    rw [e, sSum_succ, rest_succ, ih]
    grind

theorem tail_bound (t : Rat) (h1 : 0 ≤ t) (h2 : t ≤ 1/3) (n m : Nat) (hm : n ≤ m) :
    0 ≤ sSum t m - sSum t n ∧ sSum t m - sSum t n ≤ tailB t n := by
  obtain ⟨k, hk⟩ : ∃ k, m = n + k := ⟨m - n, by omega⟩
  subst hk
  have hdec := sSum_add t n k
  have hid : sSum t n + rest t n k - sSum t n = rest t n k := by grind
  constructor
  · rw [hdec, hid]
    exact rest_nn t h1 n k
  · rw [hdec, hid]
    exact rest_le t h1 h2 n k

/-! ### 增加一项：区间包含于旧区间 -/

theorem key_step (t : Rat) (h1 : 0 ≤ t) (h2 : t ≤ 1/3) (n : Nat) :
    term t n + tailB t (n+1) ≤ tailB t n := by
  have hWpos : 0 < 1 - t * t := oneSub_pos t h1 h2
  have hQpos : 0 < natQ (2*n+1) := natQ_pos' n
  have hQne := Rat.ne_of_gt hQpos
  have hWne := Rat.ne_of_gt hWpos
  have hQ2 : natQ (2*n+1) + 2 = natQ (2*(n+1)+1) := by
    have s1 : natQ (2*(n+1)+1) = natQ (2*n+1+1) + 1 := by
      have e : 2*(n+1)+1 = (2*n+1+1)+1 := by omega
      rw [e, natQ_succ]
    have s2 : natQ (2*n+1+1) = natQ (2*n+1) + 1 := natQ_succ (2*n+1)
    have s3 : natQ (2*n+1) + 2 = natQ (2*n+1) + 1 + 1 := by grind
    rw [s1, s2, s3]
  have hQle : natQ (2*n+1) ≤ natQ (2*(n+1)+1) := by grind
  have hsplit : powQ t (2*(n+1)+1) = powQ t (2*n+1) * (t*t) := by
    have e1 : 2*(n+1)+1 = (2*n+1) + 2 := by omega
    rw [e1, powQ_add, powQ_two]
  have hqnn : 0 ≤ 2 * (powQ t (2*n+1) * (t*t)) :=
    qmul_nn _ _ (by decide : 0 ≤ (2:Rat)) (qmul_nn _ _ (powQ_nn t h1 (2*n+1)) (qmul_nn _ _ h1 h1))
  have hDpos : 0 < (natQ (2*n+1) * (1 - t*t)) * natQ (2*(n+1)+1) :=
    qmul_pos _ _ (qmul_pos _ _ hQpos hWpos) (natQ_pos' (n+1))
  have hQ2ne := Rat.ne_of_gt (natQ_pos' (n+1))
  have hcleared :
      (term t n + tailB t (n+1)) * ((natQ (2*n+1) * (1 - t*t)) * natQ (2*(n+1)+1))
      ≤ tailB t n * ((natQ (2*n+1) * (1 - t*t)) * natQ (2*(n+1)+1)) := by
    rw [term_eq, tailB_eq, tailB_eq, hsplit]
    have hLexp :
        (2 * powQ t (2*n+1) / natQ (2*n+1)
              + 2 * (powQ t (2*n+1) * (t*t)) / (natQ (2*(n+1)+1) * (1 - t*t)))
            * ((natQ (2*n+1) * (1 - t*t)) * natQ (2*(n+1)+1))
          = 2 * powQ t (2*n+1) * (1 - t*t) * natQ (2*(n+1)+1)
              + 2 * (powQ t (2*n+1) * (t*t)) * natQ (2*n+1) := by grind
    have hRexp :
        2 * powQ t (2*n+1) / (natQ (2*n+1) * (1 - t*t))
            * ((natQ (2*n+1) * (1 - t*t)) * natQ (2*(n+1)+1))
          = 2 * powQ t (2*n+1) * natQ (2*(n+1)+1) := by grind
    rw [hLexp, hRexp]
    have hmid : 2 * (powQ t (2*n+1) * (t*t)) * natQ (2*n+1)
        ≤ 2 * (powQ t (2*n+1) * (t*t)) * natQ (2*(n+1)+1) :=
      qmul_mono_left _ _ _ hQle hqnn
    calc 2 * powQ t (2*n+1) * (1 - t*t) * natQ (2*(n+1)+1)
            + 2 * (powQ t (2*n+1) * (t*t)) * natQ (2*n+1)
        ≤ 2 * powQ t (2*n+1) * (1 - t*t) * natQ (2*(n+1)+1)
            + 2 * (powQ t (2*n+1) * (t*t)) * natQ (2*(n+1)+1) := qadd_mono _ _ _ _ (qle_refl _) hmid
      _ = 2 * powQ t (2*n+1) * natQ (2*(n+1)+1) := by grind
  exact qle_of_mul_le _ _ _ hDpos hcleared

theorem interval_step (t : Rat) (h1 : 0 ≤ t) (h2 : t ≤ 1/3) (n : Nat) :
    sSum t n ≤ sSum t (n+1)
      ∧ sSum t (n+1) + tailB t (n+1) ≤ sSum t n + tailB t n := by
  constructor
  · rw [sSum_succ]
    have hp := term_nn t h1 n
    grind
  · rw [sSum_succ]
    have hk := key_step t h1 h2 n
    calc sSum t n + term t n + tailB t (n+1)
        = sSum t n + (term t n + tailB t (n+1)) := by grind
      _ ≤ sSum t n + tailB t n := qadd_le_r _ _ _ hk

/-! ### 区间包围一切后续部分和 -/

theorem encloses (t : Rat) (h1 : 0 ≤ t) (h2 : t ≤ 1/3) (n m : Nat) (hm : n ≤ m) :
    sSum t n ≤ sSum t m ∧ sSum t m ≤ sSum t n + tailB t n := by
  have hb := tail_bound t h1 h2 n m hm
  constructor
  · exact qle_of_subNN _ _ hb.1
  · have hid : sSum t m = sSum t n + (sSum t m - sSum t n) := by grind
    rw [hid]
    exact qadd_le_r _ _ _ hb.2

/-! ### x 到 t 的桥：0 ≤ t ≤ 1/3 -/

theorem tOf_le_third (x : Rat) (h1 : 1 ≤ x) (h2 : x ≤ 2) : (x - 1) / (x + 1) ≤ 1/3 := by
  have hDpos : 0 < x + 1 := by grind
  have hDne : x + 1 ≠ 0 := Rat.ne_of_gt hDpos
  have hD : 0 < (3:Rat) * (x + 1) := by grind
  have hL : (x - 1) / (x + 1) * ((3:Rat) * (x + 1)) = 3 * (x-1) := by
    have hh := Rat.div_mul_cancel (a := x-1) hDne
    grind
  have hR : (1:Rat)/3 * (3 * (x+1)) = x+1 := by grind
  apply qle_of_mul_le _ _ _ hD
  rw [hL,hR]
  grind

theorem t_bounds (x : Rat) (h1 : 1 ≤ x) (h2 : x ≤ 2) : 0 ≤ tOf x ∧ tOf x ≤ 1/3 := by
  rw [tOf_eq]
  constructor
  · exact qdiv_nn _ _ (qsubNN_of_le _ _ h1) (by grind)
  · exact tOf_le_third x h1 h2

/-! ### 对 x ∈ [1,2] 的主要结论 -/

theorem main_tail_bound (x : Rat) (h1 : 1 ≤ x) (h2 : x ≤ 2) (n m : Nat) (hm : n ≤ m) :
    0 ≤ sSum (tOf x) m - sSum (tOf x) n
      ∧ sSum (tOf x) m - sSum (tOf x) n ≤ tailB (tOf x) n :=
  tail_bound (tOf x) (t_bounds x h1 h2).1 (t_bounds x h1 h2).2 n m hm

theorem main_interval_step (x : Rat) (h1 : 1 ≤ x) (h2 : x ≤ 2) (n : Nat) :
    sSum (tOf x) n ≤ sSum (tOf x) (n+1)
      ∧ sSum (tOf x) (n+1) + tailB (tOf x) (n+1) ≤ sSum (tOf x) n + tailB (tOf x) n :=
  interval_step (tOf x) (t_bounds x h1 h2).1 (t_bounds x h1 h2).2 n

theorem main_encloses (x : Rat) (h1 : 1 ≤ x) (h2 : x ≤ 2) (n m : Nat) (hm : n ≤ m) :
    sSum (tOf x) n ≤ sSum (tOf x) m
      ∧ sSum (tOf x) m ≤ sSum (tOf x) n + tailB (tOf x) n :=
  encloses (tOf x) (t_bounds x h1 h2).1 (t_bounds x h1 h2).2 n m hm

/-! ### 核：x = 1、x = 2、n = 0 -/

theorem tOf_one : tOf 1 = 0 := by grind [tOf]

theorem tOf_two : tOf 2 = 1/3 := by grind [tOf]

theorem sSum_zero_left (m : Nat) : sSum (0:Rat) m = 0 := by
  induction m with
  | zero => rfl
  | succ m ih =>
    calc sSum (0:Rat) (m+1) = sSum (0:Rat) m + term (0:Rat) m := rfl
      _ = 0 + term (0:Rat) m := by rw [ih]
      _ = 0 + 0 := by rw [term_zero]
      _ = 0 := by grind

theorem core_x1 (m : Nat) :
    sSum (tOf 1) m = 0
      ∧ 0 ≤ sSum (tOf 1) m
      ∧ sSum (tOf 1) m ≤ sSum (tOf 1) 0 + tailB (tOf 1) 0 := by
  rw [tOf_one]
  refine ⟨?_, ?_, ?_⟩
  · exact sSum_zero_left m
  · rw [sSum_zero_left]; decide
  · rw [← tOf_one]
    exact (main_encloses 1 (by grind) (by grind) 0 m (Nat.zero_le m)).2

theorem core_x2_n0 :
    sSum (tOf 2) 0 = 0
      ∧ sSum (tOf 2) 0 ≤ sSum (tOf 2) 0 + tailB (tOf 2) 0
      ∧ tailB (tOf 2) 0 = 3/4 := by
  have hb : tailB (tOf 2) 0 = 3/4 := by
    rw [tOf_two,tailB_eq]
    change (2:Rat)*powQ (1/3) 1 / (natQ 1 * (1-(1/3)*(1/3))) = 3/4
    rw [powQ_one,natQ_succ]
    change (2:Rat)*(1/3) / ((0+1) * (1-(1/3)*(1/3))) = 3/4
    grind
  refine ⟨rfl, ?_, hb⟩
  rw [hb]
  change (0:Rat) ≤ 0 + 3/4
  grind

theorem core_n0 (x : Rat) (h1 : 1 ≤ x) (h2 : x ≤ 2) (m : Nat) :
    0 ≤ sSum (tOf x) m ∧ sSum (tOf x) m ≤ sSum (tOf x) 0 + tailB (tOf x) 0 :=
  main_encloses x h1 h2 0 m (Nat.zero_le m)

/-- The implemented interval is a pair of exact rational endpoints. -/
def interval (x : Rat) (n : Nat) : Rat × Rat :=
    (sSum (tOf x) n, sSum (tOf x) n + tailB (tOf x) n)

def belongs (I : Rat × Rat) (v : Rat) : Prop := I.1 ≤ v ∧ v ≤ I.2

theorem interval_contains_all (x : Rat) (h1 : 1 ≤ x) (h2 : x ≤ 2) (n m : Nat) (hm : n ≤ m) :
    belongs (interval x n) (sSum (tOf x) m) := main_encloses x h1 h2 n m hm

theorem interval_nested (x : Rat) (h1 : 1 ≤ x) (h2 : x ≤ 2) (n : Nat) (v : Rat)
    (hv : belongs (interval x (n+1)) v) : belongs (interval x n) v := by
  obtain ⟨hl,hr⟩ := main_interval_step x h1 h2 n
  exact ⟨qle_trans _ _ _ hl hv.1,qle_trans _ _ _ hv.2 hr⟩

theorem native_pow (t : Rat) (n : Nat) : powQ t n = t ^ n := by
  induction n with
  | zero => rw [powQ_zero,Rat.pow_zero]
  | succ n ih => rw [powQ_succ, Rat.pow_succ, ih]

theorem native_nat (n : Nat) : natQ n = (n : Rat) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [natQ_succ, ih]; exact (Rat.natCast_add n 1).symm

theorem native_tail_formula (x : Rat) (h1 : 1 ≤ x) (h2 : x ≤ 2) (n m : Nat) (hm : n ≤ m) :
    0 ≤ sSum (tOf x) m - sSum (tOf x) n ∧
    sSum (tOf x) m - sSum (tOf x) n ≤
      2 * (tOf x)^(2*n+1) / (((2*n+1 : Nat) : Rat) * (1-tOf x*tOf x)) := by
  simpa only [tailB_eq,native_pow,native_nat] using main_tail_bound x h1 h2 n m hm

theorem interval_x1 (n : Nat) : interval 1 n = (0,0) := by
  unfold interval
  rw [tOf_one,sSum_zero_left,tailB_eq,powQ_zero_mul]
  have hp := natQ_pos' n
  grind

theorem interval_x2_n0 : interval 2 0 = (0,3/4) := by
  unfold interval
  rw [core_x2_n0.2.2]
  change ((0:Rat), 0+3/4) = (0,3/4)
  congr 1
  grind

end RatioSeriesTail
