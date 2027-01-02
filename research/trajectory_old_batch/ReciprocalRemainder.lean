import Std

namespace ReciprocalRemainder

/-! ## 基础工具：有理数绝对值与单调性（自带 Std，无 Mathlib，自备最小工具箱） -/

/-- 有理数绝对值。 -/
def qabs (a : Rat) : Rat := if 0 ≤ a then a else -a

theorem qabs_nonneg (a : Rat) : 0 ≤ qabs a := by
  grind [qabs]

theorem qabs_mul_le (c r : Rat) (hr : 0 ≤ r) : qabs (c * r) ≤ qabs c * r := by
  by_cases hc : 0 ≤ c
  · have hp := Rat.mul_nonneg hc hr
    simp [qabs,hc,hp]
  · have hn : 0 ≤ -c := by grind
    have hp := Rat.mul_nonneg hn hr
    have he : (-c)*r = -(c*r) := by grind
    rw [he] at hp
    by_cases hpr : 0 ≤ c*r
    · have hz : c*r = 0 := by grind
      simp [qabs,hc,hz,he]
    · simp [qabs,hc,hpr,he]

theorem qabs_add (a b : Rat) : qabs (a + b) ≤ qabs a + qabs b := by
  grind [qabs]

/-- 平方非负。 -/
theorem qsq_nonneg (a : Rat) : 0 ≤ a * a := by
  by_cases hn : 0 ≤ a
  · exact Rat.mul_nonneg hn hn
  · have ha : 0 ≤ -a := by grind
    have he : (-a)*(-a) = a*a := by grind
    rw [← he]
    exact Rat.mul_nonneg ha ha

theorem qle_refl (a : Rat) : a ≤ a := by
  first | exact Rat.le_refl a | grind

theorem qle_trans (a b c : Rat) (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  first | exact Rat.le_trans h1 h2 | grind

theorem qadd_le_add (a b c e : Rat) (h1 : a ≤ b) (h2 : c ≤ e) : a + c ≤ b + e := by
  grind

theorem qmul_pos (a b : Rat) (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by
  first | exact Rat.mul_pos ha hb | grind

/-- 同右因子乘法单调。 -/
theorem qmul_le_mul_right (a b c : Rat) (hc : 0 ≤ c) (h : a ≤ b) : a * c ≤ b * c := Rat.mul_le_mul_of_nonneg_right h hc

/-- 同左因子乘法单调。 -/
theorem qmul_le_mul_left (a b c : Rat) (hc : 0 ≤ c) (h : a ≤ b) : c * a ≤ c * b := Rat.mul_le_mul_of_nonneg_left h hc

/-- 分母为正保持非负。 -/
theorem qdiv_nonneg (N P : Rat) (hN : 0 ≤ N) (hP : 0 < P) : 0 ≤ N / P := by
  rw [Rat.div_def]
  exact Rat.mul_nonneg hN (Rat.le_of_lt (Rat.inv_pos.mpr hP))

/-- 分母大则值小（分子非负）。 -/
theorem qdiv_mono_den (N P Q : Rat) (hN : 0 ≤ N) (hQ : 0 < Q) (hQP : Q ≤ P) :
    N / P ≤ N / Q := by
  have hP : 0 < P := by grind
  have h := Rat.mul_le_mul_of_nonneg_left hQP (qdiv_nonneg N P hN hP)
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hP)] at h
  apply Rat.le_of_mul_le_mul_right _ hQ
  rw [Rat.div_mul_cancel (Rat.ne_of_gt hQ)]
  exact h

/-! ## 单项情形 -/

/-- 倒数变化量：按新值减旧值。 -/
def recipChange (x h : Rat) : Rat := 1 / (x + h) - 1 / x

/-- 线性项：−h / x²。 -/
def linearTerm (x h : Rat) : Rat := -(h / (x * x))

/-- 中心恒等式：变化量减去线性项恰余 h²/(x²(x+h))。 -/
theorem exactRemainder (x h d : Rat) (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ x + h) :
    recipChange x h - linearTerm x h = h * h / (x * x * (x + h)) := by
  have hx0 : 0 < x := by grind
  have hx1 : x ≠ 0 := by grind
  have hy0 : 0 < x + h := by grind
  have hy1 : x + h ≠ 0 := by grind
  show 1 / (x + h) - 1 / x - -(h / (x * x)) = h * h / (x * x * (x + h))
  grind

/-- 余项非负。 -/
theorem remNonneg (x h d : Rat) (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ x + h) :
    0 ≤ h * h / (x * x * (x + h)) := by
  have hx0 : 0 < x := by grind
  have hy0 : 0 < x + h := by grind
  exact qdiv_nonneg (h * h) (x * x * (x + h)) (qsq_nonneg h)
    (qmul_pos _ _ (qmul_pos _ _ hx0 hx0) hy0)

/-- 余项 ≤ h²/d³。 -/
theorem remUpper (x h d : Rat) (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ x + h) :
    h * h / (x * x * (x + h)) ≤ h * h / (d * d * d) := by
  have hd0 : 0 ≤ d := by grind
  have hxle : 0 ≤ x := by grind
  have hyle : 0 ≤ x + h := by grind
  have hdd : 0 ≤ d * d := Rat.mul_nonneg hd0 hd0
  have e1 : d * d ≤ x * x :=
    qle_trans (d * d) (x * d) (x * x) (qmul_le_mul_right d x d hd0 hx)
      (qmul_le_mul_left d x x hxle hx)
  exact qdiv_mono_den (h * h) (x * x * (x + h)) (d * d * d) (qsq_nonneg h)
    (qmul_pos _ _ (qmul_pos _ _ hd hd) hd)
    (qle_trans (d * d * d) (d * d * (x + h)) (x * x * (x + h))
      (qmul_le_mul_left d (x + h) (d * d) hdd hy)
      (qmul_le_mul_right (d * d) (x * x) (x + h) hyle e1))

/-- 变化量形式：余项非负。 -/
theorem changeRemNonneg (x h d : Rat) (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ x + h) :
    0 ≤ recipChange x h - linearTerm x h := by
  rw [exactRemainder x h d hd hx hy]
  exact remNonneg x h d hd hx hy

/-- 变化量形式：余项 ≤ h²/d³。 -/
theorem changeRemUpper (x h d : Rat) (hd : 0 < d) (hx : d ≤ x) (hy : d ≤ x + h) :
    recipChange x h - linearTerm x h ≤ h * h / (d * d * d) := by
  rw [exactRemainder x h d hd hx hy]
  exact remUpper x h d hd hx hy

/-! ## 有限加权和（符号系数） -/

/-- 加权项：系数 coef、旧值 pt、增量 inc。 -/
structure Item where
  coef : Rat
  pt : Rat
  inc : Rat

/-- 项的倒数变化量。 -/
def change (i : Item) : Rat := recipChange i.pt i.inc

/-- 项的线性项 −h/x²。 -/
def linTerm (i : Item) : Rat := linearTerm i.pt i.inc

/-- 有限和。 -/
def qsum (f : Item → Rat) : List Item → Rat
  | [] => 0
  | i :: rest => f i + qsum f rest

theorem qsum_nil (f : Item → Rat) : qsum f [] = 0 := rfl

theorem qsum_cons (f : Item → Rat) (i : Item) (rest : List Item) :
    qsum f (i :: rest) = f i + qsum f rest := rfl

/-- 总倒数变化量。 -/
def changeSum (items : List Item) : Rat := qsum (fun i => i.coef * change i) items

/-- 有符号线性项的合并。 -/
def linSum (items : List Item) : Rat := qsum (fun i => i.coef * linTerm i) items

/-- 余项。 -/
def remSum (items : List Item) : Rat := qsum (fun i => i.coef * (change i - linTerm i)) items

theorem changeSum_nil : changeSum [] = 0 := rfl

theorem changeSum_cons (i : Item) (rest : List Item) :
    changeSum (i :: rest) = i.coef * change i + changeSum rest := rfl

theorem linSum_nil : linSum [] = 0 := rfl

theorem linSum_cons (i : Item) (rest : List Item) :
    linSum (i :: rest) = i.coef * linTerm i + linSum rest := rfl

theorem remSum_nil : remSum [] = 0 := rfl

theorem remSum_cons (i : Item) (rest : List Item) :
    remSum (i :: rest) = i.coef * (change i - linTerm i) + remSum rest := rfl

/-- 余项 = 总变化 − 线性部分（逐项算线性项再合并）。 -/
theorem rem_eq (items : List Item) :
    remSum items = changeSum items - linSum items := by
  induction items with
  | nil => rw [remSum_nil,changeSum_nil,linSum_nil]; grind
  | cons i rest ih =>
    rw [remSum_cons, changeSum_cons, linSum_cons, ih]
    grind

/-- 逐项余项公式。 -/
theorem remTermForm (items : List Item) (d : Rat) (hd : 0 < d)
    (hval : ∀ j ∈ items, d ≤ j.pt ∧ d ≤ j.pt + j.inc) :
    remSum items =
      qsum (fun i => i.coef * (i.inc * i.inc / (i.pt * i.pt * (i.pt + i.inc)))) items := by
  induction items with
  | nil => rfl
  | cons i rest ih =>
    have hival := hval i (by simp)
    have hrest : ∀ j ∈ rest, d ≤ j.pt ∧ d ≤ j.pt + j.inc := fun j hj => hval j (by simp [hj])
    have hterm : change i - linTerm i = i.inc * i.inc / (i.pt * i.pt * (i.pt + i.inc)) :=
      exactRemainder i.pt i.inc d hd hival.1 hival.2
    rw [remSum_cons, hterm, ih hrest, qsum_cons]

/-- 单项余项 ≤ |coef|·inc²/d³。 -/
theorem itemBound (d : Rat) (hd : 0 < d) (i : Item) (h1 : d ≤ i.pt) (h2 : d ≤ i.pt + i.inc) :
    qabs (i.coef * (i.inc * i.inc / (i.pt * i.pt * (i.pt + i.inc)))) ≤
      qabs i.coef * (i.inc * i.inc / (d * d * d)) := by
  have hpt0 : 0 < i.pt := by grind
  have hin0 : 0 < i.pt + i.inc := by grind
  have hden : 0 < i.pt * i.pt * (i.pt + i.inc) := qmul_pos _ _ (qmul_pos _ _ hpt0 hpt0) hin0
  have hsq : 0 ≤ i.inc * i.inc := qsq_nonneg i.inc
  have hge : 0 ≤ i.inc * i.inc / (i.pt * i.pt * (i.pt + i.inc)) :=
    qdiv_nonneg _ _ hsq hden
  have hd0 : 0 ≤ d := by grind
  have hxle : 0 ≤ i.pt := by grind
  have hyle : 0 ≤ i.pt + i.inc := by grind
  have hdd : 0 ≤ d * d := Rat.mul_nonneg hd0 hd0
  have hd3 : 0 < d * d * d := qmul_pos _ _ (qmul_pos _ _ hd hd) hd
  have e1 : d * d ≤ i.pt * i.pt :=
    qle_trans (d * d) (i.pt * d) (i.pt * i.pt) (qmul_le_mul_right d i.pt d hd0 h1)
      (qmul_le_mul_left d i.pt i.pt hxle h1)
  have e2 : d * d * d ≤ d * d * (i.pt + i.inc) :=
    qmul_le_mul_left d (i.pt + i.inc) (d * d) hdd h2
  have e3 : d * d * (i.pt + i.inc) ≤ i.pt * i.pt * (i.pt + i.inc) :=
    qmul_le_mul_right (d * d) (i.pt * i.pt) (i.pt + i.inc) hyle e1
  calc qabs (i.coef * (i.inc * i.inc / (i.pt * i.pt * (i.pt + i.inc)))) ≤
      qabs i.coef * (i.inc * i.inc / (i.pt * i.pt * (i.pt + i.inc))) :=
        qabs_mul_le i.coef _ hge
    _ ≤ qabs i.coef * (i.inc * i.inc / (d * d * d)) :=
        qmul_le_mul_left (i.inc * i.inc / (i.pt * i.pt * (i.pt + i.inc))) (i.inc * i.inc / (d * d * d)) (qabs i.coef) (qabs_nonneg i.coef) (qdiv_mono_den (i.inc * i.inc) (i.pt * i.pt * (i.pt + i.inc)) (d * d * d) hsq hd3 (qle_trans (d * d * d) (d * d * (i.pt + i.inc)) (i.pt * i.pt * (i.pt + i.inc)) e2 e3))

/-- 余项被绝对系数加权界住。 -/
theorem remAbsBound (items : List Item) (d : Rat) (hd : 0 < d)
    (hval : ∀ j ∈ items, d ≤ j.pt ∧ d ≤ j.pt + j.inc) :
    qabs (remSum items) ≤
      qsum (fun i => qabs i.coef * (i.inc * i.inc / (d * d * d))) items := by
  induction items with
  | nil => simp [remSum_nil,qsum_nil,qabs]
  | cons i rest ih =>
    have hival := hval i (by simp)
    have hrest : ∀ j ∈ rest, d ≤ j.pt ∧ d ≤ j.pt + j.inc := fun j hj => hval j (by simp [hj])
    have hterm : change i - linTerm i = i.inc * i.inc / (i.pt * i.pt * (i.pt + i.inc)) :=
      exactRemainder i.pt i.inc d hd hival.1 hival.2
    rw [remSum_cons, hterm]
    calc qabs (i.coef * (i.inc * i.inc / (i.pt * i.pt * (i.pt + i.inc))) + remSum rest) ≤
        qabs (i.coef * (i.inc * i.inc / (i.pt * i.pt * (i.pt + i.inc)))) + qabs (remSum rest) := qabs_add _ _
      _ ≤ qabs i.coef * (i.inc * i.inc / (d * d * d)) + qabs (remSum rest) :=
          qadd_le_add _ _ _ _ (itemBound d hd i hival.1 hival.2) (qle_refl _)
      _ ≤ qabs i.coef * (i.inc * i.inc / (d * d * d)) + qsum (fun k => qabs k.coef * (k.inc * k.inc / (d * d * d))) rest :=
          qadd_le_add _ _ _ _ (qle_refl _) (ih hrest)
      _ = qsum (fun k => qabs k.coef * (k.inc * k.inc / (d * d * d))) (i :: rest) := by
          rw [qsum_cons]

/-! ## 反例：线性部分完全抵消 -/

/-- 两项反例：(a,x,h) = (1,1,1) 与 (−1,2,4)，d = 1。 -/
def exItems : List Item :=
  [{ coef := 1, pt := 1, inc := 1 }, { coef := -1, pt := 2, inc := 4 }]

theorem exValid : ∀ i ∈ exItems, (1 : Rat) ≤ i.pt ∧ (1 : Rat) ≤ i.pt + i.inc := by
  intro i hi
  simp only [exItems,List.mem_cons,List.not_mem_nil,or_false] at hi
  rcases hi with rfl | rfl <;> constructor <;> grind

theorem exLinearZero : linSum exItems = 0 := by
  grind [linSum,qsum,linTerm,linearTerm,exItems]

theorem exChangeNe : changeSum exItems ≠ 0 := by
  grind [changeSum,qsum,change,recipChange,exItems]

/-- 两项线性部分完全抵消但实际变化不为零。 -/
theorem exLinearCancelsButChangeNot :
    linSum exItems = 0 ∧ changeSum exItems ≠ 0 :=
  ⟨exLinearZero, exChangeNe⟩

theorem exRemNe : remSum exItems ≠ 0 := by
  rw [rem_eq]
  rw [exLinearZero]
  have h := exChangeNe
  grind

end ReciprocalRemainder
