import Std

namespace AdaptiveParityCost

/-! ## 异或与奇偶性 -/

def bxor : Bool → Bool → Bool
  | false, false => false
  | false, true => true
  | true, false => true
  | true, true => false

theorem bxor_false_left (b : Bool) : bxor false b = b := by
  cases b <;> rfl

theorem bxor_true_left (b : Bool) : bxor true b = !b := by
  cases b <;> rfl

theorem bxor_not_left (a b : Bool) : bxor (!a) b = !(bxor a b) := by
  cases a <;> cases b <;> rfl

theorem bxor_not_right (a b : Bool) : bxor a (!b) = !(bxor a b) := by
  cases a <;> cases b <;> rfl

def parity : List Bool → Bool
  | [] => false
  | b :: w => bxor b (parity w)

theorem parity_false_cons (w : List Bool) : parity (false :: w) = parity w := by
  simp [parity, bxor_false_left]

theorem parity_true_cons (w : List Bool) : parity (true :: w) = !(parity w) := by
  simp [parity, bxor_true_left]

/-! ## 位访问与单点翻转 -/

def bitAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: w, n + 1 => bitAt w n

def setBit : List Bool → Nat → Bool → List Bool
  | [], _, _ => []
  | _ :: w, 0, v => v :: w
  | b :: w, n + 1, v => b :: setBit w n v

def flipBit (w : List Bool) (i : Nat) : List Bool :=
  setBit w i (!(bitAt w i))

theorem length_setBit : ∀ (w : List Bool) (i : Nat) (v : Bool),
    (setBit w i v).length = w.length := by
  intro w
  induction w with
  | nil =>
      intro i v
      simp [setBit]
  | cons b w ih =>
      intro i v
      cases i with
      | zero => simp [setBit]
      | succ n => simp [setBit, ih n v]

theorem bitAt_setBit_ne : ∀ (w : List Bool) (i j : Nat) (v : Bool),
    j ≠ i → bitAt (setBit w i v) j = bitAt w j := by
  intro w
  induction w with
  | nil =>
      intro i j v h
      simp [setBit, bitAt]
  | cons b w ih =>
      intro i j v h
      cases i with
      | zero =>
          cases j with
          | zero => exact False.elim (h rfl)
          | succ n => simp [setBit, bitAt]
      | succ i' =>
          cases j with
          | zero => simp [setBit, bitAt]
          | succ j' =>
              have h' : j' ≠ i' := by
                intro heq
                apply h
                rw [heq]
              simp [setBit, bitAt, ih i' j' v h']

theorem parity_setBit_other : ∀ (w : List Bool) (i : Nat) (v : Bool),
    i < w.length → v ≠ bitAt w i →
      parity (setBit w i v) = !(parity w) := by
  intro w
  induction w with
  | nil =>
      intro i v hlt hne
      simp at hlt
  | cons b w ih =>
      intro i v hlt hne
      cases i with
      | zero =>
          have hv : v = !b := by
            cases b with
            | false =>
                cases v with
                | false => simp [bitAt] at hne
                | true => rfl
            | true =>
                cases v with
                | false => rfl
                | true => simp [bitAt] at hne
          rw [hv]
          simp [setBit, parity, bxor_not_left]
      | succ i' =>
          have hlt' : i' < w.length := by
            simpa using hlt
          have hne' : v ≠ bitAt w i' := by
            simpa [bitAt] using hne
          have hpar := ih i' v hlt' hne'
          simp [setBit, parity, hpar, bxor_not_right]

theorem length_flipBit (w : List Bool) (i : Nat) :
    (flipBit w i).length = w.length := by
  unfold flipBit
  exact length_setBit w i (!(bitAt w i))

theorem parity_flipBit (w : List Bool) (i : Nat) (h : i < w.length) :
    parity (flipBit w i) = !(parity w) := by
  unfold flipBit
  apply parity_setBit_other w i (!(bitAt w i)) h
  cases bitAt w i <;> simp

theorem bitAt_flipBit_ne (w : List Bool) (a b : Nat) (h : b ≠ a) :
    bitAt (flipBit w a) b = bitAt w b := by
  unfold flipBit
  exact bitAt_setBit_ne w a b (!(bitAt w a)) h

/-! ## 所有二进制串与奇偶性计数 -/

def allWords : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 =>
      (allWords n).map (fun w => false :: w) ++
      (allWords n).map (fun w => true :: w)

def countTrue {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | a :: as => (if p a then 1 else 0) + countTrue p as

theorem countTrue_append {α : Type} (p : α → Bool) (as bs : List α) :
    countTrue p (as ++ bs) = countTrue p as + countTrue p bs := by
  induction as with
  | nil => simp [countTrue]
  | cons a as ih =>
      simp [countTrue, ih, Nat.add_assoc]

theorem countTrue_map {α β : Type} (p : β → Bool) (f : α → β) (as : List α) :
    countTrue p (as.map f) = countTrue (fun a => p (f a)) as := by
  induction as with
  | nil => simp [countTrue]
  | cons a as ih =>
      simp [countTrue, ih]

theorem parity_pair_count (w : List Bool) :
    (if parity (false :: w) then 1 else 0) +
    (if parity (true :: w) then 1 else 0) = 1 := by
  rw [parity_false_cons, parity_true_cons]
  cases h : parity w <;> simp

theorem count_pair_eq_length (as : List (List Bool)) :
    countTrue (fun w => parity (false :: w)) as +
    countTrue (fun w => parity (true :: w)) as = as.length := by
  induction as with
  | nil => rfl
  | cons w ws ih =>
      simp only [countTrue, List.length_cons]
      have hp := parity_pair_count w
      omega

def oddCount (m : Nat) : Nat :=
  countTrue parity (allWords m)

theorem oddCount_succ (n : Nat) : oddCount (n + 1) = (allWords n).length := by
  simp only [oddCount, allWords, countTrue_append, countTrue_map]
  exact count_pair_eq_length (allWords n)

theorem length_allWords : ∀ n : Nat, (allWords n).length = 2 ^ n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [allWords, List.length_append, List.length_map,
        ih, Nat.pow_succ]
      omega

theorem two_mul_pow_pred (m : Nat) (hm : 1 ≤ m) :
    2 * 2 ^ (m - 1) = 2 ^ m := by
  cases m with
  | zero => omega
  | succ n =>
      change 2 * 2 ^ n = 2 ^ (n + 1)
      rw [Nat.pow_succ, Nat.mul_comm 2 (2 ^ n)]

theorem oddCount_half (m : Nat) (hm : 1 ≤ m) :
    oddCount m = 2 ^ (m - 1) := by
  cases m with
  | zero => omega
  | succ n =>
      rw [oddCount_succ n, length_allWords n]
      simp

/-! ## 两个“加开关”正确策略及其期望读取次数

对长度为 m 的数据串，按开关先问的策略：
- 开关为真：只读开关，1 次；
- 开关为假：读开关再读完所有 m 位，m+1 次。

后问策略：
- 先读完 m 位并计算奇偶性；
- 若奇偶性为 0，目标必为 0，直接停止；
- 若奇偶性为 1，再读开关。
因此开关为假时总读 m 次，开关为真且奇校验时读 m+1 次。
由于 m≥1 时均匀输入中奇校验恰占一半，后问的均匀输入平均为 m+1/2。
-/

def switchTarget (s : Bool) (w : List Bool) : Bool :=
  if s then false else parity w

def switchFirstOutput (s : Bool) (w : List Bool) : Bool :=
  if s then false else parity w

def switchFirstReads (m : Nat) (s : Bool) : Nat :=
  if s then 1 else m + 1

theorem switch_first_correct (s : Bool) (w : List Bool) :
    switchFirstOutput s w = switchTarget s w := rfl

def switchLastOutput (s : Bool) (w : List Bool) : Bool :=
  if parity w then !s else false

def switchLastReads (m : Nat) (_s : Bool) (w : List Bool) : Nat :=
  m + (if parity w then 1 else 0)

theorem switch_last_correct (s : Bool) (w : List Bool) :
    switchLastOutput s w = switchTarget s w := by
  unfold switchLastOutput switchTarget
  cases s <;> cases parity w <;> rfl

/-! 所有长度 m 的输入上，后问策略的总读取次数。 -/

def lastCostSum (m : Nat) : Nat :=
  m * (allWords m).length + oddCount m

theorem two_mul_lastCostSum (m : Nat) (hm : 1 ≤ m) :
    2 * lastCostSum m = (2 * m + 1) * (allWords m).length := by
  have hodd2 : 2 * oddCount m = (allWords m).length := by
    rw [oddCount_half m hm, length_allWords m]
    exact two_mul_pow_pred m hm
  have hdist : (2 * m + 1) * (allWords m).length
      = (2 * m) * (allWords m).length + (allWords m).length := by
    rw [Nat.add_mul, Nat.one_mul]
  unfold lastCostSum
  rw [Nat.mul_add, ← Nat.mul_assoc, hodd2, hdist]

/-! 设开关为真的权重为 k，为假的权重为 d（总权重 n = k+d，n>0）。
先问策略在开关上的加权分子为 firstNumerator。
后问策略在均匀数据上的期望为 (2m+1)/2。
用公共分母 2(k+d) 比较，先问严格更优当且仅当
2km > k+d，即 (k/(k+d))m > 1/2。
-/

def firstNumerator (k d m : Nat) : Nat :=
  k + d * (m + 1)

theorem first_weighted_reads (k d m : Nat) :
    k * switchFirstReads m true + d * switchFirstReads m false
      = firstNumerator k d m := by
  simp [switchFirstReads, firstNumerator]

/-- 先问策略的公共分母 2(k+d) 分子（展开后的等价形式）。 -/
def firstScaled (k d m : Nat) : Nat :=
  2 * k + 2 * d * m + 2 * d

/-- 后问策略的公共分母 2(k+d) 分子。 -/
def lastScaled (k d m : Nat) : Nat :=
  2 * k * m + 2 * d * m + k + d

theorem firstScaled_eq (k d m : Nat) :
    firstScaled k d m = 2 * firstNumerator k d m := by
  unfold firstScaled firstNumerator
  rw [Nat.mul_add d m 1, Nat.mul_one]
  rw [Nat.mul_add 2 k (d * m + d)]
  rw [Nat.mul_add 2 (d * m) d]
  rw [Nat.mul_assoc 2 d m]
  ac_rfl

theorem lastScaled_eq (k d m : Nat) :
    lastScaled k d m = (k + d) * (2 * m + 1) := by
  unfold lastScaled
  rw [Nat.add_mul k d (2 * m + 1)]
  rw [Nat.mul_add k (2 * m) 1]
  rw [Nat.mul_add d (2 * m) 1]
  have hk : k * (2 * m) = 2 * k * m := by
    rw [← Nat.mul_assoc k 2 m, Nat.mul_comm k 2]
  have hd2 : d * (2 * m) = 2 * d * m := by
    rw [← Nat.mul_assoc d 2 m, Nat.mul_comm d 2]
  rw [hk, hd2]
  simp only [Nat.mul_one]
  ac_rfl

theorem two_mul_eq_add (a : Nat) : 2 * a = a + a := by
  omega

theorem scaled_identity (k d m : Nat) :
    firstScaled k d m + 2 * k * m = lastScaled k d m + (k + d) := by
  unfold firstScaled lastScaled
  rw [two_mul_eq_add k, two_mul_eq_add d]
  ac_rfl

theorem first_better_iff (k d m : Nat) :
    firstScaled k d m < lastScaled k d m ↔ k + d < 2 * k * m := by
  have hid := scaled_identity k d m
  constructor
  · intro hlt
    omega
  · intro hgt
    omega

theorem first_equal_iff (k d m : Nat) :
    firstScaled k d m = lastScaled k d m ↔ 2 * k * m = k + d := by
  have hid := scaled_identity k d m
  constructor
  · intro heq
    omega
  · intro heq
    omega

theorem switch_first_better_cross (k d m : Nat) (hm : 1 ≤ m) :
    2 * firstNumerator k d m < (k + d) * (2 * m + 1)
      ↔ k + d < 2 * k * m := by
  have _ := hm
  rw [← firstScaled_eq k d m, ← lastScaled_eq k d m]
  exact first_better_iff k d m

theorem scaled_saving_eq (k d m : Nat) (h : k + d ≤ 2 * k * m) :
    lastScaled k d m - firstScaled k d m = 2 * k * m - (k + d) := by
  have hid := scaled_identity k d m
  omega

/-! ## 线性节省的概率条件

若存在与 m 无关的正整数 a,b，使得开关为真的概率满足
k/(k+d) ≥ a/b，即 a(k+d) ≤ bk，并且 m ≥ b/a，
则后问相对先问的期望节省至少为 (a/(2b))m。
下面的交叉相乘形式避免引入除法：
b·firstScaled + a(k+d)m ≤ b·lastScaled。
-/

theorem natMulLeMulRight (a b c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  induction c with
  | zero => simp
  | succ c ih =>
      simp only [Nat.mul_succ]
      omega

theorem linear_saving_from_prob_bound
    (k d m a b : Nat) (ha : 0 < a) (hb : 0 < b)
    (hprob : a * (k + d) ≤ b * k)
    (hm : b ≤ a * m) :
    b * firstScaled k d m + a * (k + d) * m ≤ b * lastScaled k d m := by
  have _ := ha
  have _ := hb
  have hA : a * (k + d) * m ≤ b * k * m :=
    natMulLeMulRight (a * (k + d)) (b * k) m hprob
  have hB : b * (k + d) ≤ b * k * m := by
    calc
      b * (k + d) ≤ (a * m) * (k + d) :=
        natMulLeMulRight b (a * m) (k + d) hm
      _ = a * (k + d) * m := by ac_rfl
      _ ≤ b * k * m := hA
  have hC : a * (k + d) * m + b * (k + d) ≤ b * (2 * k * m) := by
    have h1 : a * (k + d) * m + b * (k + d)
        ≤ b * k * m + b * k * m := by
      omega
    have h2 : b * k * m + b * k * m = b * (2 * k * m) := by
      rw [← two_mul_eq_add (b * k * m)]
      ac_rfl
    rw [h2] at h1
    exact h1
  have hEqb : b * firstScaled k d m + b * (2 * k * m)
      = b * lastScaled k d m + b * (k + d) := by
    calc
      b * firstScaled k d m + b * (2 * k * m)
          = b * (firstScaled k d m + 2 * k * m) := by
              exact (Nat.mul_add b (firstScaled k d m) (2 * k * m)).symm
      _ = b * (lastScaled k d m + (k + d)) := by
              exact congrArg (fun x => b * x) (scaled_identity k d m)
      _ = b * lastScaled k d m + b * (k + d) := by
              exact Nat.mul_add b (lastScaled k d m) (k + d)
  omega

/-! ## 决策树、完成路径与下界 -/

inductive Tree (m : Nat) where
  | leaf (out : Bool) : Tree m
  | query (pos : Fin m) (zeroBranch oneBranch : Tree m) : Tree m

def run {m : Nat} : Tree m → List Bool → Bool
  | Tree.leaf b, _ => b
  | Tree.query i t0 t1, w =>
      if bitAt w i.val then run t1 w else run t0 w

inductive Reaches {m : Nat} :
    Tree m → List Bool → Bool → List (Fin m) → Prop where
  | leaf (w : List Bool) (b : Bool) :
      Reaches (Tree.leaf b) w b []
  | queryFalse (i : Fin m) (t0 t1 : Tree m) (w : List Bool) (b : Bool)
      (qs : List (Fin m)) (hbit : bitAt w i.val = false)
      (hr : Reaches t0 w b qs) :
      Reaches (Tree.query i t0 t1) w b (i :: qs)
  | queryTrue (i : Fin m) (t0 t1 : Tree m) (w : List Bool) (b : Bool)
      (qs : List (Fin m)) (hbit : bitAt w i.val = true)
      (hr : Reaches t1 w b qs) :
      Reaches (Tree.query i t0 t1) w b (i :: qs)

theorem reaches_run {m : Nat} {t : Tree m} {w : List Bool}
    {b : Bool} {qs : List (Fin m)}
    (h : Reaches t w b qs) : run t w = b := by
  induction h with
  | leaf w b => rfl
  | queryFalse i t0 t1 w b qs hbit hrec ih =>
      simp [run, hbit, ih]
  | queryTrue i t0 t1 w b qs hbit hrec ih =>
      simp [run, hbit, ih]

theorem exists_reaches {m : Nat} (t : Tree m) (w : List Bool) :
    ∃ b qs, Reaches t w b qs := by
  induction t with
  | leaf b =>
      exact ⟨b, [], Reaches.leaf w b⟩
  | query i t0 t1 ih0 ih1 =>
      cases hbit : bitAt w i.val with
      | false =>
          obtain ⟨b, qs, hr⟩ := ih0
          exact ⟨b, i :: qs, Reaches.queryFalse i t0 t1 w b qs hbit hr⟩
      | true =>
          obtain ⟨b, qs, hr⟩ := ih1
          exact ⟨b, i :: qs, Reaches.queryTrue i t0 t1 w b qs hbit hr⟩

def containsPos {m : Nat} (i : Fin m) : List (Fin m) → Bool
  | [] => false
  | j :: qs => if j = i then true else containsPos i qs

def agreesOn {m : Nat} (w w' : List Bool) : List (Fin m) → Prop
  | [] => True
  | i :: qs => bitAt w i.val = bitAt w' i.val ∧ agreesOn w w' qs

theorem agreesOn_flip_of_not_contains {m : Nat} (w : List Bool) (i : Fin m)
    (qs : List (Fin m)) :
    containsPos i qs = false → agreesOn w (flipBit w i.val) qs := by
  induction qs with
  | nil =>
      intro h
      exact True.intro
  | cons j qs ih =>
      intro h
      by_cases hji : j = i
      · have htrue : containsPos i (j :: qs) = true := by
          simp [containsPos, hji]
        rw [htrue] at h
        cases h
      · have htail : containsPos i qs = false := by
          simp [containsPos, hji] at h
          exact h
        refine ⟨?_, ih htail⟩
        have hjne : j.val ≠ i.val := by
          intro hv
          apply hji
          exact Fin.ext hv
        exact (bitAt_flipBit_ne w i.val j.val hjne).symm

theorem reaches_agree {m : Nat} {t : Tree m} {w w' : List Bool}
    {b : Bool} {qs : List (Fin m)}
    (hr : Reaches t w b qs) :
    agreesOn w w' qs → Reaches t w' b qs := by
  induction hr with
  | leaf w b =>
      intro hag
      exact Reaches.leaf w' b
  | queryFalse i t0 t1 w b qs hbit hrec ih =>
      intro hag
      change bitAt w i.val = bitAt w' i.val ∧ agreesOn w w' qs at hag
      rcases hag with ⟨hhead, htail⟩
      have hbit' : bitAt w' i.val = false := by
        rw [← hhead]
        exact hbit
      exact Reaches.queryFalse i t0 t1 w' b qs hbit' (ih htail)
  | queryTrue i t0 t1 w b qs hbit hrec ih =>
      intro hag
      change bitAt w i.val = bitAt w' i.val ∧ agreesOn w w' qs at hag
      rcases hag with ⟨hhead, htail⟩
      have hbit' : bitAt w' i.val = true := by
        rw [← hhead]
        exact hbit
      exact Reaches.queryTrue i t0 t1 w' b qs hbit' (ih htail)

def Correct {m : Nat} (t : Tree m) : Prop :=
  ∀ (w : List Bool), w.length = m → run t w = parity w

theorem path_visits_all {m : Nat} {t : Tree m}
    (hcorrect : Correct t)
    {w : List Bool} (hw : w.length = m)
    {b : Bool} {qs : List (Fin m)}
    (hr : Reaches t w b qs) :
    ∀ i : Fin m, containsPos i qs = true := by
  intro i
  by_cases h : containsPos i qs = true
  · exact h
  · have hfalse : containsPos i qs = false := by
      cases hc : containsPos i qs with
      | false => rfl
      | true => exact False.elim (h hc)
    exfalso
    have hi : i.val < w.length := by
      rw [hw]
      exact i.isLt
    have hlen' : (flipBit w i.val).length = m := by
      rw [length_flipBit, hw]
    have hag : agreesOn w (flipBit w i.val) qs :=
      agreesOn_flip_of_not_contains w i qs hfalse
    have hr' : Reaches t (flipBit w i.val) b qs :=
      reaches_agree hr hag
    have hbw : b = parity w := by
      rw [← reaches_run hr]
      exact hcorrect w hw
    have hbw' : b = parity (flipBit w i.val) := by
      rw [← reaches_run hr']
      exact hcorrect (flipBit w i.val) hlen'
    have hp : parity (flipBit w i.val) = !(parity w) :=
      parity_flipBit w i.val hi
    rw [hp] at hbw'
    have hcontra : parity w = !(parity w) :=
      hbw.symm.trans hbw'
    cases hpar : parity w with
    | false =>
        rw [hpar] at hcontra
        cases hcontra
    | true =>
        rw [hpar] at hcontra
        cases hcontra

theorem every_run_visits_all {m : Nat} {t : Tree m} (hcorrect : Correct t)
    (w : List Bool) (hw : w.length = m) :
    ∃ b qs, Reaches t w b qs ∧ ∀ i : Fin m, containsPos i qs = true := by
  obtain ⟨b, qs, hr⟩ := exists_reaches t w
  exact ⟨b, qs, hr, path_visits_all hcorrect hw hr⟩

/-! ## 限制可行输入后下界失效 -/

def zeroWord : Nat → List Bool
  | 0 => []
  | n + 1 => false :: zeroWord n

theorem length_zeroWord : ∀ m : Nat, (zeroWord m).length = m := by
  intro m
  induction m with
  | zero => rfl
  | succ n ih => simp [zeroWord, ih]

theorem parity_zeroWord : ∀ m : Nat, parity (zeroWord m) = false := by
  intro m
  induction m with
  | zero => rfl
  | succ n ih =>
      simp [zeroWord, parity, ih, bxor_false_left]

def CorrectOn {m : Nat} (t : Tree m) (allowed : List Bool → Prop) : Prop :=
  ∀ (w : List Bool), w.length = m → allowed w → run t w = parity w

theorem restricted_lower_bound_fails (m : Nat) (hm : 1 ≤ m) :
    ∃ (t : Tree m) (allowed : List Bool → Prop),
      CorrectOn t allowed ∧
      ∃ (w : List Bool), w.length = m ∧ allowed w ∧
        ∃ (b : Bool) (qs : List (Fin m)),
          Reaches t w b qs ∧
          ¬ (∀ i : Fin m, containsPos i qs = true) := by
  refine ⟨Tree.leaf false, (fun w => w = zeroWord m), ?_, ?_⟩
  · intro w hw hallowed
    rw [hallowed]
    rw [parity_zeroWord m]
    rfl
  · refine ⟨zeroWord m, length_zeroWord m, rfl, ?_⟩
    refine ⟨false, [], ?_, ?_⟩
    · exact Reaches.leaf (zeroWord m) false
    · intro hAll
      have hpos : 0 < m := by omega
      have h0 : false = true := by
        simpa [containsPos] using hAll ⟨0, hpos⟩
      cases h0

end AdaptiveParityCost
