import Std

/-!
B-142 EqualTier —— 优先级分组、按占比精确分配可分额度。

输入模型：请求已按优先级分组，外层列表自高优先级到低优先级排列
（`runGroups budget gs`：先扣第 0 组，再扣第 1 组，依次进行）。
每组实扣 = min(剩余额度, 组请求总额)；组总额为正时按各请求占比精确分配，
份额用非负整数分子、正分母表示（公分母 = 组总额）；零总额组单列，各项 0/1。
所有结论均为交叉相乘的有理数语义。
-/

namespace EqualTier

/-- 份额：非负整数分子 × 正分母 -/
abbrev Share := Nat × Nat

/-- 同优先级的一组非负整数请求 -/
abbrev Group := List Nat

/-- 组请求总额 -/
def sumReq : Group → Nat
  | [] => 0
  | r :: rs => r + sumReq rs

/-- 份额分子之和 -/
def numsOf : List Share → Nat
  | [] => 0
  | s :: ss => s.1 + numsOf ss

/-- 自然数列表之和 -/
def sumN : List Nat → Nat
  | [] => 0
  | n :: ns => n + sumN ns

theorem sumN_cons (n : Nat) (ns : List Nat) : sumN (n :: ns) = n + sumN ns := rfl

/-- 右乘单调：`a ≤ b` 给出 `a * c ≤ b * c` -/
theorem mul_le_right {a b : Nat} (c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  induction c with
  | zero => omega
  | succ n ih =>
      rw [Nat.mul_succ, Nat.mul_succ]
      omega

/-- 正因子消去：`c ≠ 0` 且 `a * c = b * c` 给出 `a = b` -/
theorem cancelR {a b c : Nat} (hc : c ≠ 0) (h : a * c = b * c) : a = b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero => rfl
      | succ b' =>
          exfalso
          have hz : Nat.succ b' * c = 0 := by rw [← h, Nat.zero_mul]
          rcases Nat.mul_eq_zero.mp hz with hb | hc0
          · omega
          · exact hc hc0
  | succ a' ih =>
      cases b with
      | zero =>
          exfalso
          have hz : Nat.succ a' * c = 0 := by rw [h, Nat.zero_mul]
          rcases Nat.mul_eq_zero.mp hz with ha | hc0
          · omega
          · exact hc hc0
      | succ b' =>
          rw [Nat.succ_mul, Nat.succ_mul] at h
          have h2 : a' * c = b' * c := by omega
          rw [ih h2]

/-- 三因子相邻交换 -/
theorem mul_shuffle (x y z : Nat) : x * y * z = x * z * y := by
  rw [Nat.mul_assoc x y z, Nat.mul_comm y z, Nat.mul_assoc x z y]

/-- 四因子旋转：`x*y*z*w = x*w*(y*z)` -/
theorem mul_rot4 (x y z w : Nat) : x * y * z * w = x * w * (y * z) := by
  rw [Nat.mul_assoc x y z, Nat.mul_assoc x (y * z) w,
      Nat.mul_comm (y * z) w, Nat.mul_assoc x w (y * z)]

/-- 本组实扣 = min(剩余额度, 组请求总额) -/
def groupTake (rem total : Nat) : Nat :=
  if rem ≤ total then rem else total

theorem groupTake_le_rem (rem total : Nat) : groupTake rem total ≤ rem := by
  simp only [groupTake]
  split <;> omega

theorem groupTake_le_total (rem total : Nat) : groupTake rem total ≤ total := by
  simp only [groupTake]
  split <;> omega

theorem groupTake_eq_rem {rem total : Nat} (h : rem ≤ total) :
    groupTake rem total = rem := by
  simp only [groupTake]
  split
  · rfl
  · omega

theorem groupTake_eq_total {rem total : Nat} (h : total ≤ rem) :
    groupTake rem total = total := by
  simp only [groupTake]
  split
  · omega
  · rfl

/-- 单项份额：零总额组单列 0/1，否则 (实扣 × 该请求, 组总额) -/
def shareOf (take total r : Nat) : Share :=
  if total = 0 then (0, 1) else (take * r, total)

theorem shareOf_zero (take r : Nat) : shareOf take 0 r = (0, 1) := by
  simp [shareOf]

theorem shareOf_pos (take total r : Nat) (h : total ≠ 0) :
    shareOf take total r = (take * r, total) := by
  simp [shareOf, h]

theorem shareOf_num_zero (take r : Nat) : (shareOf take 0 r).1 = 0 := by
  simp [shareOf]

theorem shareOf_den_zero (take r : Nat) : (shareOf take 0 r).2 = 1 := by
  simp [shareOf]

theorem shareOf_num_pos (take total r : Nat) (h : total ≠ 0) :
    (shareOf take total r).1 = take * r := by
  simp [shareOf, h]

theorem shareOf_den_pos (take total r : Nat) (h : total ≠ 0) :
    (shareOf take total r).2 = total := by
  simp [shareOf, h]

/-- 任何份额的分母为正 -/
theorem share_den_pos (take total r : Nat) : (shareOf take total r).2 > 0 := by
  rcases Nat.eq_zero_or_pos total with h0 | hpos
  · rw [h0, shareOf_den_zero]
    omega
  · rw [shareOf_den_pos take total r (by omega)]
    exact hpos

/-- 固定公分母版逐项分配（归纳友好） -/
def shareListWith (take total : Nat) (rs : List Nat) : List Share :=
  rs.map (shareOf take total)

theorem shareListWith_cons (take total r : Nat) (rs : List Nat) :
    shareListWith take total (r :: rs) =
      shareOf take total r :: shareListWith take total rs := rfl

/-- 组内逐项精确占比分配：公分母为组总额 -/
def shareList (take : Nat) (g : Group) : List Share :=
  shareListWith take (sumReq g) g

theorem shareList_eq (take : Nat) (g : Group) :
    shareList take g = shareListWith take (sumReq g) g := rfl

/-- 组总额非零时：份额分子总和 = 实扣 × 组总额 -/
theorem nums_shareListWith_pos (take total : Nat) (h : total ≠ 0) :
    ∀ rs : List Nat, numsOf (shareListWith take total rs) = take * sumReq rs := by
  intro rs
  induction rs with
  | nil =>
      show 0 = take * 0
      rw [Nat.mul_zero]
  | cons r rs ih =>
      rw [shareListWith_cons]
      show (shareOf take total r).1 + numsOf (shareListWith take total rs)
        = take * (r + sumReq rs)
      rw [shareOf_num_pos take total r h, ih, Nat.mul_add]

/-- 零总额组：份额分子总和 = 0 = 实扣 × 0 -/
theorem nums_shareListWith_zero (take : Nat) : ∀ rs : List Nat,
    sumReq rs = 0 → numsOf (shareListWith take 0 rs) = take * 0 := by
  intro rs
  induction rs with
  | nil => intro _; simp [numsOf, shareListWith]
  | cons r rs ih =>
      intro h
      change r + sumReq rs = 0 at h
      rw [shareListWith_cons]
      show (shareOf take 0 r).1 + numsOf (shareListWith take 0 rs) = take * 0
      rw [shareOf_num_zero, Nat.zero_add, ih (by omega)]

/-- 组内守恒（公分母折算下 Σ 份额 = 本组实扣）：
    份额分子总和 = 实扣 × 组总额 -/
theorem groupConservation (take : Nat) (g : Group) :
    numsOf (shareList take g) = take * sumReq g := by
  rw [shareList_eq]
  rcases Nat.eq_zero_or_pos (sumReq g) with h0 | hpos
  · rw [h0]
    exact nums_shareListWith_zero take g h0
  · exact nums_shareListWith_pos take (sumReq g) (by omega) g

/-- 不超请求（交叉相乘）：份额分子 ≤ 请求 × 分母 -/
theorem share_le_request (take total r : Nat) (h : take ≤ total) :
    (shareOf take total r).1 ≤ r * (shareOf take total r).2 := by
  rcases Nat.eq_zero_or_pos total with h0 | hpos
  · rw [h0, shareOf_num_zero, shareOf_den_zero]
    omega
  · have hne : total ≠ 0 := by omega
    rw [shareOf_num_pos take total r hne, shareOf_den_pos take total r hne,
        Nat.mul_comm r total]
    exact mul_le_right r h

/-- 组内不超请求（对组成员实例化） -/
theorem groupShareLeRequest (rem : Nat) (g : Group) (r : Nat) (hm : r ∈ g) :
    (shareOf (groupTake rem (sumReq g)) (sumReq g) r).1
      ≤ r * (shareOf (groupTake rem (sumReq g)) (sumReq g) r).2 :=
  by
    have _ := hm
    exact share_le_request _ _ _ (groupTake_le_total _ _)

/-- 组内同率（交叉相乘）：份额ᵢ × 请求ⱼ = 份额ⱼ × 请求ᵢ，
    覆盖零总额与零请求的退化情形 -/
theorem sameRate (take total ri rj : Nat) :
    (shareOf take total ri).1 * rj = (shareOf take total rj).1 * ri := by
  rcases Nat.eq_zero_or_pos total with h0 | hpos
  · rw [h0, shareOf_num_zero, shareOf_num_zero, Nat.zero_mul, Nat.zero_mul]
  · have hne : total ≠ 0 := by omega
    rw [shareOf_num_pos take total ri hne, shareOf_num_pos take total rj hne]
    show take * ri * rj = take * rj * ri
    rw [Nat.mul_assoc, Nat.mul_assoc, Nat.mul_comm ri rj]

/-- 组内同率（对组成员实例化） -/
theorem groupSameRate (rem : Nat) (g : Group) (ri rj : Nat)
    (hmi : ri ∈ g) (hmj : rj ∈ g) :
    (shareOf (groupTake rem (sumReq g)) (sumReq g) ri).1 * rj
      = (shareOf (groupTake rem (sumReq g)) (sumReq g) rj).1 * ri :=
  by
    have _ := hmi
    have _ := hmj
    exact sameRate _ _ _ _

/-- 相邻交换保持组总额（顺序无关的生成元层面） -/
theorem sumSwap (a b : Nat) (g : Group) :
    sumReq (a :: b :: g) = sumReq (b :: a :: g) := by
  show a + (b + sumReq g) = b + (a + sumReq g)
  omega

/-- 同组顺序无关：交换相邻两项 a、b 后，a 与 b 各自的份额不变，
    且组份额分子总和（守恒量）不变；任意重排由相邻对换生成 -/
theorem allocSwapInvariant (rem a b : Nat) (g : Group) :
    shareOf (groupTake rem (sumReq (a :: b :: g))) (sumReq (a :: b :: g)) a
      = shareOf (groupTake rem (sumReq (b :: a :: g))) (sumReq (b :: a :: g)) a
    ∧ shareOf (groupTake rem (sumReq (a :: b :: g))) (sumReq (a :: b :: g)) b
      = shareOf (groupTake rem (sumReq (b :: a :: g))) (sumReq (b :: a :: g)) b
    ∧ numsOf (shareList (groupTake rem (sumReq (a :: b :: g))) (a :: b :: g))
        = numsOf (shareList (groupTake rem (sumReq (b :: a :: g))) (b :: a :: g)) := by
  rw [sumSwap]
  refine ⟨rfl, rfl, ?_⟩
  rw [groupConservation, groupConservation, sumSwap]

/-- 零总额组单列：总额为 0 时每项份额为 0/1 -/
theorem zeroTotalGroupShare (rem : Nat) (g : Group) (h : sumReq g = 0)
    (r : Nat) (hm : r ∈ g) :
    shareOf (groupTake rem (sumReq g)) (sumReq g) r = (0, 1) := by
  have _ := hm
  rw [h, shareOf_zero]

/-- 各组实扣序列（逐组扣减） -/
def takes : Nat → List Group → List Nat
  | _, [] => []
  | rem, g :: gs =>
      groupTake rem (sumReq g) :: takes (rem - groupTake rem (sumReq g)) gs

theorem takes_cons (rem : Nat) (g : Group) (gs : List Group) :
    takes rem (g :: gs) =
      groupTake rem (sumReq g) :: takes (rem - groupTake rem (sumReq g)) gs := rfl

/-- 分组分配主流程：返回各组逐项份额列表（高优先级在前）与最终余额 -/
def runGroups : Nat → List Group → List (List Share) × Nat
  | rem, [] => ([], rem)
  | rem, g :: gs =>
      (shareList (groupTake rem (sumReq g)) g
        :: (runGroups (rem - groupTake rem (sumReq g)) gs).1,
       (runGroups (rem - groupTake rem (sumReq g)) gs).2)

theorem runGroups_cons (rem : Nat) (g : Group) (gs : List Group) :
    runGroups rem (g :: gs) =
      (shareList (groupTake rem (sumReq g)) g
        :: (runGroups (rem - groupTake rem (sumReq g)) gs).1,
       (runGroups (rem - groupTake rem (sumReq g)) gs).2) := rfl

/-- 全组实扣总和 + 最终余额 = 期初额度 -/
theorem runGroups_conservation : ∀ (budget : Nat) (gs : List Group),
    budget = sumN (takes budget gs) + (runGroups budget gs).2 := by
  intro budget gs
  induction gs generalizing budget with
  | nil => simp [sumN, takes, runGroups]
  | cons g gs ih =>
      rw [takes_cons, sumN_cons, runGroups_cons]
      have hle : groupTake budget (sumReq g) ≤ budget := groupTake_le_rem _ _
      have hih := ih (budget - groupTake budget (sumReq g))
      omega

/-- 同率谓词：存在共同比率 ρn/ρd，使每项份额（按有理值）= ρ × 该请求；
    长度不齐即为 False，故同时编码方案与请求的逐项对齐。
    恰好实扣即 ρn × 组总额 = A × ρd（公分母折算下 Σ 份额 = A）。 -/
def AllRate (ρn ρd : Nat) : List Nat → List Share → Prop
  | [], [] => True
  | r :: rs, s :: ss => s.2 > 0 ∧ s.1 * ρd = ρn * r * s.2 ∧ AllRate ρn ρd rs ss
  | _, _ => False

/-- 按有理值逐项相等（交叉相乘，两侧分母为正，长度对齐） -/
def RatEq : List Share → List Share → Prop
  | [], [] => True
  | s :: ss, t :: ts => s.2 > 0 ∧ t.2 > 0 ∧ s.1 * t.2 = t.1 * s.2 ∧ RatEq ss ts
  | _, _ => False

/-- 本实现的精确占比分配落在同率类中 -/
theorem shareListWith_allRate (A T : Nat) (hT : T > 0) : ∀ rs : List Nat,
    AllRate A T rs (shareListWith A T rs) := by
  intro rs
  induction rs with
  | nil => trivial
  | cons r rs ih =>
      have hne : T ≠ 0 := by omega
      refine ⟨?_, ?_, ih⟩
      · rw [shareOf_den_pos A T r hne]
        exact hT
      · rw [shareOf_num_pos A T r hne, shareOf_den_pos A T r hne]

/-- 同率 + 恰好实扣 ⟹ 每项份额（按有理值）= (A·r)/T：
    核心交叉相乘推导 (s₁·T)·ρd = (A·r·s₂)·ρd 后消去正因子 ρd -/
theorem ratEq_of_allRate (A T ρn ρd : Nat) (hρd : ρd > 0) (hT : T > 0)
    (hsum : ρn * T = A * ρd) :
    ∀ (rs : List Nat) (other : List Share),
      AllRate ρn ρd rs other → RatEq other (shareListWith A T rs) := by
  intro rs
  induction rs with
  | nil =>
      intro other h
      cases other with
      | nil => trivial
      | cons s ss => exact False.elim h
  | cons r rs ih =>
      intro other h
      cases other with
      | nil => exact False.elim h
      | cons s ss =>
          obtain ⟨hd, hrate, hrest⟩ := h
          have hne : T ≠ 0 := by omega
          have hρd0 : ρd ≠ 0 := by omega
          refine ⟨hd, ?_, ?_, ?_⟩
          · rw [shareOf_den_pos A T r hne]
            exact hT
          · rw [shareOf_num_pos A T r hne, shareOf_den_pos A T r hne]
            have key : s.1 * T * ρd = A * r * s.2 * ρd := by
              rw [mul_shuffle s.1 T ρd, hrate, mul_rot4 ρn r s.2 T, hsum,
                  mul_shuffle A ρd (r * s.2), ← Nat.mul_assoc A r s.2]
            exact cancelR hρd0 key
          · exact ih ss hrest

/-- 不足（A < 组总额）时的唯一性：任何满足同率与恰好实扣的方案，
    按有理值逐项等于精确占比分配 (A·rᵢ)/T -/
theorem allocUnique (rs : List Nat) (A : Nat) (other : List Share)
    (hT : sumReq rs > 0) (hless : A < sumReq rs)
    (hρ : ∃ ρn ρd : Nat, ρd > 0 ∧ ρn * sumReq rs = A * ρd ∧ AllRate ρn ρd rs other) :
    RatEq other (shareListWith A (sumReq rs) rs) := by
  have _ := hless
  obtain ⟨ρn, ρd, hρd, hsum, hr⟩ := hρ
  exact ratEq_of_allRate A (sumReq rs) ρn ρd hρd hT hsum rs other hr

/-- 本实现方案在不足组上满足同率与恰好实扣（唯一性类的非空性） -/
theorem shareList_allRate (A : Nat) (rs : List Nat) (hT : sumReq rs > 0) :
    ∃ ρn ρd : Nat, ρd > 0 ∧ ρn * sumReq rs = A * ρd ∧
      AllRate ρn ρd rs (shareListWith A (sumReq rs) rs) :=
  ⟨A, sumReq rs, hT, rfl, shareListWith_allRate A (sumReq rs) hT rs⟩

theorem insuffGroupExists (rem : Nat) (g : Group) (hless : rem < sumReq g) :
    ∃ ρn ρd : Nat, ρd > 0 ∧ ρn * sumReq g = rem * ρd ∧
      AllRate ρn ρd g (shareListWith rem (sumReq g) g) :=
  shareList_allRate rem g (by omega)

/-- 不足组的唯一性（对实现的分配实例化） -/
theorem insuffGroupUnique (rem : Nat) (g : Group) (hless : rem < sumReq g)
    (other : List Share)
    (hρ : ∃ ρn ρd : Nat, ρd > 0 ∧ ρn * sumReq g = rem * ρd ∧ AllRate ρn ρd g other) :
    RatEq other (shareList (groupTake rem (sumReq g)) g) := by
  have htake : groupTake rem (sumReq g) = rem := groupTake_eq_rem (by omega)
  rw [htake]
  exact allocUnique g rem other (by omega) hless hρ

/-- 端到端数值示例：额度 5，高优先组 [2,3] 足额（各得 (10,5)、(15,5)，即 2 与 3），
    余 0，低优先组 [4] 实扣 0（(0,4)），余额 0 -/
theorem exampleRun :
    runGroups 5 [[2, 3], [4]] = ([[(10, 5), (15, 5)], [(0, 4)]], 0) := by
  decide

/-- 逐项单独四舍五入（.5 进位） -/
def roundHalfUp (s : Share) : Nat := (2 * s.1 + s.2) / (2 * s.2)

def sumRound : List Share → Nat
  | [] => 0
  | s :: ss => roundHalfUp s + sumRound ss

/-- 反例：请求 (1,1,1)、总额 3、实扣 2（不足）。精确分配各项 2/3，
    分子总和 6 = 2×3 守恒；逐项四舍五入各得 1，总和 3 ≠ 2，破坏守恒 -/
theorem roundingBreaksConservation :
    numsOf (shareListWith 2 3 [1, 1, 1]) = 2 * 3
    ∧ sumRound (shareListWith 2 3 [1, 1, 1]) = 3
    ∧ 3 ≠ 2 := by
  decide


/-- Arbitrary same-tier permutation, not only a head swap. -/
theorem sumReq_perm {g h : Group} (hp : g.Perm h) : sumReq g = sumReq h := by
  induction hp with
  | nil => rfl
  | cons a hp ih => simp [sumReq, ih]
  | swap a b l => exact sumSwap _ _ _
  | trans _ _ h₁ h₂ => exact h₁.trans h₂

theorem alloc_perm {g h : Group} (rem : Nat) (hp : g.Perm h) :
    (shareList (groupTake rem (sumReq g)) g).Perm
      (shareList (groupTake rem (sumReq h)) h) := by
  have hs := sumReq_perm hp
  simp only [shareList, shareListWith, hs]
  exact hp.map _

/-- Request's priority and amount, one row per original request, retaining duplicates. -/
abbrev Request := Nat × Nat

def descending : Nat → List Nat
  | 0 => [0]
  | n+1 => (n+1) :: descending n

def highPriority : List Request → Nat
  | [] => 0
  | r :: rs => max r.1 (highPriority rs)

def requestsAt (pri : Nat) (rs : List Request) : List Nat :=
  (rs.filter (fun r => r.1 == pri)).map Prod.snd

def groupByPriority (rs : List Request) : List Group :=
  (descending (highPriority rs)).map (fun p => requestsAt p rs)

def runPriority (budget : Nat) (rs : List Request) :=
  runGroups budget (groupByPriority rs)

theorem descending_mem (p n : Nat) (h : p ≤ n) : p ∈ descending n := by
  induction n with
  | zero =>
      have h0 : p = 0 := by omega
      simp [descending, h0]
  | succ n ih =>
      by_cases he : p = n + 1
      · simp [descending, he]
      · have h' : p ≤ n := by omega
        simp [descending, ih h']

theorem highPriority_bound (rs : List Request) (r : Request) (h : r ∈ rs) :
    r.1 ≤ highPriority rs := by
  induction rs with
  | nil => simp at h
  | cons a rs ih =>
      rcases List.mem_cons.mp h with he | hm
      · subst r; exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

theorem request_in_own_group (rs : List Request) (r : Request) (hr : r ∈ rs) :
    r.2 ∈ requestsAt r.1 rs ∧ requestsAt r.1 rs ∈ groupByPriority rs := by
  constructor
  · apply List.mem_map.mpr
    exact ⟨r, List.mem_filter.mpr ⟨hr, by simp⟩, rfl⟩
  · apply List.mem_map.mpr
    exact ⟨r.1, descending_mem _ _ (highPriority_bound rs r hr), rfl⟩

theorem runPriority_conservation (budget : Nat) (rs : List Request) :
    budget = sumN (takes budget (groupByPriority rs)) + (runPriority budget rs).2 :=
  runGroups_conservation _ _

theorem priority_example : runPriority 5 [(1,4),(2,2),(2,3),(0,1)] =
    ([[(10,5),(15,5)],[(0,4)],[(0,1)]],0) := by decide

end EqualTier
