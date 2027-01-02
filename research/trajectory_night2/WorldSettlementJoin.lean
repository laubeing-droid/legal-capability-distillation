import Std

/-
B-074 WorldSettlementJoin（世界财产分层清偿联合）

形式化口径（适用条件详见各节注释）：
* 情形 = 带权三元组：本金 principal（非负）、请求额 claim、权重 weight，均为 Nat。
* 欠额 deficit = claim - principal（截断减）；超额 surplus = principal - claim。
* 两层清偿余额 (a, b)：第一层 a，第二层 b；共享财产上限 C 以初始 a + b ≤ C 表达。
* 每笔抵扣 d：第一层扣 min d a（抵扣额与该层余额之小者）；仅当许可 allowed = true
  且 a ≤ d（第一层在本笔用尽）时，第二层补扣 min (d - min d a) b；
  许可关闭时整体即 min d a（抵扣额与可用余额之小者）。
* settle / paidTotal 沿抵扣额列表顺序清偿；"任意前缀无重复受偿"形式化为：
  每笔至多受偿其自身抵扣额，故任意前缀累计受偿 ≤ 该前缀抵扣额之和 ≤ 池容量。
* 分组：按封顶抵扣值 min d C 分组；组内可收额 p - min d C 恒同 ⟺ 任给非负权重时
  以每组任一代表替换可收额保持加权和；并给出抵扣额相同而可处分财产不同的反例。
* 概率与可达上下界：上界 min d (a+b) 对每支执行恒成立（界），仅许可分支可达（∃），
  禁止分支严格低于（¬∀）——可达性与（正权分支上的）几乎必然性是两个不同概念。
-/

namespace WorldSettlementJoin

/-! ## 一、逐情形欠额与超额（有限带权情形） -/

structure Case where
  principal : Nat
  claim : Nat
  weight : Nat

/-- 欠额：请求额超出本金的部分。 -/
def deficit (c : Case) : Nat := c.claim - c.principal

/-- 超额：本金超出请求额的部分。 -/
def surplus (c : Case) : Nat := c.principal - c.claim

/-- 逐情形欠额/超额分解：本金 + 欠额 = 请求额 + 超额。 -/
theorem principal_plus_deficit_eq_claim_plus_surplus (p c : Nat) :
    p + (c - p) = c + (p - c) := by
  omega

/-- 同一情形不可能既欠额又超额（欠额与超额之积为零）。 -/
theorem deficit_surplus_exclusive (c : Case) : deficit c * surplus c = 0 := by
  show (c.claim - c.principal) * (c.principal - c.claim) = 0
  rcases Nat.lt_or_ge c.principal c.claim with h | h
  · rw [show c.principal - c.claim = 0 from by omega]
    exact Nat.mul_zero _
  · rw [show c.claim - c.principal = 0 from by omega]
    exact Nat.zero_mul _

/-- 带权恒等式：按权重加总的（本金+欠额）分布等于（请求额+超额）分布。 -/
theorem weighted_deficit_surplus_balance (cs : List Case) :
    (cs.map (fun c => c.weight * (c.principal + deficit c))).sum =
      (cs.map (fun c => c.weight * (c.claim + surplus c))).sum := by
  induction cs with
  | nil => simp [deficit, surplus]
  | cons c rest ih =>
      rw [List.map_cons, List.map_cons, List.sum_cons, List.sum_cons, ih]
      rw [show c.weight * (c.principal + deficit c) = c.weight * (c.claim + surplus c) from
            congrArg (fun x => c.weight * x)
              (principal_plus_deficit_eq_claim_plus_surplus c.principal c.claim)]

/-! ## 二、分层逐笔实际扣减（按给定优先顺序） -/

/--
单步清偿：状态为 (第一层余额 a, 第二层余额 b)，本笔抵扣额 d。
返回 (新 a, 新 b, 实际扣减额)。第一层扣 min d a；第二层仅当
allowed = true 且 a ≤ d（第一层用完）时补扣 min (d - min d a) b。
-/
def step (allowed : Bool) (d a b : Nat) : Nat × Nat × Nat :=
  let t1 := min d a
  let t2 := if allowed = true then if a ≤ d then min (d - t1) b else 0 else 0
  (a - t1, b - t2, t1 + t2)

/-- 沿列表顺序清偿后的最终两层余额。 -/
def settle : List Nat → Bool → Nat × Nat → Nat × Nat
  | [], _, s => s
  | d :: ds, allowed, s =>
      settle ds allowed ((step allowed d s.1 s.2).1, (step allowed d s.1 s.2).2.1)

/-- 任意前缀（即任意 ds）的累计实际受偿额。 -/
def paidTotal : List Nat → Bool → Nat → Nat → Nat
  | [], _, _, _ => 0
  | d :: ds, allowed, a, b =>
      (step allowed d a b).2.2 +
        paidTotal ds allowed (step allowed d a b).1 (step allowed d a b).2.1

/-- 单步扣减恒不超过本笔抵扣额（每笔至多受偿一次，无从重复）。 -/
theorem step_paid_never_exceeds_demand (allowed : Bool) (d a b : Nat) :
    (step allowed d a b).2.2 ≤ d := by
  cases allowed with
  | false => simp [step]; omega
  | true => by_cases h : a ≤ d <;> simp [step, h] <;> omega

/-- 单步守恒：扣减后两层余额加实际扣减额等于扣减前池容量。 -/
theorem step_conserves (allowed : Bool) (d a b : Nat) :
    (step allowed d a b).1 + (step allowed d a b).2.1 + (step allowed d a b).2.2 = a + b := by
  cases allowed with
  | false => simp [step]; omega
  | true => by_cases h : a ≤ d <;> simp [step, h] <;> omega

/-- 第二层余额在单步中不增。 -/
theorem step_snd_le (allowed : Bool) (d a b : Nat) : (step allowed d a b).2.1 ≤ b := by
  cases allowed with
  | false => simp [step]
  | true => simp [step]

/-- 门控（步级）：第二层余额一旦动用，必有许可为真且第一层在本笔用尽（a ≤ d）。 -/
theorem step_tier2_used_only_when_unlocked (allowed : Bool) (d a b : Nat) :
    (step allowed d a b).2.1 < b → (a ≤ d) ∧ allowed = true := by
  cases allowed with
  | false =>
      intro h
      simp [step] at h
  | true =>
      intro h
      refine ⟨?_, rfl⟩
      by_cases hle : a ≤ d
      · exact hle
      · simp [step, hle] at h

/-- 许可开启时，动用第二层 ⟺ 第一层已在本笔用尽且本笔仍有剩余需求。 -/
theorem step_tier2_use_iff_available (d a b : Nat) :
    (step true d a b).2.1 < b ↔ 0 < min (d - a) b ∧ a ≤ d := by
  by_cases hle : a ≤ d
  · simp [step, hle]
    omega
  · simp [step, hle]

/-- 动用第二层的单步中第一层必被清空。 -/
theorem step_tier2_use_zeroes_first (allowed : Bool) (d a b : Nat)
    (hlt : (step allowed d a b).2.1 < b) : (step allowed d a b).1 = 0 := by
  rcases step_tier2_used_only_when_unlocked allowed d a b hlt with ⟨hle, hA⟩
  rw [hA]
  show a - min d a = 0
  omega

/-- 第一层清空后，任意前缀清偿中第一层恒保持为零。 -/
theorem settle_fst_first_tier_empty (ds : List Nat) :
    ∀ (allowed : Bool) (b : Nat), (settle ds allowed (0, b)).1 = 0 := by
  induction ds with
  | nil => intro allowed b; rfl
  | cons d rest ih =>
      intro allowed b
      have hcons : settle (d :: rest) allowed (0, b)
          = settle rest allowed ((step allowed d 0 b).1, (step allowed d 0 b).2.1) := rfl
      have hx : (step allowed d 0 b).1 = 0 := by simp [step]
      rw [hcons, hx]
      exact ih allowed (step allowed d 0 b).2.1

/-- 第二层余额在任意前缀清偿中不增。 -/
theorem settle_snd_never_increases (ds : List Nat) :
    ∀ (allowed : Bool) (s : Nat × Nat), (settle ds allowed s).2 ≤ s.2 := by
  induction ds with
  | nil => intro allowed s; exact Nat.le_refl s.2
  | cons d rest ih =>
      intro allowed s
      have hcons : settle (d :: rest) allowed s
          = settle rest allowed ((step allowed d s.1 s.2).1, (step allowed d s.1 s.2).2.1) := rfl
      rw [hcons]
      refine Nat.le_trans (ih allowed ((step allowed d s.1 s.2).1, (step allowed d s.1 s.2).2.1)) ?_
      exact step_snd_le allowed d s.1 s.2

/-- 池守恒：任意前缀清偿后两层余额加累计受偿等于初始池容量。 -/
theorem settle_pool_paid (ds : List Nat) :
    ∀ (allowed : Bool) (s : Nat × Nat),
      (settle ds allowed s).1 + (settle ds allowed s).2 + paidTotal ds allowed s.1 s.2 =
        s.1 + s.2 := by
  induction ds with
  | nil => intro allowed s; exact Nat.add_zero _
  | cons d rest ih =>
      intro allowed s
      have hcons : settle (d :: rest) allowed s
          = settle rest allowed ((step allowed d s.1 s.2).1, (step allowed d s.1 s.2).2.1) := rfl
      have hpaid : paidTotal (d :: rest) allowed s.1 s.2
          = (step allowed d s.1 s.2).2.2
              + paidTotal rest allowed (step allowed d s.1 s.2).1 (step allowed d s.1 s.2).2.1 := rfl
      have hstep := step_conserves allowed d s.1 s.2
      have hrest := ih allowed ((step allowed d s.1 s.2).1, (step allowed d s.1 s.2).2.1)
      dsimp only at hrest
      rw [hcons, hpaid]
      omega

/--
任意前缀无重复受偿：对任意前缀 ds，累计受偿 ≤ 该前缀抵扣额之和
（每笔至多按其自身抵扣额受偿一次，故前缀内不存在重复受偿）。 -/
theorem settle_prefix_no_double_compensation (ds : List Nat) :
    ∀ (allowed : Bool) (s : Nat × Nat), paidTotal ds allowed s.1 s.2 ≤ ds.sum := by
  induction ds with
  | nil => intro allowed s; exact Nat.zero_le _
  | cons d rest ih =>
      intro allowed s
      have hpaid : paidTotal (d :: rest) allowed s.1 s.2
          = (step allowed d s.1 s.2).2.2
              + paidTotal rest allowed (step allowed d s.1 s.2).1 (step allowed d s.1 s.2).2.1 := rfl
      rw [hpaid, List.sum_cons]
      have hd := step_paid_never_exceeds_demand allowed d s.1 s.2
      have hr := ih allowed ((step allowed d s.1 s.2).1, (step allowed d s.1 s.2).2.1)
      dsimp only at hr
      omega

/-- 共享上限封顶：若初始两层余额之和不超过共享财产上限 C，则任意前缀受偿 ≤ C。 -/
theorem settle_paid_within_shared_cap (C : Nat) (ds : List Nat) (allowed : Bool)
    (s : Nat × Nat) (h : s.1 + s.2 ≤ C) : paidTotal ds allowed s.1 s.2 ≤ C := by
  have h2 := settle_pool_paid ds allowed s
  omega

/-- 无许可时单步扣减恰为"抵扣额与第一层余额之小者"。 -/
theorem first_tier_deducts_min_of_demand_and_balance (d a b : Nat) :
    (step false d a b).2.2 = min d a := by
  show min d a + (if false = true then if a ≤ d then min (d - min d a) b else 0 else 0) = min d a
  simp

/-- 情形欠额表作为抵扣额列表：逐情形欠额按顺序实际扣减仍无重复受偿。 -/
def claims (cs : List Case) : List Nat := cs.map deficit

theorem deficit_list_no_double_compensation (cs : List Case) (allowed : Bool) (s : Nat × Nat) :
    paidTotal (claims cs) allowed s.1 s.2 ≤ (claims cs).sum :=
  settle_prefix_no_double_compensation (claims cs) allowed s

/-- 门控（过程级）：任意前缀动用第二层 ⟹ 许可为真，且清偿结束时第一层已用尽。 -/
theorem settle_second_tier_needs_permission (ds : List Nat) :
    ∀ (allowed : Bool) (s : Nat × Nat), (settle ds allowed s).2 < s.2 →
      allowed = true ∧ (settle ds allowed s).1 = 0 := by
  induction ds with
  | nil =>
      intro allowed s h
      simp [settle] at h
  | cons d rest ih =>
      intro allowed s h
      have hcons : settle (d :: rest) allowed s
          = settle rest allowed ((step allowed d s.1 s.2).1, (step allowed d s.1 s.2).2.1) := rfl
      rw [hcons] at h ⊢
      by_cases hlt : (step allowed d s.1 s.2).2.1 < s.2
      · have hA : allowed = true := by
          rcases step_tier2_used_only_when_unlocked allowed d s.1 s.2 hlt with ⟨_, rfl⟩
          exact rfl
        have hzero : (step allowed d s.1 s.2).1 = 0 :=
          step_tier2_use_zeroes_first allowed d s.1 s.2 hlt
        rw [hzero] at h ⊢
        exact ⟨hA, settle_fst_first_tier_empty rest allowed (step allowed d s.1 s.2).2.1⟩
      · have hy : (step allowed d s.1 s.2).2.1 = s.2 := by
          have hle := step_snd_le allowed d s.1 s.2
          omega
        rw [hy] at h
        simpa [hy] using ih allowed ((step allowed d s.1 s.2).1, s.2) h

/-! ## 三、按封顶抵扣值分组：组内可收额恒同 ⟺ 代表替换保持加权可收额分布 -/

/-- 封顶抵扣值（组键）：min d C。 -/
def capped (C d : Nat) : Nat := min d C

/-- 可收额：可处分财产 p 先受封顶抵扣后再余的部分。 -/
def recoverable (p d C : Nat) : Nat := p - min d C

/-- 位置加权求和：Σ_{k < n} w k · val k（权重取 Nat，天然非负）。 -/
def wsumAt : Nat → (Nat → Nat) → (Nat → Nat) → Nat
  | 0, _, _ => 0
  | n + 1, w, val => wsumAt n w val + w n * val n

theorem wsumAt_zero (n : Nat) :
    ∀ (w val : Nat → Nat), (∀ k, k < n → w k = 0) → wsumAt n w val = 0 := by
  induction n with
  | zero => intro w val h; rfl
  | succ m ih =>
      intro w val h
      show wsumAt m w val + w m * val m = 0
      rw [ih w val (fun k hk => h k (by omega)), h m (by omega), Nat.zero_mul, Nat.zero_add]

theorem wsumAt_one (n : Nat) :
    ∀ (i : Nat) (val : Nat → Nat), i < n →
      wsumAt n (fun k => if k = i then 1 else 0) val = val i := by
  induction n with
  | zero => intro i val hi; omega
  | succ m ih =>
      intro i val hi
      show wsumAt m (fun k => if k = i then 1 else 0) val
        + (if m = i then 1 else 0) * val m = val i
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
      · rw [ih i val hlt]
        rw [show (if m = i then 1 else 0) = 0 from if_neg (by omega : ¬ (m = i))]
        omega
      · subst i
        rw [wsumAt_zero m (fun k => if k = m then 1 else 0) val
          (fun k hk => if_neg (by omega : ¬ (k = m)))]
        rw [if_pos rfl, Nat.one_mul, Nat.zero_add]

theorem wsumAt_congr (n : Nat) (w : Nat → Nat) (v v' : Nat → Nat)
    (h : ∀ k, k < n → v k = v' k) : wsumAt n w v = wsumAt n w v' := by
  induction n with
  | zero => rfl
  | succ m ih =>
      show wsumAt m w v + w m * v m = wsumAt m w v' + w m * v' m
      rw [ih (fun k hk => h k (by omega)), h m (by omega)]

/--
主等价：组键（封顶抵扣值）相同的各位置可收额恒同
⟺ 任给非负权重 w 与任一"同组代表"选择 rep，逐位用代表可收额替换后加权分布不变。
-/
theorem grouped_recoverable_constant_iff_representatives_preserve_weighted_sum
    (keys vals : List Nat) :
    (∀ i j, i < keys.length → j < keys.length →
        keys.getD i 0 = keys.getD j 0 → vals.getD i 0 = vals.getD j 0) ↔
      (∀ w : Nat → Nat, ∀ rep : Nat → Nat,
          (∀ i, i < keys.length →
              rep i < keys.length ∧ keys.getD (rep i) 0 = keys.getD i 0) →
          wsumAt keys.length w (fun i => vals.getD (rep i) 0) =
            wsumAt keys.length w (fun i => vals.getD i 0)) := by
  constructor
  · intro hconst w rep hrep
    refine wsumAt_congr keys.length w (fun i => vals.getD (rep i) 0)
      (fun i => vals.getD i 0) ?_
    intro k hk
    have h1 := (hrep k hk).1
    have h2 := (hrep k hk).2
    exact hconst (rep k) k h1 hk h2
  · intro hall i j hi hj hkey
    have hrep : ∀ k, k < keys.length →
        (if k = i then j else k) < keys.length ∧
          keys.getD (if k = i then j else k) 0 = keys.getD k 0 := by
      intro k hk
      by_cases hki : k = i
      · subst k
        simpa using And.intro hj hkey.symm
      · rw [if_neg hki]
        exact ⟨hk, rfl⟩
    have hL := hall (fun k => if k = i then 1 else 0) (fun k => if k = i then j else k) hrep
    have h1 : wsumAt keys.length (fun k => if k = i then 1 else 0)
        (fun k => vals.getD k 0) = vals.getD i 0 :=
      wsumAt_one keys.length i (fun k => vals.getD k 0) hi
    have h2 : wsumAt keys.length (fun k => if k = i then 1 else 0)
        (fun k => vals.getD (if k = i then j else k) 0) = vals.getD j 0 := by
      rw [wsumAt_one keys.length i (fun k => vals.getD (if k = i then j else k) 0) hi]
      simp
    rw [h1, h2] at hL
    exact hL.symm

/-- 小例检查：组键 [2,5,2] 配可收额 [7,9,7] —— 组内恒同成立。 -/
theorem grouped_example_check_constant :
    ∀ i j, i < [2, 5, 2].length → j < [2, 5, 2].length →
      [2, 5, 2].getD i 0 = [2, 5, 2].getD j 0 →
      [7, 9, 7].getD i 0 = [7, 9, 7].getD j 0 := by
  intro i j hi hj hk
  simp at hi hj
  have hi' : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
  rcases hi' with rfl | rfl | rfl <;> rcases hj' with rfl | rfl | rfl <;> simp at hk ⊢

/-- 小例检查：组键 [2,5,2] 配可收额 [7,9,8] —— 组内恒同不成立。 -/
theorem grouped_example_check_not_constant :
    ¬ (∀ i j, i < [2, 5, 2].length → j < [2, 5, 2].length →
      [2, 5, 2].getD i 0 = [2, 5, 2].getD j 0 →
      [7, 9, 8].getD i 0 = [7, 9, 8].getD j 0) := by
  intro h
  have q := h 0 2 (by decide) (by decide) (by decide)
  contradiction

/-! ## 四、反例：抵扣额相同但可处分财产不同 -/

/-- 同抵扣额 d = 5、同上限 C = 7（故封顶组键相同），可处分财产不同则可收额不同。 -/
theorem same_capped_deduction_different_recoverable :
    ∃ p₁ p₂ : Nat, p₁ ≠ p₂ ∧ recoverable p₁ 5 7 ≠ recoverable p₂ 5 7 :=
  ⟨3, 10, by decide, by decide⟩

def counterKeys : List Nat := [capped 7 5, capped 7 5]
def counterVals : List Nat := [recoverable 3 5 7, recoverable 10 5 7]

/-- 反例组：两笔封顶抵扣值相同，但可收额不同（组内不恒同）。 -/
theorem counterexample_group_keys_agree_values_differ :
    counterKeys.getD 0 0 = counterKeys.getD 1 0 ∧
      counterVals.getD 0 0 ≠ counterVals.getD 1 0 := by
  decide

/-- 由主等价：反例组上存在权重/代表选择使加权可收额分布被改变。 -/
theorem counterexample_representative_change_detected :
    ¬ (∀ w : Nat → Nat, ∀ rep : Nat → Nat,
        (∀ i, i < counterKeys.length →
            rep i < counterKeys.length ∧
              counterKeys.getD (rep i) 0 = counterKeys.getD i 0) →
        wsumAt counterKeys.length w (fun i => counterVals.getD (rep i) 0) =
          wsumAt counterKeys.length w (fun i => counterVals.getD i 0)) := by
  intro hall
  have hbad :=
    (grouped_recoverable_constant_iff_representatives_preserve_weighted_sum
        counterKeys counterVals).mpr hall 0 1 (by decide) (by decide) (by decide)
  exact absurd hbad (by decide)

/-! ## 五、概率与可达上下界的区分 -/

/-- 可达上界对每支执行（任意许可状态）恒成立；下界 0 亦恒成立。 -/
theorem bounds_hold_for_every_run (allowed : Bool) (d a b : Nat) :
    0 ≤ (step allowed d a b).2.2 ∧ (step allowed d a b).2.2 ≤ min d (a + b) := by
  have h1 := step_paid_never_exceeds_demand allowed d a b
  have h2 := step_conserves allowed d a b
  exact ⟨Nat.zero_le _, by omega⟩

/-- 许可分支恰达上界：min d (a+b) 是可达的（存在性）。 -/
theorem upper_bound_reached_when_unlocked (d a b : Nat) :
    (step true d a b).2.2 = min d (a + b) := by
  show min d a + (if a ≤ d then min (d - min d a) b else 0) = min d (a + b)
  by_cases hle : a ≤ d
  · rw [if_pos hle, show min d a = a from by omega]
    omega
  · rw [if_neg hle, show min d a = d from by omega]
    omega

/-- 零（下界）在无许可且无第一层受偿的分支可达。 -/
theorem lower_bound_reachable (d b : Nat) : (step false d 0 b).2.2 = 0 := by
  rw [first_tier_deducts_min_of_demand_and_balance]
  omega

/--
区分概率与可达界：上界可达（∃ 分支达到）不等于上界几乎必然达到
（∀ 分支达到）——当第一层不足而第二层存在（a < d, 0 < b）时，
禁止分支严格低于上界，即存在正权分支达不到上界；
"概率"关心各分支权重占比，而界只是逐执行的点态夹逼。
-/
theorem upper_bound_reachable_not_almost_sure (d a b : Nat) (h : a < d) (hb : 0 < b) :
    (∃ s : Bool, (step s d a b).2.2 = min d (a + b)) ∧
      ¬ (∀ s : Bool, (step s d a b).2.2 = min d (a + b)) :=
  ⟨⟨true, upper_bound_reached_when_unlocked d a b⟩,
   fun hall => by
      have hf := hall false
      rw [first_tier_deducts_min_of_demand_and_balance] at hf
      have h1 : min d a = a := by omega
      have h2 : min d (a + b) = d := by omega
      rw [h1] at hf
      rw [h2] at hf
      omega⟩

end WorldSettlementJoin
