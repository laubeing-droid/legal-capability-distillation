import Std

/-!
# PipelineDrainCost：流水线排空总时长

`n`（≥1）笔同构订单依次通过非空有限顺序工段 `ts : List Nat`
（打包核验 / 输入传输 / 运算 / 输出传输……每段单笔耗时逐笔相等；
每段独占一个资源，段间缓冲充足）。另列串行费用：启动 `startup`、
结束核验 `finalCheck`、失败补算 `recompute`。

逐笔逐段最早完成时间递推：首笔逐段累加；同段相邻两笔取
`max(本段前一笔完成, 上一段本笔完成) + 本段耗时`（`nextRow`）。
主结论：最早完成总时长 = 首笔各段之和 + (n-1)×瓶颈段耗时 + 全部串行费用
（`totalDuration_closed`）。稳态瓶颈口径 `n×M` 漏计灌管/排空 `(S−M)`
与串行费用（`drainDecomposition`、`steadyOnlyUnderestimates`）。
两方向（输入/输出传输）争用同一通道时该式低估：反例中公式值 7、
争用下最早完成 8（`twoDirFormulaUnderestimates`）。
-/

namespace PipelineDrainCost

/-- 各段耗时之和（首笔走完全程的净时长）。 -/
def sumT : List Nat → Nat
  | [] => 0
  | d :: ds => sumT ds + d

/-- 瓶颈段耗时（各段取最大）。 -/
def maxT : List Nat → Nat
  | [] => 0
  | d :: ds => max (maxT ds) d

/-- 同段逐笔递推：`prev` 为上一段各笔完成时间行，`d` 为本段单笔耗时。 -/
def nextRow (d : Nat) (prev : Nat → Nat) : Nat → Nat
  | 0 => prev 0 + d
  | i + 1 => max (nextRow d prev i) (prev (i + 1)) + d

/-- 逐段推进：`pipeline ts i` = 第 `i` 笔（0 起）走完 `ts` 全部段的最早完成时间。 -/
def pipeline : List Nat → Nat → Nat
  | [], _ => 0
  | d :: ds, i => nextRow d (pipeline ds) i

/-- 递推·各段首笔：到段即开工，完成 = 上一段本笔完成 + 本段耗时。 -/
theorem nextRow_zero (d : Nat) (prev : Nat → Nat) : nextRow d prev 0 = prev 0 + d := rfl

/-- 递推·同段相邻两笔：完成 = max(本段前一笔, 上一段本笔) + 本段耗时。 -/
theorem nextRow_succ (d : Nat) (prev : Nat → Nat) (i : Nat) :
    nextRow d prev (i + 1) = max (nextRow d prev i) (prev (i + 1)) + d := rfl

theorem pipeline_nil (i : Nat) : pipeline [] i = 0 := rfl

theorem pipeline_cons (d : Nat) (ds : List Nat) (i : Nat) :
    pipeline (d :: ds) i = nextRow d (pipeline ds) i := rfl

theorem maxL (a b : Nat) (h : b ≤ a) : max a b = a := by omega

theorem maxR (a b : Nat) (h : a ≤ b) : max a b = b := by omega

theorem mul_le_mul_left' (i a b : Nat) (h : a ≤ b) : i * a ≤ i * b := by
  induction i with
  | zero => omega
  | succ k ih => rw [Nat.succ_mul, Nat.succ_mul]; omega

theorem sumT_ge_maxT (ts : List Nat) : maxT ts ≤ sumT ts := by
  induction ts with
  | nil => simp [sumT, maxT]
  | cons d ds ih => simp only [sumT, maxT]; omega

/-- 主结论·行闭式：第 `i` 笔走完全程的最早完成时间 = 各段之和 + i×瓶颈段耗时。 -/
theorem pipeline_closed (ds : List Nat) : ∀ i : Nat, pipeline ds i = sumT ds + i * maxT ds := by
  induction ds with
  | nil =>
    intro i
    rw [pipeline_nil]
    simp only [sumT, maxT]
    omega
  | cons d ds ih =>
    intro i
    induction i with
    | zero =>
      rw [pipeline_cons, nextRow_zero, ih 0]
      simp only [sumT, maxT, Nat.zero_mul]
      omega
    | succ i ihi =>
      rw [pipeline_cons, nextRow_succ, ← pipeline_cons, ihi, ih (i + 1)]
      simp only [sumT, maxT]
      rcases Nat.lt_or_ge (maxT ds) d with h | h
      · rw [maxR (maxT ds) d (by omega), Nat.succ_mul, Nat.succ_mul]
        have hp : i * maxT ds ≤ i * d := mul_le_mul_left' i (maxT ds) d (by omega)
        omega
      · rw [maxL (maxT ds) d h, Nat.succ_mul]
        omega

/-- 第 `i` 笔在第 `j` 段（0 起）的最早完成时间。 -/
def compAt (ts : List Nat) (j i : Nat) : Nat := pipeline (ts.take (j + 1)) i

theorem compAt_eq (ts : List Nat) (j i : Nat) :
    compAt ts j i = sumT (ts.take (j + 1)) + i * maxT (ts.take (j + 1)) :=
  pipeline_closed (ts.take (j + 1)) i

/-- 全流程总时长：启动 + 管线排完 n 笔 + 结束核验 + 失败补算，全部串行。 -/
def totalDuration (n : Nat) (ts : List Nat) (startup finalCheck recompute : Nat) : Nat :=
  startup + pipeline ts (n - 1) + finalCheck + recompute

/-- 主结论：最早完成总时长 = 首笔各段之和 + (n-1)×瓶颈段耗时 + 全部串行费用。 -/
theorem totalDuration_closed (n : Nat) (ts : List Nat) (startup finalCheck recompute : Nat) :
    totalDuration n ts startup finalCheck recompute =
      sumT ts + (n - 1) * maxT ts + startup + finalCheck + recompute := by
  simp only [totalDuration, pipeline_closed]
  omega

/-- 漏计分解：总时长 = n×瓶颈 + (各段和 − 瓶颈) + 全部串行费用；
    仅看稳态瓶颈 n×M 就漏掉灌管/排空 (S−M) 与全部串行费用。 -/
theorem drainDecomposition (n : Nat) (hn : 0 < n) (ts : List Nat)
    (startup finalCheck recompute : Nat) :
    totalDuration n ts startup finalCheck recompute =
      n * maxT ts + (sumT ts - maxT ts) + startup + finalCheck + recompute := by
  have hge : maxT ts ≤ sumT ts := sumT_ge_maxT ts
  have hmul : n * maxT ts = (n - 1) * maxT ts + maxT ts := by
    cases n with
    | zero => omega
    | succ k =>
      have h1 : k + 1 - 1 = k := by omega
      rw [Nat.succ_mul, h1]
  simp only [totalDuration, pipeline_closed]
  omega

/-- 只要漏计项非零，仅用稳态瓶颈口径必低估。 -/
theorem steadyOnlyUnderestimates (n : Nat) (hn : 0 < n) (ts : List Nat)
    (startup finalCheck recompute : Nat)
    (hmiss : 0 < startup + finalCheck + recompute + (sumT ts - maxT ts)) :
    n * maxT ts < totalDuration n ts startup finalCheck recompute := by
  have hd := drainDecomposition n hn ts startup finalCheck recompute
  omega

/-!
## 反例：输入/输出两方向争用同一通道

取 2 笔订单、工段耗时 `[2, 1, 2]`（输入传输 2、运算 1、输出传输 2）。
无争用公式值 = 5 + (2−1)×2 = 7。现令输入传输与输出传输共用同一条通道：
通道同一时刻只能跑一个方向的 2 拍传输，故四次传输 in₀/in₁/out₀/out₁ 两两互斥
（运算段仍独占）。任何可行调度完成 ≥ 8（通道须串行跑满 8 拍，
且存在 8 拍完成的具体调度），故最早完成 = 8 > 7，该式低估 1 拍。
仅用稳态瓶颈（2×2 = 4）则漏计：灌管/排空 5−2 = 3 拍、通道争用等待 1 拍
（本例串行费用取 0）。
-/

structure Sched2 where
  sin0 : Nat
  sc0 : Nat
  sout0 : Nat
  sin1 : Nat
  sc1 : Nat
  sout1 : Nat

/-- 完成时刻 = 两笔输出传输结束的较大者（订单序保证本笔 in/comp 均先于本笔 out 结束）。 -/
def Fin2 (s : Sched2) : Nat := max (s.sout0 + 2) (s.sout1 + 2)

/-- 争用可行性：逐笔段序、运算段独占、通道上四次传输两两互斥。 -/
def Feasible2 (s : Sched2) : Prop :=
  s.sin0 + 2 ≤ s.sc0 ∧ s.sc0 + 1 ≤ s.sout0 ∧
    s.sin1 + 2 ≤ s.sc1 ∧ s.sc1 + 1 ≤ s.sout1 ∧
    (s.sc0 + 1 ≤ s.sc1 ∨ s.sc1 + 1 ≤ s.sc0) ∧
    (s.sin0 + 2 ≤ s.sin1 ∨ s.sin1 + 2 ≤ s.sin0) ∧
    (s.sin0 + 2 ≤ s.sout1 ∨ s.sout1 + 2 ≤ s.sin0) ∧
    (s.sout0 + 2 ≤ s.sin1 ∨ s.sin1 + 2 ≤ s.sout0) ∧
    (s.sout0 + 2 ≤ s.sout1 ∨ s.sout1 + 2 ≤ s.sout0)

/-- 四个两两间隔 ≥ 2 的自然数，最大者 ≥ 6。 -/
theorem sep4_min (a b c d : Nat)
    (h1 : a + 2 ≤ b ∨ b + 2 ≤ a) (h2 : a + 2 ≤ c ∨ c + 2 ≤ a)
    (h3 : a + 2 ≤ d ∨ d + 2 ≤ a) (h4 : b + 2 ≤ c ∨ c + 2 ≤ b)
    (h5 : b + 2 ≤ d ∨ d + 2 ≤ b) (h6 : c + 2 ≤ d ∨ d + 2 ≤ c) :
    6 ≤ max (max a b) (max c d) := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rcases h3 with h3 | h3 <;>
    rcases h4 with h4 | h4 <;> rcases h5 with h5 | h5 <;> rcases h6 with h6 | h6 <;> omega

/-- 争用下界：任何可行调度的完成时刻 ≥ 8。 -/
theorem sharedChannelLowerBound (s : Sched2) (h : Feasible2 s) : 8 ≤ Fin2 s := by
  unfold Feasible2 at h
  obtain ⟨o1, o2, o3, o4, _, hab, had, hcb, hcd⟩ := h
  have hsep := sep4_min s.sin0 s.sin1 s.sout0 s.sout1 hab
    (Or.inl (show s.sin0 + 2 ≤ s.sout0 by omega)) had
    (show s.sin1 + 2 ≤ s.sout0 ∨ s.sout0 + 2 ≤ s.sin1 by omega)
    (Or.inl (show s.sin1 + 2 ≤ s.sout1 by omega)) hcd
  have e0 : s.sin0 + 2 ≤ Fin2 s := by simp only [Fin2]; omega
  have e1 : s.sin1 + 2 ≤ Fin2 s := by simp only [Fin2]; omega
  have e2 : s.sout0 + 2 ≤ Fin2 s := by simp only [Fin2]; omega
  have e3 : s.sout1 + 2 ≤ Fin2 s := by simp only [Fin2]; omega
  omega

/-- 具体争用调度：in₀=[0,2) comp₀=[2,3) in₁=[2,4) comp₁=[4,5) out₀=[4,6) out₁=[6,8)。 -/
def wit2 : Sched2 := ⟨0, 2, 4, 2, 4, 6⟩

theorem wit2_feasible : Feasible2 wit2 := by
  simp only [Feasible2, wit2]
  omega

theorem wit2_finish : Fin2 wit2 = 8 := by
  simp only [Fin2, wit2]
  omega

/-- 反例主结论：公式值 7 < 争用下最早完成 8（8 可行且为一切可行调度的下界）。 -/
theorem twoDirFormulaUnderestimates :
    sumT [2, 1, 2] + (2 - 1) * maxT [2, 1, 2] = 7 ∧
      Feasible2 wit2 ∧ Fin2 wit2 = 8 ∧
        (∀ s, Feasible2 s → Fin2 wit2 ≤ Fin2 s) ∧ 7 < Fin2 wit2 := by
  have hf : Feasible2 wit2 := wit2_feasible
  have h8 : Fin2 wit2 = 8 := wit2_finish
  refine ⟨?_, hf, h8, ?_, ?_⟩
  · decide
  · intro s hs
    have hl := sharedChannelLowerBound s hs
    omega
  · omega

/-- 稳态瓶颈口径（2×M=4）对本例漏计：灌管/排空 S−M=3 拍、通道争用 1 拍。 -/
theorem steadyBottleneckMisses :
    Fin2 wit2 = 2 * maxT [2, 1, 2] + (sumT [2, 1, 2] - maxT [2, 1, 2]) + 1 ∧
      0 < 2 * maxT [2, 1, 2] ∧ 0 < sumT [2, 1, 2] - maxT [2, 1, 2] := by
  decide

/-! Explicit forward stage order and optimality among all feasible finite schedules. -/
def forwardAt (ts : List Nat) (j i : Nat) : Nat :=
  pipeline (ts.take j).reverse i

theorem sumT_append (xs ys : List Nat) :
    sumT (xs ++ ys) = sumT xs + sumT ys := by
  induction xs with
  | nil => simp [sumT]
  | cons x xs ih => simp only [List.cons_append, sumT, ih]; omega

theorem maxT_append (xs ys : List Nat) :
    maxT (xs ++ ys) = max (maxT xs) (maxT ys) := by
  induction xs with
  | nil => simp [maxT]
  | cons x xs ih => simp only [List.cons_append, maxT, ih]; omega

theorem sumT_reverse (xs : List Nat) : sumT xs.reverse = sumT xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, sumT_append, ih]
    simp [sumT]

theorem maxT_reverse (xs : List Nat) : maxT xs.reverse = maxT xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [List.reverse_cons, maxT_append, ih]
    simp [maxT]

theorem forwardAt_zero (ts : List Nat) (i : Nat) : forwardAt ts 0 i = 0 := rfl

theorem forwardAt_next (ts : List Nat) (j i : Nat) (hj : j < ts.length) :
    forwardAt ts (j+1) i = nextRow (ts.getD j 0) (forwardAt ts j) i := by
  unfold forwardAt
  rw [List.take_succ_eq_append_getElem hj, List.reverse_append, List.getElem_eq_getD 0]
  rfl

theorem forwardAt_closed (ts : List Nat) (j i : Nat) :
    forwardAt ts j i = sumT (ts.take j) + i * maxT (ts.take j) := by
  rw [forwardAt, pipeline_closed, sumT_reverse, maxT_reverse]

/-- f j i is the completion time after j physical stages for order i (0-based).
    There are n jobs; buffers are unlimited, different stages have independent resources. -/
def Feasible (n : Nat) (ts : List Nat) (f : Nat → Nat → Nat) : Prop :=
  (∀ j i, j < ts.length → i < n → f j i + ts.getD j 0 ≤ f (j+1) i) ∧
  (∀ j i, j < ts.length → i+1 < n → f (j+1) i + ts.getD j 0 ≤ f (j+1) (i+1))

theorem nextRow_minimal (d n : Nat) (prev cand : Nat → Nat)
    (hprev : ∀ i < n, prev i + d ≤ cand i)
    (hserial : ∀ i, i+1 < n → cand i + d ≤ cand (i+1)) :
    ∀ i < n, nextRow d prev i ≤ cand i := by
  intro i
  induction i with
  | zero => intro hi; rw [nextRow_zero]; exact hprev 0 hi
  | succ i ih =>
    intro hi
    rw [nextRow_succ]
    have h1 := hprev (i+1) hi
    have h2 := hserial i hi
    have h3 := ih (by omega)
    omega

theorem forwardAt_feasible (ts : List Nat) (n : Nat) :
    Feasible n ts (forwardAt ts) := by
  constructor
  · intro j i hj hi
    rw [forwardAt_next ts j i hj]
    cases i with
    | zero => rw [nextRow_zero]; omega
    | succ i => rw [nextRow_succ]; omega
  · intro j i hj hi
    rw [forwardAt_next ts j i hj, forwardAt_next ts j (i+1) hj, nextRow_succ]
    omega

theorem forwardAt_minimal (ts : List Nat) (n : Nat) (f : Nat → Nat → Nat)
    (hf : Feasible n ts f) :
    ∀ j ≤ ts.length, ∀ i < n, forwardAt ts j i ≤ f j i := by
  intro j
  induction j with
  | zero => intro _ i _; rw [forwardAt_zero]; omega
  | succ j ih =>
    intro hj i hi
    have hj' : j < ts.length := by omega
    rw [forwardAt_next ts j i hj']
    apply nextRow_minimal (ts.getD j 0) n (forwardAt ts j) (f (j+1)) ?_ ?_ i hi
    · intro k hk
      have h := ih (by omega) k hk
      have h' := hf.1 j k hj' hk
      omega
    · intro k hk; exact hf.2 j k hj' hk

theorem forwardAt_total (ts : List Nat) (n : Nat) (start finish retry : Nat) :
    start + forwardAt ts ts.length (n-1) + finish + retry =
      totalDuration n ts start finish retry := by
  rw [forwardAt_closed, List.take_length, totalDuration_closed]
  omega

theorem earliest_total (ts : List Nat) (n : Nat) (hn : 0 < n)
    (start finish retry : Nat) :
    Feasible n ts (forwardAt ts) ∧
      (∀ f : Nat → Nat → Nat, Feasible n ts f →
        totalDuration n ts start finish retry ≤ start + f ts.length (n-1) + finish + retry) := by
  refine ⟨forwardAt_feasible ts n, ?_⟩
  intro f hf
  have h := forwardAt_minimal ts n f hf ts.length (by omega) (n-1) (by omega)
  rw [← forwardAt_total ts n start finish retry]
  omega

end PipelineDrainCost
