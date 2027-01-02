import Std

/-!
# StratifiedGaps (B-143)

有穷分层规则系统:每条规则的正前提层 ≤ 结论层、负前提层 < 结论层(违规输入被拒绝)。
正推导按层自底向上封闭;层内用单调算子迭代(fuel = |facts|+|leaves|+|rules|+2:
若未稳定则每轮至少新增一个原子；下文另证燃料充分)。
否定前提只在「严格低于结论层」的封闭层上判定:`negJudgedAfterLower` 证明该检测值
恒等于原子的最终正推导结果。

输出 `run` 枚举可补叶子的全部包含极小补集(满足目标且无互斥冲突),`run_iff` 给出充要性;
极小性按真正的包含序(所有真子集失败)判定。`naiveRun` 是「只查直接子集(删除单项)」
的朴素对照版;末尾反例显示:存在含负前提的输入与组 G,满足目标、删除任一单项均失败、
同时删两项反而成功,于是 naiveMin 误判 G 极小,而真正的极小判定将其排除。
-/

namespace StratifiedGaps

/-! ## 数据模型与层序校验 -/

/-- 一条规则:结论原子、正前提、负前提。 -/
structure Rule where
  concl : Nat
  pos : List Nat
  neg : List Nat

/-- 分层系统:层函数、初始事实、可补叶子、规则、互斥对、目标。 -/
structure Ctx where
  lvl : Nat → Nat
  facts : List Nat
  leaves : List Nat
  rules : List Rule
  pairs : List (Nat × Nat)
  targets : List Nat

/-- 单条规则层序合法:正前提层 ≤ 结论层,负前提层 < 结论层。 -/
def ruleOK (ctx : Ctx) (r : Rule) : Bool :=
  r.pos.all (fun p => decide (ctx.lvl p ≤ ctx.lvl r.concl)) &&
    r.neg.all (fun n => decide (ctx.lvl n < ctx.lvl r.concl))

/-- 输入合法:所有规则满足层序;否则 run 一律拒绝。 -/
def inputOK (ctx : Ctx) : Bool := ctx.rules.all (ruleOK ctx)

/-! ## 通用列表与 Bool 引理 -/

theorem mem_cons_here {A : Type} (x : A) (l : List A) : x ∈ x :: l := by
  rw [List.mem_cons]; exact Or.inl rfl

theorem mem_cons_tail {A : Type} {x y : A} {l : List A} (hx : x ∈ l) : x ∈ y :: l := by
  rw [List.mem_cons]; exact Or.inr hx

theorem any_nilB {A : Type} (p : A → Bool) : List.any [] p = false := rfl

theorem any_consB {A : Type} (p : A → Bool) (x : A) (l : List A) :
    List.any (x :: l) p = (p x || List.any l p) := rfl

theorem any_memB {A : Type} (p : A → Bool) :
    ∀ (l : List A), l.any p = true → ∃ x, x ∈ l ∧ p x = true
  | [], h => by rw [any_nilB p] at h; exact Bool.noConfusion h
  | y :: l, h => by
      rw [any_consB] at h
      rw [Bool.or_eq_true] at h
      rcases h with h1 | h1
      · exact ⟨y, mem_cons_here y l, h1⟩
      · rcases any_memB p l h1 with ⟨z, hz, hzz⟩
        exact ⟨z, mem_cons_tail hz, hzz⟩

theorem all_nilB {A : Type} (p : A → Bool) : List.all [] p = true := rfl

theorem all_consB {A : Type} (p : A → Bool) (x : A) (l : List A) :
    List.all (x :: l) p = (p x && List.all l p) := rfl

theorem all_memB {A : Type} (p : A → Bool) :
    ∀ (l : List A), l.all p = true → ∀ x, x ∈ l → p x = true
  | [], _, x, hx => by cases hx
  | y :: l, h, x, hx => by
      rw [all_consB, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hx with h3 | h3
      · subst h3; exact h.1
      · exact all_memB p l h.2 x h3

theorem all_trueB {A : Type} (p : A → Bool) :
    ∀ (l : List A), (∀ x, x ∈ l → p x = true) → l.all p = true
  | [], _ => rfl
  | x :: l, h => by
      rw [all_consB, Bool.and_eq_true]
      exact ⟨h x (mem_cons_here x l), all_trueB p l fun y hy => h y (mem_cons_tail hy)⟩

theorem and4_eq_true {b1 b2 b3 b4 : Bool} :
    (((b1 && b2) && b3) && b4) = true ↔ b1 = true ∧ b2 = true ∧ b3 = true ∧ b4 = true := by
  cases b1 <;> cases b2 <;> cases b3 <;> cases b4 <;> simp

/-! ## 子集枚举与包含序 -/

/-- 全部子多重集(含自身):对每个元素逐一取/舍。 -/
def subsets : List Nat → List (List Nat)
  | [] => [[]]
  | x :: l => subsets l ++ (subsets l).map fun s => x :: s

theorem subsets_nil : subsets [] = [[]] := rfl

theorem subsets_cons (x : Nat) (l : List Nat) :
    subsets (x :: l) = subsets l ++ (subsets l).map (fun s => x :: s) := rfl

theorem nil_mem_subsets : ∀ ys : List Nat, [] ∈ subsets ys
  | [] => by rw [subsets_nil]; exact List.mem_singleton.mpr rfl
  | y :: ys => by
      rw [subsets_cons]
      exact List.mem_append.mpr (Or.inl (nil_mem_subsets ys))

/-- 包含序:子序列式子多重集。 -/
inductive SubOf : List Nat → List Nat → Prop
  | nil {ys : List Nat} : SubOf [] ys
  | cons {x : Nat} {xs ys : List Nat} : SubOf xs ys → SubOf (x :: xs) (x :: ys)
  | skip {y : Nat} {xs ys : List Nat} : SubOf xs ys → SubOf xs (y :: ys)

theorem SubOf.self : ∀ l : List Nat, SubOf l l
  | [] => SubOf.nil
  | x :: l => SubOf.cons (SubOf.self l)

theorem SubOf.mem_subsets : ∀ {T S : List Nat}, SubOf T S → T ∈ subsets S := by
  intro T S h
  induction h with
  | nil => exact nil_mem_subsets _
  | @cons x xs ys _ ih =>
      rw [subsets_cons]
      exact List.mem_append.mpr (Or.inr (List.mem_map.mpr ⟨xs, ih, rfl⟩))
  | @skip y xs ys _ ih =>
      rw [subsets_cons]
      exact List.mem_append.mpr (Or.inl ih)

theorem mem_subsets_SubOf : ∀ (S T : List Nat), T ∈ subsets S → SubOf T S := by
  intro S
  induction S with
  | nil =>
      intro T h
      rw [subsets_nil] at h
      have h2 : T = [] := List.mem_singleton.mp h
      subst h2
      exact SubOf.nil
  | cons x l ih =>
      intro T h
      rw [subsets_cons, List.mem_append] at h
      rcases h with h | h
      · exact SubOf.skip (ih T h)
      · rcases List.mem_map.mp h with ⟨z, hz, hzz⟩
        have hzz' : x :: z = T := hzz
        subst hzz'
        exact SubOf.cons (ih z hz)

/-! ## 删除单项 -/

/-- 删除第一次出现的 x。 -/
def removeOne (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: l => if x = y then l else y :: removeOne x l

theorem removeOne_cons (x y : Nat) (l : List Nat) :
    removeOne x (y :: l) = if x = y then l else y :: removeOne x l := rfl

theorem removeOne_len (x : Nat) :
    ∀ (S : List Nat), x ∈ S → (removeOne x S).length + 1 = S.length := by
  intro S
  induction S with
  | nil => intro h; exact absurd h (by simp)
  | cons y l ih =>
      intro h
      rw [removeOne_cons]
      by_cases hxy : x = y
      · rw [if_pos hxy, List.length_cons]
      · rw [if_neg hxy]
        have hx : x ∈ l := by
          rcases List.mem_cons.mp h with h' | h'
          · exact absurd h' hxy
          · exact h'
        have h9 := ih hx
        simp only [List.length_cons]
        omega

theorem removeOne_ne (x : Nat) (S : List Nat) (h : x ∈ S) : removeOne x S ≠ S := by
  intro hc
  have h1 := removeOne_len x S h
  rw [hc] at h1
  omega

theorem removeOne_sub (x : Nat) : ∀ (S : List Nat), x ∈ S → SubOf (removeOne x S) S := by
  intro S
  induction S with
  | nil => intro h; exact absurd h (by simp)
  | cons y l ih =>
      intro h
      rw [removeOne_cons]
      by_cases hxy : x = y
      · rw [if_pos hxy]
        exact SubOf.skip (SubOf.self l)
      · rw [if_neg hxy]
        have hx : x ∈ l := by
          rcases List.mem_cons.mp h with h' | h'
          · exact absurd h' hxy
          · exact h'
        exact SubOf.cons (ih hx)

/-! ## 分层正推导 -/

/-- 初始事实加当前试补组。 -/
def base (ctx : Ctx) (G : List Nat) : Nat → Bool :=
  fun a => ctx.facts.contains a || G.contains a

/-- 层 k 规则 r 在原子 a 处点火:层序匹配、结论匹配、正前提取已封闭层或本层、负前提在严格下层被否定。 -/
def ruleFire (ctx : Ctx) (lower : Nat → Bool) (S : Nat → Bool) (k a : Nat) (r : Rule) : Bool :=
  ((decide (ctx.lvl r.concl = k) && decide (r.concl = a)) &&
      r.pos.all (fun p => lower p || S p)) &&
    r.neg.all (fun n => !(lower n))

theorem ruleFire_eq (ctx : Ctx) (lower : Nat → Bool) (S : Nat → Bool) (k a : Nat) (r : Rule) :
    ruleFire ctx lower S k a r =
      (((decide (ctx.lvl r.concl = k) && decide (r.concl = a)) &&
          r.pos.all (fun p => lower p || S p)) &&
        r.neg.all (fun n => !(lower n))) := rfl

/-- 层 k 的单调一步。 -/
def stepK (ctx : Ctx) (G : List Nat) (lower : Nat → Bool) (k : Nat) (S : Nat → Bool) : Nat → Bool :=
  fun a =>
    (S a || (base ctx G a && decide (ctx.lvl a = k))) ||
      ctx.rules.any (ruleFire ctx lower S k a)

theorem stepK_eq (ctx : Ctx) (G : List Nat) (lower : Nat → Bool) (k : Nat) (S : Nat → Bool)
    (a : Nat) :
    stepK ctx G lower k S a =
      ((S a || (base ctx G a && decide (ctx.lvl a = k))) ||
        ctx.rules.any (ruleFire ctx lower S k a)) := rfl

theorem stepK_inv (ctx : Ctx) (G : List Nat) (lower : Nat → Bool) (k : Nat) (S : Nat → Bool)
    (a : Nat) (h : stepK ctx G lower k S a = true) : S a = true ∨ ctx.lvl a = k := by
  rw [stepK_eq, Bool.or_eq_true] at h
  rcases h with h | hr
  · rw [Bool.or_eq_true] at h
    rcases h with h | hb
    · exact Or.inl h
    · rw [Bool.and_eq_true, decide_eq_true_eq] at hb
      exact Or.inr hb.2
  · rcases any_memB (ruleFire ctx lower S k a) ctx.rules hr with ⟨r, -, hr2⟩
    rw [ruleFire_eq, and4_eq_true] at hr2
    rcases hr2 with ⟨hd1, hd2, -, -⟩
    rw [decide_eq_true_eq] at hd1 hd2
    subst hd2
    exact Or.inr hd1

def iterateB (f : (Nat → Bool) → Nat → Bool) : Nat → (Nat → Bool) → (Nat → Bool)
  | 0, S => S
  | i + 1, S => iterateB f i (f S)

theorem iterateB_succ (f : (Nat → Bool) → Nat → Bool) (i : Nat) (S : Nat → Bool) :
    iterateB f (i + 1) S = iterateB f i (f S) := rfl

theorem iterateB_inv (f : (Nat → Bool) → Nat → Bool) (Q : Nat → Prop)
    (hf : ∀ (S : Nat → Bool) (a : Nat), f S a = true → S a = true ∨ Q a) :
    ∀ (i : Nat) (S : Nat → Bool) (a : Nat), iterateB f i S a = true → S a = true ∨ Q a
  | 0, S, _a, h => Or.inl h
  | i + 1, S, a, h => by
      rw [iterateB_succ] at h
      rcases iterateB_inv f Q hf i (f S) a h with h3 | h3
      · rcases hf S a h3 with h4 | h4
        · exact Or.inl h4
        · exact Or.inr h4
      · exact Or.inr h3

/-- 层内闭包:有界迭代；若未稳定，至少新增一个原子。 -/
def doneK (ctx : Ctx) (G : List Nat) (lower : Nat → Bool) (k : Nat) : Nat → Bool :=
  iterateB (stepK ctx G lower k)
    (ctx.facts.length + ctx.leaves.length + ctx.rules.length + 2) fun _ => false

theorem doneK_inv (ctx : Ctx) (G : List Nat) (lower : Nat → Bool) (k a : Nat)
    (h : doneK ctx G lower k a = true) : lower a = true ∨ ctx.lvl a = k := by
  simp only [doneK] at h
  have hf : ∀ (S : Nat → Bool) (a : Nat), stepK ctx G lower k S a = true →
      S a = true ∨ (lower a = true ∨ ctx.lvl a = k) := by
    intro S a hs
    rcases stepK_inv ctx G lower k S a hs with h1 | h1
    · exact Or.inl h1
    · exact Or.inr (Or.inr h1)
  rcases iterateB_inv (stepK ctx G lower k) (fun a => lower a = true ∨ ctx.lvl a = k) hf
      _ (fun _ => false) a h with h3 | h3
  · exact Bool.noConfusion h3
  · exact h3

/-- 逐层状态:state k = 已封闭层 0..k-1 的正推导赋值。 -/
def state (ctx : Ctx) (G : List Nat) : Nat → Nat → Bool
  | 0 => fun _ => false
  | k + 1 => fun a => state ctx G k a || doneK ctx G (state ctx G k) k a

theorem state_zero (ctx : Ctx) (G : List Nat) (a : Nat) : state ctx G 0 a = false := rfl

theorem state_succ_eq_def (ctx : Ctx) (G : List Nat) (k a : Nat) :
    state ctx G (k + 1) a = (state ctx G k a || doneK ctx G (state ctx G k) k a) := rfl

/-- 最终正推导结果:含原子自身层。 -/
def final (ctx : Ctx) (G : List Nat) (a : Nat) : Bool := state ctx G (ctx.lvl a + 1) a

theorem state_succ_of_true (ctx : Ctx) (G : List Nat) (k a : Nat)
    (h : state ctx G k a = true) : state ctx G (k + 1) a = true := by
  rw [state_succ_eq_def, h, Bool.true_or]

theorem state_succ_inv (ctx : Ctx) (G : List Nat) (k a : Nat)
    (h : state ctx G (k + 1) a = true) : state ctx G k a = true ∨ ctx.lvl a = k := by
  rw [state_succ_eq_def, Bool.or_eq_true] at h
  rcases h with h | h
  · exact Or.inl h
  · rcases doneK_inv ctx G (state ctx G k) k a h with h1 | h1
    · exact Or.inl h1
    · exact Or.inr h1

theorem state_ge_false (ctx : Ctx) (G : List Nat) :
    ∀ (k a : Nat), k ≤ ctx.lvl a → state ctx G k a = false
  | 0, _a, _h => rfl
  | k + 1, a, h => by
      by_cases hc : state ctx G (k + 1) a = true
      · rcases state_succ_inv ctx G k a hc with h1 | h1
        · have h2 := state_ge_false ctx G k a (by omega)
          rw [h2] at h1
          exact Bool.noConfusion h1
        · exfalso; omega
      · cases hb : state ctx G (k + 1) a with
        | false => rfl
        | true => exact absurd hb hc

theorem state_succ_eq (ctx : Ctx) (G : List Nat) (a k : Nat) (h : ctx.lvl a < k) :
    state ctx G (k + 1) a = state ctx G k a := by
  by_cases hc : state ctx G (k + 1) a = true
  · rcases state_succ_inv ctx G k a hc with h1 | h1
    · rw [hc, h1]
    · exfalso; omega
  · have hb1 : state ctx G (k + 1) a = false := by
      cases hb : state ctx G (k + 1) a with
      | false => rfl
      | true => exact absurd hb hc
    have hR : state ctx G k a = false := by
      by_cases hc2 : state ctx G k a = true
      · exact absurd (state_succ_of_true ctx G k a hc2) hc
      · cases hb : state ctx G k a with
        | false => rfl
        | true => exact absurd hb hc2
    rw [hb1, hR]

theorem state_stable (ctx : Ctx) (G : List Nat) (a : Nat) (k : Nat) (hlt : ctx.lvl a < k) :
    ∀ (k' : Nat), k ≤ k' → state ctx G k a = state ctx G k' a
  | 0, h => by omega
  | k' + 1, h => by
      by_cases heq : k = k' + 1
      · rw [heq]
      · have h1 : ctx.lvl a < k' := by omega
        rw [state_succ_eq ctx G a k' h1]
        exact state_stable ctx G a k hlt k' (by omega)

/-- 否定仅在下层求完后判定:层 k 处 n 的赋值 = n 的最终结果。 -/
theorem neg_after_lower (ctx : Ctx) (G : List Nat) (n k : Nat) (h : ctx.lvl n < k) :
    state ctx G k n = final ctx G n := by
  simp only [final]
  exact (state_stable ctx G n (ctx.lvl n + 1) (by omega) k (by omega)).symm

theorem ruleOK_neg_lt (ctx : Ctx) (r : Rule) (n : Nat) (hn : n ∈ r.neg)
    (hOK : ruleOK ctx r = true) : ctx.lvl n < ctx.lvl r.concl := by
  simp only [ruleOK, Bool.and_eq_true] at hOK
  have h1 : decide (ctx.lvl n < ctx.lvl r.concl) = true :=
    all_memB (fun m => decide (ctx.lvl m < ctx.lvl r.concl)) r.neg hOK.2 n hn
  rw [decide_eq_true_eq] at h1
  exact h1

/-- 主要结论:层 k 规则对负前提 n 的检测值恒等于最终判定,即否定只在下层求完后判定。 -/
theorem negJudgedAfterLower (ctx : Ctx) (G : List Nat) (r : Rule) (n : Nat)
    (hn : n ∈ r.neg) (hOK : ruleOK ctx r = true) :
    state ctx G (ctx.lvl r.concl) n = final ctx G n :=
  neg_after_lower ctx G n (ctx.lvl r.concl) (ruleOK_neg_lt ctx r n hn hOK)

/-! ## 满足、极小与枚举 -/

/-- 试补组 G 成功:目标全部被推出,且无互斥对双边同时成立。 -/
def satisfies (ctx : Ctx) (G : List Nat) : Bool :=
  ctx.targets.all (fun t => final ctx G t) &&
    !(ctx.pairs.any fun p => final ctx G p.1 && final ctx G p.2)

/-- 包含极小:自身成功且每个真子集(包含序)都失败。 -/
def isMin (ctx : Ctx) (S : List Nat) : Prop :=
  satisfies ctx S = true ∧ ∀ T : List Nat, SubOf T S → satisfies ctx T = true → T = S

/-- isMin 的可判定枚举版:检查 S 的全部生成子集。 -/
def isMinB (ctx : Ctx) (S : List Nat) : Bool :=
  satisfies ctx S &&
    (subsets S).all fun T => if T = S then true else !(satisfies ctx T)

theorem isMinB_iff (ctx : Ctx) (S : List Nat) : isMinB ctx S = true ↔ isMin ctx S := by
  constructor
  · intro h
    simp only [isMinB, Bool.and_eq_true] at h
    refine ⟨h.1, ?_⟩
    intro T hSub hSat
    have hall := all_memB (fun T => if T = S then true else !(satisfies ctx T)) (subsets S) h.2 T
      (SubOf.mem_subsets hSub)
    change (if T = S then true else !(satisfies ctx T)) = true at hall
    by_cases hTS : T = S
    · exact hTS
    · rw [if_neg hTS] at hall
      cases hb2 : satisfies ctx T with
      | true =>
          rw [hb2] at hall
          simp at hall
      | false =>
          rw [hb2] at hSat
          exact Bool.noConfusion hSat
  · intro h
    simp only [isMinB, Bool.and_eq_true]
    refine ⟨h.1, ?_⟩
    rw [all_trueB]
    intro T hT
    show (if T = S then true else !(satisfies ctx T)) = true
    by_cases hTS : T = S
    · rw [if_pos hTS]
    · rw [if_neg hTS]
      have hSub : SubOf T S := mem_subsets_SubOf S T hT
      cases hb : satisfies ctx T with
      | false => rfl
      | true => exact absurd (h.2 T hSub hb) hTS

/-- 只查直接子集(逐个删除单项)的朴素极小判定。 -/
def naiveMin (ctx : Ctx) (S : List Nat) : Bool :=
  satisfies ctx S && S.all fun x => !(satisfies ctx (removeOne x S))

/-- 真极小必过朴素判定:朴素法只可能多收,不会漏。 -/
theorem naive_of_isMin (ctx : Ctx) (S : List Nat) (h : isMin ctx S) : naiveMin ctx S = true := by
  simp only [naiveMin, Bool.and_eq_true]
  refine ⟨h.1, ?_⟩
  rw [all_trueB]
  intro x hx
  show (!(satisfies ctx (removeOne x S))) = true
  cases hb : satisfies ctx (removeOne x S) with
  | false => rfl
  | true =>
      exact absurd (h.2 (removeOne x S) (removeOne_sub x S hx) hb) (removeOne_ne x S hx)

/-- 正式输出:层序违规即拒绝;否则逐组试补,枚举全部包含极小补集。 -/
def run (ctx : Ctx) : List (List Nat) :=
  if inputOK ctx = true then (subsets ctx.leaves).filter (isMinB ctx) else []

/-- 朴素对照输出。 -/
def naiveRun (ctx : Ctx) : List (List Nat) :=
  if inputOK ctx = true then (subsets ctx.leaves).filter (naiveMin ctx) else []

/-- 拒绝不合层序的输入。 -/
theorem run_reject (ctx : Ctx) (h : inputOK ctx = false) : run ctx = [] := by
  simp only [run]
  by_cases hc : inputOK ctx = true
  · rw [h] at hc; exact Bool.noConfusion hc
  · rw [if_neg hc]

theorem naiveRun_reject (ctx : Ctx) (h : inputOK ctx = false) : naiveRun ctx = [] := by
  simp only [naiveRun]
  by_cases hc : inputOK ctx = true
  · rw [h] at hc; exact Bool.noConfusion hc
  · rw [if_neg hc]

theorem run_sound (ctx : Ctx) (S : List Nat) (h : S ∈ run ctx) :
    isMin ctx S ∧ SubOf S ctx.leaves := by
  simp only [run] at h
  split at h
  · rw [List.mem_filter] at h
    rcases h with ⟨h1, h2⟩
    exact ⟨(isMinB_iff ctx S).mp h2, mem_subsets_SubOf ctx.leaves S h1⟩
  · simp at h

theorem run_complete (ctx : Ctx) (S : List Nat) (hOK : inputOK ctx = true)
    (hSub : SubOf S ctx.leaves) (hMin : isMin ctx S) : S ∈ run ctx := by
  simp only [run]
  rw [if_pos hOK, List.mem_filter]
  exact ⟨SubOf.mem_subsets hSub, (isMinB_iff ctx S).mpr hMin⟩

/-- 输出充要:run 恰好收集所有包含极小的满足组,且均在可补叶子范围内。 -/
theorem run_iff (ctx : Ctx) (hOK : inputOK ctx = true) (S : List Nat) :
    S ∈ run ctx ↔ isMin ctx S ∧ SubOf S ctx.leaves :=
  ⟨fun h => run_sound ctx S h, fun h => run_complete ctx S hOK h.2 h.1⟩

theorem run_subset_naiveRun (ctx : Ctx) (S : List Nat) (h : S ∈ run ctx) : S ∈ naiveRun ctx := by
  have hmin : isMin ctx S := (run_sound ctx S h).1
  simp only [run] at h
  split at h
  · rw [List.mem_filter] at h
    simp only [naiveRun]
    rw [if_pos ‹inputOK ctx = true›, List.mem_filter]
    exact ⟨h.1, naive_of_isMin ctx S hmin⟩
  · simp at h

/-! ## 反例:负前提下「只查直接子集」误判极小 -/

/-- 层函数:0=u、1=v、2=n、3=m 在层0;4=q 在层1;5=t 在层2。 -/
def exLvl : Nat → Nat
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => 0
  | 4 => 1
  | 5 => 2
  | _ => 0

/-- 规则:n←u;m←v;q←v且非n;q←u且非m;t←非q。q 恰在 u、v 恰有其一才成立(两项齐备时被各自的否定前提封死)。 -/
def exRules : List Rule :=
  [{ concl := 2, pos := [0], neg := [] },
   { concl := 3, pos := [1], neg := [] },
   { concl := 4, pos := [1], neg := [2] },
   { concl := 4, pos := [0], neg := [3] },
   { concl := 5, pos := [], neg := [4] }]

/-- 反例系统:无初始事实;可补叶子 [u, v] = [0, 1];互斥对 (t, q);目标 [t]。 -/
def exCtx : Ctx :=
  { lvl := exLvl, facts := [], leaves := [0, 1], rules := exRules,
    pairs := [(5, 4)], targets := [5] }

theorem ex_ok : inputOK exCtx = true := by decide

/-- 反例确实用到负前提。 -/
theorem ex_uses_neg : exRules.any (fun r => !r.neg.isEmpty) = true := by decide

/-- 组 [0,1] 满足目标且不冲突。 -/
theorem ex_G_satisfies : satisfies exCtx [0, 1] = true := by decide

/-- 删除单项 u(剩 [v])失败。 -/
theorem ex_del_u_fails : satisfies exCtx (removeOne 0 [0, 1]) = false := by decide

/-- 删除单项 v(剩 [u])失败。 -/
theorem ex_del_v_fails : satisfies exCtx (removeOne 1 [0, 1]) = false := by decide

theorem ex_nil_sat : satisfies exCtx [] = true := by decide

/-- 但同时删除两项(得空组)反而成功:空组是 [0,1] 的真子集。 -/
theorem ex_del_two_succeeds :
    SubOf [] [0, 1] ∧ [] ≠ [0, 1] ∧ satisfies exCtx [] = true :=
  ⟨SubOf.nil, (fun hc => by cases hc), ex_nil_sat⟩

/-- 真极小判定排除 [0,1]:空组是满足的真子集。 -/
theorem ex_G_not_min : ¬ isMin exCtx [0, 1] := by
  intro h
  have hc := h.2 [] SubOf.nil ex_nil_sat
  cases hc

/-- 朴素判定(只查删除单项)把 [0,1] 误判为极小。 -/
theorem ex_naive_min : naiveMin exCtx [0, 1] = true := by decide

/-- 正式输出只含真正的极小组 []。 -/
theorem ex_run : run exCtx = [[]] := by decide

/-- 朴素输出额外收入了非极小组 [0,1]:只查直接子集会误判极小。 -/
theorem ex_naive_run : naiveRun exCtx = [[], [0, 1]] := by decide

/-- Count active entries in a finite carrier, retaining duplicates. -/
def activeCount (S : Nat → Bool) : List Nat → Nat
  | [] => 0
  | a :: as => (if S a then 1 else 0) + activeCount S as

theorem activeCount_bound (S : Nat → Bool) (as : List Nat) :
    activeCount S as ≤ as.length := by
  induction as with
  | nil => simp [activeCount]
  | cons a as ih =>
    simp only [activeCount, List.length_cons]
    split <;> omega

theorem activeCount_mono (S T : Nat → Bool)
    (hm : ∀ a, S a = true → T a = true) (as : List Nat) :
    activeCount S as ≤ activeCount T as := by
  induction as with
  | nil => simp [activeCount]
  | cons a as ih =>
    simp only [activeCount]
    cases hs : S a <;> cases ht : T a
    · simp [hs, ht] <;> omega
    · simp [hs, ht] <;> omega
    · have hh := hm a hs
      rw [ht] at hh
      cases hh
    · simp [hs, ht] <;> omega

theorem activeCount_strict (S T : Nat → Bool)
    (hm : ∀ a, S a = true → T a = true) (as : List Nat)
    (a : Nat) (ha : a ∈ as) (hs : S a = false) (ht : T a = true) :
    activeCount S as < activeCount T as := by
  induction as with
  | nil => cases ha
  | cons b bs ih =>
    simp only [activeCount]
    rcases List.mem_cons.mp ha with he | hb
    · subst b
      rw [hs, ht]
      simp only [Bool.false_eq_true, if_false, if_true]
      have hm' := activeCount_mono S T hm bs
      omega
    · have hi := ih hb
      cases hx : S b <;> cases hy : T b
      · simp [hx, hy] <;> omega
      · simp [hx, hy] <;> omega
      · have hh := hm b hx
        rw [hy] at hh
        cases hh
      · simp [hx, hy] <;> omega

theorem iterateB_forward (f : (Nat → Bool) → Nat → Bool) (i : Nat)
    (S : Nat → Bool) : iterateB f (i+1) S = f (iterateB f i S) := by
  induction i generalizing S with
  | zero => rfl
  | succ i ih =>
    rw [iterateB_succ, ih, iterateB_succ]

theorem iterateB_fixed (f : (Nat → Bool) → Nat → Bool)
    (S : Nat → Bool) (hf : f S = S) (n : Nat) :
    iterateB f n S = S := by
  induction n with
  | zero => rfl
  | succ i ih => rw [iterateB_succ, hf, ih]

theorem finiteClosure (f : (Nat → Bool) → Nat → Bool)
    (as : List Nat) (S : Nat → Bool)
    (hinf : ∀ X a, X a = true → f X a = true)
    (hsupp : ∀ X, (∀ a, a ∉ as → X a = false) →
      ∀ a, a ∉ as → f X a = false)
    (hS : ∀ a, a ∉ as → S a = false)
    (n : Nat) (hn : as.length < activeCount S as + n) :
    f (iterateB f n S) = iterateB f n S := by
  induction n generalizing S with
  | zero =>
    have hb := activeCount_bound S as
    omega
  | succ n ih =>
    by_cases hfix : f S = S
    · rw [iterateB_fixed f S hfix, hfix]
    · have hex : ∃ a, S a = false ∧ f S a = true := by
        classical
        apply Classical.byContradiction
        intro h
        apply hfix
        funext a
        cases hsa : S a <;> cases hfa : f S a
        · rfl
        · exfalso
          exact h ⟨a, hsa, hfa⟩
        · exfalso
          have hh := hinf S a hsa
          simp [hfa] at hh
        · rfl
      obtain ⟨a, ha, hfa⟩ := hex
      have ha' : a ∈ as := by
        by_cases hm : a ∈ as
        · exact hm
        · have hh := hsupp S hS a hm
          rw [hfa] at hh
          cases hh
      have hinc := activeCount_strict S (f S) (hinf S) as a ha' ha hfa
      rw [iterateB_succ]
      exact ih (f S) (hsupp S hS) (by omega)

theorem SubOf.length_le {T S : List Nat} (h : SubOf T S) : T.length ≤ S.length := by
  induction h with
  | nil => simp
  | cons _ ih => simp [List.length_cons, ih]
  | skip _ ih => simp only [List.length_cons]; omega

/-- For a candidate leaf list, the finite fuel does reach a closed fixed point. -/
theorem doneK_fixed (ctx : Ctx) (G : List Nat) (lower : Nat → Bool) (k : Nat)
    (hG : SubOf G ctx.leaves) :
    stepK ctx G lower k (doneK ctx G lower k) = doneK ctx G lower k := by
  let carrier := ctx.facts ++ G ++ ctx.rules.map Rule.concl
  have hGlen := hG.length_le
  have hlen : carrier.length < ctx.facts.length + ctx.leaves.length + ctx.rules.length + 2 := by
    simp [carrier]
    omega
  have hinf : ∀ (X : Nat → Bool) a, X a = true → stepK ctx G lower k X a = true := by
    intro X a h
    simp [stepK, h]
  have hsupp : ∀ (X : Nat → Bool), (∀ a, a ∉ carrier → X a = false) →
      ∀ a, a ∉ carrier → stepK ctx G lower k X a = false := by
    intro X hX a ha
    have hf : a ∉ ctx.facts := by
      intro h; apply ha; simp [carrier, h]
    have hg : a ∉ G := by
      intro h; apply ha; simp [carrier, h]
    have hr : a ∉ ctx.rules.map Rule.concl := by
      intro h; apply ha; simp [carrier, h]
    have hb : base ctx G a = false := by simp [base, hf, hg]
    have hn : ctx.rules.any (ruleFire ctx lower X k a) = false := by
      cases he : ctx.rules.any (ruleFire ctx lower X k a)
      · rfl
      · obtain ⟨r, hm, hfire⟩ := any_memB _ _ he
        rw [ruleFire_eq, and4_eq_true] at hfire
        have hcon : r.concl = a := of_decide_eq_true hfire.2.1
        exfalso
        apply hr
        exact List.mem_map.mpr ⟨r, hm, hcon⟩
    simp [stepK, hX a ha, hb, hn]
  unfold doneK
  apply finiteClosure (stepK ctx G lower k) carrier (fun _ => false) hinf hsupp
  · intro a _; rfl
  · omega

/-- Monotonicity yields leastness among all closed models of this layer. -/
theorem stepK_mono (ctx : Ctx) (G : List Nat) (lower : Nat → Bool) (k : Nat)
    (S T : Nat → Bool) (hm : ∀ a, S a = true → T a = true) :
    ∀ a, stepK ctx G lower k S a = true → stepK ctx G lower k T a = true := by
  intro a h
  rw [stepK_eq, Bool.or_eq_true] at h ⊢
  rcases h with h | h
  · left
    rw [Bool.or_eq_true] at h ⊢
    exact h.imp (hm a) id
  · right
    obtain ⟨r, hr, hfire⟩ := any_memB _ _ h
    rw [ruleFire_eq, and4_eq_true] at hfire
    apply List.any_eq_true.mpr
    refine ⟨r, hr, ?_⟩
    rw [ruleFire_eq, and4_eq_true]
    refine ⟨hfire.1, hfire.2.1, ?_, hfire.2.2.2⟩
    apply all_trueB
    intro p hp
    have hpos := all_memB _ _ hfire.2.2.1 p hp
    rw [Bool.or_eq_true] at hpos ⊢
    exact hpos.imp id (hm p)

theorem iterateB_below (f : (Nat → Bool) → Nat → Bool)
    (T : Nat → Bool) (hm : ∀ S U, (∀ a, S a = true → U a = true) →
      ∀ a, f S a = true → f U a = true)
    (hclosed : f T = T) (n : Nat) (S : Nat → Bool)
    (hS : ∀ a, S a = true → T a = true) :
    ∀ a, iterateB f n S a = true → T a = true := by
  induction n generalizing S with
  | zero => exact hS
  | succ n ih =>
    rw [iterateB_succ]
    apply ih
    intro a ha
    have hh := hm S T hS a ha
    rw [hclosed] at hh
    exact hh

theorem doneK_least (ctx : Ctx) (G : List Nat) (lower : Nat → Bool) (k : Nat)
    (T : Nat → Bool) (hclosed : stepK ctx G lower k T = T) :
    ∀ a, doneK ctx G lower k a = true → T a = true := by
  unfold doneK
  apply iterateB_below _ T (stepK_mono ctx G lower k) hclosed
  intro a h
  cases h

end StratifiedGaps
