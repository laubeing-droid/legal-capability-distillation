import Std

namespace SharedAssignments

/-! 有限按序运算图：源为常数或编号布尔选择（同号全图共用同一值），
内部行取两个较早行号的值作给定整数加/减/乘。 -/

inductive Op where
| add | sub | mul

inductive Row where
| konst (c : Int)
| choice (id : Nat)
| node (op : Op) (a : Nat) (b : Nat)

def b2n : Bool → Int
| true => 1
| false => 0

def rowEval (env : Nat → Bool) (vals : List Int) (r : Row) : Int :=
  match r with
  | .konst c => c
  | .choice id => b2n (env id)
  | .node .add a b => vals.getD a 0 + vals.getD b 0
  | .node .sub a b => vals.getD a 0 - vals.getD b 0
  | .node .mul a b => vals.getD a 0 * vals.getD b 0

def runFrom (env : Nat → Bool) : List Row → List Int → List Int
| [], acc => acc
| r :: rs, acc => runFrom env rs (acc ++ [rowEval env acc r])

def run (env : Nat → Bool) (rows : List Row) : List Int := runFrom env rows []

theorem runFrom_cons (env : Nat → Bool) (r : Row) (rs : List Row) (acc : List Int) :
    runFrom env (r :: rs) acc = runFrom env rs (acc ++ [rowEval env acc r]) := rfl

theorem rowEval_konst (env : Nat → Bool) (vals : List Int) (c : Int) :
    rowEval env vals (Row.konst c) = c := rfl

/-- 图内出现的布尔选择号（含重复出现）。 -/
def usedIds : List Row → List Nat
| [] => []
| .konst _ :: rs => usedIds rs
| .choice id :: rs => id :: usedIds rs
| .node _ _ _ :: rs => usedIds rs

theorem usedIds_here (id : Nat) (rs : List Row) : id ∈ usedIds (Row.choice id :: rs) := by
  show id ∈ id :: usedIds rs
  exact List.mem_cons_self

theorem usedIds_sub_mem (r : Row) (rs : List Row) :
    ∀ x ∈ usedIds rs, x ∈ usedIds (r :: rs) := by
  intro x hx
  cases r with
  | konst c => exact hx
  | node op a b => exact hx
  | choice id =>
    show x ∈ id :: usedIds rs
    exact List.mem_cons_of_mem id hx

theorem rowEval_congr (env1 env2 : Nat → Bool) (vals : List Int) (r : Row)
    (h : ∀ x ∈ usedIds [r], env1 x = env2 x) : rowEval env1 vals r = rowEval env2 vals r := by
  cases r with
  | konst c => rfl
  | node op a b => cases op <;> rfl
  | choice id =>
    have h' : env1 id = env2 id :=
      h id (by show id ∈ id :: usedIds []; exact List.mem_cons_self)
    show b2n (env1 id) = b2n (env2 id)
    rw [h']

theorem runFrom_congr (env1 env2 : Nat → Bool) :
    ∀ (rs : List Row), (∀ x ∈ usedIds rs, env1 x = env2 x) →
      ∀ (acc : List Int), runFrom env1 rs acc = runFrom env2 rs acc := by
  intro rs
  induction rs with
  | nil => intro _ acc; rfl
  | cons r rs ih =>
    intro hag acc
    rw [runFrom_cons, runFrom_cons]
    have hr : rowEval env1 acc r = rowEval env2 acc r := by
      apply rowEval_congr
      intro x hx
      cases r with
      | konst c => cases hx
      | node op a b => cases hx
      | choice id =>
        have h : x = id := by simpa [usedIds] using hx
        rw [h]
        exact hag id (usedIds_here id rs)
    rw [hr]
    exact ih (fun x hx => hag x (usedIds_sub_mem r rs x hx)) _

/-- 整图求值只依赖各选择号上的取值（同号全图共用）。 -/
theorem run_congr (env1 env2 : Nat → Bool) (rows : List Row)
    (hag : ∀ x ∈ usedIds rows, env1 x = env2 x) : run env1 rows = run env2 rows :=
  runFrom_congr env1 env2 rows hag []

theorem runFrom_length (env : Nat → Bool) : ∀ (rs : List Row) (acc : List Int),
    (runFrom env rs acc).length = acc.length + rs.length := by
  intro rs
  induction rs with
  | nil => intro acc; rfl
  | cons r rs ih =>
    intro acc
    rw [runFrom_cons, ih (acc ++ [rowEval env acc r]), List.length_append,
      List.length_singleton, List.length_cons]
    omega

theorem run_length (env : Nat → Bool) (rows : List Row) :
    (run env rows).length = rows.length := by
  rw [run, runFrom_length]; simp

/-- 编号成员判定。 -/
def inL (x : Nat) : List Nat → Bool
| [] => false
| y :: ys => x = y || inL x ys

theorem inL_nil (x : Nat) : inL x [] = false := rfl

theorem inL_cons (x y : Nat) (ys : List Nat) : inL x (y :: ys) = (x = y || inL x ys) := rfl

theorem inL_iff (x : Nat) : ∀ (l : List Nat), inL x l = true ↔ x ∈ l := by
  intro l
  induction l with
  | nil =>
    constructor
    · intro h; rw [inL_nil] at h; cases h
    · intro hx; simp at hx
  | cons y ys ih =>
    constructor
    · intro h
      rw [inL_cons, Bool.or_eq_true] at h
      rcases h with h | h
      · rw [List.mem_cons]; exact Or.inl (of_decide_eq_true h)
      · rw [List.mem_cons]; exact Or.inr (ih.mp h)
    · intro hx
      rw [List.mem_cons] at hx
      rcases hx with hx | hx
      · rw [inL_cons, Bool.or_eq_true]; exact Or.inl (decide_eq_true hx)
      · rw [inL_cons, Bool.or_eq_true]; exact Or.inr (ih.mpr hx)

/-- 去重插入：图内 k 个不同选择号。 -/
def insUnique (id : Nat) (l : List Nat) : List Nat :=
  if inL id l then l else id :: l

theorem insUnique_of_in (id : Nat) (l : List Nat) (h : inL id l = true) :
    insUnique id l = l := by simp [insUnique, h]

theorem insUnique_of_not_in (id : Nat) (l : List Nat) (h : inL id l = false) :
    insUnique id l = id :: l := by simp [insUnique, h]

theorem mem_insUnique_here (id : Nat) (l : List Nat) : id ∈ insUnique id l := by
  cases h : inL id l with
  | true => rw [insUnique_of_in id l h]; exact (inL_iff id l).mp h
  | false => rw [insUnique_of_not_in id l h, List.mem_cons]; exact Or.inl rfl

theorem mem_insUnique_of_mem (id x : Nat) (l : List Nat) (hx : x ∈ l) :
    x ∈ insUnique id l := by
  cases h : inL id l with
  | true => rw [insUnique_of_in id l h]; exact hx
  | false => rw [insUnique_of_not_in id l h, List.mem_cons]; exact Or.inr hx

/-- 图内出现的选择号，去重（恰 k 个不同号）。 -/
def choiceIds : List Row → List Nat
| [] => []
| .konst _ :: rs => choiceIds rs
| .choice id :: rs => insUnique id (choiceIds rs)
| .node _ _ _ :: rs => choiceIds rs

theorem choiceIds_choice (id : Nat) (rs : List Row) :
    choiceIds (Row.choice id :: rs) = insUnique id (choiceIds rs) := rfl

theorem mem_choiceIds_of_used (rows : List Row) :
    ∀ x ∈ usedIds rows, x ∈ choiceIds rows := by
  induction rows with
  | nil => intro x hx; simp [usedIds] at hx
  | cons r rs ih =>
    intro x hx
    cases r with
    | konst c => exact ih x hx
    | node op a b => exact ih x hx
    | choice id =>
      rw [choiceIds_choice]
      have h2 : x ∈ id :: usedIds rs := hx
      rcases List.mem_cons.mp h2 with hx' | hx'
      · rw [hx']; exact mem_insUnique_here id (choiceIds rs)
      · exact mem_insUnique_of_mem id x (choiceIds rs) (ih x hx')

/-- 赋值环境：键值对查找表（同号全图取同一布尔值）。 -/
def envOf (ps : List (Nat × Bool)) (x : Nat) : Bool :=
  ps.foldr (fun p acc => if p.1 = x then p.2 else acc) false

theorem envOf_cons (p : Nat × Bool) (ps : List (Nat × Bool)) (x : Nat) :
    envOf (p :: ps) x = if p.1 = x then p.2 else envOf ps x := rfl

theorem envOf_eq_of_mem : ∀ (ps : List (Nat × Bool)) (x : Nat) (t : Bool),
    (x, t) ∈ ps → (∀ p ∈ ps, p.1 = x → p.2 = t) → envOf ps x = t := by
  intro ps
  induction ps with
  | nil => intro x t hmem _; simp at hmem
  | cons p ps ih =>
    intro x t hmem hagree
    rw [envOf_cons]
    by_cases hpx : p.1 = x
    · rw [if_pos hpx]
      exact hagree p (List.mem_cons_self) hpx
    · rw [if_neg hpx]
      refine ih x t ?_ ?_
      · rcases List.mem_cons.mp hmem with h1 | h2
        · exfalso
          apply hpx
          have h4 := congrArg Prod.fst h1
          simpa using h4.symm
        · exact h2
      · intro q hq hqx
        exact hagree q (List.mem_cons_of_mem p hq) hqx

theorem zip_cons_eq (a : Nat) (as : List Nat) (b : Bool) (bs : List Bool) :
    (a :: as).zip (b :: bs) = (a, b) :: (as.zip bs) := rfl

theorem zip_nil_eq (bs : List Bool) : ([] : List Nat).zip bs = [] := rfl

theorem mem_zip_map (env : Nat → Bool) : ∀ (ids : List Nat) (x : Nat), x ∈ ids →
    (x, env x) ∈ ids.zip (ids.map env) := by
  intro ids
  induction ids with
  | nil => intro x hx; simp at hx
  | cons y ys ih =>
    intro x hx
    rw [List.map_cons, zip_cons_eq]
    rw [List.mem_cons] at hx
    rcases hx with hx | hx
    · rw [hx]; exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (ih x hx)

private theorem zip_agree_all (env : Nat → Bool) (ids : List Nat) :
    ∀ p ∈ ids.zip (ids.map env), p.2 = env p.1 := by
  induction ids with
  | nil => intro p hp; simp at hp
  | cons y ys ih =>
    intro p hp
    rw [List.map_cons, zip_cons_eq, List.mem_cons] at hp
    rcases hp with h | h
    · rw [h]
    · exact ih p h

theorem zip_agree (env : Nat → Bool) : ∀ (ids : List Nat) (x : Nat), x ∈ ids →
    ∀ p ∈ ids.zip (ids.map env), p.1 = x → p.2 = env x := by
  intro ids x _ p hp hpx
  rw [zip_agree_all env ids p hp, hpx]

theorem envOf_zip (env : Nat → Bool) : ∀ (ids : List Nat) (x : Nat), x ∈ ids →
    envOf (ids.zip (ids.map env)) x = env x := by
  intro ids x hx
  exact envOf_eq_of_mem (ids.zip (ids.map env)) x (env x) (mem_zip_map env ids x hx)
    (zip_agree env ids x hx)

/-- 对 k 个不同选择号的完整枚举：逐一引入真/假两枝，不提前剪枝。 -/
def enumVals : Nat → List (List Bool)
| 0 => [[]]
| n + 1 => (enumVals n).map (fun v => true :: v) ++ (enumVals n).map (fun v => false :: v)

theorem enumVals_zero : enumVals 0 = [[]] := rfl

theorem enumVals_succ (n : Nat) :
    enumVals (n + 1) =
      (enumVals n).map (fun v => true :: v) ++ (enumVals n).map (fun v => false :: v) := rfl

theorem pow2_succ (n : Nat) : 2 ^ (n + 1) = 2 ^ n + 2 ^ n := by
  rw [Nat.pow_succ]
  omega

/-- 叶数恰为 2^k，与各号出现次数无关。 -/
theorem enumVals_length : ∀ (n : Nat), (enumVals n).length = 2 ^ n := by
  intro n
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [enumVals_succ, List.length_append, List.length_map, List.length_map, ih, pow2_succ]

theorem mem_enumVals : ∀ (n : Nat) (v : List Bool), v.length = n → v ∈ enumVals n := by
  intro n
  induction n with
  | zero =>
    intro v hv
    cases v with
    | nil => rw [enumVals_zero, List.mem_cons]; exact Or.inl rfl
    | cons a l => rw [List.length_cons] at hv; omega
  | succ n ih =>
    intro v hv
    cases v with
    | nil => rw [List.length_nil] at hv; omega
    | cons a l =>
      rw [enumVals_succ, List.mem_append]
      have hll : l.length = n := by rw [List.length_cons] at hv; omega
      cases hb : a with
      | true => exact Or.inl (List.mem_map.mpr ⟨l, ih l hll, rfl⟩)
      | false => exact Or.inr (List.mem_map.mpr ⟨l, ih l hll, rfl⟩)

theorem length_of_mem_enumVals : ∀ (n : Nat) (v : List Bool), v ∈ enumVals n → v.length = n := by
  intro n
  induction n with
  | zero =>
    intro v hv
    rw [enumVals_zero, List.mem_cons] at hv
    rcases hv with hv | hv
    · rw [hv]; rfl
    · simp at hv
  | succ n ih =>
    intro v hv
    rw [enumVals_succ, List.mem_append] at hv
    rcases hv with hv | hv
    · rw [List.mem_map] at hv
      rcases hv with ⟨v', hv'mem, hv'eq⟩
      have heq' : true :: v' = v := hv'eq
      rw [← heq', List.length_cons, ih v' hv'mem]
    · rw [List.mem_map] at hv
      rcases hv with ⟨v', hv'mem, hv'eq⟩
      have heq' : false :: v' = v := hv'eq
      rw [← heq', List.length_cons, ih v' hv'mem]

/-- 逐条约束检查工具。 -/
def allB (f : α → Bool) : List α → Bool
| [] => true
| a :: l => f a && allB f l

theorem allB_cons (f : α → Bool) (a : α) (l : List α) :
    allB f (a :: l) = (f a && allB f l) := rfl

theorem allB_true_of (f : α → Bool) :
    ∀ (l : List α), (∀ x ∈ l, f x = true) → allB f l = true := by
  intro l
  induction l with
  | nil => intro _; rfl
  | cons a l ih =>
    intro hall
    rw [allB_cons, hall a (List.mem_cons_self),
      ih (fun x hx => hall x (List.mem_cons_of_mem a hx))]; rfl

theorem f_true_of_allB (f : α → Bool) :
    ∀ (l : List α), allB f l = true → ∀ x ∈ l, f x = true := by
  intro l
  induction l with
  | nil => intro _ x hx; simp at hx
  | cons a l ih =>
    intro h x hx
    rw [List.mem_cons] at hx
    rcases hx with hx | hx
    · rw [hx]; rw [allB_cons, Bool.and_eq_true] at h; exact h.1
    · rw [allB_cons, Bool.and_eq_true] at h; exact ih h.2 x hx

theorem allB_false_of_mem (f : α → Bool) :
    ∀ (l : List α) (x : α), x ∈ l → f x = false → allB f l = false := by
  intro l
  induction l with
  | nil => intro x hx _; simp at hx
  | cons a l ih =>
    intro x hx hfx
    rw [allB_cons]
    rw [List.mem_cons] at hx
    rcases hx with hx | hx
    · subst hx
      rw [hfx]; rfl
    · rw [ih x hx hfx]
      simp

abbrev OutCon := Nat × Int

/-- 全部输出约束检查：地址越界或值不等即拒。 -/
def allSat (vals : List Int) (outs : List OutCon) : Bool :=
  allB (fun o => decide (o.1 < vals.length) && decide (vals.getD o.1 0 = o.2)) outs

/-- 合法图：内部行地址须指向较早行。 -/
def AddressesOk : Nat → List Row → Prop
| _, [] => True
| i, .konst _ :: rs => AddressesOk (i + 1) rs
| i, .choice _ :: rs => AddressesOk (i + 1) rs
| i, .node _ a b :: rs => a < i ∧ b < i ∧ AddressesOk (i + 1) rs

/-- 合法图的布尔判定（供搜索拒绝坏地址）。 -/
def addrOk : Nat → List Row → Bool
| _, [] => true
| i, .konst _ :: rs => addrOk (i + 1) rs
| i, .choice _ :: rs => addrOk (i + 1) rs
| i, .node _ a b :: rs => (decide (a < i) && decide (b < i)) && addrOk (i + 1) rs

theorem addrOk_node (i : Nat) (op : Op) (a b : Nat) (rs : List Row) :
    addrOk i (Row.node op a b :: rs) =
      ((decide (a < i) && decide (b < i)) && addrOk (i + 1) rs) := rfl

theorem addrOk_iff : ∀ (i : Nat) (rows : List Row), addrOk i rows = true ↔ AddressesOk i rows := by
  intro i rows
  induction rows generalizing i with
  | nil =>
    constructor
    · intro _; exact True.intro
    · intro _; rfl
  | cons r rs ih =>
    cases r with
    | konst c =>
      constructor
      · intro h; exact (ih (i + 1)).mp h
      · intro h; exact (ih (i + 1)).mpr h
    | choice id =>
      constructor
      · intro h; exact (ih (i + 1)).mp h
      · intro h; exact (ih (i + 1)).mpr h
    | node op a b =>
      constructor
      · intro h
        rw [addrOk_node, Bool.and_eq_true] at h
        obtain ⟨hpair, hrest⟩ := h
        rw [Bool.and_eq_true] at hpair
        obtain ⟨h1, h2⟩ := hpair
        simp only [decide_eq_true_eq] at h1 h2
        exact ⟨h1, h2, (ih (i + 1)).mp hrest⟩
      · intro h
        obtain ⟨h1, h2, h3⟩ := h
        rw [addrOk_node, Bool.and_eq_true, Bool.and_eq_true]
        exact ⟨⟨decide_eq_true h1, decide_eq_true h2⟩, (ih (i + 1)).mpr h3⟩

/-- 编号赋值诱导的全图环境：同号全图共用同一布尔值。 -/
def valEnv (ids : List Nat) (v : List Bool) : Nat → Bool := envOf (ids.zip v)

/-- 候选赋值检查：图合法且全部输出约束在整图回放上成立。 -/
def good (rows : List Row) (outs : List OutCon) (v : List Bool) : Bool :=
  addrOk 0 rows && allSat (run (valEnv (choiceIds rows) v) rows) outs

/-- 有界搜索：在 k 个不同选择号的 2^k 个赋值叶中筛出可行者。 -/
def solve (rows : List Row) (outs : List OutCon) : List (List Bool) :=
  (enumVals (choiceIds rows).length).filter (good rows outs)

/-- 找到的赋值恰是：图合法且其回放同时满足全部输出约束。 -/
theorem mem_solve_iff (rows : List Row) (outs : List OutCon) (v : List Bool)
    (hv : v ∈ enumVals (choiceIds rows).length) :
    (v ∈ solve rows outs ↔
      addrOk 0 rows = true ∧
      ∀ o ∈ outs, o.1 < rows.length ∧ (run (valEnv (choiceIds rows) v) rows).getD o.1 0 = o.2) := by
  rw [solve, List.mem_filter]
  constructor
  · rintro ⟨_, hch⟩
    rw [good, Bool.and_eq_true] at hch
    refine ⟨hch.1, ?_⟩
    rw [allSat] at hch
    intro o ho
    have hp := (f_true_of_allB _ outs hch.2) o ho
    rw [Bool.and_eq_true] at hp
    have h2 := hp
    simp only [decide_eq_true_eq] at h2
    rw [run_length] at h2
    exact ⟨h2.1, h2.2⟩
  · rintro ⟨hok, hall⟩
    refine ⟨hv, ?_⟩
    rw [good, Bool.and_eq_true]
    refine ⟨hok, ?_⟩
    rw [allSat]
    apply allB_true_of
    intro o ho
    obtain ⟨hlt, heq⟩ := hall o ho
    rw [run_length]
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hlt, decide_eq_true heq⟩

/-- 任一报告均可整图回放：回放值表长为全图，且各输出约束在其上成立。 -/
theorem solve_replay (rows : List Row) (outs : List OutCon) (v : List Bool)
    (hv : v ∈ solve rows outs) :
    addrOk 0 rows = true ∧
      ∀ o ∈ outs, o.1 < rows.length ∧ (run (valEnv (choiceIds rows) v) rows).getD o.1 0 = o.2 :=
  (mem_solve_iff rows outs v (List.mem_filter.mp hv).1).mp hv

/-- 完备性：任一整体赋值若同时满足全部输出约束，其限制必被找到。 -/
theorem solve_complete (rows : List Row) (outs : List OutCon) (env : Nat → Bool)
    (hok : addrOk 0 rows = true)
    (hall : ∀ o ∈ outs, o.1 < rows.length ∧ (run env rows).getD o.1 0 = o.2) :
    (choiceIds rows).map env ∈ solve rows outs := by
  rw [solve, List.mem_filter]
  refine ⟨mem_enumVals _ _ ?_, ?_⟩
  · rw [List.length_map]
  · rw [good, Bool.and_eq_true]
    refine ⟨hok, ?_⟩
    rw [allSat]
    apply allB_true_of
    intro o ho
    obtain ⟨hlt, heq⟩ := hall o ho
    have hagr : ∀ x ∈ usedIds rows, valEnv (choiceIds rows) ((choiceIds rows).map env) x = env x :=
      fun x hx => envOf_zip env (choiceIds rows) x (mem_choiceIds_of_used rows x hx)
    rw [run_congr (valEnv (choiceIds rows) ((choiceIds rows).map env)) env rows hagr, run_length]
    rw [Bool.and_eq_true]
    exact ⟨decide_eq_true hlt, decide_eq_true heq⟩

/-- 拒绝坏地址（约束地址越界）：搜索无报告。 -/
theorem solve_nil_of_bad (rows : List Row) (outs : List OutCon)
    (hbad : ∃ o ∈ outs, rows.length ≤ o.1) : solve rows outs = [] := by
  -- Soundness gives a contradiction directly; no Boolean simplification is needed.
  cases hs : solve rows outs with
  | nil => rfl
  | cons v vs =>
    have hv : v ∈ solve rows outs := by
      rw [hs]
      exact List.mem_cons_self
    obtain ⟨o, ho, hle⟩ := hbad
    have hlt : o.1 < rows.length := ((solve_replay rows outs v hv).2 o ho).1
    omega

/-- 拒绝坏地址（行地址越界）：搜索无报告。 -/
theorem solve_nil_of_illegal (rows : List Row) (outs : List OutCon)
    (hbad : addrOk 0 rows = false) : solve rows outs = [] := by
  rw [solve, List.filter_eq_nil_iff]
  intro v _
  have hfalse : good rows outs v = false := by
    rw [good, hbad]; rfl
  simp [hfalse]

theorem solve_nil_of_not_AddressesOk (rows : List Row) (outs : List OutCon)
    (hbad : ¬ AddressesOk 0 rows) : solve rows outs = [] := by
  refine solve_nil_of_illegal rows outs ?_
  cases h : addrOk 0 rows with
  | false => rfl
  | true => exact False.elim (hbad ((addrOk_iff 0 rows).mp h))

/-- 合法图上对 k 个不同选择号完整枚举的叶数恰为 2^k。 -/
theorem leaves_two_pow (rows : List Row) :
    (enumVals (choiceIds rows).length).length = 2 ^ (choiceIds rows).length :=
  enumVals_length _

/-- 出现次数不计数：选择号 0 出现两次的图，叶数为 2^1 = 2 而非 2^3 = 8。 -/
def repProg : List Row := [Row.choice 0, Row.choice 0, Row.node Op.add 0 1]

theorem rep_distinct : (choiceIds repProg).length = 1 := by decide

theorem rep_leaves : (enumVals (choiceIds repProg).length).length = 2 := by
  rw [rep_distinct, enumVals_length]

theorem rep_not_by_occurrences :
    (enumVals (choiceIds repProg).length).length ≠ 2 ^ repProg.length := by
  rw [rep_leaves]
  decide

/-- 反例：共享选择跨两出口各自可行而联合不可行。 -/
def cexRows : List Row := [Row.choice 0, Row.node Op.add 0 0]

def cexOuts : List OutCon := [(0, 1), (1, 0)]

/-- 联合不可行：搜索无报告。 -/
theorem cex_joint : solve cexRows cexOuts = [] := by decide

/-- 出口 0 单独可行（取 [true]）。 -/
theorem cex_exit0 : solve cexRows [(0, 1)] = [[true]] := by decide

/-- 出口 1 单独可行（取 [false]）。 -/
theorem cex_exit1 : solve cexRows [(1, 0)] = [[false]] := by decide

/-- 环境级联合不可行：无任何布尔赋值同时满足两出口。 -/
theorem cex_no_env (env : Nat → Bool) :
    ¬ ((run env cexRows).getD 0 0 = 1 ∧ (run env cexRows).getD 1 0 = 0) := by
  intro h
  have hrun : run env cexRows = [b2n (env 0), b2n (env 0) + b2n (env 0)] := rfl
  rw [hrun] at h
  cases hb : env 0 with
  | true => rw [hb] at h; simp [b2n] at h
  | false => rw [hb] at h; simp [b2n] at h

theorem cex_exit0_env : (run (fun _ => true) cexRows).getD 0 0 = 1 := rfl

theorem cex_exit1_env : (run (fun _ => false) cexRows).getD 1 0 = 0 := rfl

theorem mem_insUnique_iff (id x : Nat) (l : List Nat) :
    x ∈ insUnique id l ↔ x = id ∨ x ∈ l := by
  cases h : inL id l with
  | false => rw [insUnique_of_not_in id l h, List.mem_cons]
  | true =>
    rw [insUnique_of_in id l h]
    constructor
    · exact Or.inr
    · intro hx
      rcases hx with hx | hx
      · rw [hx]; exact (inL_iff id l).mp h
      · exact hx

theorem choiceIds_exact (rows : List Row) (x : Nat) :
    x ∈ choiceIds rows ↔ x ∈ usedIds rows := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
    cases r with
    | konst c => exact ih
    | node op a b => exact ih
    | choice id =>
      rw [choiceIds_choice, mem_insUnique_iff]
      change (x = id ∨ x ∈ choiceIds rs) ↔ x ∈ id :: usedIds rs
      rw [List.mem_cons, ih]

theorem insUnique_nodup (id : Nat) (l : List Nat) (h : l.Nodup) :
    (insUnique id l).Nodup := by
  cases hi : inL id l with
  | true => rw [insUnique_of_in id l hi]; exact h
  | false =>
    rw [insUnique_of_not_in id l hi, List.nodup_cons]
    refine ⟨?_, h⟩
    intro hm
    have ht := (inL_iff id l).mpr hm
    rw [hi] at ht
    cases ht

theorem choiceIds_nodup (rows : List Row) : (choiceIds rows).Nodup := by
  induction rows with
  | nil => simp [choiceIds]
  | cons r rs ih =>
    cases r with
    | konst c => exact ih
    | node op a b => exact ih
    | choice id => exact insUnique_nodup id (choiceIds rs) ih

theorem rep_occurrence_count : (usedIds repProg).length = 2 := by decide

theorem rep_not_by_choice_occurrences :
    (enumVals (choiceIds repProg).length).length ≠ 2 ^ (usedIds repProg).length := by decide


/-- 精确交付条件，不预设候选已经属于枚举：长度、合法图、全部回放条件缺一不可。 -/
theorem solve_exact_iff (rows : List Row) (outs : List OutCon) (v : List Bool) :
    v ∈ solve rows outs ↔
      v.length = (choiceIds rows).length ∧ AddressesOk 0 rows ∧
      ∀ o ∈ outs, o.1 < rows.length ∧
        (run (valEnv (choiceIds rows) v) rows).getD o.1 0 = o.2 := by
  constructor
  · intro hv
    have hv' := (List.mem_filter.mp hv).1
    have h := solve_replay rows outs v hv
    exact ⟨length_of_mem_enumVals _ _ hv', (addrOk_iff 0 rows).mp h.1, h.2⟩
  · rintro ⟨hlen, hok, hall⟩
    exact (mem_solve_iff rows outs v (mem_enumVals _ _ hlen)).mpr
      ⟨(addrOk_iff 0 rows).mpr hok, hall⟩

/-- 唯一键表与候选值列表逐项相配：由环境重新限制到这些键，恰得原候选。 -/
theorem valEnv_roundtrip (ids : List Nat) (v : List Bool)
    (hn : ids.Nodup) (hlen : v.length = ids.length) :
    ids.map (valEnv ids v) = v := by
  induction ids generalizing v with
  | nil => cases v <;> simp_all [valEnv]
  | cons id ids ih =>
    rcases List.nodup_cons.mp hn with ⟨hnot, htail⟩
    cases v with
    | nil => simp at hlen
    | cons b v =>
      have hlen' : v.length = ids.length := by simpa using hlen
      have hhead : valEnv (id :: ids) (b :: v) id = b := by
        unfold valEnv
        rw [zip_cons_eq, envOf_cons, if_pos rfl]
      have htailmap : ids.map (valEnv (id :: ids) (b :: v)) =
          ids.map (valEnv ids v) := by
        apply List.map_congr_left
        intro x hx
        have hne : id ≠ x := by
          intro heq
          subst x
          exact hnot hx
        unfold valEnv
        rw [zip_cons_eq, envOf_cons, if_neg hne]
      rw [List.map_cons, hhead, htailmap, ih v htail hlen']

/-- 报告所编码的编号赋值可无损取回，同一编号不会被分配两个不同值。 -/
theorem solve_assignment_roundtrip (rows : List Row) (outs : List OutCon)
    (v : List Bool) (hv : v ∈ solve rows outs) :
    (choiceIds rows).map (valEnv (choiceIds rows) v) = v :=
  valEnv_roundtrip _ _ (choiceIds_nodup rows) ((solve_exact_iff rows outs v).mp hv).1

private theorem nodup_bool_cons_map (b : Bool) (vs : List (List Bool)) (hn : vs.Nodup) :
    (vs.map (fun v => b :: v)).Nodup := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.nodup_cons] at hn
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih hn.2⟩
    intro h
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp h
    have he : u = v := (List.cons.inj heq).2
    exact hn.1 (he ▸ hu)

/-- 完整搜索的各叶不重复，故不是通过重复计数达成指数公式。 -/
theorem enumVals_nodup (n : Nat) : (enumVals n).Nodup := by
  induction n with
  | zero => simp [enumVals]
  | succ n ih =>
    rw [enumVals_succ, List.nodup_append]
    refine ⟨nodup_bool_cons_map true _ ih, nodup_bool_cons_map false _ ih, ?_⟩
    intro a ha b hb
    obtain ⟨va, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨vb, _, rfl⟩ := List.mem_map.mp hb
    intro heq
    cases heq

end SharedAssignments
