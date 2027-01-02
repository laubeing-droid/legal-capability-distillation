import Std

/-!
# ChunkAssembly（B-135）

有限响应由标号 0 … n−1 的字节分片组成；提交方按号声明每片长度并给出总长度上限。
装配器 `assemble` 拒绝越界编号、重复编号、遗漏编号、声明长度与实际内容不符、
以及声明长度总和超上限；全部通过后按编号拼接字节串。

主要结论（顶格具名）：
- `assemble_perm` / `assemble_permR`：校验通过时，任意重排提交给出相同字节串。
- `resplit` / `resplit_assemble`：通过的输出按声明边界切回，恰为按原编号的分片序列。
- `ce_empty_response` / `ce_empty_chunk` / `ce_refs_only`：空响应、空片、
  只有引用和长度而缺内容时不能唯一复原的反例。

字节取值为 `Nat`（不另行限制 0…255，任务拒绝清单未含字节值检查）。
-/

namespace ChunkAssembly

/-- 提交中的一个分片声明：`idx` 为声明编号，`len` 为声明长度，`body` 为实际携带的字节内容。
    刻意不假定 `body.length` 等于 `len`，也不假定提交按编号排序。 -/
structure Decl where
  idx : Nat
  len : Nat
  body : List Nat
  deriving DecidableEq

/-- 拼接分片序列。 -/
def flat : List (List Nat) → List Nat
  | [] => []
  | c :: cs => c ++ flat cs

/-- 全体检查。 -/
def allD (p : Decl → Bool) : List Decl → Bool
  | [] => true
  | d :: ds => p d && allD p ds

/-- 存在检查。 -/
def anyD (p : Decl → Bool) : List Decl → Bool
  | [] => false
  | d :: ds => p d || anyD p ds

/-- 声明长度总和。 -/
def lenSum : List Decl → Nat
  | [] => 0
  | d :: ds => d.len + lenSum ds

/-- 编号两两不同的 Bool 检查（按声明编号判重复）。 -/
def noDupIdx : List Decl → Bool
  | [] => true
  | d :: ds => !(anyD (fun e => e.idx == d.idx) ds) && noDupIdx ds

/-- 编号覆盖检查：0 … n−1 每个编号都出现。 -/
def coverB : Nat → List Decl → Bool
  | 0, _ => true
  | n + 1, ds => coverB n ds && anyD (fun d => d.idx == n) ds

/-- 取编号为 i 的片的内容：首个匹配者；在通过校验的提交里唯一。 -/
def pickBody (i : Nat) : List Decl → List Nat
  | [] => []
  | d :: ds => if d.idx = i then d.body else pickBody i ds

/-- 取编号为 i 的片声明长度：首个匹配者。 -/
def lenAt (i : Nat) : List Decl → Nat
  | [] => 0
  | d :: ds => if d.idx = i then d.len else lenAt i ds

/-- 把编号 k … k+m−1 的片依序拼接。 -/
def concatFrom : Nat → Nat → List Decl → List Nat
  | _, 0, _ => []
  | k, m + 1, ds => pickBody k ds ++ concatFrom (k + 1) m ds

/-- 编号 k … k+m−1 的各片声明长度序列（即声明边界）。 -/
def lensFrom : Nat → Nat → List Decl → List Nat
  | _, 0, _ => []
  | k, m + 1, ds => lenAt k ds :: lensFrom (k + 1) m ds

/-- 编号 k … k+m−1 的各片内容序列（即按原编号的分片）。 -/
def chunksFrom : Nat → Nat → List Decl → List (List Nat)
  | _, 0, _ => []
  | k, m + 1, ds => pickBody k ds :: chunksFrom (k + 1) m ds

/-- 按编号装配的结果。 -/
def concatIdx (n : Nat) (ds : List Decl) : List Nat := concatFrom 0 n ds

/-- 按编号排好的声明长度序列。 -/
def declLens (n : Nat) (ds : List Decl) : List Nat := lensFrom 0 n ds

/-- 把字节串按给定长度序列依次切回。 -/
def cutLens : List Nat → List Nat → List (List Nat)
  | _, [] => []
  | bs, l :: ls => bs.take l :: cutLens (bs.drop l) ls

/-- 编号两两不同的命题版：逐片要求编号不与前面重复。 -/
inductive ND : List Decl → Prop
  | nil : ND []
  | cons (d : Decl) (rest : List Decl) :
      (∀ e ∈ rest, e.idx ≠ d.idx) → ND rest → ND (d :: rest)

/-- 任意重排：由空表、保头延伸、相邻交换和传递组合生成（足以表达一切重排）。 -/
inductive PermR : List Decl → List Decl → Prop
  | nil : PermR [] []
  | skip (d : Decl) (ds ds' : List Decl) : PermR ds ds' → PermR (d :: ds) (d :: ds')
  | swap (a b : Decl) (ds : List Decl) : PermR (a :: b :: ds) (b :: a :: ds)
  | trans {xs ys zs : List Decl} : PermR xs ys → PermR ys zs → PermR xs zs

/-- 装配通过条件（命题版）。 -/
def OK (n cap : Nat) (ds : List Decl) : Prop :=
  (∀ d ∈ ds, d.idx < n) ∧
    ND ds ∧
    (∀ i, i < n → ∃ d ∈ ds, d.idx = i) ∧
    (∀ d ∈ ds, d.body.length = d.len) ∧
    lenSum ds ≤ cap

/-- 装配门禁的 Bool 版：越界、重复、遗漏、长度错、超上限五查。 -/
def okB (n cap : Nat) (ds : List Decl) : Bool :=
  allD (fun d => decide (d.idx < n)) ds &&
    noDupIdx ds &&
    coverB n ds &&
    allD (fun d => decide (d.body.length = d.len)) ds &&
    decide (lenSum ds ≤ cap)

/-- 装配器：门禁全过则按编号拼接，否则拒绝。 -/
def assemble (n cap : Nat) (ds : List Decl) : Option (List Nat) :=
  if okB n cap ds then some (concatIdx n ds) else none

theorem flat_nil : flat [] = [] := rfl

theorem flat_cons (c : List Nat) (cs : List (List Nat)) :
    flat (c :: cs) = c ++ flat cs := rfl

theorem allD_nil (p : Decl → Bool) : allD p [] = true := rfl

theorem allD_cons (p : Decl → Bool) (d : Decl) (ds : List Decl) :
    allD p (d :: ds) = (p d && allD p ds) := rfl

theorem anyD_nil (p : Decl → Bool) : anyD p [] = false := rfl

theorem anyD_cons (p : Decl → Bool) (d : Decl) (ds : List Decl) :
    anyD p (d :: ds) = (p d || anyD p ds) := rfl

theorem lenSum_nil : lenSum [] = 0 := rfl

theorem lenSum_cons (d : Decl) (ds : List Decl) :
    lenSum (d :: ds) = d.len + lenSum ds := rfl

theorem noDupIdx_nil : noDupIdx [] = true := rfl

theorem noDupIdx_cons (d : Decl) (ds : List Decl) :
    noDupIdx (d :: ds) =
      (!(anyD (fun e => e.idx == d.idx) ds) && noDupIdx ds) := rfl

theorem coverB_zero (ds : List Decl) : coverB 0 ds = true := rfl

theorem coverB_succ (n : Nat) (ds : List Decl) :
    coverB (n + 1) ds = (coverB n ds && anyD (fun d => d.idx == n) ds) := rfl

theorem pickBody_nil (i : Nat) : pickBody i [] = [] := rfl

theorem pickBody_cons (i : Nat) (d : Decl) (ds : List Decl) :
    pickBody i (d :: ds) = if d.idx = i then d.body else pickBody i ds := rfl

theorem lenAt_nil (i : Nat) : lenAt i [] = 0 := rfl

theorem lenAt_cons (i : Nat) (d : Decl) (ds : List Decl) :
    lenAt i (d :: ds) = if d.idx = i then d.len else lenAt i ds := rfl

theorem concatFrom_zero (k : Nat) (ds : List Decl) : concatFrom k 0 ds = [] := rfl

theorem concatFrom_succ (k m : Nat) (ds : List Decl) :
    concatFrom k (m + 1) ds = pickBody k ds ++ concatFrom (k + 1) m ds := rfl

theorem lensFrom_zero (k : Nat) (ds : List Decl) : lensFrom k 0 ds = [] := rfl

theorem lensFrom_succ (k m : Nat) (ds : List Decl) :
    lensFrom k (m + 1) ds = lenAt k ds :: lensFrom (k + 1) m ds := rfl

theorem chunksFrom_zero (k : Nat) (ds : List Decl) : chunksFrom k 0 ds = [] := rfl

theorem chunksFrom_succ (k m : Nat) (ds : List Decl) :
    chunksFrom k (m + 1) ds = pickBody k ds :: chunksFrom (k + 1) m ds := rfl

theorem cutLens_nil (bs : List Nat) : cutLens bs [] = [] := rfl

theorem cutLens_cons (bs : List Nat) (l : Nat) (ls : List Nat) :
    cutLens bs (l :: ls) = bs.take l :: cutLens (bs.drop l) ls := rfl

theorem natBeq_refl : ∀ a : Nat, Nat.beq a a = true
  | 0 => rfl
  | a + 1 => natBeq_refl a

theorem natBeq_eq {a b : Nat} : Nat.beq a b = true ↔ a = b := by
  simp

theorem natBeq_false {a b : Nat} : (a == b) = false ↔ a ≠ b := by
  simp

theorem allD_true (p : Decl → Bool) : ∀ ds : List Decl,
    allD p ds = true → ∀ d ∈ ds, p d = true := by
  intro ds
  induction ds with
  | nil => intro _ d hd; cases hd
  | cons e es ih =>
      intro h d hd
      rw [allD_cons, Bool.and_eq_true] at h
      rcases List.mem_cons.mp hd with rfl | hm
      · exact h.1
      · exact ih h.2 d hm

theorem allD_of (p : Decl → Bool) : ∀ ds : List Decl,
    (∀ d ∈ ds, p d = true) → allD p ds = true := by
  intro ds
  induction ds with
  | nil => intro _; rfl
  | cons e es ih =>
      intro h
      rw [allD_cons, Bool.and_eq_true]
      refine ⟨h e (List.mem_cons.mpr (Or.inl rfl)), ?_⟩
      exact ih fun d hd => h d (List.mem_cons.mpr (Or.inr hd))

theorem anyD_true (p : Decl → Bool) : ∀ ds : List Decl,
    anyD p ds = true → ∃ d ∈ ds, p d = true := by
  intro ds
  induction ds with
  | nil => intro h; rw [anyD_nil] at h; exact Bool.noConfusion h
  | cons e es ih =>
      intro h
      rw [anyD_cons, Bool.or_eq_true] at h
      rcases h with h1 | h2
      · exact ⟨e, List.mem_cons.mpr (Or.inl rfl), h1⟩
      · obtain ⟨d, hd, hpd⟩ := ih h2
        exact ⟨d, List.mem_cons.mpr (Or.inr hd), hpd⟩

theorem anyD_of (p : Decl → Bool) : ∀ ds : List Decl,
    (∃ d ∈ ds, p d = true) → anyD p ds = true := by
  intro ds
  induction ds with
  | nil => intro h; obtain ⟨d, hd, _⟩ := h; cases hd
  | cons e es ih =>
      intro h
      obtain ⟨d, hd, hpd⟩ := h
      rw [anyD_cons]
      rcases List.mem_cons.mp hd with rfl | hm
      · rw [hpd]; rfl
      · rw [ih ⟨d, hm, hpd⟩]
        exact Bool.or_true _

theorem anyD_false_of_forall (p : Decl → Bool) : ∀ ds : List Decl,
    (∀ d ∈ ds, p d = false) → anyD p ds = false := by
  intro ds
  induction ds with
  | nil => intro _; rfl
  | cons e es ih =>
      intro h
      rw [anyD_cons, h e (List.mem_cons.mpr (Or.inl rfl))]
      exact ih fun d hd => h d (List.mem_cons.mpr (Or.inr hd))

theorem nd_tail {d : Decl} {rest : List Decl} (h : ND (d :: rest)) : ND rest := by
  cases h with
  | cons _ _ _ hnd => exact hnd

theorem nd_unique : ∀ ds : List Decl, ND ds →
    ∀ d₁ ∈ ds, ∀ d₂ ∈ ds, d₁.idx = d₂.idx → d₁ = d₂ := by
  intro ds
  induction ds with
  | nil => intro _ d₁ hd₁; cases hd₁
  | cons e es ih =>
      intro hnd d₁ hd₁ d₂ hd₂ hidx
      cases hnd with
      | @cons _ _ hmem hnd' =>
          rcases List.mem_cons.mp hd₁ with rfl | h₁
          · rcases List.mem_cons.mp hd₂ with rfl | h₂
            · rfl
            · exact absurd hidx.symm (hmem d₂ h₂)
          · rcases List.mem_cons.mp hd₂ with rfl | h₂
            · exact absurd hidx (hmem d₁ h₁)
            · exact ih hnd' d₁ h₁ d₂ h₂ hidx

theorem noDupIdx_iff : ∀ ds : List Decl, noDupIdx ds = true ↔ ND ds := by
  intro ds
  induction ds with
  | nil => exact ⟨fun _ => ND.nil, fun _ => rfl⟩
  | cons e es ih =>
      constructor
      · intro h
        rw [noDupIdx_cons, Bool.and_eq_true] at h
        have hany : anyD (fun x => x.idx == e.idx) es = false := by
          simpa using h.1
        refine ND.cons e es ?_ (ih.mp h.2)
        intro x hx hidx
        have hxT : anyD (fun y => y.idx == e.idx) es = true :=
          anyD_of _ es ⟨x, hx, by simp [hidx]⟩
        rw [hany] at hxT
        contradiction
      · intro h
        cases h with
        | cons _ _ hmem hnd =>
            rw [noDupIdx_cons, Bool.and_eq_true]
            refine ⟨?_, ih.mpr hnd⟩
            rw [anyD_false_of_forall (fun x => x.idx == e.idx) es
              fun x hx => natBeq_false.mpr (hmem x hx)]
            rfl

theorem coverB_iff : ∀ n : Nat, ∀ ds : List Decl,
    coverB n ds = true ↔ ∀ i, i < n → ∃ d ∈ ds, d.idx = i := by
  intro n
  induction n with
  | zero =>
      intro ds
      exact ⟨fun _ i hi => (Nat.not_lt_zero i).elim hi, fun _ => rfl⟩
  | succ n ih =>
      intro ds
      rw [coverB_succ, Bool.and_eq_true]
      constructor
      · intro h i hi
        by_cases hlt : i < n
        · exact (ih ds).mp h.1 i hlt
        · have hin : i = n := by omega
          obtain ⟨d, hd, hidx⟩ := anyD_true (fun d => d.idx == n) ds h.2
          exact ⟨d, hd, by rw [hin]; exact (beq_iff_eq.mp hidx)⟩
      · intro h
        refine ⟨(ih ds).mpr fun i hi => h i (by omega), ?_⟩
        obtain ⟨d, hd, hidx⟩ := h n (Nat.lt_succ_self n)
        exact anyD_of _ ds ⟨d, hd, by simp [hidx]⟩

theorem okB_iff : ∀ ds : List Decl, ∀ n cap : Nat, okB n cap ds = true ↔ OK n cap ds := by
  intro ds n cap
  constructor
  · intro h
    simp only [okB, Bool.and_eq_true] at h
    obtain ⟨⟨⟨⟨hr, hn⟩, hc⟩, hl⟩, ha⟩ := h
    refine ⟨?_, (noDupIdx_iff ds).mp hn, (coverB_iff n ds).mp hc, ?_, by simpa using ha⟩
    · intro d hd
      simpa using (allD_true _ ds hr d hd)
    · intro d hd
      simpa using (allD_true _ ds hl d hd)
  · intro h
    obtain ⟨hr, hn, hc, hl, ha⟩ := h
    simp only [okB, Bool.and_eq_true]
    exact ⟨⟨⟨⟨allD_of _ ds (fun d hd => by simpa using hr d hd),
      (noDupIdx_iff ds).mpr hn⟩, (coverB_iff n ds).mpr hc⟩,
      allD_of _ ds (fun d hd => by simpa using hl d hd)⟩, by simpa using ha⟩

theorem pickBody_none : ∀ i : Nat, ∀ ds : List Decl,
    (∀ d ∈ ds, d.idx ≠ i) → pickBody i ds = [] := by
  intro i ds
  induction ds with
  | nil => intro _; rfl
  | cons e es ih =>
      intro h
      rw [pickBody_cons, if_neg (h e (List.mem_cons.mpr (Or.inl rfl)))]
      exact ih fun d hd => h d (List.mem_cons.mpr (Or.inr hd))

theorem pickBody_eq : ∀ ds : List Decl, ∀ i : Nat, ∀ d : Decl,
    ND ds → d ∈ ds → d.idx = i → pickBody i ds = d.body := by
  intro ds
  induction ds with
  | nil => intro i d _ hd _; cases hd
  | cons e es ih =>
      intro i d hnd hd hidx
      by_cases heq : e.idx = i
      · rw [pickBody_cons, if_pos heq]
        have hde : e = d := by
          refine nd_unique (e :: es) hnd e (List.mem_cons.mpr (Or.inl rfl)) d ?_
            (heq.trans hidx.symm)
          exact hd
        rw [hde]
      · rw [pickBody_cons, if_neg heq]
        rcases List.mem_cons.mp hd with rfl | hm
        · exact absurd hidx heq
        · exact ih i d (nd_tail hnd) hm hidx

theorem lenAt_none : ∀ i : Nat, ∀ ds : List Decl,
    (∀ d ∈ ds, d.idx ≠ i) → lenAt i ds = 0 := by
  intro i ds
  induction ds with
  | nil => intro _; rfl
  | cons e es ih =>
      intro h
      rw [lenAt_cons, if_neg (h e (List.mem_cons.mpr (Or.inl rfl)))]
      exact ih fun d hd => h d (List.mem_cons.mpr (Or.inr hd))

theorem lenAt_eq : ∀ ds : List Decl, ∀ i : Nat, ∀ d : Decl,
    ND ds → d ∈ ds → d.idx = i → lenAt i ds = d.len := by
  intro ds
  induction ds with
  | nil => intro i d _ hd _; cases hd
  | cons e es ih =>
      intro i d hnd hd hidx
      by_cases heq : e.idx = i
      · rw [lenAt_cons, if_pos heq]
        have hde : e = d := by
          refine nd_unique (e :: es) hnd e (List.mem_cons.mpr (Or.inl rfl)) d ?_
            (heq.trans hidx.symm)
          exact hd
        rw [hde]
      · rw [lenAt_cons, if_neg heq]
        rcases List.mem_cons.mp hd with rfl | hm
        · exact absurd hidx heq
        · exact ih i d (nd_tail hnd) hm hidx

/-- 编号 i 处"内容长度 = 声明长度"的桥：长度检查在装配上的作用。 -/
theorem len_link (n cap : Nat) (ds : List Decl) (hOK : OK n cap ds) :
    ∀ i, i < n → (pickBody i ds).length = lenAt i ds := by
  intro i hi
  obtain ⟨d, hd, hidx⟩ := hOK.2.2.1 i hi
  rw [pickBody_eq ds i d hOK.2.1 hd hidx, lenAt_eq ds i d hOK.2.1 hd hidx,
    hOK.2.2.2.1 d hd]

theorem take_len_eq : ∀ bs : List Nat, bs.take bs.length = bs := by
  intro bs
  exact List.take_length

theorem take_append_len : ∀ bs cs : List Nat, (bs ++ cs).take bs.length = bs := by
  intro bs cs
  exact List.take_append_length

theorem drop_append_len : ∀ bs cs : List Nat, (bs ++ cs).drop bs.length = cs := by
  intro bs cs
  exact List.drop_append_length

theorem concatFrom_eq : ∀ ds ds' : List Decl, ∀ k m : Nat,
    (∀ j, k ≤ j → j < k + m → pickBody j ds = pickBody j ds') →
    concatFrom k m ds = concatFrom k m ds' := by
  intro ds ds' k m
  induction m generalizing k with
  | zero => intro _; rfl
  | succ m ih =>
      intro h
      rw [concatFrom_succ, concatFrom_succ,
        h k (Nat.le_refl k) (by omega),
        ih (k + 1) fun j hj _ => h j (by omega) (by omega)]

theorem concatFrom_flatten : ∀ (ds : List Decl) (k m : Nat),
    concatFrom k m ds = flat (chunksFrom k m ds) := by
  intro ds k m
  induction m generalizing k with
  | zero => rw [concatFrom_zero, chunksFrom_zero, flat_nil]
  | succ m ih => rw [concatFrom_succ, chunksFrom_succ, flat_cons, ih (k + 1)]

/-- 成功后按编号拼接 = 各原编号分片依次相连。 -/
theorem concatIdx_flatten (n : Nat) (ds : List Decl) :
    concatIdx n ds = flat (chunksFrom 0 n ds) :=
  concatFrom_flatten ds 0 n

/-- 切回主引理：在长度对齐前提下，按声明边界切回逐段复原原编号分片。 -/
theorem resplit_go (ds : List Decl) (n cap : Nat) (hOK : OK n cap ds) :
    ∀ k m, k + m ≤ n →
      cutLens (concatFrom k m ds) (lensFrom k m ds) = chunksFrom k m ds := by
  intro k m
  induction m generalizing k with
  | zero =>
      intro _
      rfl
  | succ m ih =>
      intro hkm
      have hkn : k < n := by omega
      have hlen := len_link n cap ds hOK k hkn
      rw [concatFrom_succ, lensFrom_succ, chunksFrom_succ, cutLens_cons,
        ← hlen, take_append_len, drop_append_len,
        ih (k + 1) (by omega)]

/-- 主定理（重切）：每个通过的输出按声明边界切回，恰为按原编号的分片序列。 -/
theorem resplit (n cap : Nat) (ds : List Decl) (hOK : OK n cap ds) :
    cutLens (concatIdx n ds) (declLens n ds) = chunksFrom 0 n ds :=
  resplit_go ds n cap hOK 0 n (by omega)

/-- 接口特征化：装配通过 ⇔ 校验成立且输出为按编号拼接。 -/
theorem assemble_pass_iff (n cap : Nat) (ds : List Decl) (bs : List Nat) :
    assemble n cap ds = some bs ↔ OK n cap ds ∧ bs = concatIdx n ds := by
  simp only [assemble]
  by_cases h : okB n cap ds = true
  · rw [if_pos h]
    have hOK := (okB_iff ds n cap).mp h
    constructor
    · intro hcon
      injection hcon with hbs
      exact ⟨hOK, hbs.symm⟩
    · intro hp
      rw [hp.2]
  · rw [if_neg h]
    constructor
    · intro hcon
      cases hcon
    · intro hp
      exact absurd ((okB_iff ds n cap).mpr hp.1) h

/-- 拒绝越界编号。 -/
theorem reject_out_of_range (n cap : Nat) (ds : List Decl) (d : Decl)
    (hd : d ∈ ds) (hb : n ≤ d.idx) : assemble n cap ds = none := by
  simp only [assemble]
  by_cases h : okB n cap ds = true
  · rw [if_pos h]
    have hOK := (okB_iff ds n cap).mp h
    have hlt := hOK.1 d hd
    exact absurd hlt (by omega)
  · rw [if_neg h]

/-- 拒绝重复编号。 -/
theorem reject_duplicate (n cap : Nat) (ds : List Decl) (d e : Decl)
    (hd : d ∈ ds) (he : e ∈ ds) (hidx : d.idx = e.idx) (hne : d ≠ e) :
    assemble n cap ds = none := by
  simp only [assemble]
  by_cases h : okB n cap ds = true
  · rw [if_pos h]
    have hOK := (okB_iff ds n cap).mp h
    exact absurd (nd_unique ds hOK.2.1 d hd e he hidx) hne
  · rw [if_neg h]

/-- 拒绝遗漏编号。 -/
theorem reject_missing (n cap : Nat) (ds : List Decl) (i : Nat)
    (hi : i < n) (hm : ∀ d ∈ ds, d.idx ≠ i) : assemble n cap ds = none := by
  simp only [assemble]
  by_cases h : okB n cap ds = true
  · rw [if_pos h]
    have hOK := (okB_iff ds n cap).mp h
    obtain ⟨d, hd, hidx⟩ := hOK.2.2.1 i hi
    exact absurd hidx (hm d hd)
  · rw [if_neg h]

/-- 拒绝长度错（声明长度 ≠ 实际内容长度）。 -/
theorem reject_wrong_length (n cap : Nat) (ds : List Decl) (d : Decl)
    (hd : d ∈ ds) (hl : d.body.length ≠ d.len) : assemble n cap ds = none := by
  simp only [assemble]
  by_cases h : okB n cap ds = true
  · rw [if_pos h]
    have hOK := (okB_iff ds n cap).mp h
    exact absurd (hOK.2.2.2.1 d hd) hl
  · rw [if_neg h]

/-- 拒绝超上限。 -/
theorem reject_over_cap (n cap : Nat) (ds : List Decl) (hc : cap < lenSum ds) :
    assemble n cap ds = none := by
  simp only [assemble]
  by_cases h : okB n cap ds = true
  · rw [if_pos h]
    have hOK := (okB_iff ds n cap).mp h
    have hle := hOK.2.2.2.2
    exact absurd hle (by omega)
  · rw [if_neg h]

theorem permR_mem : ∀ {ds ds' : List Decl}, PermR ds ds' → ∀ x, x ∈ ds ↔ x ∈ ds' := by
  intro ds ds' hp
  induction hp with
  | nil => intro x; simp
  | skip d ds ds' hp ih =>
      intro x
      simp only [List.mem_cons, ih x]
  | swap a b ds =>
      intro x
      simp [List.mem_cons, or_left_comm]
  | trans p q ih1 ih2 => intro x; exact (ih1 x).trans (ih2 x)

theorem permR_nd : ∀ {ds ds' : List Decl}, PermR ds ds' → ND ds → ND ds' := by
  intro ds ds' hp
  induction hp with
  | nil => intro h; exact h
  | skip d ds ds' hp ih =>
      intro h
      cases h with
      | @cons _ _ hmem hnd =>
          refine ND.cons d ds' ?_ (ih hnd)
          intro e he hidx
          exact hmem e ((permR_mem hp e).mpr he) hidx
  | swap a b ds =>
      intro h
      cases h with
      | @cons _ _ hmemA hndB =>
          cases hndB with
          | @cons _ _ hmemB hnd' =>
              refine ND.cons b (a :: ds) ?_ (ND.cons a ds ?_ hnd')
              · intro e he
                rcases List.mem_cons.mp he with rfl | he1
                · exact (hmemA b (List.mem_cons.mpr (Or.inl rfl))).symm
                · exact hmemB e he1
              · intro e he1
                exact hmemA e (List.mem_cons.mpr (Or.inr he1))
  | trans p q ih1 ih2 => intro h; exact ih2 (ih1 h)

theorem permR_lenSum : ∀ {ds ds' : List Decl}, PermR ds ds' → lenSum ds = lenSum ds' := by
  intro ds ds' hp
  induction hp with
  | nil => rfl
  | skip d ds ds' hp ih => rw [lenSum_cons, lenSum_cons, ih]
  | swap a b ds => simp only [lenSum_cons]; omega
  | trans p q ih1 ih2 => exact ih1.trans ih2

theorem ok_permR (n cap : Nat) (ds : List Decl) (hOK : OK n cap ds) {ds' : List Decl}
    (hp : PermR ds ds') : OK n cap ds' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := hOK
  refine ⟨?_, permR_nd hp h2, ?_, ?_, ?_⟩
  · intro d hd
    exact h1 d ((permR_mem hp d).mpr hd)
  · intro i hi
    obtain ⟨d, hd, hidx⟩ := h3 i hi
    exact ⟨d, (permR_mem hp d).mp hd, hidx⟩
  · intro d hd
    exact h4 d ((permR_mem hp d).mpr hd)
  · rw [← permR_lenSum hp]
    exact h5

/-- 主定理（重排不变）：同一编号集合、双方都通过校验时，装配结果与提交顺序无关。 -/
theorem assemble_perm {n cap : Nat} {ds ds' : List Decl}
    (hOK : OK n cap ds) (hOK' : OK n cap ds') (hmem : ∀ d, d ∈ ds ↔ d ∈ ds') :
    assemble n cap ds' = assemble n cap ds := by
  have hgate' : okB n cap ds' = true := (okB_iff ds' n cap).mpr hOK'
  have hgate : okB n cap ds = true := (okB_iff ds n cap).mpr hOK
  have hpt : ∀ j, j < n → pickBody j ds = pickBody j ds' := by
    intro j hj
    obtain ⟨d, hd, hidx⟩ := hOK.2.2.1 j hj
    have hd' : d ∈ ds' := (hmem d).mp hd
    rw [pickBody_eq ds j d hOK.2.1 hd hidx, pickBody_eq ds' j d hOK'.2.1 hd' hidx]
  have hcc : concatIdx n ds = concatIdx n ds' :=
    concatFrom_eq ds ds' 0 n fun j _ hj => hpt j (by omega)
  simp only [assemble]
  rw [if_pos hgate', if_pos hgate, hcc]

/-- 主定理（任意重排）：校验通过时，任何重排（空表/保头/相邻交换/传递组合生成）给出相同字节串。 -/
theorem assemble_permR (n cap : Nat) (ds ds' : List Decl)
    (hOK : OK n cap ds) (hp : PermR ds ds') :
    assemble n cap ds' = assemble n cap ds :=
  assemble_perm hOK (ok_permR n cap ds hOK hp) (permR_mem hp)

/-- 主定理（装配版重切）：通过的输出按声明边界切回，恰为按原编号的分片。 -/
theorem resplit_assemble (n cap : Nat) (ds : List Decl) (bs : List Nat)
    (hp : assemble n cap ds = some bs) :
    cutLens bs (declLens n ds) = chunksFrom 0 n ds := by
  obtain ⟨hOK, hbs⟩ := (assemble_pass_iff n cap ds bs).mp hp
  rw [hbs]
  exact resplit n cap ds hOK

/-- 反例（空响应）：空响应与"两个空片"响应都通过各自校验，装配同为 `some []`，
    因此仅凭字节串不能唯一复原响应结构。 -/
theorem ce_empty_response :
    assemble 0 0 ([] : List Decl) = some [] ∧
    assemble 2 0 [⟨0, 0, []⟩, ⟨1, 0, []⟩] = some [] ∧
    ([] : List Decl) ≠ [⟨0, 0, []⟩, ⟨1, 0, []⟩] ∧ 0 ≠ 2 := by
  decide

/-- 反例（空片）：长度 1 的单片响应，与"同内容长度 1 的片再加一个空片"的响应
    都通过各自校验，装配同为 `some [5]`；空片使边界切分不唯一。 -/
theorem ce_empty_chunk :
    assemble 1 1 [⟨0, 1, [5]⟩] = some [5] ∧
    assemble 2 1 [⟨0, 1, [5]⟩, ⟨1, 0, []⟩] = some [5] ∧
    ([⟨0, 1, [5]⟩] : List Decl) ≠ [⟨0, 1, [5]⟩, ⟨1, 0, []⟩] ∧ 1 ≠ 2 := by
  decide

/-- 反例（只有引用和长度、缺内容）：同编号同声明长度的两个声明可携带不同正文，
    各自校验通过且装配结果不同 —— 仅凭编号与声明长度不能唯一复原字节串。 -/
theorem ce_refs_only :
    (⟨0, 1, [5]⟩ : Decl).idx = (⟨0, 1, [7]⟩ : Decl).idx ∧
    (⟨0, 1, [5]⟩ : Decl).len = (⟨0, 1, [7]⟩ : Decl).len ∧
    assemble 1 1 [⟨0, 1, [5]⟩] = some [5] ∧
    assemble 1 1 [⟨0, 1, [7]⟩] = some [7] ∧
    ([5] : List Nat) ≠ [7] := by
  decide

/-!
适用条件（简）：
- 字节建模为 `Nat` 值，不检查 0…255；拒绝清单限于越界/重复/遗漏/长度错/超上限五项。
- `OK`/`okB` 为同一门禁的命题版与 Bool 版（`okB_iff` 互译）；`assemble` 以 `okB` 为门禁。
- `PermR` 由空表、保头延伸、相邻交换及传递组合生成，足以表达一切有限重排；
  `assemble_perm` 更一般：只要双方都通过校验且成员（按声明整体）一一对应即可。
- `cutLens` 对长于声明总长的尾串截断忽略；在 `OK` 下装配长度恰为声明总长，故不触发。
- 未证项：无（文件内全部 `theorem` 均已证明，未引入证明占位或新公理）。
-/

theorem permR_of_listPerm {xs ys : List Decl} (hp : xs.Perm ys) : PermR xs ys := by
  induction hp with
  | nil => exact PermR.nil
  | cons x h ih => exact PermR.skip x _ _ ih
  | swap x y l => exact PermR.swap y x l
  | trans h1 h2 ih1 ih2 => exact PermR.trans ih1 ih2

theorem assemble_listPerm (n cap : Nat) (ds ds' : List Decl)
    (hOK : OK n cap ds) (hp : ds.Perm ds') :
    assemble n cap ds' = assemble n cap ds :=
  assemble_permR n cap ds ds' hOK (permR_of_listPerm hp)

end ChunkAssembly
