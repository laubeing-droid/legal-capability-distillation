import Std

/-!
IncompatibleAlternatives —— 有限取值下的逐值判别与举证责任处置。

给定有限取值、显式对称互斥表、带等级的支持/直接反对证据与逐值举证责任处置表。
逐值判别保留三类事实证据：正证（pos）、反证（con）、支持互斥替代项的来源（cross）；
按最高有效等级比较，等强相反见解留冲突，两侧皆空留未知。

主要结论：
1. 调整「未知」时的责任处置不会增添/改变原事实证据
   （factsOf_setDisp、adjudicate_setDisp、resolve_status_setDisp、
   dispositionKeepsStatus、dispositionNoExtraEvidence、resolve_annotationOnlyIfUnknown）；
2. 互不排斥的异值不构成反证
   （mem_crossAux_iff、mem_cross_iff、crossAux_setPro、factsOf_setPro、
   adjudicate_setPro_ne、nonExclusiveDiffNotContra）；
3. 两个误判反例：把未证视作否定（unprovenAsNegatedMisjudges），
   把所有异值设为排斥（allExclusiveMisjudges）。
-/

namespace IncompatibleAlternatives

/-! 证据原语 -/

/-- 带等级的证据条目：`level` 为有效等级（约定取正数，0 视为无证据），`source` 标记来源。 -/
structure Ev where
  level : Nat
  source : Nat
deriving DecidableEq

/-- 单个取值的直接证据：正面支持与直接反对。 -/
structure DirectEv where
  pro : List Ev
  con : List Ev

/-- 「未知」时的举证责任处置。 -/
inductive Disp where
  | reject       -- 未证按不成立处理（举证责任在主张方）
  | presumeTrue  -- 未证按成立处理（举证责任转由反对方）
deriving DecidableEq

/-- 逐值判别保留的三类事实证据。 -/
structure Facts where
  pos : List Ev
  con : List Ev
  cross : List Ev

/-- 判别状态。 -/
inductive Status where
  | affirmed | negated | conflict | unknown
deriving DecidableEq

/-- 一侧证据的最高有效等级；空侧记 0。 -/
def maxLevel : List Ev → Nat
  | [] => 0
  | e :: es => max e.level (maxLevel es)

theorem maxLevel_nil : maxLevel [] = 0 := rfl

theorem maxLevel_cons (e : Ev) (es : List Ev) :
    maxLevel (e :: es) = max e.level (maxLevel es) := rfl

/-! 判别模型 -/

/-- 有限取值上的判别模型：互斥表显式给出、对称且不自斥；
    每个取值带直接证据与「未知」时的举证责任处置。 -/
structure Model (α : Type) where
  vals : List α
  incomp : α → α → Bool
  sym : ∀ x y, incomp x y = incomp y x
  irrefl : ∀ x, incomp x x = false
  evidence : α → DirectEv
  disp : α → Disp

/-- 只调整整张举证责任处置表，其余一切不动。 -/
def Model.setDisp (m : Model α) (d : α → Disp) : Model α :=
  { m with disp := d }

/-- 只改取值 `w` 的正面支持（直接反对保持不变），其余证据不动。 -/
def Model.setPro (m : Model α) [DecidableEq α] (w : α) (s : List Ev) : Model α :=
  { m with
    evidence := fun x =>
      if x = w then { pro := s, con := (m.evidence x).con } else m.evidence x }

theorem setPro_pro_ne (m : Model α) [DecidableEq α] (w v : α) (hvw : v ≠ w) (s : List Ev) :
    ((m.setPro w s).evidence v).pro = (m.evidence v).pro := by
  by_cases h : v = w
  · exact absurd h hvw
  · simp [Model.setPro, h]

theorem setPro_con_ne (m : Model α) [DecidableEq α] (w v : α) (hvw : v ≠ w) (s : List Ev) :
    ((m.setPro w s).evidence v).con = (m.evidence v).con := by
  by_cases h : v = w
  · exact absurd h hvw
  · simp [Model.setPro, h]

/-! 逐值判别 -/

/-- 沿取值清单收集「支持互斥替代项的来源」。 -/
def crossAux (m : Model α) (v : α) : List α → List Ev
  | [] => []
  | w :: ws =>
    if m.incomp v w then (m.evidence w).pro ++ crossAux m v ws
    else crossAux m v ws

theorem crossAux_nil (m : Model α) (v : α) : crossAux m v [] = [] := rfl

theorem crossAux_cons (m : Model α) (v : α) (w : α) (ws : List α) :
    crossAux m v (w :: ws)
      = if m.incomp v w then (m.evidence w).pro ++ crossAux m v ws
        else crossAux m v ws := rfl

/-- 逐值保留：正证、反证、互斥替代项的支持来源。 -/
def factsOf (m : Model α) (v : α) : Facts :=
  { pos := (m.evidence v).pro
    con := (m.evidence v).con
    cross := crossAux m v m.vals }

/-- 按最高有效等级比较：两侧皆空留未知；正证占优判成立；
    反证占优判否定；等强相反见解留冲突。 -/
def statusOf (f : Facts) : Status :=
  if maxLevel f.pos = 0 ∧ maxLevel (f.con ++ f.cross) = 0 then Status.unknown
  else if maxLevel f.pos > maxLevel (f.con ++ f.cross) then Status.affirmed
  else if maxLevel (f.con ++ f.cross) > maxLevel f.pos then Status.negated
  else Status.conflict

theorem unknown_of_quiet (f : Facts)
    (h : maxLevel f.pos = 0 ∧ maxLevel (f.con ++ f.cross) = 0) :
    statusOf f = Status.unknown := by
  simp [statusOf, h]

theorem unknown_of_emptySides (f : Facts) (h1 : f.pos = []) (h2 : f.con ++ f.cross = []) :
    statusOf f = Status.unknown := by
  simp [statusOf, h1, h2, maxLevel]

theorem affirmed_of_dom (f : Facts)
    (h : maxLevel f.pos > maxLevel (f.con ++ f.cross)) :
    statusOf f = Status.affirmed := by
  have h1 : ¬(maxLevel f.pos = 0 ∧ maxLevel (f.con ++ f.cross) = 0) := by
    intro hc
    cases hc with
    | intro e1 e2 =>
      rw [e1, e2] at h
      omega
  simp [statusOf, h1, h]

theorem negated_of_dom (f : Facts)
    (h : maxLevel (f.con ++ f.cross) > maxLevel f.pos) :
    statusOf f = Status.negated := by
  have h1 : ¬(maxLevel f.pos = 0 ∧ maxLevel (f.con ++ f.cross) = 0) := by
    intro hc
    cases hc with
    | intro e1 e2 =>
      rw [e1, e2] at h
      omega
  have h2 : ¬(maxLevel f.pos > maxLevel (f.con ++ f.cross)) := by omega
  simp [statusOf, h1, h2, h]

theorem conflict_of_tie (f : Facts)
    (h1 : ¬(maxLevel f.pos = 0 ∧ maxLevel (f.con ++ f.cross) = 0))
    (h2 : ¬(maxLevel f.pos > maxLevel (f.con ++ f.cross)))
    (h3 : ¬(maxLevel (f.con ++ f.cross) > maxLevel f.pos)) :
    statusOf f = Status.conflict := by
  simp [statusOf, h1, h2, h3]

theorem negated_implies (f : Facts) (h : statusOf f = Status.negated) :
    ¬(maxLevel f.pos = 0 ∧ maxLevel (f.con ++ f.cross) = 0)
      ∧ maxLevel (f.con ++ f.cross) > maxLevel f.pos := by
  by_cases h1 : maxLevel f.pos = 0 ∧ maxLevel (f.con ++ f.cross) = 0
  · simp [statusOf, h1] at h
  · by_cases h2 : maxLevel f.pos > maxLevel (f.con ++ f.cross)
    · simp [statusOf, h1, h2] at h
    · by_cases h3 : maxLevel (f.con ++ f.cross) > maxLevel f.pos
      · exact ⟨h1, h3⟩
      · simp [statusOf, h1, h2, h3] at h

/-- 逐值判别入口。 -/
def adjudicate (m : Model α) (v : α) : Status :=
  statusOf (factsOf m v)

/-- 「两侧皆空留未知」的精确刻画。 -/
theorem adjudicate_unknown_iff (m : Model α) (v : α) :
    adjudicate m v = Status.unknown
      ↔ maxLevel (factsOf m v).pos = 0
        ∧ maxLevel ((factsOf m v).con ++ (factsOf m v).cross) = 0 := by
  constructor
  · intro h
    simp only [adjudicate] at h
    by_cases h1 : maxLevel (factsOf m v).pos = 0
        ∧ maxLevel ((factsOf m v).con ++ (factsOf m v).cross) = 0
    · exact h1
    · by_cases h2 : maxLevel (factsOf m v).pos
          > maxLevel ((factsOf m v).con ++ (factsOf m v).cross)
      · simp [statusOf, h1, h2] at h
      · by_cases h3 : maxLevel ((factsOf m v).con ++ (factsOf m v).cross)
            > maxLevel (factsOf m v).pos
        · simp [statusOf, h1, h2, h3] at h
        · simp [statusOf, h1, h2, h3] at h
  · intro h1
    simp only [adjudicate]
    exact unknown_of_quiet _ h1

/-- `cross` 侧来源的精确刻画：恰为互斥替代项的支持来源。 -/
theorem mem_crossAux_iff (m : Model α) (v : α) :
    ∀ xs : List α, ∀ e : Ev,
      e ∈ crossAux m v xs ↔ ∃ w, e ∈ (m.evidence w).pro ∧ w ∈ xs ∧ m.incomp v w = true := by
  intro xs
  induction xs with
  | nil =>
    intro e
    constructor
    · intro hmem
      simp [crossAux_nil] at hmem
    · intro hex
      cases hex with
      | intro w hw =>
        cases hw with
        | intro _he hrest =>
          cases hrest with
          | intro hwIn _hc =>
            simp at hwIn
  | cons x xs ih =>
    intro e
    rw [crossAux_cons]
    by_cases h : m.incomp v x = true
    · rw [if_pos h]
      constructor
      · intro hmem
        cases List.mem_append.mp hmem with
        | inl h1 =>
          exact ⟨x, h1, List.mem_cons.mpr (Or.inl rfl), h⟩
        | inr h2 =>
          cases (ih e).mp h2 with
          | intro w hw' =>
            cases hw' with
            | intro he hrest =>
              cases hrest with
              | intro hwIn hc =>
                exact ⟨w, he, List.mem_cons.mpr (Or.inr hwIn), hc⟩
      · intro hex
        cases hex with
        | intro w hw =>
          cases hw with
          | intro he hrest =>
            cases hrest with
            | intro hwIn hc =>
              cases List.mem_cons.mp hwIn with
              | inl hxe =>
                subst hxe
                exact List.mem_append.mpr (Or.inl he)
              | inr hwIn' =>
                exact List.mem_append.mpr (Or.inr ((ih e).mpr ⟨w, he, hwIn', hc⟩))
    · rw [if_neg h]
      constructor
      · intro hmem
        cases (ih e).mp hmem with
        | intro w hw =>
          cases hw with
          | intro he hrest =>
            cases hrest with
            | intro hwIn hc =>
              exact ⟨w, he, List.mem_cons.mpr (Or.inr hwIn), hc⟩
      · intro hex
        cases hex with
        | intro w hw =>
          cases hw with
          | intro he hrest =>
            cases hrest with
            | intro hwIn hc =>
              cases List.mem_cons.mp hwIn with
              | inl hxe =>
                rw [hxe] at hc
                exact absurd hc h
              | inr hwIn' =>
                exact (ih e).mpr ⟨w, he, hwIn', hc⟩

theorem mem_cross_iff (m : Model α) (v : α) (e : Ev) :
    e ∈ (factsOf m v).cross
      ↔ ∃ w, e ∈ (m.evidence w).pro ∧ w ∈ m.vals ∧ m.incomp v w = true :=
  mem_crossAux_iff m v m.vals e

/-! 责任处置只在「未知」处起作用 -/

theorem factsOf_setDisp (m : Model α) (d : α → Disp) (v : α) :
    factsOf (m.setDisp d) v = factsOf m v := by
  have hcross : ∀ xs : List α, crossAux (m.setDisp d) v xs = crossAux m v xs := by
    intro xs
    induction xs with
    | nil => rfl
    | cons w ws ih =>
      simp only [crossAux_cons]
      have hi : (m.setDisp d).incomp v w = m.incomp v w := rfl
      have he : ((m.setDisp d).evidence w).pro = (m.evidence w).pro := rfl
      rw [hi, he, ih]
  change Facts.mk (m.evidence v).pro (m.evidence v).con (crossAux (m.setDisp d) v m.vals) =
    Facts.mk (m.evidence v).pro (m.evidence v).con (crossAux m v m.vals)
  rw [hcross]

theorem adjudicate_setDisp (m : Model α) (d : α → Disp) (v : α) :
    adjudicate (m.setDisp d) v = adjudicate m v := by
  simp [adjudicate, factsOf_setDisp]

/-- 最终输出：事实状态 + 仅在未知时附上的责任处置标注。 -/
def resolve (m : Model α) (v : α) : Status × Option Disp :=
  match statusOf (factsOf m v) with
  | Status.affirmed => (Status.affirmed, none)
  | Status.negated => (Status.negated, none)
  | Status.conflict => (Status.conflict, none)
  | Status.unknown => (Status.unknown, some (m.disp v))

theorem resolve_status_setDisp (m : Model α) (d : α → Disp) (v : α) :
    (resolve (m.setDisp d) v).1 = adjudicate m v := by
  cases hs : statusOf (factsOf m v) <;>
    simp [resolve, factsOf_setDisp, adjudicate, hs]

/-- 主结论：任意调整「未知」时的责任处置，事实认定不变。 -/
theorem dispositionKeepsStatus (m : Model α) (d1 d2 : α → Disp) (v : α) :
    (resolve (m.setDisp d1) v).1 = (resolve (m.setDisp d2) v).1 := by
  rw [resolve_status_setDisp m d1 v, resolve_status_setDisp m d2 v]

/-- 主结论：责任处置不会增添原事实证据，证据三联只由证据基决定。 -/
theorem dispositionNoExtraEvidence (m : Model α) (d1 d2 : α → Disp) (v : α) :
    factsOf (m.setDisp d1) v = factsOf m v
      ∧ factsOf (m.setDisp d2) v = factsOf m v :=
  ⟨factsOf_setDisp m d1 v, factsOf_setDisp m d2 v⟩

/-- 责任处置标注只在「未知」处出现。 -/
theorem resolve_annotationOnlyIfUnknown (m : Model α) (d : α → Disp) (v : α) :
    (resolve (m.setDisp d) v).2 = none ∨ statusOf (factsOf m v) = Status.unknown := by
  cases hs : statusOf (factsOf m v) <;>
    simp [resolve, factsOf_setDisp, hs]

/-! 互不排斥的异值不构成反证 -/

theorem crossAux_setPro (m : Model α) [DecidableEq α] (v w : α) (s : List Ev)
    (hni : m.incomp v w = false) :
    ∀ xs : List α, crossAux (m.setPro w s) v xs = crossAux m v xs := by
  intro xs
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hinc : (m.setPro w s).incomp = m.incomp := rfl
    by_cases h : m.incomp v x = true
    · have hxw : x ≠ w := by
        intro hxe
        rw [hxe] at h
        rw [hni] at h
        simp at h
      rw [crossAux_cons, crossAux_cons, hinc, if_pos h]
      rw [setPro_pro_ne m w x hxw s, ih]
      simp [h]
    · rw [crossAux_cons, crossAux_cons, hinc, if_neg h, if_neg h, ih]

theorem factsOf_setPro (m : Model α) [DecidableEq α] (v w : α) (hvw : v ≠ w)
    (hni : m.incomp v w = false) (s : List Ev) :
    factsOf (m.setPro w s) v = factsOf m v := by
  have h1 : ((m.setPro w s).evidence v).pro = (m.evidence v).pro :=
    setPro_pro_ne m w v hvw s
  have h2 : ((m.setPro w s).evidence v).con = (m.evidence v).con :=
    setPro_con_ne m w v hvw s
  have h3 : crossAux (m.setPro w s) v m.vals = crossAux m v m.vals :=
    crossAux_setPro m v w s hni m.vals
  have hvals : (m.setPro w s).vals = m.vals := rfl
  simp only [factsOf, h1, h2, hvals, h3]

theorem adjudicate_setPro_ne (m : Model α) [DecidableEq α] (v w : α) (hvw : v ≠ w)
    (hni : m.incomp v w = false) (s : List Ev) :
    adjudicate (m.setPro w s) v = adjudicate m v := by
  unfold adjudicate
  rw [factsOf_setPro m v w hvw hni s]

/-- 主结论：对与 `v` 不同且不互斥的 `w`，无论 `w` 的支持证据如何增删，
    `v` 的事实证据与判别都毫不变动——互不排斥的异值不构成反证。 -/
theorem nonExclusiveDiffNotContra (m : Model α) [DecidableEq α] (v w : α) (hvw : v ≠ w)
    (hni : m.incomp v w = false) (s : List Ev) :
    factsOf (m.setPro w s) v = factsOf m v
      ∧ adjudicate (m.setPro w s) v = adjudicate m v :=
  ⟨factsOf_setPro m v w hvw hni s, adjudicate_setPro_ne m v w hvw hni s⟩

/-! 错误处置与错误互斥表的误判 -/

/-- 错误实现：把「未证」直接改判为「否定」。 -/
def resolveAsNegation (m : Model α) (v : α) : Status :=
  match statusOf (factsOf m v) with
  | Status.affirmed => Status.affirmed
  | Status.negated => Status.negated
  | Status.conflict => Status.conflict
  | Status.unknown => Status.negated

/-- 事实层面的否定必须确有占优的反证：正证最高等级低于反证最高等级且反证侧非空。 -/
theorem negatedNeedsCounterEvidence (m : Model α) (v : α)
    (h : adjudicate m v = Status.negated) :
    ¬(maxLevel (factsOf m v).pos = 0
        ∧ maxLevel ((factsOf m v).con ++ (factsOf m v).cross) = 0)
      ∧ maxLevel ((factsOf m v).con ++ (factsOf m v).cross) > maxLevel (factsOf m v).pos := by
  simp only [adjudicate] at h
  exact negated_implies (factsOf m v) h

/-! 具体三值示例 -/

/-- 三个取值。 -/
inductive Tri where
  | a | b | c
deriving DecidableEq

/-- 互斥表。`allPairs = false`：仅 a⊥b；`allPairs = true`：任意两个不同取值都互斥（错误表）。 -/
def pairTable (allPairs : Bool) : Tri → Tri → Bool
  | Tri.a, Tri.b => true
  | Tri.b, Tri.a => true
  | Tri.a, Tri.a => false
  | Tri.b, Tri.b => false
  | Tri.c, Tri.c => false
  | Tri.a, Tri.c => allPairs
  | Tri.c, Tri.a => allPairs
  | Tri.b, Tri.c => allPairs
  | Tri.c, Tri.b => allPairs

theorem pairTable_sym (allPairs : Bool) (x y : Tri) :
    pairTable allPairs x y = pairTable allPairs y x := by
  cases x <;> cases y <;> simp [pairTable]

theorem pairTable_irrefl (allPairs : Bool) (x : Tri) :
    pairTable allPairs x x = false := by
  cases x <;> simp [pairTable]

/-- 单条来源 `src`、等级 `lv` 的证据。 -/
def evFor (lv src : Nat) : List Ev := [{ level := lv, source := src }]

def baseEvidence : Tri → DirectEv :=
  fun x =>
    match x with
    | Tri.a => { pro := evFor 2 1, con := [] }
    | Tri.b => { pro := [], con := [] }
    | Tri.c => { pro := evFor 3 2, con := [] }

def quietEvidence : Tri → DirectEv :=
  fun _ => { pro := [], con := [] }

/-- 正确表：a⊥b，c 与谁都互不排斥；证据：a 有等级 2 支持，c 有等级 3 支持，b 无证据。 -/
def baseModel : Model Tri where
  vals := [Tri.a, Tri.b, Tri.c]
  incomp := pairTable false
  sym := pairTable_sym false
  irrefl := pairTable_irrefl false
  evidence := baseEvidence
  disp := fun _ => Disp.reject

/-- 错误表：所有不同取值两两互斥（证据与处置不变）。 -/
def wideModel : Model Tri where
  vals := [Tri.a, Tri.b, Tri.c]
  incomp := pairTable true
  sym := pairTable_sym true
  irrefl := pairTable_irrefl true
  evidence := baseEvidence
  disp := fun _ => Disp.reject

/-- 全体取值皆无任何证据。 -/
def quietModel : Model Tri := { baseModel with evidence := quietEvidence }

/-- 误判一：把「未证」视作否定。c 三侧证据全空，事实状态为未知（且确非否定），
    `resolveAsNegation` 却给出否定——凭空制造了没有任何反证支撑的否定。 -/
theorem unprovenAsNegatedMisjudges :
    adjudicate quietModel Tri.c = Status.unknown
      ∧ resolveAsNegation quietModel Tri.c = Status.negated
      ∧ (factsOf quietModel Tri.c).pos = []
      ∧ (factsOf quietModel Tri.c).con = []
      ∧ (factsOf quietModel Tri.c).cross = []
      ∧ ¬(adjudicate quietModel Tri.c = Status.negated) := by
  decide

/-- 误判二：把所有异值设为排斥。同一份证据，正确表下 a 因等级 2 支持成立；
    错表却把「支持 c 的来源」（等级 3，而 c 与 a 本不互斥）算成反对 a 的反证，翻成否定。 -/
theorem allExclusiveMisjudges :
    adjudicate baseModel Tri.a = Status.affirmed
      ∧ adjudicate wideModel Tri.a = Status.negated
      ∧ (factsOf baseModel Tri.a).cross = []
      ∧ (factsOf wideModel Tri.a).cross = evFor 3 2
      ∧ pairTable false Tri.a Tri.c = false
      ∧ pairTable true Tri.a Tri.c = true := by
  decide

/-- 对照：c 与 a 不互斥时，把 c 的支持加到任意强度，a 的事实证据与判别不变，
    且 c 自身照常成立——印证 nonExclusiveDiffNotContra。 -/
def cBoosted : Model Tri := Model.setPro baseModel Tri.c (evFor 5 9)

theorem nonExclusiveCDoesNotTouchA :
    adjudicate cBoosted Tri.a = Status.affirmed
      ∧ adjudicate cBoosted Tri.c = Status.affirmed
      ∧ (factsOf cBoosted Tri.c).pos = evFor 5 9 := by
  decide

/-- 责任处置调整实例：reject 与 presumeTrue 只改「未知」标注，事实状态不变。 -/
theorem quietBurdenSwap :
    (resolve (quietModel.setDisp (fun _ => Disp.reject)) Tri.c).1
        = (resolve (quietModel.setDisp (fun _ => Disp.presumeTrue)) Tri.c).1
      ∧ (resolve (quietModel.setDisp (fun _ => Disp.reject)) Tri.c).2 = some Disp.reject
      ∧ (resolve (quietModel.setDisp (fun _ => Disp.presumeTrue)) Tri.c).2
          = some Disp.presumeTrue := by
  decide

end IncompatibleAlternatives
