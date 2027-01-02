import Std

namespace VersionNotice

/-- 正证 / 反证标记 -/
inductive Sign where
  | pos
  | neg

/-- 需要核查的项：三个前置条件按 (对象, 版号, 条件号)，通知按 (对象, 版号, 接收人)。 -/
inductive Item where
  | cond (obj ver idx : Nat)
  | notice (obj ver rcpt : Nat)

/-- 一条登记记录。 -/
structure Entry where
  item : Item
  sign : Sign
  time : Nat

/-- 自带的 Nat 布尔相等，避免依赖外部实现细节。 -/
def natEq : Nat → Nat → Bool
  | 0, 0 => true
  | 0, Nat.succ _ => false
  | Nat.succ _, 0 => false
  | Nat.succ a, Nat.succ b => natEq a b

theorem natEq_true_iff (a b : Nat) : natEq a b = true ↔ a = b := by
  induction a generalizing b with
  | zero =>
      cases b with
      | zero =>
          constructor
          · intro _
            rfl
          · intro _
            rfl
      | succ b =>
          constructor
          · intro h
            have hfalse : natEq 0 (Nat.succ b) = false := rfl
            rw [hfalse] at h
            exact absurd h (by decide)
          · intro h
            cases h
  | succ a ih =>
      cases b with
      | zero =>
          constructor
          · intro h
            have hfalse : natEq (Nat.succ a) 0 = false := rfl
            rw [hfalse] at h
            exact absurd h (by decide)
          · intro h
            cases h
      | succ b =>
          constructor
          · intro h
            have hstep : natEq (Nat.succ a) (Nat.succ b) = natEq a b := rfl
            rw [hstep] at h
            have hab : a = b := (ih b).mp h
            omega
          · intro h
            have hab : a = b := by omega
            have hstep : natEq (Nat.succ a) (Nat.succ b) = natEq a b := rfl
            rw [hstep]
            exact (ih b).mpr hab

/-- 自带的 Nat 布尔小于等于。 -/
def leB : Nat → Nat → Bool
  | 0, _ => true
  | Nat.succ _, 0 => false
  | Nat.succ a, Nat.succ b => leB a b

theorem leB_true_iff (a b : Nat) : leB a b = true ↔ a ≤ b := by
  induction a generalizing b with
  | zero =>
      constructor
      · intro _
        omega
      · intro _
        rfl
  | succ a ih =>
      cases b with
      | zero =>
          constructor
          · intro h
            have hfalse : leB (Nat.succ a) 0 = false := rfl
            rw [hfalse] at h
            exact absurd h (by decide)
          · intro h
            have hfalse : leB (Nat.succ a) 0 = false := rfl
            rw [hfalse]
            exact absurd h (by omega)
      | succ b =>
          constructor
          · intro h
            have hstep : leB (Nat.succ a) (Nat.succ b) = leB a b := rfl
            rw [hstep] at h
            have hab : a ≤ b := (ih b).mp h
            omega
          · intro h
            have hab : a ≤ b := by omega
            have hstep : leB (Nat.succ a) (Nat.succ b) = leB a b := rfl
            rw [hstep]
            exact (ih b).mpr hab

def ltB (a b : Nat) : Bool := leB (Nat.succ a) b

theorem ltB_true_iff (a b : Nat) : ltB a b = true ↔ a < b := by
  unfold ltB
  rw [leB_true_iff]
  constructor
  · intro h
    omega
  · intro h
    omega

theorem and_true_iff (a b : Bool) : (a && b) = true ↔ a = true ∧ b = true := by
  cases a <;> cases b <;> decide

theorem bool_eq_false_iff_not_true (b : Bool) : b = false ↔ ¬ b = true := by
  cases b <;> decide

theorem bnot_eq_false_iff (b : Bool) : (!b) = false ↔ b = true := by
  cases b <;> decide

theorem not_true_eq_false : (!true) = false := rfl

theorem bool_and_false (a : Bool) : (a && false) = false := by
  cases a <;> rfl

theorem bool_eq_of_iff_true {a b : Bool} (h : (a = true) ↔ (b = true)) : a = b := by
  cases a with
  | false =>
      cases b with
      | false => rfl
      | true =>
          have hb : true = true := rfl
          have hfa : false = true := h.mpr hb
          exact absurd hfa (by decide)
  | true =>
      cases b with
      | true => rfl
      | false =>
          have ha : true = true := rfl
          have hfb : false = true := h.mp ha
          exact absurd hfb (by decide)

theorem natEq3_and_true_iff (a1 a2 b1 b2 c1 c2 : Nat) :
    (natEq a1 a2 && (natEq b1 b2 && natEq c1 c2)) = true ↔
      a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  constructor
  · intro h
    have h1 := (and_true_iff (natEq a1 a2) (natEq b1 b2 && natEq c1 c2)).mp h
    have h2 := (and_true_iff (natEq b1 b2) (natEq c1 c2)).mp h1.2
    exact ⟨(natEq_true_iff a1 a2).mp h1.1,
           (natEq_true_iff b1 b2).mp h2.1,
           (natEq_true_iff c1 c2).mp h2.2⟩
  · intro h
    rcases h with ⟨h1, h2, h3⟩
    exact (and_true_iff (natEq a1 a2) (natEq b1 b2 && natEq c1 c2)).mpr
      ⟨(natEq_true_iff a1 a2).mpr h1,
       (and_true_iff (natEq b1 b2) (natEq c1 c2)).mpr
         ⟨(natEq_true_iff b1 b2).mpr h2,
          (natEq_true_iff c1 c2).mpr h3⟩⟩

/-- 列表上的存在性布尔扫描。 -/
def anyB {α : Type} (p : α → Bool) : List α → Bool
  | [] => false
  | a :: as => p a || anyB p as

theorem anyB_true_iff {α : Type} (p : α → Bool) (l : List α) :
    anyB p l = true ↔ ∃ x ∈ l, p x = true := by
  induction l with
  | nil =>
      constructor
      · intro h
        have hfalse : anyB p [] = false := rfl
        rw [hfalse] at h
        exact absurd h (by decide)
      · intro h
        rcases h with ⟨x, hx, _⟩
        cases hx
  | cons a as ih =>
      cases hp : p a with
      | false =>
          have hstep : anyB p (a :: as) = anyB p as := by
            simp [anyB, hp]
          constructor
          · intro h
            rw [hstep] at h
            rcases ih.mp h with ⟨x, hx, hpx⟩
            exact ⟨x, List.mem_cons.mpr (Or.inr hx), hpx⟩
          · intro h
            rcases h with ⟨x, hx, hpx⟩
            rcases List.mem_cons.mp hx with hxa | hxas
            · rw [hxa] at hpx
              rw [hp] at hpx
              exact absurd hpx (by decide)
            · rw [hstep]
              exact ih.mpr ⟨x, hxas, hpx⟩
      | true =>
          constructor
          · intro _
            exact ⟨a, List.mem_cons.mpr (Or.inl rfl), hp⟩
          · intro _
            simp [anyB, hp]

/-- 项的布尔相等。 -/
def itemEq : Item → Item → Bool
  | Item.cond o1 v1 c1, Item.cond o2 v2 c2 =>
      natEq o1 o2 && (natEq v1 v2 && natEq c1 c2)
  | Item.notice o1 v1 r1, Item.notice o2 v2 r2 =>
      natEq o1 o2 && (natEq v1 v2 && natEq r1 r2)
  | _, _ => false

theorem itemEq_true_iff (a b : Item) : itemEq a b = true ↔ a = b := by
  cases a with
  | cond o1 v1 c1 =>
      cases b with
      | cond o2 v2 c2 =>
          have hdef : itemEq (Item.cond o1 v1 c1) (Item.cond o2 v2 c2)
              = (natEq o1 o2 && (natEq v1 v2 && natEq c1 c2)) := rfl
          rw [hdef]
          rw [natEq3_and_true_iff]
          constructor
          · intro h
            rcases h with ⟨ho, hv, hc⟩
            cases ho
            cases hv
            cases hc
            rfl
          · intro h
            injection h with ho hv hc
            exact ⟨ho, hv, hc⟩
      | notice o2 v2 r2 =>
          have hdef : itemEq (Item.cond o1 v1 c1) (Item.notice o2 v2 r2) = false := rfl
          rw [hdef]
          constructor
          · intro h
            exact absurd h (by decide)
          · intro h
            cases h
  | notice o1 v1 r1 =>
      cases b with
      | cond o2 v2 c2 =>
          have hdef : itemEq (Item.notice o1 v1 r1) (Item.cond o2 v2 c2) = false := rfl
          rw [hdef]
          constructor
          · intro h
            exact absurd h (by decide)
          · intro h
            cases h
      | notice o2 v2 r2 =>
          have hdef : itemEq (Item.notice o1 v1 r1) (Item.notice o2 v2 r2)
              = (natEq o1 o2 && (natEq v1 v2 && natEq r1 r2)) := rfl
          rw [hdef]
          rw [natEq3_and_true_iff]
          constructor
          · intro h
            rcases h with ⟨ho, hv, hr⟩
            cases ho
            cases hv
            cases hr
            rfl
          · intro h
            injection h with ho hv hr
            exact ⟨ho, hv, hr⟩

def signIsPos : Sign → Bool
  | Sign.pos => true
  | Sign.neg => false

def signIsNeg : Sign → Bool
  | Sign.pos => false
  | Sign.neg => true

theorem signIsPos_true_iff (s : Sign) : signIsPos s = true ↔ s = Sign.pos := by
  cases s with
  | pos =>
      constructor
      · intro _
        rfl
      · intro _
        rfl
  | neg =>
      constructor
      · intro h
        have hf : signIsPos Sign.neg = false := rfl
        rw [hf] at h
        exact absurd h (by decide)
      · intro h
        cases h

theorem signIsNeg_true_iff (s : Sign) : signIsNeg s = true ↔ s = Sign.neg := by
  cases s with
  | pos =>
      constructor
      · intro h
        have hf : signIsNeg Sign.pos = false := rfl
        rw [hf] at h
        exact absurd h (by decide)
      · intro h
        cases h
  | neg =>
      constructor
      · intro _
        rfl
      · intro _
        rfl

def InWindow (lo hi t : Nat) : Prop := lo ≤ t ∧ t < hi

def inWindowB (lo hi t : Nat) : Bool := leB lo t && ltB t hi

theorem inWindowB_true_iff (lo hi t : Nat) :
    inWindowB lo hi t = true ↔ InWindow lo hi t := by
  unfold inWindowB InWindow
  constructor
  · intro h
    have h1 : leB lo t = true ∧ ltB t hi = true := (and_true_iff _ _).mp h
    exact ⟨(leB_true_iff lo t).mp h1.1, (ltB_true_iff t hi).mp h1.2⟩
  · intro h
    rcases h with ⟨h1, h2⟩
    exact (and_true_iff _ _).mpr
      ⟨(leB_true_iff lo t).mpr h1, (ltB_true_iff t hi).mpr h2⟩

def posPred (lo hi : Nat) (it : Item) (e : Entry) : Bool :=
  itemEq e.item it && (signIsPos e.sign && inWindowB lo hi e.time)

theorem posPred_true_iff (lo hi : Nat) (it : Item) (e : Entry) :
    posPred lo hi it e = true ↔
      e.item = it ∧ e.sign = Sign.pos ∧ InWindow lo hi e.time := by
  unfold posPred
  constructor
  · intro h
    have h1 : itemEq e.item it = true ∧ (signIsPos e.sign && inWindowB lo hi e.time) = true :=
      (and_true_iff _ _).mp h
    have h2 : signIsPos e.sign = true ∧ inWindowB lo hi e.time = true :=
      (and_true_iff _ _).mp h1.2
    exact ⟨(itemEq_true_iff e.item it).mp h1.1,
           (signIsPos_true_iff e.sign).mp h2.1,
           (inWindowB_true_iff lo hi e.time).mp h2.2⟩
  · intro h
    rcases h with ⟨h1, h2, h3⟩
    exact (and_true_iff _ _).mpr
      ⟨(itemEq_true_iff e.item it).mpr h1,
       (and_true_iff _ _).mpr
         ⟨(signIsPos_true_iff e.sign).mpr h2,
          (inWindowB_true_iff lo hi e.time).mpr h3⟩⟩

def negPred (lo hi : Nat) (it : Item) (e : Entry) : Bool :=
  itemEq e.item it && (signIsNeg e.sign && inWindowB lo hi e.time)

theorem negPred_true_iff (lo hi : Nat) (it : Item) (e : Entry) :
    negPred lo hi it e = true ↔
      e.item = it ∧ e.sign = Sign.neg ∧ InWindow lo hi e.time := by
  unfold negPred
  constructor
  · intro h
    have h1 : itemEq e.item it = true ∧ (signIsNeg e.sign && inWindowB lo hi e.time) = true :=
      (and_true_iff _ _).mp h
    have h2 : signIsNeg e.sign = true ∧ inWindowB lo hi e.time = true :=
      (and_true_iff _ _).mp h1.2
    exact ⟨(itemEq_true_iff e.item it).mp h1.1,
           (signIsNeg_true_iff e.sign).mp h2.1,
           (inWindowB_true_iff lo hi e.time).mp h2.2⟩
  · intro h
    rcases h with ⟨h1, h2, h3⟩
    exact (and_true_iff _ _).mpr
      ⟨(itemEq_true_iff e.item it).mpr h1,
       (and_true_iff _ _).mpr
         ⟨(signIsNeg_true_iff e.sign).mpr h2,
          (inWindowB_true_iff lo hi e.time).mpr h3⟩⟩

def posAnyPred (it : Item) (e : Entry) : Bool :=
  itemEq e.item it && signIsPos e.sign

theorem posAnyPred_true_iff (it : Item) (e : Entry) :
    posAnyPred it e = true ↔ e.item = it ∧ e.sign = Sign.pos := by
  unfold posAnyPred
  constructor
  · intro h
    have h1 : itemEq e.item it = true ∧ signIsPos e.sign = true :=
      (and_true_iff _ _).mp h
    exact ⟨(itemEq_true_iff e.item it).mp h1.1,
           (signIsPos_true_iff e.sign).mp h1.2⟩
  · intro h
    rcases h with ⟨h1, h2⟩
    exact (and_true_iff _ _).mpr
      ⟨(itemEq_true_iff e.item it).mpr h1,
       (signIsPos_true_iff e.sign).mpr h2⟩

/-- 同一键、窗内、正证的存在。 -/
def HasPosIn (lo hi : Nat) (es : List Entry) (it : Item) : Prop :=
  ∃ e ∈ es, e.item = it ∧ e.sign = Sign.pos ∧ InWindow lo hi e.time

/-- 同一键、窗内、反证的存在。 -/
def HasNegIn (lo hi : Nat) (es : List Entry) (it : Item) : Prop :=
  ∃ e ∈ es, e.item = it ∧ e.sign = Sign.neg ∧ InWindow lo hi e.time

/-- 同一键、任意时点的正证（用于判断越窗）。 -/
def HasPosAny (es : List Entry) (it : Item) : Prop :=
  ∃ e ∈ es, e.item = it ∧ e.sign = Sign.pos

def hasPosIn (lo hi : Nat) (es : List Entry) (it : Item) : Bool :=
  anyB (posPred lo hi it) es

theorem hasPosIn_true_iff (lo hi : Nat) (es : List Entry) (it : Item) :
    hasPosIn lo hi es it = true ↔ HasPosIn lo hi es it := by
  constructor
  · intro h
    have hany : ∃ e ∈ es, posPred lo hi it e = true :=
      (anyB_true_iff (posPred lo hi it) es).mp h
    rcases hany with ⟨e, he, hp⟩
    exact ⟨e, he, (posPred_true_iff lo hi it e).mp hp⟩
  · intro h
    rcases h with ⟨e, he, hp⟩
    exact (anyB_true_iff (posPred lo hi it) es).mpr
      ⟨e, he, (posPred_true_iff lo hi it e).mpr hp⟩

def hasNegIn (lo hi : Nat) (es : List Entry) (it : Item) : Bool :=
  anyB (negPred lo hi it) es

theorem hasNegIn_true_iff (lo hi : Nat) (es : List Entry) (it : Item) :
    hasNegIn lo hi es it = true ↔ HasNegIn lo hi es it := by
  constructor
  · intro h
    have hany : ∃ e ∈ es, negPred lo hi it e = true :=
      (anyB_true_iff (negPred lo hi it) es).mp h
    rcases hany with ⟨e, he, hp⟩
    exact ⟨e, he, (negPred_true_iff lo hi it e).mp hp⟩
  · intro h
    rcases h with ⟨e, he, hp⟩
    exact (anyB_true_iff (negPred lo hi it) es).mpr
      ⟨e, he, (negPred_true_iff lo hi it e).mpr hp⟩

def hasPosAny (es : List Entry) (it : Item) : Bool :=
  anyB (posAnyPred it) es

theorem hasPosAny_true_iff (es : List Entry) (it : Item) :
    hasPosAny es it = true ↔ HasPosAny es it := by
  constructor
  · intro h
    have hany : ∃ e ∈ es, posAnyPred it e = true :=
      (anyB_true_iff (posAnyPred it) es).mp h
    rcases hany with ⟨e, he, hp⟩
    exact ⟨e, he, (posAnyPred_true_iff it e).mp hp⟩
  · intro h
    rcases h with ⟨e, he, hp⟩
    exact (anyB_true_iff (posAnyPred it) es).mpr
      ⟨e, he, (posAnyPred_true_iff it e).mpr hp⟩

/-- 按谓词收集元素。 -/
def collect {α : Type} (p : α → Bool) : List α → List α
  | [] => []
  | a :: as => if p a = true then a :: collect p as else collect p as

theorem mem_cons_of_ne {α : Type} {a x : α} {l : List α} (h : x ≠ a) :
    x ∈ a :: l ↔ x ∈ l := by
  constructor
  · intro hmem
    rcases List.mem_cons.mp hmem with hxa | hrest
    · exact absurd hxa h
    · exact hrest
  · intro hrest
    exact List.mem_cons.mpr (Or.inr hrest)

theorem mem_collect_iff {α : Type} (p : α → Bool) (l : List α) (x : α) :
    x ∈ collect p l ↔ x ∈ l ∧ p x = true := by
  induction l with
  | nil => simp [collect]
  | cons a as ih =>
      by_cases hp : p a = true
      · by_cases hx : x = a
        · cases hx
          simp [collect, hp]
        · have hcol : collect p (a :: as) = a :: collect p as := by
            simp [collect, hp]
          have hmemL : (x ∈ a :: collect p as) ↔ x ∈ collect p as :=
            mem_cons_of_ne (l := collect p as) hx
          have hmemR : (x ∈ a :: as) ↔ x ∈ as :=
            mem_cons_of_ne (l := as) hx
          rw [hcol]
          constructor
          · intro hxl
            have hxcol : x ∈ collect p as := hmemL.mp hxl
            rcases ih.mp hxcol with ⟨hxas, hpx⟩
            exact ⟨hmemR.mpr hxas, hpx⟩
          · intro hrhs
            rcases hrhs with ⟨hxmem, hpx⟩
            have hxas : x ∈ as := hmemR.mp hxmem
            exact hmemL.mpr (ih.mpr ⟨hxas, hpx⟩)
      · have hpf : p a = false := by
          cases hval : p a with
          | false => rfl
          | true => exact absurd hval hp
        by_cases hx : x = a
        · cases hx
          simp [collect, hpf, ih]
        · have hcol : collect p (a :: as) = collect p as := by
            simp [collect, hpf]
          have hmemR : (x ∈ a :: as) ↔ x ∈ as :=
            mem_cons_of_ne (l := as) hx
          rw [hcol]
          constructor
          · intro hxcol
            rcases ih.mp hxcol with ⟨hxas, hpx⟩
            exact ⟨hmemR.mpr hxas, hpx⟩
          · intro hrhs
            rcases hrhs with ⟨hxmem, hpx⟩
            exact ih.mpr ⟨hmemR.mp hxmem, hpx⟩

theorem collect_nil_iff {α : Type} (p : α → Bool) (l : List α) :
    collect p l = [] ↔ ∀ x ∈ l, p x = false := by
  induction l with
  | nil => simp [collect]
  | cons a as ih =>
      by_cases hp : p a = true
      · have hne : collect p (a :: as) ≠ [] := by
          intro hnil
          have hcol : collect p (a :: as) = a :: collect p as := by
            simp [collect, hp]
          rw [hcol] at hnil
          cases hnil
        constructor
        · intro h
          exact absurd h hne
        · intro hall
          have hpa : p a = false := hall a (by simp)
          rw [hp] at hpa
          exact absurd hpa (by decide)
      · have hpf : p a = false := by
          cases hval : p a with
          | false => rfl
          | true => exact absurd hval hp
        constructor
        · intro h
          have has : collect p as = [] := by
            simpa [collect, hpf] using h
          have hrec : ∀ x ∈ as, p x = false := ih.mp has
          intro x hx
          rcases List.mem_cons.mp hx with hxa | hxas
          · cases hxa
            exact hpf
          · exact hrec x hxas
        · intro hall
          have has : collect p as = [] := by
            apply ih.mpr
            intro x hx
            exact hall x (List.mem_cons.mpr (Or.inr hx))
          simp [collect, hpf, has]

theorem collect_congr {α : Type} (p q : α → Bool) (l : List α)
    (h : ∀ x ∈ l, p x = q x) : collect p l = collect q l := by
  induction l with
  | nil => rfl
  | cons a as ih =>
      have ha : p a = q a := h a (by simp)
      have hrest : ∀ x ∈ as, p x = q x := by
        intro x hx
        exact h x (List.mem_cons.mpr (Or.inr hx))
      have hrec : collect p as = collect q as := ih hrest
      by_cases hq : q a = true
      · have hp : p a = true := ha.trans hq
        have hstepP : collect p (a :: as) = a :: collect p as := by
          simp [collect, hp]
        have hstepQ : collect q (a :: as) = a :: collect q as := by
          simp [collect, hq]
        calc
          collect p (a :: as) = a :: collect p as := hstepP
          _ = a :: collect q as := congrArg (fun xs => a :: xs) hrec
          _ = collect q (a :: as) := hstepQ.symm
      · have hqf : q a = false := by
          cases hval : q a with
          | false => rfl
          | true => exact absurd hval hq
        have hp : p a = false := ha.trans hqf
        have hstepP : collect p (a :: as) = collect p as := by
          simp [collect, hp]
        have hstepQ : collect q (a :: as) = collect q as := by
          simp [collect, hqf]
        calc
          collect p (a :: as) = collect p as := hstepP
          _ = collect q as := hrec
          _ = collect q (a :: as) := hstepQ.symm

/-- 某一 (对象, 版号, 接收人) 需要满足的全部四项：三个前置条件 + 该接收人的通知。 -/
def requiredItems (o v r : Nat) : List Item :=
  [Item.cond o v 0, Item.cond o v 1, Item.cond o v 2, Item.notice o v r]

def missingList (lo hi : Nat) (es : List Entry) (items : List Item) : List Item :=
  collect (fun it => !(hasPosIn lo hi es it)) items

def counterList (lo hi : Nat) (es : List Entry) (items : List Item) : List Item :=
  collect (fun it => hasNegIn lo hi es it) items

def conflictList (lo hi : Nat) (es : List Entry) (items : List Item) : List Item :=
  collect (fun it => hasPosIn lo hi es it && hasNegIn lo hi es it) items

def outWindowList (lo hi : Nat) (es : List Entry) (items : List Item) : List Item :=
  collect (fun it => hasPosAny es it && !(hasPosIn lo hi es it)) items

/-- 通过：同键每一项都有窗内正证且无窗内反证。 -/
def Approved (lo hi : Nat) (es : List Entry) (items : List Item) : Prop :=
  ∀ it ∈ items, HasPosIn lo hi es it ∧ ¬ HasNegIn lo hi es it

def ScanEmpty (lo hi : Nat) (es : List Entry) (items : List Item) : Prop :=
  missingList lo hi es items = [] ∧
  counterList lo hi es items = [] ∧
  conflictList lo hi es items = [] ∧
  outWindowList lo hi es items = []

/-- 主结论：通过当且仅当四张清单全空。 -/
theorem approved_iff_scan_empty (lo hi : Nat) (es : List Entry) (items : List Item) :
    Approved lo hi es items ↔ ScanEmpty lo hi es items := by
  unfold Approved ScanEmpty
  constructor
  · intro h
    have hmiss : missingList lo hi es items = [] := by
      unfold missingList
      rw [collect_nil_iff]
      intro it hit
      rcases h it hit with ⟨hp, _hn⟩
      have hpt : hasPosIn lo hi es it = true := (hasPosIn_true_iff lo hi es it).mpr hp
      simp [hpt]
    have hcounter : counterList lo hi es items = [] := by
      unfold counterList
      rw [collect_nil_iff]
      intro it hit
      rcases h it hit with ⟨_hp, hn⟩
      have hnegFalse : hasNegIn lo hi es it = false := by
        cases hb : hasNegIn lo hi es it with
        | false => rfl
        | true => exact absurd ((hasNegIn_true_iff lo hi es it).mp hb) hn
      change hasNegIn lo hi es it = false
      exact hnegFalse
    have hconflict : conflictList lo hi es items = [] := by
      unfold conflictList
      rw [collect_nil_iff]
      intro it hit
      rcases h it hit with ⟨hp, hn⟩
      have hpt : hasPosIn lo hi es it = true := (hasPosIn_true_iff lo hi es it).mpr hp
      have hnegFalse : hasNegIn lo hi es it = false := by
        cases hb : hasNegIn lo hi es it with
        | false => rfl
        | true => exact absurd ((hasNegIn_true_iff lo hi es it).mp hb) hn
      simp [hpt, hnegFalse]
    have hout : outWindowList lo hi es items = [] := by
      unfold outWindowList
      rw [collect_nil_iff]
      intro it hit
      rcases h it hit with ⟨hp, _hn⟩
      have hpt : hasPosIn lo hi es it = true := (hasPosIn_true_iff lo hi es it).mpr hp
      simp [hpt]
    exact ⟨hmiss, hcounter, hconflict, hout⟩
  · intro hs
    rcases hs with ⟨hmiss, hcounter, _hconflict, _hout⟩
    have hmissAll : ∀ it ∈ items, (!(hasPosIn lo hi es it)) = false := by
      have h := hmiss
      unfold missingList at h
      exact (collect_nil_iff (fun it => !(hasPosIn lo hi es it)) items).mp h
    have hcounterAll : ∀ it ∈ items, hasNegIn lo hi es it = false := by
      have h := hcounter
      unfold counterList at h
      exact (collect_nil_iff (fun it => hasNegIn lo hi es it) items).mp h
    intro it hit
    constructor
    · have hb : hasPosIn lo hi es it = true :=
        (bnot_eq_false_iff (hasPosIn lo hi es it)).mp (hmissAll it hit)
      exact (hasPosIn_true_iff lo hi es it).mp hb
    · intro hHas
      have hbTrue : hasNegIn lo hi es it = true :=
        (hasNegIn_true_iff lo hi es it).mpr hHas
      have hbFalse : hasNegIn lo hi es it = false := hcounterAll it hit
      rw [hbFalse] at hbTrue
      exact absurd hbTrue (by decide)

/-- 无关记录：其项不等于该目标要求检查的任何项。 -/
def NoMatch (extra : List Entry) (it : Item) : Prop :=
  ∀ e ∈ extra, e.item ≠ it

theorem HasPosIn_append_iff (lo hi : Nat) (es extra : List Entry) (it : Item) :
    HasPosIn lo hi (es ++ extra) it ↔
      HasPosIn lo hi es it ∨ HasPosIn lo hi extra it := by
  unfold HasPosIn
  constructor
  · rintro ⟨e, he, hitem, hsign, hwin⟩
    rcases List.mem_append.mp he with h1 | h2
    · exact Or.inl ⟨e, h1, hitem, hsign, hwin⟩
    · exact Or.inr ⟨e, h2, hitem, hsign, hwin⟩
  · intro h
    rcases h with hleft | hright
    · rcases hleft with ⟨e, he, hitem, hsign, hwin⟩
      exact ⟨e, List.mem_append.mpr (Or.inl he), hitem, hsign, hwin⟩
    · rcases hright with ⟨e, he, hitem, hsign, hwin⟩
      exact ⟨e, List.mem_append.mpr (Or.inr he), hitem, hsign, hwin⟩

theorem HasNegIn_append_iff (lo hi : Nat) (es extra : List Entry) (it : Item) :
    HasNegIn lo hi (es ++ extra) it ↔
      HasNegIn lo hi es it ∨ HasNegIn lo hi extra it := by
  unfold HasNegIn
  constructor
  · rintro ⟨e, he, hitem, hsign, hwin⟩
    rcases List.mem_append.mp he with h1 | h2
    · exact Or.inl ⟨e, h1, hitem, hsign, hwin⟩
    · exact Or.inr ⟨e, h2, hitem, hsign, hwin⟩
  · intro h
    rcases h with hleft | hright
    · rcases hleft with ⟨e, he, hitem, hsign, hwin⟩
      exact ⟨e, List.mem_append.mpr (Or.inl he), hitem, hsign, hwin⟩
    · rcases hright with ⟨e, he, hitem, hsign, hwin⟩
      exact ⟨e, List.mem_append.mpr (Or.inr he), hitem, hsign, hwin⟩

theorem HasPosAny_append_iff (es extra : List Entry) (it : Item) :
    HasPosAny (es ++ extra) it ↔ HasPosAny es it ∨ HasPosAny extra it := by
  unfold HasPosAny
  constructor
  · rintro ⟨e, he, hitem, hsign⟩
    rcases List.mem_append.mp he with h1 | h2
    · exact Or.inl ⟨e, h1, hitem, hsign⟩
    · exact Or.inr ⟨e, h2, hitem, hsign⟩
  · intro h
    rcases h with hleft | hright
    · rcases hleft with ⟨e, he, hitem, hsign⟩
      exact ⟨e, List.mem_append.mpr (Or.inl he), hitem, hsign⟩
    · rcases hright with ⟨e, he, hitem, hsign⟩
      exact ⟨e, List.mem_append.mpr (Or.inr he), hitem, hsign⟩

theorem HasPosIn_append_of_noMatch (lo hi : Nat) (es extra : List Entry) (it : Item)
    (hno : NoMatch extra it) :
    HasPosIn lo hi (es ++ extra) it ↔ HasPosIn lo hi es it := by
  rw [HasPosIn_append_iff]
  constructor
  · intro h
    rcases h with hleft | hright
    · exact hleft
    · rcases hright with ⟨e, he, hitem, _⟩
      exact absurd hitem (hno e he)
  · intro h
    exact Or.inl h

theorem HasNegIn_append_of_noMatch (lo hi : Nat) (es extra : List Entry) (it : Item)
    (hno : NoMatch extra it) :
    HasNegIn lo hi (es ++ extra) it ↔ HasNegIn lo hi es it := by
  rw [HasNegIn_append_iff]
  constructor
  · intro h
    rcases h with hleft | hright
    · exact hleft
    · rcases hright with ⟨e, he, hitem, _⟩
      exact absurd hitem (hno e he)
  · intro h
    exact Or.inl h

theorem HasPosAny_append_of_noMatch (es extra : List Entry) (it : Item)
    (hno : NoMatch extra it) :
    HasPosAny (es ++ extra) it ↔ HasPosAny es it := by
  rw [HasPosAny_append_iff]
  constructor
  · intro h
    rcases h with hleft | hright
    · exact hleft
    · rcases hright with ⟨e, he, hitem, _⟩
      exact absurd hitem (hno e he)
  · intro h
    exact Or.inl h

theorem hasPosIn_append_of_noMatch (lo hi : Nat) (es extra : List Entry) (it : Item)
    (hno : NoMatch extra it) :
    hasPosIn lo hi (es ++ extra) it = hasPosIn lo hi es it := by
  apply bool_eq_of_iff_true
  simp only [hasPosIn_true_iff]
  exact HasPosIn_append_of_noMatch lo hi es extra it hno

theorem hasNegIn_append_of_noMatch (lo hi : Nat) (es extra : List Entry) (it : Item)
    (hno : NoMatch extra it) :
    hasNegIn lo hi (es ++ extra) it = hasNegIn lo hi es it := by
  apply bool_eq_of_iff_true
  simp only [hasNegIn_true_iff]
  exact HasNegIn_append_of_noMatch lo hi es extra it hno

theorem hasPosAny_append_of_noMatch (es extra : List Entry) (it : Item)
    (hno : NoMatch extra it) :
    hasPosAny (es ++ extra) it = hasPosAny es it := by
  apply bool_eq_of_iff_true
  simp only [hasPosAny_true_iff]
  exact HasPosAny_append_of_noMatch es extra it hno

def NoMatchItems (extra : List Entry) (items : List Item) : Prop :=
  ∀ e ∈ extra, ∀ it ∈ items, e.item ≠ it

theorem missingList_append_irrelevant (lo hi : Nat) (es extra : List Entry) (items : List Item)
    (hno : NoMatchItems extra items) :
    missingList lo hi (es ++ extra) items = missingList lo hi es items := by
  unfold missingList
  apply collect_congr
  intro it hit
  change (!(hasPosIn lo hi (es ++ extra) it)) = (!(hasPosIn lo hi es it))
  have heq : hasPosIn lo hi (es ++ extra) it = hasPosIn lo hi es it :=
    hasPosIn_append_of_noMatch lo hi es extra it (fun e he => hno e he it hit)
  exact congrArg (fun b : Bool => !b) heq

theorem counterList_append_irrelevant (lo hi : Nat) (es extra : List Entry) (items : List Item)
    (hno : NoMatchItems extra items) :
    counterList lo hi (es ++ extra) items = counterList lo hi es items := by
  unfold counterList
  apply collect_congr
  intro it hit
  change hasNegIn lo hi (es ++ extra) it = hasNegIn lo hi es it
  exact hasNegIn_append_of_noMatch lo hi es extra it (fun e he => hno e he it hit)

theorem conflictList_append_irrelevant (lo hi : Nat) (es extra : List Entry) (items : List Item)
    (hno : NoMatchItems extra items) :
    conflictList lo hi (es ++ extra) items = conflictList lo hi es items := by
  unfold conflictList
  apply collect_congr
  intro it hit
  change (hasPosIn lo hi (es ++ extra) it && hasNegIn lo hi (es ++ extra) it)
      = (hasPosIn lo hi es it && hasNegIn lo hi es it)
  have hpos : hasPosIn lo hi (es ++ extra) it = hasPosIn lo hi es it :=
    hasPosIn_append_of_noMatch lo hi es extra it (fun e he => hno e he it hit)
  have hneg : hasNegIn lo hi (es ++ extra) it = hasNegIn lo hi es it :=
    hasNegIn_append_of_noMatch lo hi es extra it (fun e he => hno e he it hit)
  calc
    (hasPosIn lo hi (es ++ extra) it && hasNegIn lo hi (es ++ extra) it)
        = (hasPosIn lo hi es it && hasNegIn lo hi (es ++ extra) it) :=
          congrArg (fun b : Bool => b && hasNegIn lo hi (es ++ extra) it) hpos
    _ = (hasPosIn lo hi es it && hasNegIn lo hi es it) :=
          congrArg (fun b : Bool => hasPosIn lo hi es it && b) hneg

theorem outWindowList_append_irrelevant (lo hi : Nat) (es extra : List Entry) (items : List Item)
    (hno : NoMatchItems extra items) :
    outWindowList lo hi (es ++ extra) items = outWindowList lo hi es items := by
  unfold outWindowList
  apply collect_congr
  intro it hit
  change (hasPosAny (es ++ extra) it && !(hasPosIn lo hi (es ++ extra) it))
      = (hasPosAny es it && !(hasPosIn lo hi es it))
  have hpos : hasPosIn lo hi (es ++ extra) it = hasPosIn lo hi es it :=
    hasPosIn_append_of_noMatch lo hi es extra it (fun e he => hno e he it hit)
  have hpany : hasPosAny (es ++ extra) it = hasPosAny es it :=
    hasPosAny_append_of_noMatch es extra it (fun e he => hno e he it hit)
  calc
    (hasPosAny (es ++ extra) it && !(hasPosIn lo hi (es ++ extra) it))
        = (hasPosAny es it && !(hasPosIn lo hi (es ++ extra) it)) :=
          congrArg (fun b : Bool => b && !(hasPosIn lo hi (es ++ extra) it)) hpany
    _ = (hasPosAny es it && !(hasPosIn lo hi es it)) :=
          congrArg (fun b : Bool => hasPosAny es it && !b) hpos

theorem scan_append_irrelevant (lo hi : Nat) (es extra : List Entry) (items : List Item)
    (hno : NoMatchItems extra items) :
    missingList lo hi (es ++ extra) items = missingList lo hi es items ∧
    counterList lo hi (es ++ extra) items = counterList lo hi es items ∧
    conflictList lo hi (es ++ extra) items = conflictList lo hi es items ∧
    outWindowList lo hi (es ++ extra) items = outWindowList lo hi es items := by
  exact ⟨missingList_append_irrelevant lo hi es extra items hno,
         counterList_append_irrelevant lo hi es extra items hno,
         conflictList_append_irrelevant lo hi es extra items hno,
         outWindowList_append_irrelevant lo hi es extra items hno⟩

theorem approved_append_irrelevant (lo hi : Nat) (es extra : List Entry) (items : List Item)
    (hno : NoMatchItems extra items) :
    Approved lo hi (es ++ extra) items ↔ Approved lo hi es items := by
  unfold Approved
  constructor
  · intro h it hit
    rcases h it hit with ⟨hp, hn⟩
    have hnoit : NoMatch extra it := fun e he => hno e he it hit
    constructor
    · exact (HasPosIn_append_of_noMatch lo hi es extra it hnoit).mp hp
    · intro hneg
      exact hn ((HasNegIn_append_of_noMatch lo hi es extra it hnoit).mpr hneg)
  · intro h it hit
    rcases h it hit with ⟨hp, hn⟩
    have hnoit : NoMatch extra it := fun e he => hno e he it hit
    constructor
    · exact (HasPosIn_append_of_noMatch lo hi es extra it hnoit).mpr hp
    · intro hneg
      exact hn ((HasNegIn_append_of_noMatch lo hi es extra it hnoit).mp hneg)

theorem scanEmpty_append_irrelevant (lo hi : Nat) (es extra : List Entry) (items : List Item)
    (hno : NoMatchItems extra items) :
    ScanEmpty lo hi (es ++ extra) items ↔ ScanEmpty lo hi es items := by
  have hs := scan_append_irrelevant lo hi es extra items hno
  rcases hs with ⟨h1, h2, h3, h4⟩
  unfold ScanEmpty
  constructor
  · intro h
    rcases h with ⟨a, b, c, d⟩
    exact ⟨h1 ▸ a, h2 ▸ b, h3 ▸ c, h4 ▸ d⟩
  · intro h
    rcases h with ⟨a, b, c, d⟩
    exact ⟨h1.symm ▸ a, h2.symm ▸ b, h3.symm ▸ c, h4.symm ▸ d⟩

/-- 只按对象匹配通知（忽略版号、忽略接收人）的错误检查方式。 -/
def noticeHasObject (o : Nat) (it : Item) : Bool :=
  match it with
  | Item.notice o' _ _ => natEq o' o
  | _ => false

def naiveNoticePred (lo hi o : Nat) (e : Entry) : Bool :=
  noticeHasObject o e.item && (signIsPos e.sign && inWindowB lo hi e.time)

def hasNaiveNoticePosIn (lo hi : Nat) (es : List Entry) (o : Nat) : Bool :=
  anyB (naiveNoticePred lo hi o) es

/-- 错误检查：前置条件仍按版号，但通知只看对象。 -/
def naiveApprovedByObject (lo hi : Nat) (es : List Entry) (o v : Nat) : Bool :=
  hasPosIn lo hi es (Item.cond o v 0) &&
  hasPosIn lo hi es (Item.cond o v 1) &&
  hasPosIn lo hi es (Item.cond o v 2) &&
  !(hasNegIn lo hi es (Item.cond o v 0)) &&
  !(hasNegIn lo hi es (Item.cond o v 1)) &&
  !(hasNegIn lo hi es (Item.cond o v 2)) &&
  hasNaiveNoticePosIn lo hi es o

/--
示例：对象 1 的版 1 条件与通知齐全；版 2 只有三个条件，没有本版通知。
窗口为 [0, 10)。
-/
def exampleEntries : List Entry :=
  [ { item := Item.cond 1 1 0, sign := Sign.pos, time := 1 },
    { item := Item.cond 1 1 1, sign := Sign.pos, time := 1 },
    { item := Item.cond 1 1 2, sign := Sign.pos, time := 1 },
    { item := Item.notice 1 1 0, sign := Sign.pos, time := 1 },
    { item := Item.cond 1 2 0, sign := Sign.pos, time := 2 },
    { item := Item.cond 1 2 1, sign := Sign.pos, time := 2 },
    { item := Item.cond 1 2 2, sign := Sign.pos, time := 2 } ]

theorem example_old_notice_present :
    hasPosIn 0 10 exampleEntries (Item.notice 1 1 0) = true := by
  decide

theorem example_new_notice_absent :
    hasPosIn 0 10 exampleEntries (Item.notice 1 2 0) = false := by
  decide

theorem example_missing_new_version_notice :
    Item.notice 1 2 0 ∈ missingList 0 10 exampleEntries (requiredItems 1 2 0) := by
  unfold missingList
  rw [mem_collect_iff]
  constructor
  · unfold requiredItems
    exact List.mem_cons.mpr (Or.inr
      (List.mem_cons.mpr (Or.inr
        (List.mem_cons.mpr (Or.inr
          (List.mem_cons.mpr (Or.inl rfl)))))))
  · change (!(hasPosIn 0 10 exampleEntries (Item.notice 1 2 0))) = true
    exact congrArg (fun b : Bool => !b) example_new_notice_absent

theorem naive_by_object_approves_new_version :
    naiveApprovedByObject 0 10 exampleEntries 1 2 = true := by
  decide

theorem version_scoped_rejects_new_version :
    ¬ Approved 0 10 exampleEntries (requiredItems 1 2 0) := by
  intro h
  have hempty := (approved_iff_scan_empty 0 10 exampleEntries (requiredItems 1 2 0)).mp h
  unfold ScanEmpty at hempty
  rcases hempty with ⟨hm, _⟩
  have hmem := example_missing_new_version_notice
  rw [hm] at hmem
  cases hmem

theorem naive_vs_version_scoped_example :
    naiveApprovedByObject 0 10 exampleEntries 1 2 = true ∧
    ¬ Approved 0 10 exampleEntries (requiredItems 1 2 0) :=
  ⟨naive_by_object_approves_new_version, version_scoped_rejects_new_version⟩

end VersionNotice
