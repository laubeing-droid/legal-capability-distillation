import Init

namespace Calendar14

-- Days are nonnegative offsets from a fixed epoch. The right endpoint
-- of the published calendar is excluded.
structure Snapshot where
  start : Nat
  finish : Nat
  work : Nat → Bool

def seek (f : Nat → Bool) (u : Nat) : Nat → Option Nat
  | 0 => none
  | k+1 => if f u then some u else seek f (u+1) k

private theorem seekSpec (f : Nat → Bool) (u k d : Nat) :
    seek f u k = some d ↔
      u ≤ d ∧ d < u + k ∧ f d = true ∧ ∀ t, u ≤ t → t < d → f t = false := by
  induction k generalizing u with
  | zero => simp [seek]; omega
  | succ k ih =>
    rw [seek]
    cases h : f u with
    | true =>
      simp only [if_true,Option.some.injEq]
      constructor
      · rintro rfl
        exact ⟨(Nat.le_refl _),by omega,h,by intros; omega⟩
      · rintro ⟨_,_,_,before⟩
        by_cases g : u < d
        · have q := before u (Nat.le_refl _) g
          simp [h] at q
        · omega
    | false =>
      simp only [Bool.false_eq_true,if_false,ih]
      constructor
      · rintro ⟨_,_,hd,earlier⟩
        refine ⟨by omega,by omega,hd,?_⟩
        intro t lo hi
        by_cases q : u = t
        · exact q ▸ h
        · exact earlier t (by omega) hi
      · rintro ⟨lo,hi,hd,earlier⟩
        have neq : u ≠ d := by intro e; rw [e,hd] at h; contradiction
        exact ⟨by omega,by omega,hd,fun t l r => earlier t (by omega) r⟩

def roll (s : Snapshot) (u : Nat) :=
  if s.start ≤ u then seek s.work u (s.finish-u) else none

theorem firstWork (s : Snapshot) (u d : Nat) :
    roll s u = some d ↔ s.start ≤ u ∧ u ≤ d ∧ d < s.finish ∧
      s.work d = true ∧ ∀ t, u ≤ t → t < d → s.work t = false := by
  unfold roll
  split
  · rw [seekSpec]
    constructor
    · rintro ⟨a,b,c,d⟩
      exact ⟨by omega,a,by omega,c,d⟩
    · rintro ⟨_,a,b,c,d⟩
      exact ⟨a,by omega,c,d⟩
  · rename_i h
    simp [h]

theorem missing (s : Snapshot) (u : Nat) :
    roll s u = none ↔ u < s.start ∨ ∀ d, u ≤ d → d < s.finish → s.work d = false := by
  constructor
  · intro h
    by_cases hlow : u < s.start
    · exact Or.inl hlow
    · right
      have aux : ∀ n, u+n < s.finish → s.work (u+n) = false := by
        intro n
        induction n using Nat.strongRecOn with
        | ind n ih =>
          intro valid
          cases eq : s.work (u+n) with
          | false => rfl
          | true =>
            have hit : roll s u = some (u+n) := by
              refine (firstWork _ _ _).2 ⟨by omega,by omega,valid,eq,?_⟩
              intro t lo hi
              have prev := ih (t-u) (by omega) (by omega)
              rwa [show u+(t-u)=t by omega] at prev
            simp [h] at hit
      intro d lo hi
      have a := aux (d-u) (by omega)
      rwa [show u+(d-u)=d by omega] at a
  · intro h
    cases eq : roll s u with
    | none => rfl
    | some d =>
      obtain ⟨l,a,b,c,_⟩ := (firstWork _ _ _).1 eq
      have q := h.resolve_left (by omega) d a b
      simp [c] at q

theorem workingFixed (s : Snapshot) (u : Nat) :
    roll s u = some u ↔ s.start ≤ u ∧ u < s.finish ∧ s.work u = true := by
  rw [firstWork]
  exact ⟨fun h => ⟨h.1,h.2.2.1,h.2.2.2.1⟩,
    fun h => ⟨h.1,(Nat.le_refl _),h.2.1,h.2.2,by intros; omega⟩⟩

theorem rollSeparation (s : Snapshot) {u v a b : Nat} (uv : u ≤ v)
    (hu : roll s u = some a) (hv : roll s v = some b) :
    a ≤ b ∧ (a < b ↔ ∃ t, u ≤ t ∧ t < v ∧ s.work t = true) := by
  obtain ⟨_,ua,_,wa,pa⟩ := (firstWork _ _ _).1 hu
  obtain ⟨_,vb,_,wb,pb⟩ := (firstWork _ _ _).1 hv
  have ab : a ≤ b := by
    by_cases h : a ≤ b
    · exact h
    have x := pa b (by omega) (by omega)
    simp [wb] at x
  refine ⟨ab,?_,?_⟩
  · intro lt
    by_cases h : v ≤ a
    · have x := pb a h lt
      simp [wa] at x
    · exact ⟨a,ua,by omega,wa⟩
  · rintro ⟨t,lo,hi,wt⟩
    by_cases h : t < a
    · have x := pa t lo h
      simp [wt] at x
    · omega

def BreakBound (s : Snapshot) (h : Nat) : Prop :=
  ∀ l r, s.start ≤ l → l ≤ r → r ≤ s.finish →
    (∀ t, l ≤ t → t < r → s.work t = false) → r-l ≤ h

theorem strictGap (s : Snapshot) {u v a b h : Nat} (short : BreakBound s h)
    (gap : u+h < v) (hu : roll s u = some a) (hv : roll s v = some b) : a < b := by
  obtain ⟨l,_,_,_,pa⟩ := (firstWork _ _ _).1 hu
  obtain ⟨_,vb,r,_,_⟩ := (firstWork _ _ _).1 hv
  by_cases g : a < b
  · exact g
  · have y := short u v l (by omega) (by omega) (fun t lo hi => pa t lo (by omega))
    omega

def nextCount (s : Snapshot) (first : Nat) : Nat → Option Nat
  | 0 => roll s first
  | n+1 => (roll s first).bind (fun t => nextCount s (t+1) n)

def elapsed (first count : Nat) := first + count - 1

theorem dayCounting (service n : Nat) :
    elapsed (service+1) (n+1) = service+n+1 ∧
    elapsed (service+1) 10 = service+10 ∧ elapsed (service+1) 15 = service+15 ∧
    elapsed (service+2) 10 ≠ service+10 := by
  unfold elapsed
  omega

theorem rollWitnesses :
    let s : Snapshot := ⟨100,110,fun t => decide (107 ≤ t)⟩
    roll s 101 = some 107 ∧ roll s 105 = some 107 ∧
    roll s 99 = none ∧ roll s 110 = none ∧
    nextCount s 105 1 = some 108 ∧ roll s (elapsed 105 2) = some 107 := by
  decide

theorem countChain (s : Snapshot) (u n d : Nat) :
    nextCount s u (n+1) = some d ↔
      ∃ t, roll s u = some t ∧ nextCount s (t+1) n = some d := by
  cases h : roll s u <;> simp [nextCount,h]

theorem countSound (s : Snapshot) (u n d : Nat) (h : nextCount s u n = some d) :
    s.start ≤ u ∧ u+n ≤ d ∧ d < s.finish ∧ s.work d = true := by
  induction n generalizing u with
  | zero =>
    obtain ⟨l,a,b,c,_⟩ := (firstWork s u d).1 h
    exact ⟨l,a,b,c⟩
  | succ n ih =>
    obtain ⟨t,ht,r⟩ := (countChain _ _ _ _).1 h
    obtain ⟨l,a,_,_,_⟩ := (firstWork _ _ _).1 ht
    obtain ⟨_,b,c,e⟩ := ih (t+1) r
    exact ⟨l,by omega,c,e⟩

structure Clock where
  base : Nat
  opens : Nat
  plusSix : Nat → Nat
  plusFull : Nat → Nat

inductive Mode where
  | fixed | suspension | restart | comparison
  deriving DecidableEq

def raw (c : Clock) (a b : Nat) : Mode → Nat
  | .fixed => c.base
  | .suspension => if a ≤ c.base ∧ c.opens ≤ b then c.plusSix b else c.base
  | .restart => c.plusFull b
  | .comparison => c.base + (b-a)

def domestic (c : Clock) (a b : Nat) (m : Mode) :=
  if m = .comparison ∨ b < a ∨ a > c.base ∨ (m = .restart ∧ c.base < b)
  then none else some (raw c a b m)

theorem modeGate (c : Clock) (a b d : Nat) (m : Mode) :
    domestic c a b m = some d ↔
    m ≠ .comparison ∧ a ≤ b ∧ a ≤ c.base ∧ (m = .restart → b ≤ c.base) ∧
      raw c a b m = d := by
  unfold domestic
  split
  · rename_i h
    constructor
    · simp
    · rintro ⟨n,x,y,t,_⟩
      rcases h with h|h|h|h
      · contradiction
      · omega
      · omega
      · have := t h.1
        omega
  · rename_i h
    simp only [not_or] at h
    have hb : m = .restart → b ≤ c.base := by
      intro e
      by_cases lt : c.base < b
      · exact False.elim (h.2.2.2 ⟨e,lt⟩)
      · omega
    exact ⟨fun e => ⟨h.1,by omega,by omega,hb,Option.some.inj e⟩,
      fun e => congrArg some e.2.2.2.2⟩

theorem early (c : Clock) {a b : Nat} (pos : a < b) (before : b < c.opens) :
    raw c a b .suspension = c.base ∧
    raw c a b .suspension < raw c a b .comparison := by
  simp only [raw,if_neg (show ¬(a ≤ c.base ∧ c.opens ≤ b) by omega)]
  exact ⟨trivial,by omega⟩

theorem active (c : Clock) {a b : Nat} (lo : a ≤ c.base) (hi : c.opens ≤ b) :
    raw c a b .suspension = c.plusSix b := by
  exact if_pos ⟨lo,hi⟩

theorem lastRemoval (c : Clock) {a b d : Nat} (lo : a ≤ c.base) (hi : c.opens ≤ b)
    (mon : ∀ x y, x ≤ y → c.plusSix x ≤ c.plusSix y) :
    raw c a (max b d) .suspension = max (c.plusSix b) (c.plusSix d) := by
  rw [active c lo (by omega)]
  by_cases h : b ≤ d
  · have := mon b d h
    rw [Nat.max_eq_right h,Nat.max_eq_right this]
  · have := mon d b (by omega)
    rw [Nat.max_eq_left (by omega),Nat.max_eq_left this]

theorem late (c : Clock) {a b : Nat} (ordered : a ≤ b) (lo : a ≤ c.base)
    (hi : c.opens ≤ b) (short : c.base < a+181)
    (month : b+181 ≤ c.plusSix b ∧ c.plusSix b ≤ b+184) :
    raw c a b .comparison < raw c a b .suspension ∧
    raw c a b .suspension - raw c a b .comparison + (c.base-a) = c.plusSix b - b ∧
    raw c a b .suspension ≤ raw c a b .comparison + 184 := by
  rw [active c lo hi]
  simp only [raw]
  omega

theorem afterRolling (s : Snapshot) (c : Clock) {a b h x y : Nat}
    (ordered : a ≤ b) (lo : a ≤ c.base) (hi : c.opens ≤ b)
    (month : b+181 ≤ c.plusSix b) (short : c.base+h < a+181)
    (br : BreakBound s h)
    (u : roll s (raw c a b .comparison) = some x)
    (v : roll s (raw c a b .suspension) = some y) : x < y := by
  apply strictGap s br _ u v
  rw [active c lo hi]
  simp only [raw]
  omega

theorem lateProbe (c : Clock) {a b : Nat} (step : a < b) (inside : b ≤ c.base)
    (hi : c.opens ≤ b) (month : b+181 ≤ c.plusSix b) (short : c.base < a+181)
    (long : c.plusSix b < c.plusFull b) (m n : Mode) :
    raw c a b m = raw c a b n ↔ m = n := by
  have g : a ≤ c.base ∧ c.opens ≤ b := by omega
  cases m <;> cases n <;> simp [raw,g] <;> omega

theorem comparisonWitness :
    let c : Clock := ⟨1095,912,(·+183),(·+1095)⟩
    raw c 1080 1090 .comparison = 1105 ∧ raw c 1080 1090 .suspension = 1273 ∧
    raw c 910 911 .suspension = 1095 ∧ raw c 910 912 .suspension = 1095 ∧
    raw c 910 913 .suspension = 1096 ∧ raw c 910 913 .comparison = 1098 ∧
    domestic c 1080 1090 .comparison = none ∧
    domestic c 1095 1100 .suspension = some 1283 ∧
    domestic c 1095 1100 .restart = none := by
  decide


-- A literal substring scan over Unicode characters.
def occurs (needle : List Char) : List Char → Bool
  | [] => needle.isPrefixOf []
  | c :: cs => needle.isPrefixOf (c::cs) || occurs needle cs

theorem occursSpec (p xs : List Char) :
    occurs p xs = true ↔ ∃ l r, l ++ (p ++ r) = xs := by
  induction xs with
  | nil =>
    simp [occurs,List.isPrefixOf_iff_prefix,List.IsPrefix]
  | cons x xs ih =>
    rw [occurs,Bool.or_eq_true,List.isPrefixOf_iff_prefix,ih]
    constructor
    · rintro (⟨r,h⟩|⟨l,r,h⟩)
      · exact ⟨[],r,h⟩
      · exact ⟨x::l,r,congrArg (x :: ·) h⟩
    · rintro ⟨l,r,h⟩
      cases l with
      | nil => exact Or.inl ⟨r,h⟩
      | cons c cs => exact Or.inr ⟨cs,r,(List.cons.inj h).2⟩

def clean (bans : List String) (text : String) : Bool :=
  bans.all (fun w => !(occurs w.toList text.toList))

theorem cleanSpec (bans : List String) (text : String) :
    clean bans text = true ↔
    ∀ w ∈ bans, ¬∃ l r, l ++ (w.toList ++ r) = text.toList := by
  simp only [clean,List.all_eq_true,Bool.not_eq_true',← occursSpec,Bool.not_eq_true]

-- Each approved slot is a position in a fixed layout. Only a neutral
-- connector is selectable. Alternative claims use separate layouts.
inductive Join where
  | plain | explicit
  deriving DecidableEq

structure Money where
  units : Nat
  upper : String
  lower : String
  deriving DecidableEq

structure Person where
  id : Nat
  name : String
  deriving DecidableEq

structure Layout where
  plaintiff : Person
  defendant : Person
  day : String
  items : List Money
  total : Money
  deriving DecidableEq

structure Page where
  head : Person × Person
  day : String
  items : List Money
  total : Money
  payer : Person
  payee : Person
  connective : Join
  deriving DecidableEq

def fill (k : Layout) (j : Join) : Page :=
  ⟨(k.plaintiff,k.defendant),k.day,k.items,k.total,k.defendant,k.plaintiff,j⟩

def amountText (m : Money) := m.upper ++ "（" ++ m.lower ++ "）"

def showPage (d : Page) :=
  "原告" ++ d.head.1.name ++ "。被告" ++ d.head.2.name ++ "。日期" ++ d.day ++
  "。分项" ++ String.join (d.items.map amountText) ++
  (match d.connective with | .plain => "。" | .explicit => "。综上，") ++
  "被告" ++ d.payer.name ++ "向原告" ++ d.payee.name ++ "支付合计" ++
  amountText d.total ++ "。"

def canon (table : List Money) (m : Money) :=
  decide (m ∈ table) && table.all (fun v =>
    if v.upper = m.upper ∨ v.lower = m.lower then decide (v.units = m.units) else true)

theorem canonSpec (table : List Money) (m : Money) :
    canon table m = true ↔
    m ∈ table ∧ ∀ v ∈ table, v.upper = m.upper ∨ v.lower = m.lower → v.units = m.units := by
  simp only [canon,List.all_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro ok v hv h
    have x := ok v hv
    rwa [if_pos h,decide_eq_true_eq] at x
  · intro ok v hv
    split
    · exact decide_eq_true (ok v hv ‹_›)
    · rfl

def fields (k : Layout) (table : List Money) (d : Page) :=
  decide (d.day = k.day ∧ d.items = k.items ∧ d.total = k.total) &&
    (d.total :: d.items).all (canon table)

def totalOK (d : Page) :=
  decide ((d.items.map Money.units).sum = d.total.units)

def roles (k : Layout) (d : Page) :=
  decide (d.head = (k.plaintiff,k.defendant) ∧ d.head.1.id ≠ d.head.2.id ∧
    d.head.1.name ≠ d.head.2.name ∧ d.payer = d.head.2 ∧ d.payee = d.head.1)

def check (k : Layout) (table : List Money) (bans : List String) (d : Page) :=
  fields k table d && totalOK d && roles k d && clean bans (showPage d)

theorem acceptedExactly (k : Layout) (table : List Money) (bans : List String) (d : Page) :
    check k table bans d = true ↔
    d = fill k d.connective ∧
    (∀ m ∈ d.total :: d.items, m ∈ table ∧
      ∀ v ∈ table, v.upper = m.upper ∨ v.lower = m.lower → v.units = m.units) ∧
    (d.items.map Money.units).sum = d.total.units ∧
    k.plaintiff.id ≠ k.defendant.id ∧ k.plaintiff.name ≠ k.defendant.name ∧
    ∀ w ∈ bans, ¬∃ l r, l ++ (w.toList ++ r) = (showPage d).toList := by
  simp only [check,fields,totalOK,roles,Bool.and_eq_true,decide_eq_true_eq,
    List.all_eq_true,canonSpec,cleanSpec]
  constructor
  · rintro ⟨⟨⟨⟨⟨day,items,total⟩,money⟩,sum⟩,⟨head,ids,names,payer,payee⟩⟩,ok⟩
    rw [head] at ids names payer payee
    refine ⟨?_,money,sum,ids,names,ok⟩
    cases d
    simp_all [fill]
  · rintro ⟨same,money,sum,ids,names,ok⟩
    have a := congrArg Page.head same
    have b := congrArg Page.payer same
    have c := congrArg Page.payee same
    simp only [fill] at a b c
    refine ⟨⟨⟨⟨⟨congrArg Page.day same,congrArg Page.items same,
      congrArg Page.total same⟩,money⟩,sum⟩,a,?_⟩,ok⟩
    rw [a]
    exact ⟨ids,names,b,c⟩

def itemOne : Money := ⟨100,"壹元整","1.00"⟩
def itemTwo : Money := ⟨200,"贰元整","2.00"⟩
def combined : Money := ⟨300,"叁元整","3.00"⟩
def exampleForm : Layout :=
  ⟨⟨1,"甲"⟩,⟨2,"乙"⟩,"第十日",[itemOne,itemTwo],combined⟩
def exampleBook := [itemOne,itemTwo,combined]
def exampleBans := ["XX","TODO"]

theorem fourEdits :
    let k := exampleForm
    let p := fill k .plain
    check k exampleBook exampleBans p = true ∧
    fields k exampleBook {p with total := {combined with lower := "3.01"}} = false ∧
    totalOK {p with items := [itemOne]} = false ∧
    roles k {p with payer := p.payee,payee := p.payer} = false ∧
    clean exampleBans (showPage {p with day := "XX"}) = false ∧
    clean ["XX"] ("第X" ++ "X日") = false ∧
    canon (⟨301,"叁元整","3.01"⟩ :: exampleBook) combined = false := by
  decide +kernel

def loose (d : Page) (tailText : String) :=
  fields exampleForm exampleBook d && totalOK d && roles exampleForm d &&
    clean exampleBans (showPage d ++ tailText)

theorem freeTextCollision :
    let p := fill exampleForm .plain
    loose p "上述款项已全部支付。" = true ∧
    loose p "上述款项尚未支付。" = true ∧
    loose p "改由原告向被告付款。" = true ∧
    loose p "XX" = false := by
  decide +kernel

end Calendar14
