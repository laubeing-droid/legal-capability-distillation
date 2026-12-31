import Init

namespace Transfer10

structure Item where
  units : Nat
  positive : 0 < units
  prob : Rat
  low : 0 ≤ prob
  high : prob ≤ 1

-- Full binary tree of independent increments. Neither branch reads a
-- probability conditional on the choices already made.
def worlds (v : Nat → Rat) : List Item → Nat → Rat
  | [],s => v s
  | j::js,s => (1-j.prob)*worlds v js s + j.prob*worlds v js (s+j.units)

def read (a : Array Rat) (s : Nat) := a[s]?.getD 0

-- Backward table of continuation values indexed by the already applied
-- amount. Only the previous array, not the enumeration tree, is used.
def dp (P : Nat) (v : Nat → Rat) : List Item → Array Rat
  | [] => Array.ofFn (fun i : Fin P => v i.val)
  | j::js =>
    let q := dp P v js
    Array.ofFn (fun i : Fin P =>
      (1-j.prob)*read q i.val + j.prob*read q (i.val+j.units))

private theorem tab (P : Nat) (f : Nat → Rat) (s : Nat) :
    read (Array.ofFn (fun i : Fin P => f i.val)) s =
      if s < P then f s else 0 := by
  simp only [read,Array.getElem?_ofFn]
  split <;> rfl

theorem truncated (P : Nat) (v : Nat → Rat) (vanish : ∀ s, P ≤ s → v s = 0)
    (js : List Item) (s : Nat) : read (dp P v js) s = worlds v js s := by
  induction js generalizing s with
  | nil =>
    rw [dp,worlds,tab P v]
    split
    · rfl
    · exact (vanish _ (by omega)).symm
  | cons j js h =>
    rw [dp,worlds,tab P (fun i => (1-j.prob)*read (dp P v js) i +
      j.prob*read (dp P v js) (i+j.units))]
    split
    · rw [h,h]
    · rename_i outside
      have zero : ∀ n, P ≤ n → read (dp P v js) n = 0 := by
        intro n hn
        have size : (dp P v js).size = P := by cases js <;> simp [dp]
        simp [read, Array.getElem?_eq_none (by omega : (dp P v js).size ≤ n)]
      rw [← h,← h,zero _ (by omega),zero _ (by omega)]
      simp [Rat.add_zero]

def debt (P s : Nat) := max 0 ((P:Rat)-s)
def surplus (P s : Nat) := max 0 ((s:Rat)-P)

private theorem ratLaw (p s : Rat) :
    let c := max 0 (p-s)
    let u := max 0 (s-p)
    c-u+s = p ∧ 0 ≤ c ∧ 0 ≤ u ∧ c*u=0 := by
  simp only [Rat.max_def]
  split <;> split <;> grind

theorem perWorld (P s : Nat) :
    debt P s - surplus P s + s = P ∧
    0 ≤ debt P s ∧ 0 ≤ surplus P s ∧ debt P s * surplus P s = 0 := by
  exact ratLaw P s

def recognized : List Item → Rat
  | [] => 0
  | j::js => j.prob * j.units + recognized js

theorem recognize (js : List Item) (s : Nat) :
    worlds (fun n => (n:Rat)) js s = s + recognized js := by
  induction js generalizing s with
  | nil => simp [worlds,recognized,Rat.add_zero]
  | cons j js h =>
    rw [worlds,h,h,recognized,Rat.natCast_add]
    grind

theorem conservation (P : Nat) (js : List Item) (s : Nat) :
    worlds (debt P) js s - worlds (surplus P) js s + (s + recognized js) = P := by
  induction js generalizing s with
  | nil => simpa [worlds,recognized,Rat.add_zero] using (perWorld P s).1
  | cons j js h =>
    rw [worlds,worlds,recognized]
    have u := h s
    have v := h (s+j.units)
    rw [Rat.natCast_add] at v
    grind

def solve (P : Nat) (js : List Item) : Rat × Rat × Rat :=
  let c := read (dp P (debt P) js) 0
  let r := recognized js
  (c,c+r-P,r)

theorem exactResult (P : Nat) (js : List Item) :
    solve P js = (worlds (debt P) js 0,worlds (surplus P) js 0,
      worlds (fun n => (n:Rat)) js 0) := by
  have gone : ∀ n, P ≤ n → debt P n = 0 := by
    intro n hn
    have e : (P:Rat) ≤ n := Rat.natCast_le_natCast.mpr hn
    have aux : ∀ a b : Rat, a ≤ b → max 0 (a-b) = 0 := by
      intro a b _
      rw [Rat.max_def]
      split <;> grind
    exact aux _ _ e
  unfold solve
  rw [truncated _ _ gone,recognize]
  have law := conservation P js 0
  simp [Rat.zero_add] at law ⊢
  grind

-- Coefficient arithmetic in the quotient by X^P. Multiply the prior
-- coefficient vector by (1-p) + p X^r, dropping degrees outside 0..P-1.
def point (i s : Nat) : Rat := if s = i then 1 else 0

def poly (P : Nat) : List Item → Array Rat
  | [] => Array.ofFn (fun i : Fin P => point 0 i.val)
  | j::js =>
    let q := poly P js
    Array.ofFn (fun i : Fin P =>
      read q i.val * (1-j.prob) +
        if j.units ≤ i.val then read q (i.val-j.units)*j.prob else 0)

private theorem translated (js : List Item) (f g : Nat → Rat) (x y : Nat)
    (h : ∀ n, f (x+n) = g (y+n)) : worlds f js x = worlds g js y := by
  induction js generalizing x y with
  | nil => exact h 0
  | cons a as ih =>
    rw [worlds,worlds,ih x y h,ih (x+a.units) (y+a.units) (by
      intro n; rw [Nat.add_assoc,Nat.add_assoc]; exact h _)]

private theorem gone (js : List Item) (i x : Nat) (o : i < x) :
    worlds (point i) js x = 0 := by
  induction js generalizing x with
  | nil => simp [worlds,point,show x ≠ i by omega]
  | cons a as ih =>
    rw [worlds,ih _ o,ih _ (by omega)]
    simp [Rat.add_zero]

theorem coefficients (P : Nat) (js : List Item) (i : Nat) (hi : i < P) :
    read (poly P js) i = worlds (point i) js 0 := by
  induction js generalizing i with
  | nil =>
    rw [poly,worlds,tab P (point 0),if_pos hi]
    simp [point,eq_comm]
  | cons j js h =>
    rw [poly,worlds,tab P (fun s =>
      read (poly P js) s * (1-j.prob) +
        if j.units ≤ s then read (poly P js) (s-j.units)*j.prob else 0),
      if_pos hi,h i hi,Nat.zero_add]
    by_cases e : j.units ≤ i
    · rw [if_pos e,h (i-j.units) (by omega)]
      have v := translated js (point i) (point (i-j.units)) j.units 0 (by
        intro n; simp only [point]; split <;> split <;> first | rfl | omega)
      rw [v,Rat.mul_comm _ (1-j.prob),Rat.mul_comm _ j.prob]
    · rw [if_neg e,gone js i j.units (by omega),Rat.mul_zero,Rat.mul_comm _ (1-j.prob)]

private theorem linear (js : List Item) (s : Nat)
    (f g h : Nat → Rat) (c : Rat) (eq : ∀ n, f n = g n + c*h n) :
    worlds f js s = worlds g js s + c*worlds h js s := by
  induction js generalizing s with
  | nil => exact eq s
  | cons j js ih =>
    rw [worlds,worlds,worlds,ih s,ih (s+j.units)]
    grind

def loadDebt (P : Nat) (q : Array Rat) : Nat → Rat
  | 0 => 0
  | i+1 => loadDebt P q i + debt P i * read q i

def slice (P k s : Nat) := if s < k then debt P s else 0

private theorem cumulative (P : Nat) (js : List Item) (k : Nat) (hk : k ≤ P) :
    loadDebt P (poly P js) k = worlds (slice P k) js 0 := by
  induction k with
  | zero =>
    have e : ∀ s, worlds (slice P 0) js s = 0 := by
      clear hk
      induction js with
      | nil => simp [worlds,slice]
      | cons x xs ih => intro s; rw [worlds,ih,ih]; simp [Rat.add_zero]
    exact (e _).symm
  | succ n ih =>
    rw [loadDebt,ih (by omega),coefficients _ _ _ (by omega)]
    symm
    apply linear
    intro s
    by_cases e : s = n
    · subst s; simp [slice,point,Rat.zero_add,Rat.mul_one]
    · have eq : (s < n + 1) ↔ s < n := by omega
      simp [slice,point,e,eq,Rat.add_zero]

theorem twoPaths (P : Nat) (js : List Item) :
    loadDebt P (poly P js) P = (solve P js).1 := by
  rw [cumulative P js P (Nat.le_refl _),exactResult]
  apply translated js (slice P P) (debt P)
  intro n
  rw [slice]
  split
  · rfl
  · rename_i h
    have e : (P:Rat) ≤ ((0+n:Nat):Rat) := Rat.natCast_le_natCast.mpr (by omega)
    have aux : ∀ a b : Rat, a ≤ b → max 0 (a-b) = 0 := by
      intro a b _
      rw [Rat.max_def]
      split <;> grind
    exact (aux _ _ e).symm


def reaches (t : Nat → Prop) : List Item → Nat → Prop
  | [],s => t s
  | j::js,s => (j.prob < 1 ∧ reaches t js s) ∨
    (0 < j.prob ∧ reaches t js (s+j.units))

private theorem support (t : Nat → Prop) (v : Nat → Rat)
    (ok : ∀ s, 0 ≤ v s) (strict : ∀ s, t s → 0 < v s)
    (js : List Item) (s : Nat) : 0 ≤ worlds v js s ∧ (reaches t js s → 0 < worlds v js s) := by
  induction js generalizing s with
  | nil => exact ⟨ok s,strict s⟩
  | cons j js ih =>
    rw [worlds,reaches]
    have left := Rat.mul_nonneg (show 0 ≤ 1-j.prob by have := j.high; grind) (ih s).1
    have right := Rat.mul_nonneg j.low (ih (s+j.units)).1
    refine ⟨Rat.add_nonneg left right,?_⟩
    rintro (⟨a,h⟩|⟨a,h⟩)
    · have := Rat.mul_pos (show 0 < 1-j.prob by grind) ((ih s).2 h)
      grind
    · have := Rat.mul_pos a ((ih (s+j.units)).2 h)
      grind

private theorem posGap (x y : Rat) (h : x < y) : 0 < max 0 (y-x) := by
  rw [Rat.max_def]
  split <;> grind

private theorem gap (C U P R : Rat) (law : C-U+R=P) (hc : 0<C) (hu : 0<U) :
    max 0 (P-R) < C ∧ max 0 (R-P) < U := by
  simp only [Rat.max_def]
  split <;> split <;> grind

theorem bias (P : Nat) (js : List Item)
    (under : reaches (· < P) js 0) (over : reaches (P < ·) js 0) :
    max 0 ((P:Rat)-recognized js) < (solve P js).1 ∧
    max 0 (recognized js-P) < (solve P js).2.1 := by
  rw [exactResult]
  have law := conservation P js 0
  simp [Rat.zero_add] at law
  exact gap _ _ _ _ law
    ((support (· < P) (debt P) (fun n => (perWorld P n).2.1)
      (fun _ h => posGap _ _ (Rat.natCast_lt_natCast.mpr h)) js 0).2 under)
    ((support (P < ·) (surplus P) (fun n => (perWorld P n).2.2.1)
      (fun _ h => posGap _ _ (Rat.natCast_lt_natCast.mpr h)) js 0).2 over)

def fairFour : Item := ⟨4,by decide,1/2,by decide +kernel,by decide +kernel⟩

theorem jointLawMatters :
    solve 5 [fairFour,fairFour] = (7/4,3/4,4) ∧
    (debt 5 0 + debt 5 8)/2 = 5/2 ∧
    (surplus 5 0 + surplus 5 8)/2 = 3/2 ∧
    debt 5 4 = 1 ∧ surplus 5 4 = 0 := by
  rw [exactResult]
  decide +kernel

def fullFive : Item := ⟨5,by decide,1,by decide,by decide⟩

theorem finalSupportFails :
    read (poly 5 [fairFour]) 0 = 1/2 ∧ read (poly 5 [fairFour]) 4 = 1/2 ∧
    (poly 5 [fullFive,fairFour]).toList = [0,0,0,0,0] ∧
    debt 5 6 = 0 ∧ debt 5 (6-3) = 2 := by decide +kernel

def writes (P : Nat) : List Item → Nat
  | [] => P
  | _::js => P + writes P js

theorem arrayBudget (P : Nat) (js : List Item) :
    (dp P (debt P) js).size = P ∧ (poly P js).size = P ∧
    writes P js = P * (js.length+1) := by
  induction js with
  | nil => simp [dp,poly,writes]
  | cons j js ih =>
    simp only [dp,poly,Array.size_ofFn,writes,ih.2.2,List.length_cons]
    exact ⟨trivial,trivial,by rw [Nat.mul_succ P (js.length+1),Nat.add_comm]⟩


def scale (g : Nat) (hg : 0 < g) (j : Item) : Item :=
  {j with units := g*j.units, positive := Nat.mul_pos hg j.positive}

private theorem scaleWorld (g : Nat) (hg : 0 < g) (f v : Nat → Rat)
    (unit : ∀ s, v (g*s) = (g:Rat)*f s) (js : List Item) (s : Nat) :
    worlds v (js.map (scale g hg)) (g*s) = (g:Rat) * worlds f js s := by
  induction js generalizing s with
  | nil => exact unit s
  | cons j js ih =>
    simp only [List.map_cons,worlds,scale,← Nat.mul_add,ih]
    grind

private theorem unitGap (g x y : Rat) (hg : 0 ≤ g) :
    max 0 (g*x-g*y) = g*max 0 (x-y) := by
  have a : x ≤ y → g*x ≤ g*y := fun h => Rat.mul_le_mul_of_nonneg_left h hg
  have b : y ≤ x → g*y ≤ g*x := fun h => Rat.mul_le_mul_of_nonneg_left h hg
  simp only [Rat.max_def]
  split <;> split <;> grind

theorem denomination (g : Nat) (hg : 0 < g) (P : Nat) (js : List Item) :
    solve (g*P) (js.map (scale g hg)) =
      ((g:Rat)*(solve P js).1,g*(solve P js).2.1,g*(solve P js).2.2) := by
  rw [exactResult,exactResult]
  have a : 0 ≤ (g:Rat) := by simpa using (Rat.natCast_le_natCast.mpr (Nat.zero_le g))
  have u := scaleWorld g hg (debt P) (debt (g*P))
    (by intro s; simp only [debt,Rat.natCast_mul]; exact unitGap _ _ _ a) js 0
  have v := scaleWorld g hg (surplus P) (surplus (g*P))
    (by intro s; simp only [surplus,Rat.natCast_mul]; exact unitGap _ _ _ a) js 0
  have w := scaleWorld g hg (fun n => n) (fun n => n)
    (fun s => Rat.natCast_mul _ _) js 0
  simp only [Nat.mul_zero] at u v w
  exact Prod.ext u (Prod.ext v w)


-- Cross-document reduction. Source IDs are topologically numbered inside
-- a frozen bundle. The covered list is scoped to this precise field.
structure Key where
  tx : Nat
  party : Nat
  slot : Nat
  deriving DecidableEq

inductive Value where
  | amount (v : Nat)
  | explicitNeg
  | notYet
  deriving DecidableEq

inductive Status where
  | outside
  | silent
  | unknown
  | disputed
  | result (v : Value)
  deriving DecidableEq

structure Mention where
  key : Key
  source : Nat
  rank : Fin 5
  verified : Bool
  value : Value
  covered : List Nat

def localRows (k : Key) (xs : List Mention) :=
  xs.filter fun x => decide (x.key = k)

def formal (xs : List Mention) :=
  xs.filter fun x => x.verified && decide (3 ≤ x.rank.val)

def dominates (y x : Mention) : Bool :=
  decide (x.rank < y.rank ∨
    (x.rank = y.rank ∧ x.source < y.source ∧ x.source ∈ y.covered))

def frontier (xs : List Mention) :=
  let fs := formal xs
  fs.filter fun x => fs.all fun y => !(dominates y x)

theorem maximalIff (k : Key) (xs : List Mention) (x : Mention) :
    x ∈ frontier (localRows k xs) ↔
    (x ∈ xs ∧ x.key = k) ∧ (x.verified = true ∧ 3 ≤ x.rank.val) ∧
    ∀ y ∈ formal (localRows k xs), dominates y x = false := by
  simp only [frontier,List.mem_filter,List.all_eq_true,Bool.not_eq_true']
  rw [formal,List.mem_filter,localRows,List.mem_filter]
  simp [and_assoc]

def outcome (xs : List Mention) : Status :=
  match frontier xs with
  | [] => if xs.any (fun x => decide (0 < x.rank.val)) then .unknown else .silent
  | x::others =>
    if others.all (fun y => decide (y.value = x.value)) then .result x.value else .disputed

def reduce (applies : Key → Bool) (xs : List Mention) (k : Key) : Status :=
  if applies k then outcome (localRows k xs) else .outside

theorem consensus (xs : List Mention) (v : Value) :
    outcome xs = .result v ↔ frontier xs ≠ [] ∧ ∀ x ∈ frontier xs, x.value = v := by
  unfold outcome
  cases he : frontier xs with
  | nil => simp; split <;> simp
  | cons x ys =>
    simp [List.all_eq_true]
    split <;> grind

theorem noPromotion (applies : Key → Bool) (k : Key) (xs : List Mention) (v : Value)
    (h : reduce applies xs k = .result v) :
    ∃ x ∈ xs, x.key = k ∧ x.verified = true ∧ 3 ≤ x.rank.val ∧ x.value = v := by
  unfold reduce at h
  split at h
  · obtain ⟨nonempty,same⟩ := (consensus _ _).mp h
    obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ nonempty
    obtain ⟨⟨hx',hk⟩,⟨hv,hr⟩,_⟩ := (maximalIff _ _ _).mp hx
    exact ⟨x,hx',hk,hv,hr,same x hx⟩
  · contradiction

def restrict (ks : List Key) (xs : List Mention) :=
  xs.filter fun x => decide (x.key ∈ ks)

theorem separable {α : Type} (applies : Key → Bool) (ks : List Key) (xs : List Mention)
    (rule : List Status → α) :
    rule (ks.map (reduce applies (restrict ks xs))) = rule (ks.map (reduce applies xs)) := by
  apply congrArg rule
  apply List.map_inj_left.mpr
  intro k hk
  have h : localRows k (restrict ks xs) = localRows k xs := by
    rw [localRows,restrict,List.filter_filter,localRows]
    apply congrArg (fun f => xs.filter f)
    funext x
    by_cases e : x.key = k <;> simp [e,hk]
  simp only [reduce,h]

def field (n : Nat) : Key := ⟨1,1,n⟩

def bundle (principal : Nat) : List Mention :=
  [⟨field 0,1,3,true,.amount principal,[]⟩,⟨field 1,1,3,true,.amount 80,[]⟩,
   ⟨field 1,2,3,true,.amount 30,[1]⟩,⟨field 0,3,0,true,.amount 400,[]⟩]

theorem syntheticBundle :
    [field 0,field 1,field 2].map (reduce (fun _ => true) (bundle 500)) =
      [.result (.amount 500),.result (.amount 30),.silent] ∧
    reduce (fun _ => true) (bundle 50) (field 0) = .result (.amount 50) ∧
    reduce (fun _ => true) (⟨field 1,4,3,true,.amount 40,[]⟩::bundle 500) (field 1) =
      .disputed ∧
    min 500 (520-30) ≠ min 500 (520-40) := by decide +kernel

private theorem squares (m bound : Nat) (ls : List Nat) (h : ∀ l ∈ ls, m*l ≤ bound) :
    m*(ls.map fun l => l*l).sum ≤ bound*ls.sum := by
  induction ls with
  | nil => simp
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    rw [← Nat.mul_assoc]
    exact Nat.add_le_add (Nat.mul_le_mul_right _ (h x (by simp)))
      (ih (fun l hl => h l (by simp [hl])))

theorem attentionTerm (ls : List Nat) (γ : Nat)
    (balanced : ∀ l ∈ ls, ls.length*l ≤ γ*ls.sum) :
    ls.length*(ls.map fun l => l*l).sum ≤ γ*ls.sum*ls.sum :=
  squares _ _ _ balanced


-- A signature carries the threshold. Syntactic literal tests do not
-- check whether the gate enforces the signed comparison and authority.
inductive Gate where
  | strict
  | shifted (c : Nat)
  | ignoreScope

structure Request where
  used : Nat
  cap : Nat
  allowed : Bool

def literals : Gate → List Nat
  | .shifted c => [c]
  | _ => []

def valid (r : Request) : Bool := r.allowed && decide (r.used ≤ r.cap)

def gate : Gate → Request → Bool
  | .strict,r => r.allowed && decide (r.used < r.cap)
  | .shifted c,r => r.allowed && decide (r.used + c ≤ r.cap)
  | .ignoreScope,r => decide (r.used ≤ r.cap)

theorem syntaxFails :
    literals .strict = [] ∧ gate .strict ⟨1,1,true⟩ ≠ valid ⟨1,1,true⟩ ∧
    literals .ignoreScope = [] ∧ gate .ignoreScope ⟨0,1,false⟩ ≠ valid ⟨0,1,false⟩ ∧
    literals (.shifted 0) ≠ [] ∧ (∀ r, gate (.shifted 0) r = valid r) ∧
    gate (.shifted 0) ⟨1,0,true⟩ ≠ gate (.shifted 0) ⟨1,1,true⟩ := by
  exact ⟨rfl,by decide,rfl,by decide,by decide,fun _ => rfl,by decide⟩

def check {A B : Type} [DecidableEq B] (domain : List A) (run spec : A → B) :=
  domain.all fun x => decide (run x = spec x)

theorem compatibility {A B : Type} [DecidableEq B] (domain : List A) (run spec : A → B) :
    check domain run spec = true ↔ ∀ x ∈ domain, run x = spec x := by
  simp [check,List.all_eq_true]

-- Weighted target rows. Each position is evaluated against independent
-- reference data. A distinct term accounts for old slots on these rows.
structure Case where
  mass : Nat
  actual : Key → Status
  inferred : Key → Status
  target : Bool

def errors (x : Case) : List Key → Nat
  | [] => 0
  | k::ks => (if x.inferred k = x.actual k then 0 else x.mass) + errors x ks

private theorem plusErrors (x : Case) (a b : List Key) :
    errors x (a++b) = errors x a + errors x b := by
  induction a <;> simp [errors, *,Nat.add_assoc]

private theorem zeroOrMass (x : Case) (ks : List Key) :
    ks.map x.inferred = ks.map x.actual ∨ x.mass ≤ errors x ks := by
  induction ks with
  | nil => exact Or.inl rfl
  | cons k ks ih =>
    rw [errors]
    split <;> simp only [List.map_cons] <;> grind

def miss (f : List Status → Bool) (ks : List Key) (x : Case) :=
  if f (ks.map x.inferred) = x.target then 0 else x.mass

def audit (f : List Status → Bool) (ks : List Key) (xs : List Case) :=
  check xs (fun x => f (ks.map x.actual)) Case.target

def risk (f : List Status → Bool) (ks : List Key) (xs : List Case) :=
  (xs.map (miss f ks)).sum

def slotRisk (ks : List Key) (xs : List Case) :=
  (xs.map fun x => errors x ks).sum

theorem targetBound (old fresh : List Key) (xs : List Case) (f : List Status → Bool)
    (h : audit f (old++fresh) xs = true) :
    risk f (old++fresh) xs ≤ slotRisk old xs + slotRisk fresh xs := by
  have ok := (compatibility _ _ _).mp h
  clear h
  induction xs with
  | nil => simp [risk,slotRisk]
  | cons x xs ih =>
    have step := ih (fun y hy => ok y (by simp [hy]))
    have one : miss f (old++fresh) x ≤ errors x old + errors x fresh := by
      rw [← plusErrors]
      unfold miss
      split
      · exact Nat.zero_le _
      · have e := ok x (by simp)
        rcases zeroOrMass x (old++fresh) with same|pay
        · rename_i hn; exact False.elim (hn (by rw [same]; exact e))
        · exact pay
    simp only [risk,slotRisk,List.map_cons,List.sum_cons] at step ⊢
    omega

theorem transferBound (old fresh : List Key) (xs : List Case) (f : List Status → Bool)
    (h : audit f (old++fresh) xs = true) (historical shift additional : Nat)
    (moved : slotRisk old xs ≤ historical + shift)
    (newKeys : slotRisk fresh xs ≤ additional) :
    risk f (old++fresh) xs ≤ historical + shift + additional :=
  Nat.le_trans (targetBound _ _ _ _ h) (Nat.add_le_add moved newKeys)

def badCase (truth : Status) : Case := ⟨1,fun _ => truth,fun _ => .silent,decide (truth = .unknown)⟩

theorem oldShift :
    audit (fun v => decide (v = [.unknown])) [field 0] [badCase .silent] = true ∧
    risk (fun v => decide (v = [.unknown])) [field 0] [badCase .silent] = 0 ∧
    slotRisk [field 0] [badCase .silent] = 0 ∧
    slotRisk [field 0] [badCase .unknown] = 1 ∧
    slotRisk [] [badCase .unknown] = 0 ∧
    audit (fun v => decide (v = [.unknown])) [field 0] [badCase .unknown] = true ∧
    risk (fun v => decide (v = [.unknown])) [field 0] [badCase .unknown] = 1 := by
  decide +kernel

inductive Advice where
  | pointOnly (x : Nat)
  | band (ends : Nat × Nat) (checklist : Bool)

def accepted (ref : Nat × Nat) : Advice → Bool
  | .pointOnly _ => false
  | .band ends listOK => listOK && decide (ends = ref)

theorem anchorBoundary (ref : Nat → Nat × Nat) (x y : Nat) :
    accepted (ref x) (.pointOnly y) = false ∧
    accepted (ref x) (.band (ref y) false) = false ∧
    (accepted (ref x) (.band (ref y) true) = true ↔ ref y = ref x) ∧
    (y = x → accepted (ref x) (.band (ref y) true) = true) := by
  simp [accepted]
  grind

theorem coalescingAnchors :
    let bandOf := fun n : Nat => (n/2,n/2+1)
    (0:Nat) ≠ 1 ∧ accepted (bandOf 0) (.band (bandOf 1) true) = true := by decide

end Transfer10
