import Schedule34

namespace Inquiry15
open Schedule34

-- Fixed positive-cost work M is charged if the veto gates all pass.
def bill (xs : List Block) (m : Block) := mean .all (xs ++ [m])

def Best (xs : List Block) (m : Block) :=
  ∀ ys, xs.Perm ys → bill xs m ≤ bill ys m

theorem withMaterial (xs : List Block) (m : Block) :
    bill xs m = mean .all xs + survive .all xs * m.c := by
  unfold bill
  induction xs with
  | nil => simp [mean,survive]; grind
  | cons x xs ih =>
    rw [List.cons_append,mean,ih,mean,survive]
    grind

private theorem first (x : Block) (xs : List Block) (m : Block) :
    bill (x::xs) m = x.c + x.p * bill xs m := by
  simp only [bill,List.cons_append,mean,stop]
  grind

private theorem needsRank (xs : List Block) (m : Block)
    (live : ∀ x ∈ xs, 0 < x.p) (best : Best xs m) :
    xs.Pairwise (fun x y => key .all y ≤ key .all x) := by
  induction xs with
  | nil => exact .nil
  | cons x xs ih =>
    have tail : Best xs m := by
      intro ys perm
      have h := best _ (.cons x perm)
      rw [first,first] at h
      exact Rat.le_of_mul_le_mul_left (Rat.add_le_add_left.mp h) (live _ List.mem_cons_self)
    have hrest := ih (fun a ha => live a (List.mem_cons_of_mem _ ha)) tail
    refine List.pairwise_cons.mpr ⟨?_,hrest⟩
    cases xs with
    | nil => simp
    | cons y ys =>
      have order := (exchange .all x y (ys ++ [m])).mp (best _ (.swap y x ys))
      intro a ha
      rcases List.mem_cons.mp ha with rfl | ht
      · exact order
      · exact Rat.le_trans ((List.pairwise_cons.mp hrest).1 a ht) order

-- Only the necessity direction for positive reach and the material interface
-- are new. The permutation minimizer itself comes from Schedule34.optimal.
private theorem sortedMaterial (xs : List Block) (m : Block)
    (noCut : m.p = 1) :
    xs.Pairwise (fun x y => key .all y ≤ key .all x) → Best xs m := by
  intro ord ys perm
  have last : ∀ x ∈ xs, key .all m ≤ key .all x := by
    intro x _
    apply (exchange .all x m []).mp
    have high := x.hi
    have cost := Rat.mul_le_mul_of_nonneg_right high (Rat.le_of_lt m.pos)
    simp only [mean,stop,noCut]
    grind
  have sorted : (xs ++ [m]).Pairwise (fun x y => key .all y ≤ key .all x) := by
    rw [List.pairwise_append]
    exact ⟨ord,by simp,fun x hx y hy => (List.mem_singleton.mp hy).symm ▸ last x hx⟩
  have unchanged : arrange .all (xs ++ [m]) = xs ++ [m] :=
    List.mergeSort_of_pairwise (sorted.imp (fun h => decide_eq_true h))
  have pass := (optimal .all (xs ++ [m])).2.2 _ (perm.append_right [m])
  rw [unchanged] at pass
  exact pass

theorem reachableOrder (xs : List Block) (m : Block)
    (noCut : m.p = 1) (live : ∀ x ∈ xs, 0 < x.p) :
    Best xs m ↔ xs.Pairwise (fun x y => key .all y ≤ key .all x) := by
  exact ⟨needsRank xs m live,sortedMaterial xs m noCut⟩

theorem prefixFactor (pre u v : List Block) (m : Block) :
    bill (pre ++ u) m - bill (pre ++ v) m =
      survive .all pre * (bill u m - bill v m) := by
  induction pre with
  | nil => simp [survive]
  | cons x xs ih =>
    rw [List.cons_append,List.cons_append,first,first,survive,stop]
    grind

private def halt : Block := ⟨1,0,1,by decide +kernel,by decide +kernel,by decide +kernel⟩
private def low : Block := ⟨2,3/4,1,by decide +kernel,by decide +kernel,by decide +kernel⟩
private def high : Block := ⟨3,1/2,1,by decide +kernel,by decide +kernel,by decide +kernel⟩
private def ledger : Block := ⟨4,1,40,by decide +kernel,by decide +kernel,by decide +kernel⟩

theorem zeroPrefix :
    key .all low < key .all high ∧
    bill [halt,low,high] ledger = bill [halt,high,low] ledger ∧
    bill [halt,low,high] ledger = 1 ∧
    bill [low,high] ledger > bill [high,low] ledger := by
  decide +kernel

theorem deadOptimal :
    Best [halt,low,high] ledger ∧
    ¬ [halt,low,high].Pairwise (fun x y => key .all y ≤ key .all x) := by
  have ord : [halt,high,low].Pairwise (fun x y => key .all y ≤ key .all x) := by
    simp [List.pairwise_cons]
    decide +kernel
  constructor
  · intro ys perm
    rw [zeroPrefix.2.1]
    exact sortedMaterial _ _ (by rfl) ord ys ((List.Perm.cons halt (.swap low high [])).trans perm)
  · intro h
    have wrong := (List.pairwise_cons.mp (List.pairwise_cons.mp h).2).1 high List.mem_cons_self
    exact Rat.not_le.mpr zeroPrefix.1 wrong

theorem sameCheck (x m : Block) (material : m.p = 1) :
    mean .all [m,x] - bill [x] m = stop .all x * m.c ∧
    m.c - bill [x] m = stop .all x * m.c - x.c ∧
    (bill [x] m < m.c ↔ x.c < stop .all x * m.c) := by
  simp only [bill,List.cons_append,List.nil_append,mean,stop,material]
  grind

theorem twoBaselines :
    mean .all [ledger,low] = 41 ∧ bill [low] ledger = 31 ∧
    ledger.c - bill [low] ledger = 9 := by
  decide +kernel

-- A world list has equal mass per row. Repeating a row gives rational
-- frequency weights. Values below are totals before dividing by that mass.
variable {W A : Type}

def total (ws : List W) (f : W → Rat) : Rat :=
  match ws with
  | [] => 0
  | w::us => f w + total us f

def mass (ws : List W) := total ws (fun _ => 1)

private theorem positive (ws : List W) (h : ws ≠ []) : 0 < mass ws := by
  induction ws with
  | nil => contradiction
  | cons w ws ih =>
    cases ws with
    | nil => change (0 : Rat) < 1 + 0; decide +kernel
    | cons v vs =>
      have p := ih (by simp)
      change 0 < 1 + mass (v::vs)
      grind

private theorem constTotal (ws : List W) (x : Rat) :
    total ws (fun _ => x) = mass ws * x := by
  unfold mass
  induction ws with
  | nil => simp only [total]; grind
  | cons w ws ih => simp only [total]; grind

private theorem monotone {ws : List W} {f g : W → Rat} (h : ∀ w ∈ ws, f w ≤ g w) :
    total ws f ≤ total ws g := by
  induction ws with
  | nil => exact Rat.le_refl
  | cons w ws ih =>
    have a := h w List.mem_cons_self
    have b := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [total]
    grind

private theorem scale (ws : List W) (c : Rat) (f : W → Rat) :
    total ws (fun w => c * f w) = c * total ws f := by
  induction ws with
  | nil => simp only [total]; grind
  | cons w ws ih => simp only [total]; grind

private theorem shift (ws : List W) (f : W → Rat) (d : Rat) :
    total ws (fun w => f w + d) = total ws f + mass ws * d := by
  unfold mass
  induction ws with
  | nil => simp only [total]; grind
  | cons w ws ih => simp only [total]; grind

def Anchor (ws : List W) (u : A → W → Rat) (a : A) :=
  ∀ b, total ws (u b) ≤ total ws (u a)

def Spread (ws : List W) (u : A → W → Rat) (d : Rat) :=
  ∀ a w, w ∈ ws → ∀ v, v ∈ ws → u a w ≤ u a v + d

-- Compare a clairvoyant decision at each w to the *same* action in all
-- other worlds, then sum over w. The decision may depend on all evidence.
theorem perfectInformation (ws : List W) (nonempty : ws ≠ [])
    (u : A → W → Rat) (a : A) (d : Rat)
    (base : Anchor ws u a) (span : Spread ws u d) (choose : W → A) :
    total ws (fun w => u (choose w) w) ≤ total ws (u a) + mass ws * d := by
  have localBound (w : W) (hw : w ∈ ws) :
      mass ws * u (choose w) w ≤ total ws (u a) + mass ws * d := by
    have h := monotone (ws := ws) (f := fun _ => u (choose w) w)
      (g := fun v => u (choose w) v + d) (span (choose w) w hw)
    rw [constTotal,shift] at h
    exact Rat.le_trans h (Rat.add_le_add_right.mpr (base _))
  have all := monotone (ws := ws) (f := fun w => mass ws * u (choose w) w)
    (g := fun _ => total ws (u a) + mass ws * d) localBound
  rw [scale,constTotal] at all
  exact Rat.le_of_mul_le_mul_left all (positive ws nonempty)

-- Lipschitz control is uniform over a fixed feasible action set. No
-- assumption on the information pattern or independence is needed here.
theorem moneySpan (ws : List W) (v : W → Rat) (pay : A → Rat → Rat)
    (lo hi L : Rat) (nonneg : 0 ≤ L) (range : ∀ w ∈ ws, lo ≤ v w ∧ v w ≤ hi)
    (lip : ∀ a r s, lo ≤ r → r ≤ hi → lo ≤ s → s ≤ hi → s ≤ r →
       pay a r ≤ pay a s + L * (r-s) ∧ pay a s ≤ pay a r + L * (r-s)) :
    Spread ws (fun a w => pay a (v w)) (L*(hi-lo)) := by
  intro a w hw z hz
  obtain ⟨wl,wh⟩ := range w hw
  obtain ⟨zl,zh⟩ := range z hz
  rcases Rat.le_total (a := v w) (b := v z) with h|h
  · have gap : v z - v w ≤ hi - lo := by grind
    exact Rat.le_trans (lip a _ _ zl zh wl wh h).2
      (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left gap nonneg))
  · have gap : v w - v z ≤ hi - lo := by grind
    exact Rat.le_trans (lip a _ _ wl wh zl zh h).1
      (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left gap nonneg))

structure Probe (W : Type) where
  observe : W → Bool
  fee : W → Rat
  nonneg : ∀ w, 0 ≤ fee w

inductive Tree (W A : Type) where
  | stop (a : A)
  | ask (q : Probe W) (yes no : Tree W A)

def play (w : W) : Tree W A → A × Rat
  | .stop a => (a,0)
  | .ask q yes no =>
    let result := if q.observe w then play w yes else play w no
    (result.1, q.fee w + result.2)

def net (ws : List W) (u : A → W → Rat) (t : Tree W A) :=
  total ws (fun w => u (play w t).1 w) - total ws (fun w => (play w t).2)

private theorem feeNonneg (w : W) (t : Tree W A) : 0 ≤ (play w t).2 := by
  induction t with
  | stop => exact Rat.le_refl
  | ask q yes no ih ik =>
    simp only [play]
    apply Rat.add_nonneg (q.nonneg w)
    split <;> assumption

-- Strict dominance of every continuation with this first query, even
-- when its cost depends on the realized world and future queries adapt.
theorem stopStrict (ws : List W) (nonempty : ws ≠ [])
    (u : A → W → Rat) (a : A) (d : Rat)
    (base : Anchor ws u a) (span : Spread ws u d)
    (q : Probe W) (expensive : mass ws * d < total ws q.fee)
    (yes no : Tree W A) :
    net ws u (.ask q yes no) < net ws u (.stop a) := by
  have gross := perfectInformation ws nonempty u a d base span
    (fun w => (play w (.ask q yes no)).1)
  have cost : total ws q.fee ≤ total ws (fun w => (play w (.ask q yes no)).2) := by
    apply monotone
    intro w _
    simp only [play]
    have y := feeNonneg w yes
    have n := feeNonneg w no
    split <;> grind
  change _ - _ < total ws (u a) - total ws (fun _ => 0)
  rw [constTotal]
  grind

abbrev BitPair := Bool × Bool

def worlds : List BitPair := [(false,false),(false,true),(true,false),(true,true)]

def reward (a : Bool) (w : BitPair) : Rat :=
  if a = (w.1 != w.2) then 10 else 0

def seeX : Probe BitPair := ⟨Prod.fst,fun _ => 1,fun _ => by exact (by decide : (0:Rat) ≤ 1)⟩
def seeY : Probe BitPair := ⟨Prod.snd,fun _ => 1,fun _ => by exact (by decide : (0:Rat) ≤ 1)⟩

def oneBit (q : Probe BitPair) (l r : Bool) : Tree BitPair Bool :=
  .ask q (.stop l) (.stop r)

def bothBits : Tree BitPair Bool :=
  .ask seeX (oneBit seeY false true) (oneBit seeY true false)

theorem xorInteraction :
    (∀ a : Bool, net worlds reward (.stop a) = 20) ∧
    (∀ l r : Bool, net worlds reward (oneBit seeX l r) = 16 ∧
      net worlds reward (oneBit seeY l r) = 16) ∧
    net worlds reward bothBits = 32 ∧ ¬Spread worlds reward 0 := by
  refine ⟨?_,?_,?_,?_⟩
  · intro a
    cases a <;> decide +kernel
  · intro l r
    cases l <;> cases r <;> decide +kernel
  · decide +kernel
  · intro h
    have bad := h false (false,false) (by decide) (false,true) (by decide)
    exact (by decide +kernel : ¬reward false (false,false) ≤ reward false (false,true) + 0) bad

-- A and B have identical outcomes. C is independent with lower
-- unconditional veto rate. All three gates cost one tick each.
inductive Test where
  | a | b | c

def correlated : List BitPair :=
  [(false,false),(false,true),(false,true),(false,true),
   (true,false),(true,true),(true,true),(true,true)]

def pass (w : BitPair) : Test → Bool
  | .a | .b => w.1
  | .c => w.2

def vetoes (t : Test) := (correlated.filter fun w => !pass w t).length

def ticks (w : BitPair) : List Test → Nat
  | [] => 0
  | t::ts => 1 + if pass w t then ticks w ts else 0

def spent (ts : List Test) := (correlated.map fun w => ticks w ts).sum

theorem dependentGates :
    vetoes .a = 4 ∧ vetoes .b = 4 ∧ vetoes .c = 2 ∧
    spent [.a,.b,.c] = 16 ∧ spent [.a,.c,.b] = 15 := by
  decide

-- With only one fixed Boolean observation, its pass branch cannot
-- certify failure of either named half-mass gate on all those rows.
theorem indicatorImpossible (ws : List W) (indicator veto : W → Bool)
    (enough : 0 < ws.length)
    (seen : 25 * (ws.filter indicator).length = 22 * ws.length)
    (half : 2 * (ws.filter veto).length = ws.length) :
    ¬ (∀ w ∈ ws, indicator w = true → veto w = true) := by
  intro all
  have within : (ws.filter indicator).length ≤ (ws.filter veto).length := by
    have keep : (ws.filter veto).filter indicator = ws.filter indicator := by
      rw [List.filter_filter]
      apply List.filter_congr
      intro w hw
      by_cases hit : indicator w = true
      · simp [hit,all w hw hit]
      · simp [hit]
    exact keep ▸ List.length_filter_le indicator (ws.filter veto)
  omega

end Inquiry15
