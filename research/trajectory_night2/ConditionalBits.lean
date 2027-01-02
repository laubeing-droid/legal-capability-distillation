import VisibleOrder

namespace ConditionalBits
open Lean.Grind ProperFibres
open scoped Classical
variable {X S Y Z U K : Type} [Field K] [LE K] [LT K]
  [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]

-- Only scalar laws. For log base 2 the tangent coefficient is 1 / ln 2.
structure Bits (K : Type) [Field K] [LE K] [LT K] where
  log : K → K
  two : log 2 = 1
  mul : ∀ x y, 0 < x → 0 < y → log (x*y) = log x + log y
  inc : ∀ x y, 0 < x → x < y → log x < log y
  gain : K
  pos : 0 < gain
  line : ∀ x, 0 < x → log x ≤ gain * (x-1)

structure Law (X K : Type) [Field K] [LT K] where
  xs : List X
  w : X → K
  pos : ∀ x ∈ xs, 0 < w x
  one : total xs w = 1

variable (b : Bits K) (P : Law X K)

def avg (P : Law X K) (f : X → K) := total P.xs (fun x => P.w x * f x)
def join (s : X → S) (y : X → Y) := fun x => (s x,y x)

noncomputable def H (b : Bits K) (P : Law X K) (s : X → S) :=
  VisibleOrder.info P.xs P.w (fun u => - b.log u) s
noncomputable def givenH (b : Bits K) (P : Law X K) (s : X → S) (y : X → Y) :=
  H b P (join s y) - H b P s
noncomputable def mutualInfo (b : Bits K) (P : Law X K)
    (s : X → S) (y : X → Y) (u : X → U) :=
  givenH b P s y - givenH b P (join s u) y

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem congr (xs : List X) (f g : X → K) (h : ∀ x ∈ xs, f x = g x) :
    total xs f = total xs g := congrArg List.sum (List.map_congr_left h)

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem constant (c : K) : avg P (fun _ => c) = c := by
  unfold avg
  rw [congr _ _ (fun x => c * P.w x) (by intros; grind), scale, P.one, Semiring.mul_one]

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem combine (f g : X → K) (c d : K) :
    avg P (fun x => c * f x + d * g x) = c * avg P f + d * avg P g := by
  unfold avg
  rw [← ProperFibres.split]
  apply congr
  intros
  grind

omit [LE K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem minus (f g : X → K) :
    avg P (fun x => f x - g x) = avg P f - avg P g := by
  have e := combine P f g 1 (-1)
  rw [show (fun x => f x - g x) = (fun x => 1 * f x + -1 * g x) by funext; grind,e]
  grind

theorem refineH (s : X → S) (y : X → Y)
    (h : VisibleOrder.Refines P.xs s y) : H b P y ≤ H b P s := by
  apply (VisibleOrder.order P.xs P.w _ s y P.pos _ h).1
  intro u v pu lt
  have := b.inc u v pu lt
  grind

theorem channel (s : X → S) (y : X → Y) (z : X → Z) (u : X → U)
    (readout : ∀ x ∈ P.xs, ∀ a ∈ P.xs, s x = s a → z x = z a → u x = u a) :
    mutualInfo b P s y u ≤ givenH b P s z := by
  have f := refineH b P (join (join s u) y) (join s y) (by
    intro x _ a _ h; simp [join] at h ⊢; grind)
  have g := refineH b P (join s z) (join s u) (by
    intro x hx a ha h; simp [join] at h ⊢; exact ⟨h.1,readout x hx a ha h.1 h.2⟩)
  unfold mutualInfo givenH
  grind

theorem chain (s : X → S) (y : X → Y) (u : X → U) :
    givenH b P s y ≤ givenH b P s u + givenH b P (join s u) y := by
  have f := refineH b P (join (join s u) y) (join s y) (by
    intro x _ a _ h; simp [join] at h ⊢; grind)
  unfold givenH
  grind

theorem logOne : b.log 1 = 0 := by
  have t := b.mul 1 1 OrderedRing.zero_lt_one OrderedRing.zero_lt_one
  rw [Semiring.one_mul] at t
  grind

theorem tangent {m W q : K} (hm : 0 < m) (hw : 0 < W) (hq : 0 < q) :
    m * (b.log W - b.log m + b.log q) ≤ b.gain * (W*q - m) := by
  let a := W*q / m
  have ha : 0 < a := by
    unfold a
    rw [Field.div_eq_mul_inv]
    exact OrderedRing.mul_pos (OrderedRing.mul_pos hw hq) (Field.IsOrdered.inv_pos_iff.mpr hm)
  have e : a*m = W*q := Field.div_mul_cancel (Preorder.ne_of_gt hm)
  have f := b.mul a m ha hm
  rw [e,b.mul _ _ hw hq] at f
  have t := OrderedRing.mul_le_mul_of_nonneg_left (b.line a ha) (Preorder.le_of_lt hm)
  rw [show b.log W - b.log m + b.log q = b.log a by grind]
  rw [show b.gain * (W*q-m) = m * (b.gain * (a-1)) by rw [← e]; grind]
  exact t

-- A subprobability on a finite cover. Unseen labels may carry zero.
def Budget (P : Law X K) (s : X → S) (y : X → Y) (q : S → Y → K) :=
  (∀ x ∈ P.xs, 0 < q (s x) (y x)) ∧
  ∀ a, (∃ x ∈ P.xs, s x = a) → ∃ ys : List Y, ys.Nodup ∧
    (∀ x ∈ P.xs, s x = a → y x ∈ ys) ∧ (∀ v ∈ ys, 0 ≤ q a v) ∧ total ys (q a) ≤ 1

theorem keys (xs : List X) (s : X → S) :
    ∃ ss : List S, ss.Nodup ∧ (∀ x ∈ xs, s x ∈ ss) := by
  induction xs with
  | nil => exact ⟨[],by simp⟩
  | cons x xs ih =>
    obtain ⟨ss,nd,h⟩ := ih
    by_cases m : s x ∈ ss
    · exact ⟨ss,nd,List.forall_mem_cons.mpr ⟨m,h⟩⟩
    · exact ⟨s x :: ss,List.nodup_cons.mpr ⟨m,nd⟩, List.forall_mem_cons.mpr
        ⟨by simp,fun a ha => List.mem_cons_of_mem _ (h a ha)⟩⟩

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem slice [DecidableEq S] (xs : List X) (s : X → S) (w : X → K) (x : X) :
    VisibleOrder.mass xs w s x = total (cell xs s (s x)) w := by
  unfold VisibleOrder.mass VisibleOrder.share cell total
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    by_cases h : s a = s x
    · simp [h,ih]
    · simp [h,Ne.symm h,ih,AddCommMonoid.zero_add]

omit [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem nested [DecidableEq S] [DecidableEq Y] (xs : List X) (s : X → S)
    (y : X → Y) (a : S) (v : Y) :
    cell (cell xs s a) y v = cell xs (join s y) (a,v) := by
  simp only [cell,List.filter_filter,join]
  apply List.filter_congr
  intros
  simp [Bool.and_comm]

omit [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K] in
theorem formula (s : X → S) (y : X → Y) :
    givenH b P s y = avg P (fun x =>
      b.log (VisibleOrder.mass P.xs P.w s x) -
      b.log (VisibleOrder.mass P.xs P.w (join s y) x)) := by
  unfold givenH
  change avg P (fun x => - b.log (VisibleOrder.mass P.xs P.w (join s y) x)) -
      avg P (fun x => - b.log (VisibleOrder.mass P.xs P.w s x)) = _
  rw [← minus]
  apply congrArg (avg P)
  funext; grind

-- Each conditional KL inequality uses only the scalar tangent at 1.
theorem localBound (s : X → S) (y : X → Y) (q : S → Y → K)
    (hq : Budget P s y q) (a : S) :
    total (cell P.xs s a) (fun x => P.w x *
      (b.log (VisibleOrder.mass P.xs P.w s x) -
       b.log (VisibleOrder.mass P.xs P.w (join s y) x) - - b.log (q (s x) (y x)))) ≤ 0 := by
  let xs := cell P.xs s a
  let W := total xs P.w
  by_cases h : xs = []
  · change total xs _ ≤ _
    simp [h,total]
  have hw := positive xs P.w (fun x hx => P.pos x (List.mem_filter.mp hx).1) h
  have m (x : X) (hx : x ∈ xs) : x ∈ P.xs ∧ s x = a := by
    simpa [xs,cell] using hx
  obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil _ h
  obtain ⟨ys,nd,cover,nonneg,bound⟩ := hq.2 a ⟨x,m x hx⟩
  have hit (x : X) (hx : x ∈ xs) := cover x (m x hx).1 (m x hx).2
  let mass := fun v => total (cell xs y v) P.w
  have sumMass : total ys mass = W := group xs y ys nd hit P.w
  let u := fun v => b.gain * W * q a v + (-b.gain) * mass v
  have rest : total ys u ≤ 0 := by
    unfold u
    rw [ProperFibres.split, sumMass]
    have hh : 0 < b.gain * W := OrderedRing.mul_pos b.pos hw
    have t := OrderedRing.mul_le_mul_of_nonneg_left bound (Preorder.le_of_lt hh)
    grind
  rw [← group xs y ys nd hit]
  refine Std.le_trans (b := total ys u) (compare _ _ _ ?_).1 rest
  intro v hv
  let zs := cell xs y v
  have tag (x : X) (hx : x ∈ zs) : x ∈ P.xs ∧ s x = a ∧ y x = v := by
    simp [zs,xs,cell] at hx
    exact ⟨hx.1,hx.2.2,hx.2.1⟩
  have reduce : total zs (fun x => P.w x *
      (b.log (VisibleOrder.mass P.xs P.w s x) -
       b.log (VisibleOrder.mass P.xs P.w (join s y) x) - - b.log (q (s x) (y x)))) =
      (b.log W - b.log (mass v) + b.log (q a v)) * mass v := by
    change _ = _ * total zs P.w
    rw [← scale]
    apply congr
    intro j hj
    obtain ⟨_,side,label⟩ := tag j hj
    have sa : VisibleOrder.mass P.xs P.w s j = W := by rw [slice,side]
    have ya : VisibleOrder.mass P.xs P.w (join s y) j = mass v := by
      rw [slice,show join s y j = (a,v) by simp [join,side,label],← nested]
    rw [sa,ya,side,label]
    grind
  change total zs _ ≤ u v
  rw [reduce]
  have rhs : u v = b.gain * (W * q a v - mass v) := by unfold u; grind
  rw [rhs, CommSemiring.mul_comm]
  by_cases em : zs = []
  · have z : mass v = 0 := by change total zs _ = _; simp [em,total]
    rw [z,Semiring.zero_mul]
    have f := OrderedRing.mul_nonneg (Preorder.le_of_lt hw) (nonneg v hv)
    exact OrderedRing.mul_nonneg (Preorder.le_of_lt b.pos) (by change 0 ≤ W * q a v at f; grind)
  · obtain ⟨j,hj⟩ := List.exists_mem_of_ne_nil _ em
    obtain ⟨inside,side,label⟩ := tag j hj
    have qp := hq.1 j inside
    rw [side,label] at qp
    exact tangent b (positive zs P.w (fun z hz => P.pos z (tag z hz).1) em) hw qp

theorem cross (s : X → S) (y : X → Y) (q : S → Y → K) (hq : Budget P s y q) :
    givenH b P s y ≤ avg P (fun x => -b.log (q (s x) (y x))) := by
  obtain ⟨ss,nd,full⟩ := keys P.xs s
  have h : givenH b P s y - avg P (fun x => -b.log (q (s x) (y x))) ≤ 0 := by
    rw [formula,← minus]
    unfold avg
    rw [← group P.xs s ss nd full]
    have z (ts : List S) : total ts (fun _ => (0:K)) = 0 := by
      unfold total
      induction ts with
      | nil => rfl
      | cons t ts ih => simp [ih, AddCommMonoid.zero_add]
    rw [← z ss]
    exact (compare _ _ _ (fun a _ => localBound b P s y q hq a)).1
  grind

end ConditionalBits
