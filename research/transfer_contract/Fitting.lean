import Cut
import Rate

namespace Fitting
open Clocked Bridge LegalAnonymizer.Spec.DistillationBound
open Capacity16 (Pair term channel)

abbrev Rows := List (Nat × Int)
abbrev Pred := Nat → Int

def response (base : Int) (us : List Pair) : Pred := fun t => base + channel us t

def square (x : Int) := x*x

def sse (s : Rows) (p : Pred) :=
  Rate.total s (fun z => square (p z.1 - z.2))

def distance (s : Rows) (p q : Pred) :=
  Rate.total s (fun z => square (p z.1 - q z.1))

def cross (s : Rows) (p col : Pred) :=
  Rate.total s (fun z => 2 * (p z.1 - z.2) * col z.1)

def slope (s : Rows) (p : Pred) (price : Nat) (u : Pair) :=
  cross s p (term u) + price

def objective (s : Rows) (base : Int) (price : Nat) (us : List Pair) :=
  sse s (response base us) + (price:Int)*us.length

-- The finite pool is frozen before fitting. All rounding in a column
-- is performed before mixing. Mixed rounded gains would be nonlinear.
def inside (pool : List Pair) (u : Pair) :=
  pool.any fun v => decide (u.lo = v.lo ∧ u.hi = v.hi ∧ u.gain = v.gain)

def passes (s : Rows) (base : Int) (pool : List Pair) (price : Nat) (us : List Pair) :=
  let g := slope s (response base us) price
  pool.all (fun u => decide (u.lo < u.hi ∧ 0 ≤ g u)) &&
    us.all (fun u => inside pool u && decide (g u = 0))

def optimum (s : Rows) (base : Int) (pool : List Pair) (price : Nat) (us : List Pair) :=
  (∀ u ∈ us, u ∈ pool) ∧
  ∀ vs : List Pair, (∀ v ∈ vs, v ∈ pool) →
    objective s base price us + distance s (response base vs) (response base us) ≤
      objective s base price vs

private theorem expand (x y z b : Int) :
    square (y-z) - square (x-z) =
    square (y-x) + 2*(x-z)*(y-b) - 2*(x-z)*(x-b) := by
  unfold square
  grind

private theorem difference (s : Rows) (base : Int) (us vs : List Pair) :
    let p := response base us
    let q := response base vs
    sse s q - sse s p = distance s q p + cross s p (channel vs) - cross s p (channel us) := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    have h := expand (response base us z.1) (response base vs z.1) z.2 base
    rw [show response base vs z.1 - base = channel vs z.1 by unfold response; omega,
        show response base us z.1 - base = channel us z.1 by unfold response; omega] at h
    simp only [sse,distance,cross,Rate.total] at ih ⊢
    omega

private theorem splitCol (s : Rows) (p : Pred) (u : Pair) (us : List Pair) :
    cross s p (channel (u::us)) = cross s p (term u) + cross s p (channel us) := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    simp only [cross,Rate.total] at ih ⊢
    rw [channel,Int.mul_add]
    omega

private theorem inactive (s : Rows) (p : Pred) : cross s p (channel []) = 0 := by
  induction s with
  | nil => rfl
  | cons z s ih =>
    simp only [cross,Rate.total] at ih ⊢
    rw [channel,Int.mul_zero,Int.zero_add]
    exact ih

private theorem account (s : Rows) (p : Pred) (price : Nat) (us : List Pair) :
    cross s p (channel us) + (price:Int)*us.length = Rate.total us (slope s p price) := by
  induction us with
  | nil => simp [inactive,Rate.total]
  | cons u us ih =>
    rw [splitCol,List.length_cons,Rate.total,slope]
    have n : ((us.length + 1 : Nat) : Int) = (us.length:Int)+1 := by omega
    rw [n,Int.mul_add,Int.mul_one]
    omega

-- A computable lower bound even if some active costs are not zero.
theorem identity (s : Rows) (base : Int) (price : Nat) (us vs : List Pair) :
    let p := response base us
    let q := response base vs
    let g := slope s p price
    objective s base price vs - objective s base price us =
      distance s q p + Rate.total vs g - Rate.total us g := by
  have h := difference s base us vs
  have a := account s (response base us) price vs
  have b := account s (response base us) price us
  simp only [objective] at *
  omega

private theorem atLeast {X : Type} (xs : List X) (g : X → Int) (h : ∀ x ∈ xs, 0 ≤ g x) :
    0 ≤ Rate.total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    rw [Rate.total]
    exact Int.add_nonneg (h x (by simp)) (ih (fun i m => h i (List.mem_cons_of_mem _ m)))

private theorem zero {X : Type} (xs : List X) (g : X → Int) (h : ∀ x ∈ xs, g x = 0) :
    Rate.total xs g = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [Rate.total,h x (by simp),Int.zero_add]
    exact ih (fun i m => h i (List.mem_cons_of_mem _ m))

theorem gap (s : Rows) (base : Int) (pool : List Pair) (price : Nat) (us vs : List Pair)
    (dual : ∀ u ∈ pool, 0 ≤ slope s (response base us) price u)
    (legal : ∀ v ∈ vs, v ∈ pool) :
    objective s base price us + distance s (response base vs) (response base us) ≤
      objective s base price vs + Rate.total us (slope s (response base us) price) := by
  have h := identity s base price us vs
  have a := atLeast vs (slope s (response base us) price) (fun i m => dual i (legal i m))
  omega

private theorem belongs (pool : List Pair) (u : Pair) (h : inside pool u = true) :
    u ∈ pool := by
  obtain ⟨v,m,e⟩ := List.any_eq_true.mp h
  obtain ⟨a,b,c⟩ := of_decide_eq_true e
  have eq : u = v := by
    cases u
    cases v
    simp only at a b c
    rw [a,b,c]
  rw [eq]
  exact m

theorem optimal (s : Rows) (base : Int) (pool : List Pair) (price : Nat) (us : List Pair)
    (h : passes s base pool price us = true) : optimum s base pool price us := by
  simp only [passes,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  refine ⟨fun u m => belongs pool u (h.2 u m).1,?_⟩
  intro vs legal
  have z := zero us (slope s (response base us) price) (fun i m => (h.2 i m).2)
  have e := gap s base pool price us vs (fun i m => (h.1 i m).2) legal
  omega

theorem upper (s : Rows) (p : Pred) (b : Int) (h : ∀ z ∈ s, iabs (p z.1-z.2) ≤ b) :
    sse s p ≤ (s.length:Int)*(b*b) := by
  induction s with
  | nil => simp [sse,Rate.total]
  | cons z s ih =>
    have u := h z (by simp)
    have e := iabs_mul_le (Int.le_trans (iabs_nonneg _) u) u u
    have v := ((iabs_le_iff _ _).mp e).2
    have t := ih (fun i m => h i (List.mem_cons_of_mem _ m))
    have n : ((z::s).length : Int) = (s.length:Int)+1 := by simp
    rw [n,Int.add_mul,Int.one_mul]
    simp only [sse,Rate.total,square] at t ⊢
    omega

private theorem nonneg (x : Int) : 0 ≤ square x := by
  by_cases h : 0 ≤ x
  · exact Int.mul_nonneg h h
  · unfold square
    rw [← Int.neg_mul_neg x x]
    exact Int.mul_nonneg (by omega) (by omega)

theorem required (s : Rows) (base : Int) (pool : List Pair) (price : Nat) (us vs : List Pair)
    (cert : optimum s base pool price us)
    (legal : ∀ v ∈ vs, v ∈ pool)
    (b : Int) (near : ∀ z ∈ s, iabs (response base vs z.1 - z.2) ≤ b) :
    objective s base price us ≤ (s.length:Int)*(b*b) + (price:Int)*vs.length := by
  have n := atLeast s (fun z => square (response base vs z.1 - response base us z.1))
    (fun _ _ => nonneg _)
  have c := cert.2 vs legal
  have r := upper s (response base vs) b near
  unfold distance objective at c
  unfold objective
  omega

variable {f : Origin.Image} {J : Type} (d : Rig f J) (a : Slice f) (c : Window.Chart f)
variable (i : Reg f)

def data : Rows := c.rows.map fun z => (pos a z,Bridge.score d z i)
def cells := Capacity16.build 0 (Cut.model a i).origin (Cut.model a i).sent
def audit (pool : List Pair) (price : Nat) :=
  passes (data d a c i) (Cut.model a i).origin pool price (cells a i)
def Best (pool : List Pair) (price : Nat) :=
  optimum (data d a c i) (Cut.model a i).origin pool price (cells a i)

theorem certify (pool : List Pair) (price : Nat) (h : audit d a c i pool price = true) :
    Best d a c i pool price :=
  optimal _ _ _ _ _ h

variable [DecidableEq J]

theorem observed (qs : Tickets.Points f) (init : Input f) (B E : Int) (ed : Cut.Plan f)
    (verified : Panel.verify d a c qs init B E = true) (cutOK : Cut.test d a c ed = true)
    (j : Reg f) :
    sse (data d a c j) (fun t => Cut.score a t j) ≤ (c.rows.length:Int)*(a.c.noise*a.c.noise) := by
  simp only [Panel.verify,Bool.and_eq_true,List.all_eq_true] at verified
  have t := verified.1.2
  simp only [Tickets.check,Bool.and_eq_true] at t
  have hd := t.1.1.2
  have len : (data d a c j).length = c.rows.length := by simp [data]
  rw [← len]
  apply upper
  intro z m
  obtain ⟨u,mem,rfl⟩ := List.mem_map.mp m
  have h := verified.2 u mem
  simp only [Panel.row,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  change iabs (Cut.score a (pos a u) j - Bridge.score d u j) ≤ a.c.noise
  rw [(Cut.realized d a c ed cutOK hd j (pos a u)).1]
  exact (h.2 j (Tickets.allHeads a hd j)).2

-- Every strict sign column is realizable for the identity data matrix.
-- This concerns an explicit sign table, not every optimization method.
theorem patterns {I : Type} [DecidableEq I] (cols : List I) (tbl : List (I → Int))
    (nd : cols.Nodup) (valid : ∀ w ∈ tbl, ∀ k ∈ cols, w k = 0 ∨ w k = 1)
    (complete : ∀ w : I → Int, ∃ u ∈ tbl, ∀ i ∈ cols, u i = if 0 < w i then 1 else 0) :
    2^cols.length ≤ tbl.length := by
  let x : I → Int := fun _ => 1
  let c : Prune.Spec I := ⟨[x],[],tbl,cols,(fun _ _ => none),0⟩
  have mix : Prune.spliceOK c = true := by
    simp only [Prune.spliceOK,c,List.mem_singleton,List.all_eq_true,
      List.any_eq_true,decide_eq_true_eq]
    intro y e v mv i _
    subst y
    obtain ⟨u,m,h⟩ := complete (fun j => if j = i then 1 else v j)
    refine ⟨u,m,?_⟩
    intro j hj
    rw [h j hj]
    by_cases e : j = i
    · simp [e,x]
    · simp only [if_neg e]
      have r : v j = 0 ∨ v j = 1 := by
        exact valid v mv j hj
      split <;> omega
  obtain ⟨v,m,h⟩ := complete (fun _ => -1)
  exact Prune.editFloor c mix x (by simp [c]) v m nd (by
    intro j hj
    rw [h j hj]
    simp [x])

-- A per-summand second mask collapses the signed branch. This calculation
-- does not apply to a shared mask constraint on the sum of the branches.
def gate (b : Bool) (t : Int) := if b then t else 0
def aligned (b : Bool) (t : Int) := if b then 0 ≤ t else t ≤ 0

theorem column (first second pos : Bool) (t : Int)
    (localSign : aligned first (if pos then t else -t))
    (outer : aligned second (gate first t)) :
    gate second (gate first t) = if pos then Controlled.relu t else 0 := by
  cases first <;> cases second <;> cases pos <;>
    simp [aligned,gate,Controlled.relu] at * <;> (first | omega | split <;> omega)

structure Plane where
  a : Int
  b : Int
  c : Int

def oddNet (l : List Plane) (x y : Int) :=
  Rate.total l (fun u => u.c * Controlled.relu (u.a*x + u.b*y))

private theorem anti (x : Int) : Controlled.relu x - Controlled.relu (-x) = x := by
  unfold Controlled.relu
  split <;> split <;> omega

theorem six (l : List Plane) :
    oddNet l 1 0 - oddNet l (-1) 0 + oddNet l 0 1 - oddNet l 0 (-1) =
      oddNet l 1 1 - oddNet l (-1) (-1) := by
  induction l with
  | nil => rfl
  | cons u l ih =>
    have n (a b : Int) : -a + -b = -(a+b) := by omega
    simp only [oddNet,Rate.total,Int.mul_zero,Int.mul_one,Int.mul_neg,Int.add_zero,
      Int.zero_add,n] at ih ⊢
    have a := congrArg (fun z => u.c*z) (anti u.a)
    have b := congrArg (fun z => u.c*z) (anti u.b)
    have c := congrArg (fun z => u.c*z) (anti (u.a+u.b))
    simp only [Int.mul_sub,Int.mul_add] at a b c
    omega

private theorem lower (a b c d e f s : Int) (h : a+b+c+d+e+f = s) :
    s*s ≤ 6*(square a + square b + square c + square d + square e + square f) := by
  have step (v : Int) : 12*(s*v) ≤ 36*square v + s*s := by
    have t := nonneg (6*v-s)
    unfold square at *
    grind
  have u := congrArg (fun z => s*z) h
  simp only [Int.mul_add] at u
  have i := step a
  have j := step b
  have k := step c
  have m := step d
  have n := step e
  have p := step f
  omega

def penalty (l : List Plane) (s : Int) :=
  square (s - oddNet l 1 0) + square (oddNet l (-1) 0) +
  square (-oddNet l 0 1) + square (oddNet l 0 (-1)) +
  square (oddNet l 1 1) + square (-oddNet l (-1) (-1))

theorem maskGap (l : List Plane) (s : Int) (pos : 0 < s) : s*s < 8*penalty l s := by
  have h := six l
  have up : s*s ≤ 6*penalty l s := by
    unfold penalty
    apply lower
    omega
  have nz := Int.mul_pos pos pos
  omega

def deep (x y : Int) := Controlled.relu (Controlled.relu x - Controlled.relu y)

theorem target : [deep 1 0, deep (-1) 0, deep 0 1, deep 0 (-1), deep 1 1, deep (-1) (-1)] =
    [1,0,0,0,0,0] := by decide

end Fitting
