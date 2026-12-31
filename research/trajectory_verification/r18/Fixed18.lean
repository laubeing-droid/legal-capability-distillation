import Init

namespace Fixed18

-- Bipartite maximum closure. Source -> reward j has capacity value j.
-- Each prerequisite edge goes from reward to operation. Operation i ->
-- sink has capacity fee i. Both shores use their own identifier space.
abbrev Choice := Nat → Bool

structure Reward where
  key : Nat
  requires : List Nat
  value : Nat
  deriving DecidableEq

structure System where
  items : List Reward
  ops : List Nat
  fee : Nat → Nat
  ids : (items.map Reward.key).Nodup
  once : ops.Nodup
  known : ∀ r ∈ items, r.requires ⊆ ops

def feasible (x : Choice) (r : Reward) := r.requires.all x
def weight (rs : List Reward) := (rs.map Reward.value).sum
def gain (rs : List Reward) (x : Choice) :=
  (rs.map fun r => if feasible x r then r.value else 0).sum

def price (d : System) (x : Choice) :=
  (d.ops.map fun i => if x i then d.fee i else 0).sum

def net (d : System) (x : Choice) : Int := (gain d.items x : Int) - price d x
def barrier (d : System) := weight d.items + 1

def lost (rs : List Reward) (y : Choice) :=
  (rs.map fun r => if y r.key then 0 else r.value).sum
def broken (rs : List Reward) (x y : Choice) :=
  (rs.map fun r => if y r.key then (r.requires.filter fun i => !x i).length else 0).sum

def cut (d : System) (x y : Choice) :=
  price d x + lost d.items y + barrier d * broken d.items x y

def close (d : System) (x : Choice) : Choice := fun j =>
  d.items.any fun r => decide (r.key = j) && feasible x r

private theorem unique (rs : List Reward) (h : (rs.map Reward.key).Nodup)
    (r s : Reward) (a : r ∈ rs) (b : s ∈ rs) (key : r.key = s.key) : r = s := by
  induction rs with
  | nil => contradiction
  | cons t ts ih =>
    obtain ⟨ne,nd⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp a with rfl|ar <;> rcases List.mem_cons.mp b with rfl|br
    · rfl
    · exact False.elim (ne (List.mem_map.mpr ⟨s,br,key.symm⟩))
    · exact False.elim (ne (List.mem_map.mpr ⟨r,ar,key⟩))
    · exact ih nd ar br

theorem selects (d : System) (x : Choice) (r : Reward) (m : r ∈ d.items) :
    close d x r.key = feasible x r := by
  apply Bool.eq_iff_iff.mpr
  simp only [close,List.any_eq_true,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨s,a,e,v⟩
    rw [unique _ d.ids _ _ a m e] at v
    exact v
  · exact fun a => ⟨r,m,rfl,a⟩

theorem legal (rs : List Reward) (x y : Choice) :
    broken rs x y = 0 ↔ ∀ r ∈ rs, y r.key = true → feasible x r = true := by
  induction rs with
  | nil => simp [broken]
  | cons r rs ih =>
    simp only [broken,List.map_cons,List.sum_cons,Nat.add_eq_zero_iff] at *
    rw [ih]
    cases h : y r.key <;> simp [h,feasible,List.all_eq_true,List.filter_eq_nil_iff]

private theorem bestAt (rs : List Reward) (x y : Choice)
    (ok : ∀ r ∈ rs, y r.key = feasible x r) :
    lost rs y + gain rs x = weight rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    have a := ih (fun t m => ok t (by simp [m]))
    simp only [lost,gain,weight,List.map_cons,List.sum_cons] at *
    rw [ok r List.mem_cons_self]
    cases feasible x r <;> simp <;> omega

private theorem lower (rs : List Reward) (x y : Choice)
    (ok : ∀ r ∈ rs, y r.key = true → feasible x r = true) :
    weight rs ≤ lost rs y + gain rs x := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have a := ih (fun t m => ok t (by simp [m]))
    have b := ok r List.mem_cons_self
    simp only [lost,gain,weight,List.map_cons,List.sum_cons] at *
    cases h : y r.key <;> cases g : feasible x r <;> simp [h,g] at b ⊢ <;> omega

theorem identity (d : System) (x : Choice) :
    broken d.items x (close d x) = 0 ∧
    (cut d x (close d x) : Int) = (weight d.items : Int) - net d x := by
  have h := selects d x
  have e : broken d.items x (close d x) = 0 :=
    (legal _ _ _).mpr (fun r m b => (h r m).symm.trans b)
  have a := bestAt _ _ _ h
  refine ⟨e,?_⟩
  simp [cut,net,e]
  omega

theorem dominates (d : System) (x y : Choice) :
    cut d x (close d x) ≤ cut d x y := by
  have a := (identity d x).1
  have b := bestAt _ _ _ (selects d x)
  simp only [cut,a,Nat.mul_zero,Nat.add_zero]
  by_cases z : broken d.items x y = 0
  · have c := lower _ _ _ ((legal _ _ _).mp z)
    omega
  · have h := Nat.mul_le_mul_left (barrier d) (show 1 ≤ broken d.items x y by omega)
    rw [Nat.mul_one] at h
    unfold barrier at *
    omega

def minimum (d : System) (x y : Choice) :=
  ∀ a b, cut d x y ≤ cut d a b

theorem optimum (d : System) (x : Choice) :
    minimum d x (close d x) ↔ ∀ a, net d a ≤ net d x := by
  constructor
  · intro h a
    have g := h a (close d a)
    have u := (identity d x).2
    have v := (identity d a).2
    omega
  · intro h a b
    have g := h a
    have u := (identity d x).2
    have v := (identity d a).2
    have w := dominates d a b
    omega

theorem extract (d : System) (x y : Choice) (h : minimum d x y) :
    (∀ r ∈ d.items, y r.key = true → ∀ i ∈ r.requires, i ∈ d.ops ∧ x i = true) ∧
    (∀ a, net d a ≤ net d x) ∧
    (cut d x y : Int) = (weight d.items : Int) - net d x := by
  have a := dominates d x y
  have e := Nat.le_antisymm (h x (close d x)) a
  have b := (identity d x).2
  refine ⟨?_,(optimum d x).mp (fun u v => Nat.le_trans a (h u v)),by omega⟩
  let zero : Choice := fun _ => false
  have free : price d zero = 0 := by
    simp [price,zero]
    generalize d.ops = xs
    induction xs with
    | nil => rfl
    | cons i xs ih => simpa using ih
  have g := (identity d zero).2
  simp only [net,free] at g
  have k := h zero (close d zero)
  have z : broken d.items x y = 0 := by
    apply Nat.eq_zero_of_not_pos
    intro bad
    have p := Nat.mul_le_mul_left (barrier d) (show 1 ≤ broken d.items x y from bad)
    rw [Nat.mul_one] at p
    have right : cut d zero (close d zero) ≤ weight d.items := by omega
    have cheap := Nat.le_trans k right
    unfold cut at cheap
    unfold barrier at *
    omega
  intro r hr sel i hi
  exact ⟨d.known r hr hi,List.all_eq_true.mp ((legal _ _ _).mp z r hr sel) i hi⟩

-- Conjunctions are intersection closed. A single required list cannot
-- express a choice of two independent substitutes.
theorem intersection (r : Reward) (x y : Choice)
    (l : feasible x r = true) (h : feasible y r = true) :
    feasible (fun i => x i && y i) r = true := by
  exact List.all_eq_true.mpr fun i m => Bool.and_eq_true_iff.mpr
    ⟨List.all_eq_true.mp l _ m,List.all_eq_true.mp h _ m⟩

theorem orFails :
    ¬ ∃ r : Reward, ∀ x : Choice, feasible x r = (x 0 || x 1) := by
  rintro ⟨r,h⟩
  let a : Choice := fun i => i == 0
  let b : Choice := fun i => i == 1
  have e := intersection r a b (h a) (h b)
  rw [h] at e
  contradiction

-- Nonnegative sums of fixed conjunctions still cannot realize a
-- once-only OR reward. All terms see the same purchased operation set.
theorem supermodular (rs : List Reward) (x y : Choice) :
    gain rs x + gain rs y ≤ gain rs (fun i => x i || y i) +
      gain rs (fun i => x i && y i) := by
  induction rs with
  | nil => exact Nat.le_refl _
  | cons r rs ih =>
    have a := intersection r x y
    have b : feasible x r = true → feasible (fun i => x i || y i) r = true :=
      fun l => List.all_eq_true.mpr fun i m => Bool.or_eq_true_iff.mpr
        (.inl (List.all_eq_true.mp l i m))
    have c : feasible y r = true → feasible (fun i => x i || y i) r = true :=
      fun l => List.all_eq_true.mpr fun i m => Bool.or_eq_true_iff.mpr
        (.inr (List.all_eq_true.mp l i m))
    simp only [gain,List.map_cons,List.sum_cons] at ih ⊢
    grind

theorem noAdditiveClone :
    ¬ ∃ rs : List Reward, ∀ x : Choice, gain rs x = if x 0 || x 1 then 1 else 0 := by
  rintro ⟨rs,h⟩
  have q := supermodular rs (fun i => i == 0) (fun i => i == 1)
  simp [h] at q

end Fixed18
