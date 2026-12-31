import Init

namespace Shared18

-- One row per disjoint piece of work in a single, additive cost axis.
-- Keys in "byAny" are alternatives. Gains count once, even on overlap.
structure UnitWork where
  ticket : Nat
  byAny : List Nat
  value : Nat

abbrev Plan := List Nat
def covered (s : Plan) (x : UnitWork) :=
  x.byAny.any fun c => decide (c ∈ s)

def benefit (xs : List UnitWork) (s : Plan) :=
  (xs.map fun x => if covered s x then x.value else 0).sum

def novel (xs : List UnitWork) (s t : Plan) :=
  (xs.map fun x => if !covered s x && covered t x then x.value else 0).sum

def overlap (xs : List UnitWork) (s t : Plan) :=
  (xs.map fun x => if covered s x && covered t x then x.value else 0).sum

private theorem union (s t : Plan) (x : UnitWork) :
    covered (s++t) x = (covered s x || covered t x) := by
  apply Bool.eq_iff_iff.mpr
  simp [covered,List.any_eq_true]
  grind

theorem accounts (xs : List UnitWork) (s t : Plan) :
    benefit xs (s++t) = benefit xs s + novel xs s t ∧
    benefit xs t = novel xs s t + overlap xs s t := by
  induction xs with
  | nil => simp [benefit,novel,overlap]
  | cons x xs ih =>
    simp only [benefit,novel,overlap,List.map_cons,List.sum_cons,union] at *
    cases a : covered s x <;> cases b : covered t x <;> simp only
      [Bool.false_eq_true,Bool.not_true,Bool.not_false,Bool.and_true,Bool.and_false,
        Bool.or_false,Bool.or_true,if_true,if_false] <;> omega

theorem diminishing (xs : List UnitWork) (s t r : Plan) (sub : s ⊆ t) :
    novel xs t r ≤ novel xs s r := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have h : covered s x = true → covered t x = true := by
      simp only [covered,List.any_eq_true,decide_eq_true_eq]
      exact fun ⟨c,m,a⟩ => ⟨c,m,sub a⟩
    simp only [novel,List.map_cons,List.sum_cons] at *
    apply Nat.add_le_add _ ih
    split <;> split <;> simp_all <;> grind

-- Fees are per attempt. The extra entry can include set-dependent
-- verification, failed attempts or changed fallback work.
structure Account where
  rows : List UnitWork
  distinct : (rows.map UnitWork.ticket).Nodup
  fee : Nat → Nat
  extra : Plan → Nat

def spend (b : Account) (s : Plan) := (s.map b.fee).sum + b.extra s
def net (b : Account) (s : Plan) : Int := (benefit b.rows s : Int) - spend b s

theorem orderedGain (b : Account) (s t : Plan) :
    net b (s++t) - net b s =
      (novel b.rows s t : Int) - (t.map b.fee).sum -
      ((b.extra (s++t) : Int) - b.extra s) := by
  simp only [net,spend,(accounts b.rows s t).1,List.map_append,List.sum_append,Int.natCast_add]
  omega

theorem noDoubleCount (b : Account) (s t : Plan) :
    net b (s++t) = net b s + net b t - overlap b.rows s t -
      ((b.extra (s++t) : Int) - b.extra s - b.extra t) := by
  have h := accounts b.rows s t
  simp only [net,spend,List.map_append,List.sum_append,Int.natCast_add]
  omega

-- Separate ledgers. No coercion from a forecast to a measured outcome.
structure Comparison where
  expected : Account
  settled : Option Account

def realized (c : Comparison) (s : Plan) := c.settled.map fun b => net b s

theorem independent (x y : Account) (s : Plan) (obs : Option Account) :
    realized ⟨x,obs⟩ s = realized ⟨y,obs⟩ s := rfl

private def exampleBill (n : Nat) : Account :=
  ⟨[⟨1,[0,1],n⟩],by simp,fun _ => 6,fun _ => 0⟩

theorem duplicated :
    let b := exampleBill 10
    net b [0] = 4 ∧ net b [1] = 4 ∧ overlap b.rows [0] [1] = 10 ∧
    net b [0,1] = -2 ∧ net b [0,1] - net b [0] = -6 ∧
    realized ⟨b,none⟩ [0] = none ∧
    realized ⟨b,some (exampleBill 3)⟩ [0] = some (-3) := by decide +kernel

theorem interaction :
    let b : Account := ⟨[⟨1,[0],10⟩,⟨2,[1],10⟩],by decide,
      fun _ => 6,fun s => if s.length ≥ 2 then 11 else 0⟩
    overlap b.rows [0] [1] = 0 ∧ net b [0] = 4 ∧ net b [1] = 4 ∧
    net b [0,1] = -3 := by decide +kernel

end Shared18
