import Identity18
import Portfolio21
import Core20

namespace Limits21
open Identity18

-- One simultaneous alternative must actually belong to the family.
def different (ids : List Nat) (bits : Nat → Nat → Bool) (x : Nat)
    (keys : List Nat) :=
  ids.find? fun i => keys.all fun k => bits i k != bits x k

theorem jointChoice (ids : List Nat) (bits : Nat → Nat → Bool) (x : Nat)
    (keys : List Nat) :
    different ids bits x keys = none ↔
      ∀ i ∈ ids, ∃ k ∈ keys, bits i k = bits x k := by
  simp [different,List.find?_eq_none,List.all_eq_true]

def risk (ids : List Nat) (view : Nat → Nat) (x : Nat)
    (weight : Nat → Nat) (a b : Nat) :=
  let xs := support ids view x
  let den := (xs.map weight).sum
  decide (x ∈ ids ∧ 0 < den ∧ 0 < b) &&
    xs.all fun i => decide (b * weight i ≤ a * den)

theorem bounded (ids : List Nat) (view : Nat → Nat) (x : Nat)
    (w : Nat → Nat) (a b : Nat) :
    let mass := ((support ids view x).map w).sum
    risk ids view x w a b = true ↔ x ∈ ids ∧ 0 < mass ∧ 0 < b ∧
      ∀ i ∈ ids, view i = view x → b * w i ≤ a * mass := by
  simp only [risk,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,
    (exactSupport ids view x).2,and_assoc]
  grind

theorem concentrated :
    let t := fun i k : Nat => i == k+1
    let v := fun _ : Nat => 0
    let w := fun i : Nat => if i=0 then 98 else 1
    different [1,2] t 0 [0] = some 1 ∧ different [1,2] t 0 [1] = some 2 ∧
    different [1,2] t 0 [0,1] = none ∧
    (support [0,1,2] v 0).length = 3 ∧ risk [0,1,2] v 0 w 1 2 = false ∧
    risk [0,1,2] v 0 (fun _ => 1) 1 2 = true ∧
    risk [0,1,2] v 0 (fun _ => 0) 1 2 = false := by decide +kernel

-- Finite cohorts. Each gate must control survival on the remaining
-- cohort, not merely on the original population.
def survivors {W : Type} : List (W → Bool) → List W → List W
  | [], xs => xs
  | f::fs, xs => survivors fs (xs.filter f)

def controlled {W : Type} (a b : Nat) : List (W → Bool) → List W → Prop
  | [], _ => True
  | f::fs, xs => b * (xs.filter f).length ≤ a * xs.length ∧ controlled a b fs (xs.filter f)

theorem history {W : Type} (a b : Nat) (fs : List (W → Bool)) (xs : List W)
    (h : controlled a b fs xs) :
    b^fs.length * (survivors fs xs).length ≤ a^fs.length * xs.length := by
  induction fs generalizing xs with
  | nil => simp [survivors]
  | cons f fs ih =>
    rw [controlled] at h
    rw [survivors,List.length_cons,Nat.pow_succ,Nat.pow_succ]
    calc
      _ = b * (b^fs.length * (survivors fs (xs.filter f)).length) := by
        rw [← Nat.mul_assoc,Nat.mul_comm b]
      _ ≤ b * (a^fs.length * (xs.filter f).length) :=
        Nat.mul_le_mul_left b (ih _ h.2)
      _ = a^fs.length * (b * (xs.filter f).length) := by rw [Nat.mul_left_comm]
      _ ≤ _ := by rw [Nat.mul_assoc (a^fs.length) a]; exact Nat.mul_le_mul_left _ h.1

theorem retry :
    let fail := fun i : Nat => i < 5
    let lost := fun i : Nat => decide (fail i)
    let pop := List.range 10
    (pop.filter lost).length = 5 ∧ (survivors [lost,lost] pop).length = 5 ∧
    ¬controlled 1 2 [lost,lost] pop := by
  simp only [controlled]
  decide +kernel

-- Parallel hypotheses, keeping the premises of each branch.
def forecast (keys : List Nat) (licensed : List Nat → Bool) (value : List Nat → Nat) :=
  ((Portfolio21.lists keys).filter licensed).map fun a => (a,value a)

theorem lattice (keys : List Nat) (licensed : List Nat → Bool) (value : List Nat → Nat)
    (a : List Nat) (r : Nat) :
    ((a,r) ∈ forecast keys licensed value ↔ a.Sublist keys ∧ licensed a = true ∧ r = value a) ∧
    (forecast keys licensed value).length ≤ 2^keys.length := by
  constructor
  · simp only [forecast,List.mem_map,List.mem_filter,Portfolio21.catalog,Prod.mk.injEq]
    constructor
    · rintro ⟨z,⟨m,e⟩,rfl,rfl⟩
      exact ⟨m,e,rfl⟩
    · rintro ⟨m,e,rfl⟩
      exact ⟨_,⟨m,e⟩,rfl,rfl⟩
  · rw [forecast,List.length_map,← Portfolio21.count keys]
    exact List.length_filter_le _ _

theorem mixed :
    let val := fun a : List Nat => (if 1 ∈ a then 3 else 0) + (if 2 ∈ a then 5 else 0)
    ([1],3) ∈ forecast [1,2] (fun _ => true) val ∧ 3 ∉ [val [],val [1,2]] ∧
    ([1],3) ∉ forecast [1,2] (fun a => decide (1 ∈ a → 2 ∈ a)) val := by decide +kernel

end Limits21
