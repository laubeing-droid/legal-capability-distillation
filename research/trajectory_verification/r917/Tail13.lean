import Bill78

namespace Tail13
open Bill78

def saved (xs : List Case) (d : Axis) : Int :=
  refBill (xs.filter (fun x => !x.fallback)) d - (first (xs.filter (fun x => !x.fallback)) d : Int)
def excess (xs : List Case) (d : Axis) : Int :=
  run (xs.filter (·.fallback)) d - (refBill (xs.filter (·.fallback)) d : Int)

theorem partition (xs : List Case) (d : Axis) :
    (refBill xs d : Int) - run xs d = saved xs d - excess xs d := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [saved,excess,first,refBill,run,total] at *
    cases h : x.fallback <;>
      simp only [List.filter_cons,h,Bool.not_true,Bool.not_false,Bool.false_eq_true,
        if_false,if_true,List.map_cons,List.sum_cons,Int.natCast_add] <;> omega

theorem strict (xs : List Case) (d : Axis) :
    run xs d < refBill xs d ↔ excess xs d < saved xs d := by
  have := partition xs d
  omega

def dot (f g : Case → Int) : List Case → Int
  | [] => 0
  | x::xs => x.mass * (f x * g x) + dot f g xs

private theorem sq (a : Int) : 0 ≤ a*a := by
  by_cases h : 0 ≤ a
  · exact Int.mul_nonneg h h
  · have p : 0 ≤ -a := by omega
    have eq : -a * -a = a*a := by grind
    exact eq ▸ (Int.mul_nonneg p p)

private theorem cross (a b : Int) (f g : Case → Int) (xs : List Case) :
    0 ≤ a*a*dot g g xs + b*b*dot f f xs - 2*a*b*dot f g xs := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih =>
    let v := a*g x-b*f x
    have eq : a*a*dot g g (x::xs) + b*b*dot f f (x::xs) - 2*a*b*dot f g (x::xs) =
        x.mass * (v*v) + (a*a*dot g g xs + b*b*dot f f xs - 2*a*b*dot f g xs) := by
      simp only [dot,v]
      grind
    rw [eq]
    exact Int.add_nonneg (Int.mul_nonneg (by omega) (sq v)) ih

theorem cauchy (xs : List Case) (f g : Case → Int) :
    dot f g xs * dot f g xs ≤ dot f f xs * dot g g xs := by
  induction xs with
  | nil => simp [dot]
  | cons x xs ih =>
    have h := Int.mul_nonneg (show 0 ≤ (x.mass : Int) by omega) (cross (f x) (g x) f g xs)
    have eq : dot f f (x::xs)*dot g g (x::xs) - dot f g (x::xs)*dot f g (x::xs) =
        (dot f f xs * dot g g xs - dot f g xs * dot f g xs) +
        x.mass * (f x*f x*dot g g xs + g x*g x*dot f f xs - 2*f x*g x*dot f g xs) := by
      simp only [dot]
      grind
    omega

def potential (xs : List Case) (d : Axis) := total xs (fun x => x.extra d)
def ind (n f : Int) (x : Case) := (if x.fallback then n else 0) - f
def cost (d : Axis) (n y : Int) (x : Case) := n*x.extra d - y

private theorem centered (xs : List Case) (d : Axis) (n f y : Int) :
    dot (ind n f) (cost d n y) xs =
      n*n*incurred xs d - n*y*called xs - n*f*potential xs d + f*y*population xs := by
  induction xs with
  | nil => simp [dot,incurred,called,potential,population,total]
  | cons x xs ih =>
    rw [dot,ih]
    cases h : x.fallback <;>
      simp [ind,cost,h,incurred,called,potential,population,total] <;> grind

def centeredCall (xs : List Case) := ind (population xs) (called xs)
def centeredExtra (xs : List Case) (d : Axis) := cost d (population xs) (potential xs d)

theorem covariance (xs : List Case) (d : Axis) :
    dot (centeredCall xs) (centeredExtra xs d) xs =
      (population xs : Int) * (population xs * (incurred xs d : Int) - called xs * (potential xs d : Int)) := by
  unfold centeredCall centeredExtra
  rw [centered]
  grind

def slack (xs : List Case) (d : Axis) : Int :=
  (population xs : Int) *
    ((population xs : Int) * ((refBill xs d : Int) - first xs d) - called xs * (potential xs d : Int))

theorem envelope (xs : List Case) (d : Axis) (positive : 0 < slack xs d)
    (guarded : dot (centeredCall xs) (centeredCall xs) xs *
      dot (centeredExtra xs d) (centeredExtra xs d) xs < slack xs d * slack xs d) :
    run xs d < refBill xs d := by
  have bound := Int.lt_of_le_of_lt (cauchy xs _ _) guarded
  have h : dot (centeredCall xs) (centeredExtra xs d) xs < slack xs d := by
    apply Classical.byContradiction
    intro fail
    have l := Int.le_of_not_gt fail
    have r := Int.mul_le_mul_of_nonneg_left l (Int.le_of_lt positive)
    have t := Int.mul_le_mul_of_nonneg_right l (Int.le_trans (Int.le_of_lt positive) l)
    omega
  rw [covariance] at h
  unfold slack at h
  rw [Bill78.split]
  apply Nat.lt_of_not_ge
  intro bad
  have le : (refBill xs d : Int) - first xs d ≤ incurred xs d := by omega
  have a := Int.mul_le_mul_of_nonneg_left le (show 0 ≤ (population xs : Int) by omega)
  have b := Int.mul_le_mul_of_nonneg_left
    (Int.sub_le_sub_right a (called xs * (potential xs d : Int))) (show 0 ≤ (population xs : Int) by omega)
  omega

theorem looseCap :
    let xs : List Case := [⟨1,true,fun _ => 12,fun _ => 9,fun _ => 1⟩]
    run xs .ops < refBill xs .ops ∧ incurred xs .ops ≤ called xs * 5 ∧
    first xs .ops + called xs * 5 ≥ refBill xs .ops := by decide +kernel

theorem positiveCovariance :
    let xs : List Case := [⟨1,false,fun _ => 10,fun _ => 1,fun _ => 0⟩,
      ⟨1,true,fun _ => 10,fun _ => 1,fun _ => 2⟩]
    0 < dot (centeredCall xs) (centeredExtra xs .ops) xs ∧
    incurred xs .ops * population xs < called xs * refBill xs .ops ∧
    printed xs .ops < refBill xs .ops * population xs := by decide +kernel


-- Each time slot of a unit-task trace has actual occupied lanes and a
-- drop of the longest remaining dependency chain. A short slot must
-- execute every ready vertex and therefore decrease the height.
structure Slot where
  used : Nat
  drop : Nat
  bytes : Nat

def work (xs : List Slot) := (xs.map Slot.used).sum
def span (xs : List Slot) := (xs.map Slot.drop).sum
def traffic (xs : List Slot) := (xs.map Slot.bytes).sum

def feasible (p b : Nat) (s : Slot) :=
  s.used ≤ p ∧ s.drop ≤ 1 ∧ s.bytes ≤ b

theorem lower (xs : List Slot) (p b : Nat) (fit : ∀ s ∈ xs, feasible p b s) :
    work xs ≤ p*xs.length ∧ span xs ≤ xs.length ∧ traffic xs ≤ b*xs.length := by
  induction xs with
  | nil => simp [work,span,traffic]
  | cons x xs ih =>
    obtain ⟨a,c,d⟩ := fit x (by simp)
    have e := ih (fun i h => fit i (by simp [h]))
    simp only [work,span,traffic,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,
      Nat.mul_one] at *
    omega

-- The upper bound excludes idle slots not justified by the height.
-- Stall and synchronization slots must be counted separately.
theorem brent (xs : List Slot) (p : Nat) (pos : 0 < p)
    (fills : ∀ s ∈ xs, s.used = p ∨ (0 < s.used ∧ s.drop = 1)) :
    p * xs.length ≤ work xs + (p-1)*span xs := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have le := ih (fun i h => fills i (by simp [h]))
    have bound : p ≤ x.used + (p-1)*x.drop := by
      rcases fills x (by simp) with a|⟨b,c⟩
      · omega
      · rw [c,Nat.mul_one]
        omega
    simp only [work,span,List.map_cons,List.sum_cons,List.length_cons,Nat.mul_add,Nat.mul_one] at *
    omega

-- Per-slot lists have one entry per live, distinct allocation.
def peak : List (List Nat) → Nat
  | [] => 0
  | xs::xss => max xs.sum (peak xss)

theorem resident (xss : List (List Nat)) (k : Nat) :
    peak xss ≤ k ↔ ∀ xs ∈ xss, xs.sum ≤ k := by
  induction xss with
  | nil => simp [peak]
  | cons _ _ ih => simp [peak,Nat.max_le,ih]

theorem stalls :
    let xs : List Slot := [⟨0,0,1⟩,⟨0,0,1⟩,⟨0,0,1⟩,⟨2,1,1⟩]
    (∀ x ∈ xs, feasible 2 1 x) ∧
    traffic xs = 4 ∧ work xs = 2 ∧ span xs = 1 ∧
    work xs + (2-1)*span xs < 2*xs.length ∧
    peak [[4,5]] = 9 ∧ peak [[4],[5]] = 5 := by
  simp [feasible,work,span,traffic,peak]

theorem serialQueue :
    let xs : List Slot := [⟨1,0,0⟩,⟨1,1,0⟩]
    (∀ x ∈ xs, feasible 1 1 x) ∧ span xs = 1 ∧ xs.length = 2 := by
  simp [feasible,span]

end Tail13
