import Controlled

/- Piecewise affine inversion. Each equality concerns exact Int coordinates.
   Coefficients for different output coordinates may share the same tests.
   No topology, floating-point implementation or coverage oracle is assumed. -/
namespace Hinges
open Controlled

/-- One knot followed by the new slope and intercept. -/
structure Join where
  knot : Int
  slope : Int
  bias : Int

/-- Local checks on adjacent pieces, including continuity at each knot. -/
def Joined : Int → Int → List Join → Prop
  | _, _, [] => True
  | a, b, j :: js =>
      a * j.knot + b = j.slope * j.knot + j.bias ∧
      (∀ k, k ∈ js → j.knot ≤ k.knot) ∧ Joined j.slope j.bias js

def piece : Int → Int → List Join → Int → Int
  | a, b, [], x => a*x+b
  | a, b, j :: js, x =>
      if x ≤ j.knot then a*x+b else piece j.slope j.bias js x

/-- Recover the parameters using only slopes and knot positions. -/
def recover : Int → List Join → List (Int × Int)
  | _, [] => []
  | a, j :: js => (j.knot, j.slope-a) :: recover j.slope js

def bank : List (Int × Int) → Int → Int
  | [], _ => 0
  | (t,w) :: rest, x => w * relu (x-t) + bank rest x

private theorem dormant (js : List Join) (x a : Int)
    (later : ∀ j, j ∈ js → x ≤ j.knot) : bank (recover a js) x = 0 := by
  induction js generalizing a with
  | nil => rfl
  | cons j js ih =>
    have h := later j (by simp)
    have off : relu (x-j.knot) = 0 := by
      unfold relu
      split <;> omega
    have tail : ∀ k, k ∈ js → x ≤ k.knot := by
      intro k hk
      exact later k (by simp [hk])
    rw [recover, bank, off, ih j.slope tail, Int.mul_zero, Int.add_zero]

/-- Arbitrarily many ordered knots. Equality at a knot uses the left piece. -/
theorem recoverPieces (js : List Join) (a b x : Int) (ok : Joined a b js) :
    piece a b js x = a*x+b + bank (recover a js) x := by
  induction js generalizing a b with
  | nil => simp only [piece, recover, bank, Int.add_zero]
  | cons j js ih =>
    rw [Joined] at ok
    obtain ⟨matchAt, ordered, tail⟩ := ok
    by_cases h : x ≤ j.knot
    · have later : ∀ k, k ∈ j :: js → x ≤ k.knot := by
        intro k hk
        rcases List.mem_cons.mp hk with eq | ht
        · subst k
          exact h
        · exact Int.le_trans h (ordered k ht)
      rw [piece, if_pos h, dormant (j :: js) x a later, Int.add_zero]
    · have onSide : relu (x-j.knot) = x-j.knot := by
        unfold relu
        split <;> omega
      rw [piece, if_neg h, ih j.slope j.bias tail, recover, bank, onSide]
      simp only [Int.mul_sub, Int.sub_mul]
      omega

/-- At coincident knots it is the signed sum that is determined. -/
def mass : List (Int × Int) → Int → Int
  | [], _ => 0
  | (t,w) :: rest, x => w * (if x = t then 1 else 0) + mass rest x

private theorem atom (x t : Int) :
    relu (x+1-t) - relu (x-t) - (relu (x-t) - relu (x-1-t)) =
      (if x = t then 1 else 0) := by
  unfold relu
  by_cases h : x = t
  · rw [if_pos h]
    split <;> split <;> split <;> omega
  · rw [if_neg h]
    split <;> split <;> split <;> omega

private theorem curvature (terms : List (Int × Int)) (x : Int) :
    bank terms (x+1) - bank terms x - (bank terms x - bank terms (x-1)) =
      mass terms x := by
  induction terms with
  | nil => simp [bank, mass]
  | cons p ps ih =>
    obtain ⟨t,w⟩ := p
    have a := congrArg (fun z : Int => w*z) (atom x t)
    simp only [Int.mul_sub] at a
    simp only [bank, mass]
    omega

/-- Converse on the integer grid: three consecutive exact observations
    force the total signed coefficient at the central integer knot. -/
theorem forcedMass (terms : List (Int × Int)) (a b x : Int) (f : Int → Int)
    (fits : ∀ y, x-1 ≤ y → y ≤ x+1 → f y = a*y+b + bank terms y) :
    mass terms x = f (x+1) - f x - (f x - f (x-1)) := by
  have h := curvature terms x
  rw [fits (x+1) (by omega) (by omega), fits x (by omega) (by omega),
      fits (x-1) (by omega) (by omega)]
  simp only [Int.mul_add, Int.mul_sub, Int.mul_one]
  omega

/-- Interval identification with noisy observations. -/
theorem noisyMass (terms : List (Int × Int)) (a b x e : Int) (f : Int → Int)
    (fits : ∀ y, x-1 ≤ y → y ≤ x+1 →
      f y - e ≤ a*y+b + bank terms y ∧ a*y+b + bank terms y ≤ f y + e) :
    let observed := f (x+1) - f x - (f x - f (x-1))
    observed - 4*e ≤ mass terms x ∧ mass terms x ≤ observed + 4*e := by
  have exactFit := forcedMass terms a b x (fun y => a*y+b + bank terms y) (by intros; rfl)
  dsimp only at exactFit
  have left := fits (x-1) (by omega) (by omega)
  have mid := fits x (by omega) (by omega)
  have right := fits (x+1) (by omega) (by omega)
  omega

/- Multivariate case. The plane and extension arguments are functions;
   proving that supplied extensions are affine and that a geometric domain
   has the certified adjacency relation is a separate premise in applications. -/
variable {I C X : Type}

def total : List I → (I → Int) → Int
  | [], _ => 0
  | i :: rest, v => v i + total rest v

private theorem totalAppend (l r : List I) (v : I → Int) :
    total (l ++ r) v = total l v + total r v := by
  induction l with
  | nil => simp [total]
  | cons i l ih => simp only [List.cons_append, total, ih, Int.add_assoc]

private theorem totalAgree (l : List I) (u v : I → Int)
    (eq : ∀ i, i ∈ l → u i = v i) : total l u = total l v := by
  induction l with
  | nil => rfl
  | cons i l ih =>
    have hi := eq i (by simp)
    have ht : ∀ j, j ∈ l → u j = v j := by
      intro j hj
      exact eq j (by simp [hj])
    simp only [total, hi, ih ht]

/-- Connectivity permits traversing each oriented edge in either direction. -/
inductive Walk (edge : C → C → Prop) (root : C) : C → Prop where
  | start : Walk edge root root
  | forward {a b : C} : Walk edge root a → edge a b → Walk edge root b
  | reverse {a b : C} : Walk edge root b → edge a b → Walk edge root a

/-- The full list of tests is fixed. A local witness changes exactly one
    sign and gives the corresponding difference of affine *extensions*.
    The scalar coefficient for a plane must be shared across its edges. -/
def Cross (planes : List I) (active : C → I → Bool)
    (test : I → X → Int) (weight : I → Int) (ext : C → X → Int) (a b : C) : Prop :=
  ∃ (l r : List I) (i : I), planes = l ++ (i :: r) ∧
    active a i = false ∧ active b i = true ∧
    (∀ j, j ∈ l → active a j = active b j) ∧
    (∀ j, j ∈ r → active a j = active b j) ∧
    ∀ x, ext b x - ext a x = weight i * test i x

def linearTerm (active : C → I → Bool) (test : I → X → Int)
    (weight : I → Int) (c : C) (x : X) (i : I) : Int :=
  if active c i = true then weight i * test i x else 0

def remainder (planes : List I) (active : C → I → Bool)
    (test : I → X → Int) (weight : I → Int) (ext : C → X → Int)
    (c : C) (x : X) : Int :=
  ext c x - total planes (linearTerm active test weight c x)

private theorem cancelEdge (planes : List I) (active : C → I → Bool)
    (test : I → X → Int) (weight : I → Int) (ext : C → X → Int)
    (a b : C) (crossing : Cross planes active test weight ext a b) (x : X) :
    remainder planes active test weight ext a x =
    remainder planes active test weight ext b x := by
  obtain ⟨l,r,i,partition,off,onB,left,right,jump⟩ := crossing
  have agree (s : List I) (same : ∀ j, j ∈ s → active a j = active b j) :
      total s (linearTerm active test weight a x) =
      total s (linearTerm active test weight b x) := by
    apply totalAgree
    intro j hj
    unfold linearTerm
    rw [same j hj]
  have za : linearTerm active test weight a x i = 0 := by simp [linearTerm, off]
  have zb : linearTerm active test weight b x i = weight i * test i x := by
    simp [linearTerm, onB]
  have diff := jump x
  unfold remainder
  rw [partition]
  simp only [totalAppend, total, agree l left, agree r right, za, zb]
  omega

/-- Subtracting the active hinges in any root cell recovers one common
    residual. Weak inequalities allow a point to lie on several faces. -/
theorem glueCells (planes : List I) (active : C → I → Bool)
    (test : I → X → Int) (weight : I → Int) (ext : C → X → Int)
    (root c : C) (path : Walk (Cross planes active test weight ext) root c)
    (x : X) (signs : ∀ i, i ∈ planes →
      (active c i = true → 0 ≤ test i x) ∧ (active c i = false → test i x ≤ 0)) :
    ext c x = remainder planes active test weight ext root x +
      total planes (fun i => weight i * relu (test i x)) := by
  have common (d : C) (route : Walk (Cross planes active test weight ext) root d) :
      remainder planes active test weight ext d x =
      remainder planes active test weight ext root x := by
    induction route with
    | start => rfl
    | forward _ edge ih => exact (cancelEdge planes active test weight ext _ _ edge x).symm.trans ih
    | reverse _ edge ih => exact (cancelEdge planes active test weight ext _ _ edge x).trans ih
  have matchTerms : total planes (linearTerm active test weight c x) =
      total planes (fun i => weight i * relu (test i x)) := by
    apply totalAgree
    intro i hi
    have bound := signs i hi
    cases h : active c i with
    | false =>
      have le := bound.2 h
      have zz : relu (test i x) = 0 := by unfold relu; split <;> omega
      simp [linearTerm, h, zz]
    | true =>
      have le := bound.1 h
      have zz : relu (test i x) = test i x := by unfold relu; split <;> omega
      simp [linearTerm, h, zz]
  have base := common c path
  rw [← matchTerms, ← base]
  unfold remainder
  omega

end Hinges
