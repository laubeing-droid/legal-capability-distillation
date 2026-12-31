import Envelope34

namespace Proxy78
open Cell18 Envelope34

-- Use only a received upper bound. The unknown primary x is never an
-- argument to this contraction, nor is a list of possible worlds.
def tighten (a : Box) (z : Int) : Box := ⟨a.lo, min a.hi z⟩

theorem support (a : Box) (x z : Int) :
    (tighten a z).covers x ↔ a.covers x ∧ x ≤ z := by
  unfold Box.covers tighten
  simp only
  omega

theorem graphPort (g : Net) (a : Box) (z : Int) (tail : List Box)
    (port : Nat) (v : Int)
    (ok : certify g (tighten a z :: tail) port = some v)
    (x : Int) (xs : List Int) (prior : a.covers x) (boundX : x ≤ z)
    (rest : Covers tail xs) :
    ∃ ys, run g (x :: xs) = some ys ∧ ys[port]? = some v := by
  apply constantAt _ _ _ _ ok
  refine ⟨by simp [rest.1], ?_⟩
  intro i b h
  cases i with
  | zero =>
    have hb : tighten a z = b := Option.some.inj h
    exact ⟨x,rfl,hb ▸ (support a x z).mpr ⟨prior,boundX⟩⟩
  | succ i => exact rest.2 i b h

-- Simplest decision using only the top endpoint after tightening [0,u].
def stop (u t z : Int) := decide ((tighten ⟨0,u⟩ z).hi ≤ t)

theorem exactStop (u t z : Int) (nonempty : 0 ≤ min u z) :
    stop u t z = true ↔ ∀ x : Int, 0 ≤ x → x ≤ u → x ≤ z → x ≤ t := by
  simp only [stop,tighten,decide_eq_true_eq]
  constructor
  · intro x0 x hx hu hz
    omega
  · intro h
    exact h _ nonempty (by omega) (by omega)

-- Inputs are already authorized observations at one snapshot. No receipt,
-- malformed receipt and missing detail all fail closed. The flag means
-- the detail read was attempted, including a failed detail request.
def query (u t : Int) (proxy : Option Int) (detail : Unit → Option Int) :
    Option Bool × Bool :=
  match proxy with
  | none => (none,false)
  | some z =>
    if 0 ≤ z ∧ z ≤ u then
      if stop u t z then (some true,false)
      else match detail () with
        | some x => (if 0 ≤ x ∧ x ≤ z then some (decide (x ≤ t)) else none,true)
        | none => (none,true)
    else (none,false)

theorem lawful (u t x z : Int) (hx : 0 ≤ x) (hz : x ≤ z) (hu : z ≤ u) :
    query u t (some z) (fun _ => some x) = (some (decide (x ≤ t)), !stop u t z) ∧
    (stop u t z = true → ∀ f, query u t (some z) f = (some true,false)) := by
  have a : 0 ≤ z ∧ z ≤ u := ⟨by omega,hu⟩
  have b : 0 ≤ x ∧ x ≤ z := ⟨hx,hz⟩
  by_cases e : stop u t z = true
  · have d := (exactStop u t z (by omega)).mp e x hx (by omega) hz
    simp [query,a,e,d]
  · simp [query,a,b,e]

theorem sourceFailure :
    query 100 50 none (fun _ => some 20) = (none,false) ∧
    query 100 50 (some 101) (fun _ => some 20) = (none,false) ∧
    query 100 50 (some 80) (fun _ => none) = (none,true) ∧
    query 100 50 (some 80) (fun _ => some 90) = (none,true) ∧
    query 100 50 (some 50) (fun _ => some 90) = (some true,false) ∧
    decide ((90:Int) ≤ 50) = false := by
  decide

-- Weighted finite support. No assumption of independent prices.
structure Row where
  x : Int
  z : Int
  mass : Nat

def valid (u : Int) (r : Row) := decide (0 ≤ r.x ∧ r.x ≤ r.z ∧ r.z ≤ u)
def skip (u t : Int) (r : Row) := stop u t r.z

def need (u t : Int) (r : Row) :=
  (query u t (some r.z) (fun _ => some r.x)).2

def bill (f : Row → Nat) (rs : List Row) : Nat :=
  (rs.map fun r => r.mass * f r).sum

def hits (p : Row → Bool) := bill (fun r => if p r then 1 else 0)
def weight := bill (fun _ => 1)

theorem netBill (u t : Int) (rs : List Row) (ok : rs.all (valid u) = true)
    (front detail : Row → Nat) :
    bill (fun r => front r + if need u t r then detail r else 0) rs +
      bill (fun r => if skip u t r then detail r else 0) rs =
    bill front rs + bill detail rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    obtain ⟨a,b⟩ := ok
    obtain ⟨hx,hz,hu⟩ := of_decide_eq_true (show decide (0 ≤ r.x ∧ r.x ≤ r.z ∧ r.z ≤ u) = true from a)
    have eq : need u t r = !skip u t r := congrArg Prod.snd (lawful u t r.x r.z hx hz hu).1
    specialize ih b
    unfold bill at *
    simp only [Nat.mul_add] at ih
    cases e : skip u t r <;> simp only [List.map_cons,List.sum_cons,eq,e,
      Bool.not_true,Bool.not_false,Bool.false_eq_true,if_true,if_false,Nat.add_zero,Nat.mul_zero,
      Nat.mul_add] <;> omega

private theorem billConst (rs : List Row) (p : Row → Bool) (c : Nat) :
    bill (fun r => if p r then c else 0) rs = hits p rs * c ∧
    bill (fun _ => c) rs = weight rs * c := by
  induction rs with
  | nil => simp [bill,hits,weight]
  | cons r rs ih =>
    unfold hits weight bill at *
    cases e : p r <;> simp [e,Nat.add_mul,ih.1,ih.2]

theorem strictCost (u t : Int) (rs : List Row) (ok : rs.all (valid u) = true)
    (front detail : Nat) :
    let b := bill (fun r => front + if need u t r then detail else 0) rs
    b + hits (skip u t) rs * detail = weight rs * front + weight rs * detail ∧
    (b < weight rs * detail ↔ weight rs * front < hits (skip u t) rs * detail) := by
  have h := netBill u t rs ok (fun _ => front) (fun _ => detail)
  rw [(billConst rs (skip u t) detail).1, (billConst rs (skip u t) front).2,
    (billConst rs (skip u t) detail).2] at h
  exact ⟨h,by omega⟩

theorem coupledProxyContraction_strictlyReducesQueryCost (rs : List Row)
    (ok : rs.all (valid 100) = true) (pos : 0 < weight rs)
    (rate : 5 * hits (skip 100 50) rs = 4 * weight rs) :
    let b := bill (fun r => 1 + if need 100 50 r then 100 else 0) rs
    b = weight rs * 21 ∧ b < weight rs * 100 := by
  have h := (strictCost 100 50 rs ok 1 100).1
  dsimp
  omega

-- Finite event independence with denominators cleared. The proxy may be
-- probed through any predicate of its value, including a threshold.
def goal (t : Int) (r : Row) := decide (r.x ≤ t)
def opposite (t : Int) (r : Row) := !goal t r
def independent (rs : List Row) (t : Int) :=
  ∀ (a : Bool → Bool) (b : Int → Bool),
    hits (fun r => a (goal t r) && b r.z) rs * weight rs =
    hits (fun r => a (goal t r)) rs * hits (fun r => b r.z) rs

private theorem excluded (u t : Int) (rs : List Row) (ok : rs.all (valid u) = true) :
    hits (fun r => opposite t r && skip u t r) rs = 0 := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    specialize ih ok.2
    have h : 0 ≤ r.x ∧ r.x ≤ r.z ∧ r.z ≤ u := of_decide_eq_true ok.1
    have e : (opposite t r && skip u t r) = false := by
      by_cases k : r.x ≤ t
      · simp [opposite,goal,k]
      · have bad : ¬min u r.z ≤ t := by omega
        simp [skip,stop,tighten,bad]
    simp only [hits,bill] at *
    simp only [List.map_cons,List.sum_cons,e,Bool.false_eq_true,if_false,Nat.mul_zero,ih,Nat.zero_add]

theorem dependence (u t : Int) (rs : List Row) (ok : rs.all (valid u) = true)
    (stops : 0 < hits (skip u t) rs) (neg : 0 < hits (opposite t) rs) :
    ¬ independent rs t := by
  intro ind
  have eq := ind Bool.not (fun z => stop u t z)
  have zero : hits (fun r => !goal t r && stop u t r.z) rs = 0 :=
    excluded u t rs ok
  rw [zero,Nat.zero_mul] at eq
  exact Nat.ne_of_gt (Nat.mul_pos neg stops) eq.symm

-- Identical proxy marginal, but only the first distribution has a negative.
def varied : List Row := [⟨10,40,4⟩,⟨90,90,1⟩]
def quiet : List Row := [⟨10,40,4⟩,⟨45,90,1⟩]

theorem missingSupport :
    varied.all (valid 100) = true ∧ quiet.all (valid 100) = true ∧
    weight varied = 5 ∧ weight quiet = 5 ∧
    hits (skip 100 50) varied = 4 ∧ hits (skip 100 50) quiet = 4 ∧
    ¬ independent varied 50 ∧ independent quiet 50 ∧
    (45,40) ∉ quiet.map (fun r => (r.x,r.z)) ∧
    (45:Int) ∈ quiet.map Row.x ∧ (40:Int) ∈ quiet.map Row.z := by
  refine ⟨by decide,by decide,by decide,by decide,by decide,by decide,
    dependence 100 50 varied (by decide) (by decide) (by decide),?_,
    by decide,by decide,by decide⟩
  intro a b
  simp only [hits,bill,weight,quiet,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
  change (4*(if (a true && b 40) then 1 else 0) +
      (1*(if (a true && b 90) then 1 else 0) + 0))*5 =
    (4*(if a true then 1 else 0) + (1*(if a true then 1 else 0)+0)) *
    (4*(if b 40 then 1 else 0) + (1*(if b 90 then 1 else 0)+0))
  cases a true <;> simp <;> omega

theorem priceBoundary :
    bill (fun r => 80 + if need 100 50 r then 100 else 0) varied = weight varied * 100 ∧
    bill (fun r => 81 + if need 100 50 r then 100 else 0) varied > weight varied * 100 ∧
    bill (fun r => 1 + if need 100 50 r then 100 else 0) varied = 5 * 21 ∧
    bill (fun r => 1 + if need 100 50 r then 100 else 0) quiet = 5 * 21 := by
  decide

-- Binary questions have names and fixed prices. No extra observation or
-- adaptively chosen discount arises from querying an auxiliary bit.
section Product
variable {M A : Type}

inductive Tree (M A : Type) where
  | done (out : Bool)
  | main (i : M) (yes no : Tree M A)
  | aux (j : A) (yes no : Tree M A)

def plusCost (c : Nat) (r : Bool × Nat) := (r.1,c+r.2)

def play (p : M → Nat) (q : A → Nat) (x : M → Bool) (z : A → Bool) :
    Tree M A → Bool × Nat
  | .done b => (b,0)
  | .main i l r => plusCost (p i) (if x i then play p q x z l else play p q x z r)
  | .aux j l r => plusCost (q j) (if z j then play p q x z l else play p q x z r)

def erase (z : A → Bool) : Tree M A → Tree M Empty
  | .done b => .done b
  | .main i l r => .main i (erase z l) (erase z r)
  | .aux j l r => if z j then erase z l else erase z r

theorem eraseTrace (p : M → Nat) (q : A → Nat) (x : M → Bool) (z : A → Bool)
    (g : Tree M A) :
    let old := play p q x z g
    let new := play p Empty.elim x Empty.elim (erase z g)
    new.1 = old.1 ∧ new.2 ≤ old.2 := by
  induction g with
  | done b => exact ⟨rfl,Nat.le_refl _⟩
  | main i l r h₁ h₂ =>
    cases h : x i <;> simp only [erase,play,h,Bool.false_eq_true,if_true,if_false,plusCost]
    · exact ⟨h₂.1,Nat.add_le_add_left h₂.2 _⟩
    · exact ⟨h₁.1,Nat.add_le_add_left h₁.2 _⟩
  | aux j l r h₁ h₂ =>
    cases h : z j <;> simp only [erase,play,h,Bool.false_eq_true,if_true,if_false,plusCost]
    · exact ⟨h₂.1,Nat.le_trans h₂.2 (Nat.le_add_left _ _)⟩
    · exact ⟨h₁.1,Nat.le_trans h₁.2 (Nat.le_add_left _ _)⟩

def sliceCost (p : M → Nat) (q : A → Nat) (g : Tree M A)
    (xs : List (M → Bool)) (z : A → Bool) :=
  (xs.map fun x => (play p q x z g).2).sum

private theorem eraseSlice (p : M → Nat) (q : A → Nat) (g : Tree M A)
    (xs : List (M → Bool)) (z : A → Bool) :
    sliceCost p Empty.elim (erase z g) xs Empty.elim ≤ sliceCost p q g xs z := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih => exact Nat.add_le_add (eraseTrace p q x z g).2 ih

private theorem belowAvg {α : Type} (f : α → Nat) (ys : List α) (ne : ys ≠ []) :
    ∃ y ∈ ys, ys.length * f y ≤ (ys.map f).sum := by
  induction ys with
  | nil => contradiction
  | cons y ys ih =>
    by_cases e : ys = []
    · exact ⟨y, by simp, by simp [e]⟩
    obtain ⟨z,hz,le⟩ := ih e
    by_cases k : f y ≤ f z
    · refine ⟨y,by simp,?_⟩
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
      have l := Nat.le_trans (Nat.mul_le_mul_left ys.length k) le
      omega
    · refine ⟨z,List.mem_cons_of_mem _ hz,?_⟩
      simp only [List.length_cons,List.map_cons,List.sum_cons,Nat.succ_mul]
      omega

-- Lists give the two finite marginals by multiplicity. Correctness is
-- required on their product. The replacement uses no auxiliary question.
theorem productElimination (p : M → Nat) (q : A → Nat) (g : Tree M A)
    (xs : List (M → Bool)) (zs : List (A → Bool)) (nonempty : zs ≠ [])
    (goalM : (M → Bool) → Bool)
    (works : ∀ x ∈ xs, ∀ z ∈ zs, (play p q x z g).1 = goalM x) :
    ∃ pureTree : Tree M Empty,
      (∀ x ∈ xs, (play p Empty.elim x Empty.elim pureTree).1 = goalM x) ∧
      zs.length * sliceCost p Empty.elim pureTree xs Empty.elim ≤
        (zs.map (sliceCost p q g xs)).sum := by
  obtain ⟨z,hz,le⟩ := belowAvg (sliceCost p q g xs) zs nonempty
  exact ⟨erase z g,
    fun x hx => (eraseTrace p q x z g).1.trans (works x hx z hz),
    Nat.le_trans (Nat.mul_le_mul_left _ (eraseSlice p q g xs z)) le⟩

end Product

-- Independent marginals by repetition. The product list here describes
-- a distribution, not the implementation of a query.
def productRows (xs zs : List Int) : List Row :=
  xs.flatMap fun x => zs.map fun z => ⟨x,z,1⟩

private theorem factor (p q : Int → Bool) (xs zs : List Int) :
    hits (fun r => p r.x && q r.z) (productRows xs zs) = xs.countP p * zs.countP q := by
  let score := fun r : Row => r.mass * if (p r.x && q r.z) then 1 else 0
  have col (x : Int) :
      ((zs.map fun z => Row.mk x z 1).map score).sum = (if p x then 1 else 0) * zs.countP q := by
    induction zs with
    | nil => simp
    | cons z zs ih =>
      simp only [List.map_cons,List.sum_cons,List.countP_cons,ih]
      cases e : p x <;> simp [score,e,Nat.add_comm]
  change ((productRows xs zs).map score).sum = _
  induction xs with
  | nil => simp [productRows]
  | cons x xs ih =>
    change ((zs.map (fun z => Row.mk x z 1) ++ productRows xs zs).map score).sum = _
    rw [List.map_append,List.sum_append,col,ih,List.countP_cons,Nat.add_mul,Nat.add_comm]

theorem independentProduct (xs zs : List Int) (t : Int) :
    independent (productRows xs zs) t := by
  intro a b
  let p : Int → Bool := fun i => a (decide (i ≤ t))
  let all : Int → Bool := fun _ => true
  have mass : weight (productRows xs zs) = xs.countP all * zs.countP all := factor all all _ _
  have left : hits (fun r => a (goal t r)) (productRows xs zs) =
      xs.countP p * zs.countP all := by
    simpa only [all,p,goal,Bool.and_true] using factor p all xs zs
  have right : hits (fun r => b r.z) (productRows xs zs) =
      xs.countP all * zs.countP b := factor all b _ _
  have pair : hits (fun r => a (goal t r) && b r.z) (productRows xs zs) =
      xs.countP p * zs.countP b := factor p b _ _
  rw [mass,left,right,pair]
  simp [Nat.mul_left_comm,Nat.mul_comm,Nat.mul_assoc]

end Proxy78
