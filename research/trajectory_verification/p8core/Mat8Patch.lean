import Mat8Gauge

namespace Mat8Patch
open Mat8Calc Mat8Gauge
variable {m n r q : Nat}

-- A local affine chart is determined by its Jacobian and any one value.
structure Chart (n m : Nat) where
  J : Mat m n
  b : Vec m

def value (c : Chart n m) (x : Vec n) : Vec m :=
  fun i => mv c.J x i + c.b i

theorem displacement (c : Chart n m) (x y : Vec n) :
    minus (value c x) (value c y) = mv c.J (minus x y) := by
  rw [move]
  funext i
  simp only [minus,value]
  grind

private theorem assoc (A : Mat m r) (B : Mat r q) (C : Mat q n) :
    mm A (mm B C) = mm (mm A B) C := by
  funext i j
  exact congrFun (product A B (fun k => C k j)) i

-- On a chart with hidden Jacobian H, the two flanking maps are B then A.
def chart (A : Mat m r) (B : Mat r n) (c : Chart r r) : Chart n m :=
  ⟨mm A (mm c.J B),mv A c.b⟩

theorem physical (A : Mat m r) (B : Mat r n) (c : Chart r r) (x : Vec n) :
    value (chart A B c) x = mv A (value c (mv B x)) := by
  have a : minus (value c (mv B x)) c.b = mv c.J (mv B x) := by
    funext i
    simp only [value,minus]
    grind
  have p := move A (value c (mv B x)) c.b
  rw [a,product _ B,product] at p
  funext i
  have z := congrFun p i
  simp only [value,chart,minus] at z ⊢
  grind

def conjugate (g : Gauge r) (c : Chart r r) : Chart r r :=
  ⟨right g (left g c.J),applyG g c.b⟩

-- Both the slope matrix and the offset are conserved, including an inner bias.
theorem sameChart (g : Gauge r) (A : Mat m r) (B : Mat r n) (c : Chart r r) :
    chart (left g A) (right g B) (conjugate g c) = chart A B c := by
  have offset : mv (left g A) (applyG g c.b) = mv A c.b := by
    simpa only [transport] using localMap g A B (fun _ => c.b) (fun _ => 0)
  simp only [chart,conjugate,offset]
  rw [assoc,invariant,← assoc,invariant]

variable {ι : Type}

-- Shared endpoints allow propagation across cells. No slope is required at a kink.
inductive Linked (cell : ι → Vec n → Prop) (a : Vec n) : Vec n → Prop where
  | start : Linked cell a a
  | cross {x y} (c : ι) : Linked cell a x → cell c x → cell c y → Linked cell a y

def models (cell : ι → Vec n → Prop) (p : ι → Chart n m) (f : Vec n → Vec m) :=
  ∀ i x, cell i x → f x = value (p i) x

theorem rigidity (cell : ι → Vec n → Prop) (p q : ι → Chart n m)
    (f g : Vec n → Vec m) (u : models cell p f) (v : models cell q g)
    (same : ∀ i, (p i).J = (q i).J) (a x : Vec n) (path : Linked cell a x) :
    minus (f x) (g x) = minus (f a) (g a) := by
  induction path with
  | start => rfl
  | @cross x y i _ cx cy ih =>
    have d : minus (f y) (f x) = minus (g y) (g x) := by
      rw [u i y cy,u i x cx,v i y cy,v i x cx,displacement,displacement,same]
    rw [← ih]
    funext j
    have h := congrFun d j
    simp only [minus] at h ⊢
    grind

theorem anchored (cell : ι → Vec n → Prop) (p q : ι → Chart n m)
    (f g : Vec n → Vec m) (u : models cell p f) (v : models cell q g)
    (same : ∀ i, (p i).J = (q i).J) (a x : Vec n)
    (base : f a = g a) (path : Linked cell a x) : f x = g x := by
  have h := rigidity cell p q f g u v same a x path
  rw [base] at h
  funext j
  have d := congrFun h j
  simp only [minus] at d
  grind

def point (a : Rat) : Vec 1 := fun _ => a
def line (b : Rat) : Chart 1 1 := ⟨fun _ _ => 1,point b⟩
def split (rightSide : Bool) (x : Vec 1) :=
  if rightSide then 0 < x 0 else x 0 < 0
def jump (x : Vec 1) := if 0 < x 0 then value (line 1) x else value (line 0) x

theorem disconnected :
    let p := fun _ : Bool => line 0
    let q := fun i : Bool => if i then line 1 else line 0
    let f := value (line 0)
    models split p f ∧ models split q jump ∧
    (∀ i, (p i).J = (q i).J) ∧ f (point (-1)) = jump (point (-1)) ∧
    f (point 1) 0 ≠ jump (point 1) 0 ∧ ¬ Linked split (point (-1)) (point 1) := by
  intro p q f
  have u : models split p f := fun _ _ _ => rfl
  have v : models split q jump := by
    intro i x h
    cases i with
    | false =>
      change x 0 < 0 at h
      exact if_neg (Rat.not_lt.mpr (Rat.le_of_lt h))
    | true => exact if_pos h
  have same : ∀ i, (p i).J = (q i).J := by intro i; cases i <;> rfl
  have base : f (point (-1)) = jump (point (-1)) :=
    (if_neg (show ¬ 0 < point (-1) 0 by decide +kernel)).symm
  have ne : f (point 1) 0 ≠ jump (point 1) 0 := by
    change value (line 0) (point 1) 0 ≠ jump (point 1) 0
    decide +kernel
  exact ⟨u,v,same,base,ne,fun path => ne (congrFun (anchored _ _ _ _ _ u v same _ _ base path) 0)⟩

theorem missingAnchor :
    (line 0).J = (line 1).J ∧ value (line 0) (point 0) 0 ≠ value (line 1) (point 0) 0 := by
  exact ⟨rfl,by decide +kernel⟩

end Mat8Patch
