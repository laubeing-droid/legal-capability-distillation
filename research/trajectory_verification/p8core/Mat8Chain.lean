import Mat8Calc

namespace Mat8Chain
open Mat8Calc

-- A stated operator bound is verified against every coefficient in a row.
-- Only the activation has a semantic contract on a declared interval/domain.
structure Layer (n m r : Nat) where
  W : Mat m n
  A : Mat m r
  B : Mat r n
  P : Mat n n
  bias : Vec m
  act : Fin m → Rat → Rat
  region : Fin m → Rat → Prop
  M : Rat
  eta : Rat
  lip : Rat
  gain : Rat
  eps : Rat
  defect : Rat
  signs : 0 ≤ M ∧ 0 ≤ eta ∧ 0 ≤ lip ∧ 0 ≤ gain ∧ 0 ≤ eps ∧ 0 ≤ defect
  compact : rows (mm A B) gain
  projected : rows (mm (delta W (mm A B)) P) eps
  global : rows (delta W (mm A B)) defect
  lipschitz : ∀ i a b, region i a → region i b → (act i a - act i b).abs ≤ lip * (a-b).abs

variable {n m r q : Nat}

def full (s : Layer n m r) (x : Vec n) : Vec m := fun i => mv s.W x i + s.bias i
def small (s : Layer n m r) (y : Vec n) : Vec m :=
  fun i => mv s.A (mv s.B y) i + s.bias i

def localOK (s : Layer n m r) (x y : Vec n) :=
  box x s.M ∧ box (minus x (mv s.P x)) s.eta ∧
  ∀ i, s.region i (full s x i) ∧ s.region i (small s y i)

def activate (s : Layer n m r) (v : Vec m) : Vec m := fun i => s.act i (v i)
def budget (s : Layer n m r) (e : Rat) :=
  s.lip*s.gain*e + s.lip*(s.eps*s.M+s.defect*s.eta)

private theorem bound3 (u v w a b c : Rat)
    (p : u.abs ≤ a) (q : v.abs ≤ b) (r : w.abs ≤ c) :
    (u+(v+w)).abs ≤ a+(b+c) := by
  have h := absPlus u (v+w)
  have k := absPlus v w
  grind

theorem one (s : Layer n m r) (x y : Vec n) (e : Rat)
    (ok : localOK s x y) (h : box (minus x y) e) (nn : 0 ≤ e) :
    box (minus (activate s (full s x)) (activate s (small s y))) (budget s e) := by
  obtain ⟨mx,res,inside⟩ := ok
  obtain ⟨a,b,c,_⟩ := s.signs
  have p := action _ _ s.compact h nn
  have u := action _ _ s.projected mx a
  have z := action _ _ s.global res b
  intro i
  apply Rat.le_trans (s.lipschitz i _ _ (inside i).1 (inside i).2)
  have g : full s x i - small s y i = mv s.W x i - mv (mm s.A s.B) y i := by
    simp only [full,small,product]
    grind
  rw [g,splitDefect _ _ s.P,budget,Rat.mul_assoc,← Rat.mul_add]
  exact Rat.mul_le_mul_of_nonneg_left (bound3 _ _ _ _ _ _ (p i) (u i) (z i)) c

inductive Chain : Nat → Nat → Type where
  | done {n : Nat} : Chain n n
  | more {n m r q : Nat} (s : Layer n m r) (tail : Chain m q) : Chain n q

def original {n q : Nat} (net : Chain n q) (x : Vec n) : Vec q :=
  match net with
  | .done => x
  | .more s tail => original tail (activate s (full s x))

def candidate {n q : Nat} (net : Chain n q) (y : Vec n) : Vec q :=
  match net with
  | .done => y
  | .more s tail => candidate tail (activate s (small s y))

def limit {n q : Nat} (net : Chain n q) (e : Rat) : Rat :=
  match net with
  | .done => e
  | .more s tail => limit tail (budget s e)

def ready {n q : Nat} (net : Chain n q) (x y : Vec n) : Prop :=
  match net with
  | .done => True
  | .more s tail => localOK s x y ∧ ready tail (activate s (full s x)) (activate s (small s y))

private theorem nextNonneg (s : Layer n m r) {e : Rat} (h : 0 ≤ e) : 0 ≤ budget s e := by
  obtain ⟨a,b,c,d,f,g⟩ := s.signs
  have t := Rat.mul_nonneg (Rat.mul_nonneg c d) h
  have p := Rat.mul_nonneg f a
  have z := Rat.mul_nonneg g b
  have u := Rat.mul_nonneg c (show 0 ≤ s.eps*s.M+s.defect*s.eta by grind)
  unfold budget
  grind

theorem propagate (net : Chain n q) (x y : Vec n) (e : Rat)
    (ok : ready net x y) (h : box (minus x y) e) (nn : 0 ≤ e) :
    box (minus (original net x) (candidate net y)) (limit net e) ∧ 0 ≤ limit net e := by
  induction net generalizing e with
  | done => exact ⟨h,nn⟩
  | more s tail ih =>
    rw [ready] at ok
    exact ih _ _ _ ok.2 (one s x y e ok.1 h nn) (nextNonneg s nn)

-- Kappa bounds the pairwise margin rows. A per-logit bound alone is insufficient.
def gaps (U : Mat m q) (w : Fin m) : Mat m q := fun j => minus (U w) (U j)
def score (U : Mat m q) (b : Vec m) (z : Vec q) : Vec m := fun i => mv U z i + b i

theorem stable (net : Chain n q) (x y : Vec n) (e : Rat)
    (ok : ready net x y) (h : box (minus x y) e) (nn : 0 ≤ e)
    (U : Mat m q) (b : Vec m) (w : Fin m) (gamma kappa : Rat)
    (cost : rows (gaps U w) kappa)
    (margin : ∀ j, j ≠ w →
      gamma ≤ score U b (original net x) w - score U b (original net x) j)
    (strict : kappa * limit net e < gamma) :
    ∀ j, j ≠ w → score U b (candidate net y) j < score U b (candidate net y) w := by
  intro j ne
  obtain ⟨error,pos⟩ := propagate net x y e ok h nn
  have z := action _ _ cost error pos j
  let T : Mat m q := fun _ => U w
  change (mv (delta T U) _ j).abs ≤ _ at z
  rw [move,perturb,perturb] at z
  have p := margin j ne
  have a (v : Rat) : v ≤ v.abs := by unfold Rat.abs; split <;> grind
  apply Rat.not_le.mp
  intro bad
  have c := Rat.le_trans (a _) z
  simp only [minus,score,T,mv] at c p bad
  grind

-- Zero projected mismatch can hide a nonzero action off the task subspace.
theorem residualNeeded :
    let W : Mat 1 2 := fun _ j => if j = 0 then 0 else 2
    let C : Mat 1 2 := fun _ _ => 0
    let P : Mat 2 2 := fun i j => if i = 0 ∧ j = 0 then 1 else 0
    let x : Vec 2 := fun j => if j = 0 then 0 else 1
    (∀ i j, mm (delta W C) P i j = 0) ∧
    minus x (mv P x) 1 = 1 ∧ mv W x 0 - mv C x 0 = 2 := by
  decide +kernel

theorem boundary :
    let U : Mat 2 1 := fun i _ => if i = 0 then 1 else -1
    let b : Vec 2 := fun _ => 0
    let x : Vec 1 := fun _ => 1
    let y : Vec 1 := fun _ => 0
    (minus x y 0).abs = 1 ∧ gaps U 0 1 0 = 2 ∧
    score U b x 0 - score U b x 1 = 2 ∧ score U b y 0 = score U b y 1 := by
  decide +kernel

end Mat8Chain
