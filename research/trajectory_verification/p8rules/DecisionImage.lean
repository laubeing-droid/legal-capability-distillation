import Init

namespace DecisionImage

variable {A B : Type} [DecidableEq B]

-- Relevant interpretations and candidate interpretations have different sources.
-- A result may be a structured decision, including its evidence obligations.
def covered (f : A → B) (full seen : List A) :=
  full.all (fun x => seen.any (fun y => decide (f y = f x)))

theorem image (f : A → B) (full seen : List A) :
    covered f full seen = true ↔ full.map f ⊆ seen.map f := by
  simp only [covered,List.all_eq_true,List.any_eq_true,decide_eq_true_eq]
  constructor
  · intro h z hz
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
    exact List.mem_map.mpr (h x hx)
  · exact fun h x hx => List.mem_map.mp (h (List.mem_map.mpr ⟨x,hx,rfl⟩))

theorem complete (f : A → B) (full seen : List A) (all : full ⊆ seen) :
    covered f full seen = true :=
  (image _ _ _).mpr (List.map_subset f all)

def point (f : A → B) : List A → Option B
  | [] => none
  | x::xs => if xs.all (fun y => decide (f y = f x)) then some (f x) else none

theorem singleton (f : A → B) (seen : List A) (r : B) :
    point f seen = some r ↔ seen ≠ [] ∧ ∀ y ∈ seen, f y = r := by
  cases seen with
  | nil => simp [point]
  | cons x xs =>
    simp only [point,List.all_eq_true,decide_eq_true_eq]
    split <;> simp <;> grind

def answer (f : A → B) (full seen : List A) :=
  if covered f full seen then point f seen else none

theorem safe (f : A → B) (full seen : List A) (r : B)
    (ok : answer f full seen = some r) :
    seen ≠ [] ∧ (∀ x ∈ seen, f x = r) ∧ ∀ y ∈ full, f y = r := by
  unfold answer at ok
  split at ok
  · next h =>
    obtain ⟨n,s⟩ := (singleton _ _ _).mp ok
    refine ⟨n,s,?_⟩
    intro y hy
    obtain ⟨x,hx,e⟩ := List.mem_map.mp
      ((image _ _ _).mp h (List.mem_map.mpr ⟨y,hy,rfl⟩))
    exact e.symm.trans (s x hx)
  · contradiction

-- For a genuine candidate subset there is no loss of decisiveness on
-- a unanimous nonempty domain, even if interpretations have been merged.
theorem sharp (f : A → B) (full seen : List A) (r : B) (valid : seen ⊆ full) :
    answer f full seen = some r ↔ seen ≠ [] ∧ ∀ y ∈ full, f y = r := by
  constructor
  · intro ok
    have s := safe _ _ _ _ ok
    exact ⟨s.1,s.2.2⟩
  · rintro ⟨n,h⟩
    have c : covered f full seen = true := by
      obtain ⟨x,hx⟩ := List.exists_mem_of_ne_nil seen n
      simp only [covered,List.all_eq_true,List.any_eq_true,decide_eq_true_eq]
      exact fun y hy => ⟨x,hx,(h x (valid hx)).trans (h y hy).symm⟩
    rw [answer,if_pos c]
    exact (singleton _ _ _).mpr ⟨n,fun y hy => h y (valid hy)⟩

theorem disagree (f : A → B) (full seen : List A) (x y : A)
    (a : x ∈ full) (b : y ∈ full) (diff : f x ≠ f y) : answer f full seen = none := by
  cases e : answer f full seen with
  | none => rfl
  | some r =>
    have d := (safe _ _ _ _ e).2.2
    exact False.elim (diff ((d x a).trans (d y b).symm))

-- A normalized score table in thousandths. Even mass one may change
-- the result. No probabilistic error estimate follows from this example.
def candidates := [0,1,2]
def score : Nat → Nat
  | 0 => 955
  | 1 => 44
  | _ => 1
def cutoff := candidates.filter (fun i => decide (50 ≤ score i))
def hop (xs : List Nat) := xs ++ xs.map Nat.succ
def outcome (i : Nat) := decide (2 ≤ i)

theorem funnel :
    (candidates.map score).sum = 1000 ∧ cutoff = [0] ∧
    hop cutoff = [0,1] ∧ point outcome (hop cutoff) = some false ∧
    covered outcome candidates (hop cutoff) = false ∧
    answer outcome candidates (hop cutoff) = none ∧
    answer outcome candidates candidates = none ∧
    covered outcome candidates [0,2] = true ∧
    answer outcome candidates [] = none ∧
    answer (fun _ : Nat => 9) candidates (hop cutoff) = some 9 := by
  decide +kernel

-- Equal-width integer plane, orthogonal reflection. Any number of collinear
-- anchors leaves the transverse direction unconstrained.
abbrev Plane := Int × Int
def flip (v : Plane) : Plane := (v.1,-v.2)
def dot (u v : Plane) := u.1*v.1 + u.2*v.2
def loss (g : Plane → Plane) (a : Plane) :=
  ((g a).1 - a.1).natAbs + ((g a).2 - a.2).natAbs
def objective (g : Plane → Plane) (xs : List Plane) :=
  (xs.map (fun x => (loss g x)^2)).sum

theorem anchors (xs : List Int) (n : Nat) :
    (∀ u v, dot (flip u) (flip v) = dot u v) ∧
    (∀ g, objective flip (xs.map (fun x => (x,0))) ≤
      objective g (xs.map (fun x => (x,0)))) ∧
    loss flip (0,n) = 2*n := by
  have e : objective flip (xs.map (fun x => (x,0))) = 0 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      unfold objective at *
      rw [List.map_cons,List.map_cons,List.sum_cons,ih]
      simp [loss,flip]
  refine ⟨fun u v => ?_,fun g => e ▸ Nat.zero_le _,?_⟩
  · simp [dot,flip,Int.neg_mul_neg]
  · simp only [loss,flip]
    omega

end DecisionImage
