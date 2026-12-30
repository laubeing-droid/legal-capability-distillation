import Inverse
import Rate
import Program

/- Offline robust program selection. The selector sees a fixed layout,
   change costs and interval probes. The teacher is a separate witness.
   The same file supplies every coordinate at every later input. -/
namespace Compiler
open LegalAnonymizer.Spec.DistillationBound

variable {X I V : Type}

/-- The decoder (including its layout) and input map are shared assets.
    Only the code among its first 2^bits entries is charged here. -/
structure Samples (X I : Type) where
  center : X → I → Int
  decode : Nat → List (Program.Op I)
  bits : Nat
  probes : I → Inverse.Probes X Nat
  cost : I → Inverse.Cost X
  first : X × I
  rest : List (X × I)

structure Fit (X I : Type) extends Samples X I where
  teacher : X → I → Int
  sound : ∀ i, Inverse.model (probes i) (cost i) (fun x => teacher x i)

def worst (g : V → Int) (a : V) (l : List V) :=
  g (Rate.pick (fun (_ : Unit) v => -g v) () a l)

theorem worstBound (g : V → Int) (a : V) (l : List V) (r : Int) :
    worst g a l ≤ r ↔ ∀ v, v ∈ a :: l → g v ≤ r := by
  let j := Rate.pick (fun (_ : Unit) v => -g v) () a l
  have h : j ∈ a :: l ∧ ∀ v, v ∈ a :: l → -g j ≤ -g v :=
    Rate.pickBest (fun (_ : Unit) v => -g v) () a l
  change g j ≤ r ↔ _
  constructor
  · intro q v hv
    have e := h.2 v hv
    omega
  · intro q
    exact q j h.1

variable [DecidableEq I]

def Samples.score (d : Samples X I) (k : Nat) (x : X) (i : I) :=
  Program.read (Program.run true (d.decode k) (Program.seed (d.center x)) i)

def Samples.risk (d : Samples X I) (k : Nat) (x : X) (i : I) :=
  let z := d.score k x i
  let a := z - Inverse.lower (d.probes i) (d.cost i) x
  let b := Inverse.upper (d.probes i) (d.cost i) x - z
  if a ≤ b then b else a

def Samples.loss (d : Samples X I) (k : Nat) :=
  worst (fun p : X × I => d.risk k p.1 p.2) d.first d.rest

/-- Prefix search. Code zero is the seed and is also allowed to tie. -/
def Samples.best (d : Samples X I) (n : Nat) :=
  Rate.pick (fun (_ : Unit) => d.loss) () 0 (List.range n)

theorem search (d : Samples X I) (n : Nat) (hn : 0 < n) :
    d.best n < n ∧ ∀ k, k < n → d.loss (d.best n) ≤ d.loss k := by
  have h : d.best n ∈ 0 :: List.range n ∧
      ∀ k, k ∈ 0 :: List.range n → d.loss (d.best n) ≤ d.loss k :=
    Rate.pickBest (fun (_ : Unit) => d.loss) () 0 (List.range n)
  constructor
  · rcases List.mem_cons.mp h.1 with eq | mem
    · rw [eq]
      exact hn
    · exact List.mem_range.mp mem
  · intro k hk
    exact h.2 k (List.mem_cons.mpr (Or.inr (List.mem_range.mpr hk)))

theorem refinement (d : Samples X I) (n m : Nat) (hn : 0 < n) (le : n ≤ m) :
    d.loss (d.best m) ≤ d.loss (d.best n) :=
  (search d m (Nat.lt_of_lt_of_le hn le)).2 _
    (Nat.lt_of_lt_of_le (search d n hn).1 le)

variable (c : Fit X I)

def Fit.code (s : Fit X I) := s.toSamples.best (2 ^ s.bits)
def Fit.ops (s : Fit X I) := s.decode s.code
def Fit.mid (s : Fit X I) (x : X) (i : I) :=
  Program.read (Program.run true s.ops (Program.seed (s.center x)) i)
def Fit.error (s : Fit X I) (x : X) (i : I) := s.toSamples.risk s.code x i
def Fit.limit (s : Fit X I) := s.toSamples.loss s.code

private theorem countPos (b : Nat) : 0 < (2 : Nat)^b :=
  Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.zero_le b)

theorem storage : c.code < 2 ^ c.bits :=
  (search c.toSamples _ (countPos c.bits)).1

/-- Exact robust radius for a fixed program at a single query.
    Extremal alternatives are allowed by the scalar observation contract. -/
theorem riskBound (k : Nat) (x : X) (i : I) (r : Int) :
    c.toSamples.risk k x i ≤ r ↔
    ∀ f, Inverse.model (c.probes i) (c.cost i) f →
      iabs (f x - c.toSamples.score k x i) ≤ r := by
  let p := c.probes i
  let t := c.cost i
  let z := c.toSamples.score k x i
  let a := z - Inverse.lower p t x
  let b := Inverse.upper p t x - z
  change (if a ≤ b then b else a) ≤ r ↔ ∀ f, Inverse.model p t f → iabs (f x - z) ≤ r
  constructor
  · intro hr f hf
    have pair : a ≤ r ∧ b ≤ r := by split at hr <;> omega
    obtain ⟨l,u⟩ := Inverse.sandwich p t f hf x
    apply (iabs_le_iff _ _).mpr
    unfold a b at pair
    omega
  · intro h
    have ok := (Inverse.realizable p t).mp ⟨_, c.sound i⟩
    obtain ⟨l,u⟩ := Inverse.extremal p t ok
    have left := (iabs_le_iff _ _).mp (h _ l)
    have right := (iabs_le_iff _ _).mp (h _ u)
    unfold a b
    split <;> omega

/-- Exact decision of robust feasibility over all files at this bit depth,
    simultaneously on all calibration queries. -/
theorem minimax (r : Int) :
    c.limit ≤ r ↔
    ∃ k, k < 2 ^ c.bits ∧ ∀ p, p ∈ c.first :: c.rest →
      ∀ f, Inverse.model (c.probes p.2) (c.cost p.2) f →
        iabs (f p.1 - c.toSamples.score k p.1 p.2) ≤ r := by
  constructor
  · intro h
    refine ⟨c.code, storage c, ?_⟩
    intro p hp
    exact (riskBound c c.code p.1 p.2 r).mp
      ((worstBound (fun q : X × I => c.error q.1 q.2) c.first c.rest r).mp h p hp)
  · rintro ⟨k,hk,g⟩
    have le : c.toSamples.loss c.code ≤ c.toSamples.loss k :=
      (search c.toSamples _ (countPos c.bits)).2 k hk
    apply Int.le_trans le
    apply (worstBound (fun q : X × I => c.toSamples.risk k q.1 q.2) c.first c.rest r).mpr
    intro p hp
    exact (riskBound c k p.1 p.2 r).mpr (g p hp)

/-- No calibration-membership requirement on the queried input. -/
theorem precision (x : X) (i : I) : iabs (c.teacher x i - c.mid x i) ≤ c.error x i :=
  (riskBound c c.code x i (c.error x i)).mp (Int.le_refl _) _ (c.sound i)

/-- A same-head calibration cover controls the out-of-set radius by the
    teacher change cost and the actual selected program's displacement. -/
theorem extension (x y : X) (i : I) (hy : (y,i) ∈ c.first :: c.rest) :
    c.error x i ≤ c.limit + (c.cost i).d x y + iabs (c.mid x i - c.mid y i) := by
  have atY : c.error y i ≤ c.limit :=
    (worstBound (fun p : X × I => c.error p.1 p.2) c.first c.rest c.limit).mp
      (Int.le_refl _) (y,i) hy
  apply (riskBound c c.code x i _).mpr
  intro f hf
  have e : iabs (f y - c.mid y i) ≤ c.limit :=
    (riskBound c c.code y i c.limit).mp atY f hf
  have h := (iabs_le_iff _ _).mp e
  have k := (iabs_le_iff _ _).mp (Int.le_refl (iabs (c.mid x i - c.mid y i)))
  have a := hf.1 x y
  have b := hf.1 y x
  rw [(c.cost i).sym y x] at b
  change iabs (f x - c.mid x i) ≤ _
  apply (iabs_le_iff _ _).mpr
  omega

/-- Extend a finite calibration certificate to a whole input box. The
    displacement charge is computed from the selected program's edges. -/
theorem box (x y : X) (i : I) (hy : (y,i) ∈ c.first :: c.rest) (b : I → Int)
    (inside : Program.Near (Program.seed (c.center x)) (Program.seed (c.center y)) b) :
    c.error x i ≤ c.limit + (c.cost i).d x y +
      Program.radii true c.ops (Program.seed (c.center y)) b i := by
  apply Int.le_trans (extension c x y i hy)
  exact Int.add_le_add (Int.le_refl _)
    (Program.enclose true c.ops _ _ b inside i)

end Compiler
