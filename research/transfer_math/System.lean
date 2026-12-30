import Program

namespace SystemProof
open Program LegalAnonymizer.Spec.DistillationBound Contracts
variable {I : Type} [DecidableEq I]

def changed (x y : I → Int) := fun i => decide (x i ≠ y i)

omit [DecidableEq I] in
theorem initial (x y : I → Int) : Clean (changed x y) (seed x) (seed y) := by
  intro i h
  simp [changed] at h
  simp [seed,h]

-- One tick per primitive. Append one scalar per tick. Shared-cache reads
-- cost one slot, and dependency testing is charged even for clean nodes.
def ticks (o : Op I) : Nat := 2*o.fan.length + 2

def base : List (Op I) → Nat
  | [] => 0
  | o :: p => ticks o + base p

def reserve : List (Op I) → Nat
  | [] => 0
  | o :: p => o.fan.length + 1 + ticks o + reserve p

def used : List (Op I) → (I → Bool) → Nat
  | [], _ => 0
  | o :: p, d => o.fan.length + 1 + (if touch d o.fan then ticks o else 1) +
      used p (advance d o)

theorem charge (p : List (Op I)) (d : I → Bool) : used p d ≤ reserve p := by
  induction p generalizing d with
  | nil => exact Nat.le_refl _
  | cons o p ih =>
    have h := ih (advance d o)
    rw [used, reserve]
    have n : 1 ≤ ticks o := by unfold ticks; omega
    split <;> omega

structure Instance (I : Type) where
  ops : List (Op I)
  old : I → Int
  proposed : I → Int
  center : I → Int
  width : I → Int
  focus : I
  protect : I → Prop
  permit : Prop
  setup : Nat
  resident : Nat
  budget : Stage
  price : Nat

variable (r : Instance I)
def mask := changed r.old r.proposed
def cached := run false r.ops (seed r.old)
def target := run true r.ops (seed r.center)
def radius (side : Bool) := radii side r.ops (seed r.center) r.width
def inside (x : I → Int) := Near (seed x) (seed r.center) r.width
def difference (i : I) := iabs (read (cached r i) - read (target r i))
def first := r.setup + base r.ops
def before : Stage := ⟨first r, first r, first r⟩
def extra (n : Nat) : Stage := ⟨n,n,first r+n⟩
def allowed := r.permit ∧ inside r r.proposed ∧
    ∀ j, r.protect j → marks r.ops (mask r) j = false

def lower := difference r r.focus - radius r true r.focus
def upper := radius r false r.focus + radius r true r.focus

def gate (pass : Nat) :=
  Retry pass r.resident (r.old ≠ r.proposed) (allowed r) r.budget
    (before r) (extra r (reserve r.ops)) (lower r) (upper r) r.price

def revised := (patch r.ops (tape r.ops (seed r.old)) (mask r)
    (seed r.proposed)).getD (cached r)

theorem matchesFull : revised r = run false r.ops (seed r.proposed) := by
  unfold revised mask
  rw [(update _ _ _ _ (initial r.old r.proposed)).1]
  rfl

def loss (x : I → Int) (s : Bank I) :=
  iabs (read (s r.focus) - read (run true r.ops (seed x) r.focus))

theorem bound (x : I → Int) (hx : inside r x) (hy : inside r r.proposed) :
    lower r ≤ loss r x (cached r) ∧ loss r x (revised r) ≤ upper r := by
  have a := enclose true r.ops (seed x) (seed r.center) r.width hx r.focus
  have b := enclose false r.ops (seed r.proposed) (seed r.center) r.width hy r.focus
  rw [← matchesFull r] at b
  have l := iabs_triangle (read (cached r r.focus)) (read (run true r.ops (seed x) r.focus))
    (read (target r r.focus))
  have u := iabs_triangle (read (revised r r.focus)) (read (target r r.focus))
    (read (run true r.ops (seed x) r.focus))
  rw [iabs_sub_comm (read (target r r.focus))] at u
  unfold lower upper difference loss
  unfold target radius at *
  omega

open Classical in
noncomputable def choose {V : Type} (yes no : V) := if gate r 1 then yes else no

noncomputable def result := choose r (revised r) (cached r)
noncomputable def evidence := choose r (tape r.ops (seed r.proposed)) (tape r.ops (seed r.old))
noncomputable def input := choose r r.proposed r.old
noncomputable def bill := choose r
  (Serial (before r) (extra r (used r.ops (mask r)))) (before r)
noncomputable def deviation (i : I) := choose r (radius r false i) (difference r i)
noncomputable def err (i : I) := deviation r i + radius r true i

theorem possible (x : I → Int) (hx : inside r x) :
    Near (result r) (run true r.ops (seed x)) (err r) := by
  intro i
  have a := enclose true r.ops (seed x) (seed r.center) r.width hx i
  have b : iabs (read (result r i) - read (target r i)) ≤ deviation r i := by
    by_cases g : gate r 1
    · simp only [result, deviation, choose, if_pos g, matchesFull]
      exact enclose false r.ops (seed r.proposed) (seed r.center) r.width g.2.2.1.2.1 i
    · simp [result, deviation, choose, g, difference]
  have h := iabs_triangle (read (result r i)) (read (target r i)) (read (run true r.ops (seed x) i))
  rw [iabs_sub_comm (read (target r i))] at h
  exact Int.le_trans h (Int.add_le_add b a)

theorem margin (x : I → Int) (hx : inside r x) (i j : I)
    (strict : err r i + err r j < read (result r i) - read (result r j)) :
    read (run true r.ops (seed x) j) < read (run true r.ops (seed x) i) := by
  have a := (iabs_le_iff _ _).mp (possible r x hx i)
  have b := (iabs_le_iff _ _).mp (possible r x hx j)
  omega

end SystemProof
