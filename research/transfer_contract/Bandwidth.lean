import Meaning

namespace Bandwidth
open Clocked Bridge LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {J : Type}

-- Random-access bit probes. The address at depth j depends only on
-- the j answers already observed. A halted machine can pad its tape.
structure Reader where
  address : Nat → Nat → Nat
  decode : Nat → Int
  bits : Nat

def tape (r : Reader) (x : Nat → Bool) : Nat → Nat
  | 0 => 0
  | j+1 =>
    let z := tape r x j
    z+z+if x (r.address j z) then 1 else 0

theorem bound (r : Reader) (x : Nat → Bool) (b : Nat) : tape r x b < 2^b := by
  induction b with
  | zero => exact Nat.zero_lt_one
  | succ b ih =>
    rw [tape,Nat.pow_succ]
    dsimp only
    split <;> omega

def read (r : Reader) (x : Nat → Bool) := r.decode (tape r x r.bits)

variable (c : Window.Chart f) (a : Slice f) (r : Reader)
variable (store : Origin.Packet → Nat → Bool) (i : Reg f)

-- Check a proposed implementation on the same support used by the
-- signed response head. No oracle identity is assumed off support.
def check := c.rows.all fun x => decide (read r (store x.val) = Panel.value a (pos a x) i)

variable (d : Rig f J)

theorem lower {m : Nat} (points : Fin m → Input f)
    (inBook : ∀ j, points j ∈ c.rows)
    (cal : ∀ z ∈ c.rows, iabs (Panel.value a (pos a z) i - score d z i) ≤ a.c.noise)
    (gap : ∀ u v, u ≠ v → a.c.noise+a.c.noise <
      iabs (score d (points u) i - score d (points v) i))
    (runs : check c a r store i = true) :
    m ≤ 2^r.bits := by
  have near (j : Fin m) : iabs (score d (points j) i - read r (store (points j).val)) ≤ a.c.noise := by
    rw [iabs_sub_comm,of_decide_eq_true (List.all_eq_true.mp runs _ (inBook j))]
    exact cal _ (inBook j)
  let cut : Capacity.Cut (Fin m) Unit Nat Int :=
    { domain := fun _ => True
      side := fun _ => ()
      encode := fun j => tape r (store (points j).val) r.bits
      goal := fun j => score d (points j) i
      readout := fun _ u => r.decode u
      dist := fun u v => iabs (u-v)
      viaCenter := by
        intro u v z
        have k := distillation_pointwise_triangle u z v _ _ (Int.le_refl _) (Int.le_refl _)
        rw [iabs_sub_comm z v] at k
        exact k
      radius := fun _ => a.c.noise
      nonneg := fun j _ => Int.le_trans (iabs_nonneg _) (near j)
      fits := fun j _ => near j }
  let code : Nat → Fin (2^r.bits) := fun n =>
    if h : n < 2^r.bits then ⟨n,h⟩ else ⟨0,Nat.pow_pos (by decide)⟩
  apply Capacity.packing cut m (2^r.bits) id (fun _ => trivial) (fun _ _ => rfl) gap code
  intro u v same
  change code (tape r (store (points u).val) r.bits) = code (tape r (store (points v).val) r.bits) at same
  simp only [code,dif_pos (bound r _ r.bits)] at same
  exact congrArg Fin.val same

theorem floorFromRows [DecidableEq J] (qs : Tickets.Points f) (init : Input f) (B E : Int)
    (ok : Panel.verify d a c qs init B E = true) {m : Nat} (points : Fin m → Input f)
    (inBook : ∀ j, points j ∈ c.rows)
    (gap : ∀ u v, u ≠ v → a.c.noise+a.c.noise <
      iabs (score d (points u) i - score d (points v) i))
    (runs : check c a r store i = true) :
    m ≤ 2^r.bits := by
  refine lower c a r store i d points inBook ?_ gap runs
  simp only [Panel.verify,Bool.and_eq_true,List.all_eq_true] at ok
  have tk := ok.1.2
  simp only [Tickets.check,Bool.and_eq_true] at tk
  intro z hz
  have row := ok.2 z hz
  simp only [Panel.row,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at row
  exact (row.2 i (Tickets.allHeads a tk.1.1.2 i)).2

end Bandwidth
