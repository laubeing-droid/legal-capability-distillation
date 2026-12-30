import Signed
import Issue17

namespace Charge17
open Clocked Bridge Costs17 Kernel17
variable {f : Origin.Image} {J X I O K : Type}

-- review covers other tests, materialization and arithmetic not included
-- in the selected input/table probe model. Rates require a physical witness.
def rates (r : Row f) (v : Rates) : Rates :=
  { v with
    assets := v.assets + assets r
    kernelCalls := v.kernelCalls + 1
    kernelPerCall := v.kernelPerCall + work r + Issue17.cap r * (v.wordBits+1) }

variable (d : Rig f J) (c : Window.Chart f) (r : Row f)

def cold :=
  assets r + 2*r.table.length + r.cols.length + Issue17.duplicateProbes r.table +
    Issue17.construction d r c.rows

-- One more readiness check and a reference comparison per row for Swap17.
def calibration := c.rows.length * (Issue17.pre r + 2*Issue17.upper r + 2)

variable [DecidableEq I] [DecidableEq O] (g : Finite.Data X I O K)
variable (fan n : Nat) (x : X) (prior : Nat)

def Funded : Prop :=
  ∀ (candidate chosen : Repair.Controller X I) (v : Rates) (limit : Nat),
    prior + (Issue17.buildCap r c.rows.length + calibration c r)*(v.wordBits+1) +
      hold g (rates r v) fan n ≤ limit →
    prior + (cold d c r + calibration c r)*(v.wordBits+1) +
      gross (rates r v) n (actual g candidate chosen n x) ≤ limit

theorem pay (h : Covered g fan n g.initial x) : Funded d c r g fan n x prior := by
  intro candidate chosen v limit room
  apply fund g fan n x h candidate chosen (rates r v)
  have a : cold d c r ≤ Issue17.buildCap r c.rows.length :=
    Issue17.buildBound d r c.rows
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add_right a _)) prior) _) room

end Charge17
