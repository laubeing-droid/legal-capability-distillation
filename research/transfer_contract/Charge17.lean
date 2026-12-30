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

-- Walk actual candidate rows, stopping after the first refused test.
-- Each row is padded to include its output and the independent reference.
def certifyBank (a : Slice f) (E : Int) : List (Input f) → Bool × Nat
  | [] => (true,0)
  | z::l =>
    let t := pos a z
    let y := Swap17.shadow r (Swap17.reduced a r) t
    let u := (Issue17.assess r y).2 + 2*Issue17.lane r y + 2
    if Swap17.bench a r t E then
      let rest := certifyBank a E l
      (rest.1,u + rest.2)
    else (false,u)

theorem calibrate (a : Slice f) (E : Int) :
    (certifyBank r a E c.rows).1 = Swap17.check a r c E ∧
    (certifyBank r a E c.rows).2 ≤ calibration c r := by
  unfold calibration Swap17.check
  induction c.rows with
  | nil => simp [certifyBank]
  | cons z l ih =>
    let y := Swap17.shadow r (Swap17.reduced a r) (pos a z)
    have h := (Issue17.readiness r y).2
    have k := Issue17.laneBound r y
    have t := ih.2
    dsimp only [y] at h k
    simp only [certifyBank,List.all_cons,List.length_cons]
    rw [Nat.succ_mul l.length]
    cases yes : Swap17.bench a r (pos a z) E with
    | true =>
      simp only [if_true,Bool.true_and,ih.1]
      exact ⟨trivial,by omega⟩
    | false =>
      simp only [Bool.false_eq_true,if_false,Bool.false_and]
      exact ⟨trivial,by omega⟩

variable [DecidableEq I] [DecidableEq O] (g : Finite.Data X I O K)
variable (fan n : Nat) (x : X) (prior : Nat)

def Funded : Prop :=
  ∀ (a : Slice f) (E : Int) (candidate chosen : Repair.Controller X I) (v : Rates) (limit : Nat),
    prior + (Issue17.buildCap r c.rows.length + calibration c r)*(v.wordBits+1) +
      hold g (rates r v) fan n ≤ limit →
    prior + (cold d c r + (certifyBank r a E c.rows).2)*(v.wordBits+1) +
      gross (rates r v) n (actual g candidate chosen n x) ≤ limit

theorem pay (h : Covered g fan n g.initial x) : Funded d c r g fan n x prior := by
  intro plan E candidate chosen v limit room
  apply fund g fan n x h candidate chosen (rates r v)
  have a : cold d c r ≤ Issue17.buildCap r c.rows.length :=
    Issue17.buildBound d r c.rows
  exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left
    (Nat.mul_le_mul_right _ (Nat.add_le_add a (calibrate c r plan E).2)) prior) _) room

end Charge17
