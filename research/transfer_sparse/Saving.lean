import Invoice
import Blind

namespace Saving
open Clocked Bridge Tickets
variable {f : Origin.Image} {J : Type} (d : Rig f J) (a : Slice f)
variable (c : Window.Chart f) (qs : Points f) (N : Nat)

-- Compare the actual price expression, not just the number of probes.
-- poly controls each named size, not a claimed running time on the axis.
theorem strict (z : Input f) (radix : 1 ≤ a.coordinate) (posOK : pos a z ≤ a.c.n)
    (C u t : Nat)
    (long : C^60*(u*60+1)^(u*60) ≤ t)
    (len : z.val.seen.length = (u*60+1)*t)
    (poly : Price.Sizes d a c.rows qs (c.events.map Prod.snd) c.k N
      (C*(z.val.seen.length+1)^u)) :
    Price.work d a c.rows qs (c.events.map Prod.snd) c.k N < Requests.extra d a := by
  have upper := (Price.polynomial d a c.rows qs (c.events.map Prod.snd) c.k N _ poly).1
  have legacy := Blind.legacy d a z radix posOK
  apply Nat.lt_of_le_of_lt upper
  apply Nat.lt_of_lt_of_le _ (Nat.le_trans legacy.1 legacy.2)
  rw [Nat.mul_pow,← Nat.pow_mul,len]
  exact Blind.separation (C^60) (u*60) t long

theorem repetitions (p l : Nat) :
    (l+1)*p*(a.c.n+1) ≤ (l+1)*p*Requests.extra d a :=
  Nat.mul_le_mul_left _ (Blind.axisCharge d a)

-- A path upper bound and a serial full replay bound are different
-- operations. Reuse the validated archive once, even on the empty tree.
def serial (setup : Nat) (per : Nat) (lens : List Nat) :=
  setup + (lens.map (fun l => (l+1)*per)).sum

theorem envelope (setup per : Nat) (lens : List Nat) (maxLen leaves : Nat)
    (depth : ∀ l ∈ lens, l ≤ maxLen) (count : lens.length ≤ leaves) :
    serial setup per lens ≤ setup + leaves * ((maxLen+1)*per) := by
  unfold serial
  apply Nat.add_le_add_left
  refine Nat.le_trans ?_ (Nat.mul_le_mul_right _ count)
  clear count
  induction lens with
  | nil => simp
  | cons k l ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul l.length,Nat.add_comm (l.length*_)]
    exact Nat.add_le_add
      (Nat.mul_le_mul_right _ (Nat.add_le_add_right (depth k (by simp)) 1))
      (ih (fun i m => depth i (List.mem_cons_of_mem _ m)))

end Saving
