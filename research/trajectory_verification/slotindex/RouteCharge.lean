import IndexedGate
import FirstBill

namespace RouteCharge
open ActionBank BookClosure IndexedGate

structure Price where
  unit : Nat
  pair : Event → Event → Nat
  lookup : Nat
  append : Nat
  sortAndCheck : Nat → Nat → Nat
  slots : SlotMeter.Rate
  pick : Nat
  length : Nat

def rest (p : Price) (d : Packet) :=
  p.append * d.left.length +
    (PairBill.dual p.pair (d.left ++ d.right)).2 +
    match (FirstBill.pass d.left d.right).1 with
    | none => 0
    | some xs => p.sortAndCheck xs.length d.last

def ordinary (p : Price) (d : Packet) :=
  FirstBill.charge p.unit p.lookup (rest p d) d.left d.right

def selector (p : Price) (d : Packet) :=
  p.pick + p.length * (d.left.length + d.right.length)

-- A fallback is chosen before allocating the table. A collision or
-- missing slot is never a reason to try a weaker verifier.
def selected (p : Price) (policy : Plan) (d : Packet) :=
  selector p d + match route policy d with
    | .gap => 0
    | .small | .space => ordinary p d
    | .indexed => (SlotMeter.run p.slots d.last d.left d.right).2

theorem fallback (p : Price) (policy : Plan) (d : Packet)
    (skip : route policy d = .small ∨ route policy d = .space) :
    selected p policy d = selector p d + ordinary p d ∧
    merge policy d = closed d := by
  refine ⟨?_,ordered _ _⟩
  rcases skip with h|h <;> simp [selected,h]

theorem affine (p : Price) (policy : Plan) (d : Packet)
    (use : route policy d = .indexed) (limit : Nat) (cap : SlotMeter.Capped p.slots limit) :
    selected p policy d ≤
      (p.length + SlotMeter.slope p.slots limit)*(d.left.length+d.right.length) +
      (p.pick+p.slots.setup) := by
  have h := SlotMeter.linear p.slots limit cap d.last d.left d.right
  simp only [selected,use,selector,Nat.add_mul]
  omega

theorem strict (p : Price) (policy : Plan) (d : Packet) (xs : List Event)
    (use : route policy d = .indexed) (ok : closed d = some xs)
    (limit : Nat) (cap : SlotMeter.Capped p.slots limit) (unit : 1 ≤ p.unit)
    (large : p.length + SlotMeter.slope p.slots limit + (p.pick+p.slots.setup) <
      d.left.length+d.right.length) :
    selected p policy d < ordinary p d := by
  have h := PairBill.strict d.last d.left d.right xs ok p.unit (rest p d)
    _ _ (selected p policy d) unit large (affine _ _ _ use _ cap)
  exact Nat.lt_of_lt_of_le h (Nat.le_add_right _ _)

-- The old sort is priced only after a successful first pass. This
-- illustrative quote is an input contract, not a sort comparison count.
def table (storage : Nat) : SlotMeter.Rate :=
  ⟨1,1,1,storage,fun _ => 1,fun _ => 1,fun _ => 1,fun _ _ => 1,1,1,1⟩

def sample (storage : Nat) : Price :=
  ⟨1,fun x y => if x.serial = y.serial then 1 else 0,1,1,
    fun k n => k*(Nat.log2 k+1)+n,table storage,1,1⟩

theorem interval (policy : Plan) (d : Packet) (xs : List Event)
    (use : route policy d = .indexed) (ok : closed d = some xs)
    (large : 11 ≤ d.left.length + d.right.length) :
    selected (sample 1) policy d < ordinary (sample 1) d := by
  let m := d.left.length + d.right.length
  have cap : SlotMeter.Capped (sample 1).slots 3 := fun _ => ⟨Nat.le_refl 3,fun _ => Nat.le_refl 3⟩
  have a : selected (sample 1) policy d ≤ 10*m+2 := affine _ _ _ use _ cap
  have low : 11*m ≤ m*m := Nat.mul_le_mul_right m large
  have l := FirstBill.lower d.last d.left d.right xs ok 1 1 (rest (sample 1) d)
  change _ < FirstBill.charge 1 1 (rest (sample 1) d) d.left d.right
  rw [Nat.one_mul] at l
  unfold m at low a
  omega

open BatchCases (packet events firstTry)
def autoPlan : Plan := ⟨11,8,true⟩

-- Includes the successful original task. A tighter space allowance,
-- expensive cells and an immediate conflict are distinct cases.
theorem prices :
    let fallbackPlan := {autoPlan with maxCells := 7}
    let clash := {packet with left := firstTry::{firstTry with worker := 99}::packet.left}
    route autoPlan packet = .indexed ∧
    ordinary (sample 1) packet = 251 ∧ selected (sample 1) autoPlan packet = 102 ∧
    selected (sample 20) autoPlan packet = 254 ∧
    route fallbackPlan packet = .space ∧ selected (sample 1) fallbackPlan packet = 264 ∧
    route autoPlan clash = .indexed ∧
    ordinary (sample 1) clash = 14 ∧ selected (sample 1) autoPlan clash = 52 := by
  decide +kernel

end RouteCharge
