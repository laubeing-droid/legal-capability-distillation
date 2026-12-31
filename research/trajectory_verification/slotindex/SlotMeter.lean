import SlotOrder
import PairBill

namespace SlotMeter
open ActionBank SlotTable

-- Separate record units. A quoted access can include the full width
-- of an address, an event comparison or a physical array copy.
structure Rate where
  setup : Nat
  length : Nat
  build : Nat
  space : Nat
  check : Event → Nat
  fetch : Event → Nat
  store : Event → Nat
  compare : Event → Event → Nat
  freeze : Nat
  hole : Nat
  emit : Nat

def touch (p : Rate) (t : Slots) (e : Event) :=
  p.check e + match t[e.serial]? with
  | none => 0
  | some none => p.fetch e + p.store e
  | some (some x) => p.fetch e + p.compare x e

-- Shadow interpreter. Bill the rejected step and stop on that step.
def trace (p : Rate) (t : Slots) : List Event → Option Slots × Nat
  | [] => (some t,0)
  | e::es =>
    let paid := touch p t e
    match put t e with
    | none => (none,paid)
    | some u =>
      let z := trace p u es
      (z.1,paid+z.2)

theorem result (p : Rate) (t : Slots) (xs : List Event) :
    (trace p t xs).1 = fill t xs := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih => cases h : put t x <;> simp [trace,fill,h,ih]

def Capped (p : Rate) (limit : Nat) :=
  ∀ e, p.check e + p.fetch e + p.store e ≤ limit ∧
    ∀ x, p.check e + p.fetch e + p.compare x e ≤ limit

theorem rows (p : Rate) (limit : Nat) (cap : Capped p limit) (t : Slots) (xs : List Event) :
    (trace p t xs).2 ≤ limit * xs.length := by
  induction xs generalizing t with
  | nil => simp [trace]
  | cons x xs ih =>
    have a := (cap x).1
    have cost : touch p t x ≤ limit := by
      unfold touch
      split
      · omega
      · exact (Nat.add_assoc _ _ _ ▸ a)
      · next y _ => exact (Nat.add_assoc _ _ _ ▸ (cap x).2 y)
    cases h : put t x with
    | none => simp only [trace,h,List.length_cons,Nat.mul_succ]; omega
    | some u =>
      have := ih u
      simp only [trace,h,List.length_cons,Nat.mul_succ]
      omega

def checks : List (Option Event) → Nat
  | [] => 0
  | none::_ => 1
  | some _::xs => 1 + checks xs

theorem holes (xs : List (Option Event)) :
    checks xs ≤ xs.length ∧ (xs.all Option.isSome = true → checks xs = xs.length) := by
  induction xs with
  | nil => simp [checks]
  | cons x xs ih =>
    cases x <;> simp only [checks,List.length_cons,List.all_cons,Bool.and_eq_true,
      Option.isSome_none,Option.isSome_some] <;> simp_all <;> omega

def finish (p : Rate) (t : Slots) : Option (List Event) × Nat :=
  let y := SlotOrder.collect t
  let endCost := p.freeze*t.size + p.hole*checks t.toList +
    if y.isSome then p.emit*t.size else 0
  (y,endCost)

def slope (p : Rate) (limit : Nat) :=
  p.length + p.build + p.space + limit + p.freeze + p.hole + p.emit

def run (p : Rate) (n : Nat) (a b : List Event) : Option (List Event) × Nat :=
  let m := a.length + b.length
  let entry := p.setup + p.length*m
  if n ≤ m then
    let z := trace p (Array.replicate n none) (a++b)
    let subtotal := entry + p.build*n + p.space*n + z.2
    match z.1 with
    | none => (none,subtotal)
    | some t =>
      let w := finish p t
      (w.1,subtotal+w.2)
  else (none,entry)

theorem replay (p : Rate) (n : Nat) (a b : List Event) :
    (run p n a b).1 = EventOrder.close n a b := by
  rw [← SlotOrder.equivalent]
  simp only [run,SlotOrder.close,result,segment,finish,bind,Option.bind]
  split
  · cases fill (Array.replicate n none) a with
    | none => rfl
    | some t => simp only; cases fill t b <;> rfl
  · rfl

theorem linear (p : Rate) (limit : Nat) (cap : Capped p limit) (n : Nat) (a b : List Event) :
    (run p n a b).2 ≤ slope p limit * (a.length+b.length) + p.setup := by
  let m := a.length+b.length
  let t := Array.replicate n (none : Option Event)
  have cost : (trace p t (a++b)).2 ≤ limit * m := by
    simpa [m] using rows p limit cap t (a++b)
  unfold run slope
  dsimp only
  simp only [Nat.add_mul]
  split
  · next h =>
    have u := Nat.mul_le_mul_left p.build h
    have v := Nat.mul_le_mul_left p.space h
    cases k : (trace p t (a++b)).1 with
    | none =>
      simp only [t,m] at k cost
      simp only
      omega
    | some x =>
      have g := k
      rw [result] at g
      have s := (extendsLog _ _ _ _ _ (start n) g).1
      have l := (holes x.toList).1
      rw [Array.length_toList] at l
      have c := Nat.mul_le_mul_left p.freeze (Nat.le_trans (Nat.le_of_eq s) h)
      have d := Nat.mul_le_mul_left p.hole (Nat.le_trans l (Nat.le_trans (Nat.le_of_eq s) h))
      have f := Nat.mul_le_mul_left p.emit (Nat.le_trans (Nat.le_of_eq s) h)
      simp only [t,m] at k cost
      simp only [finish]
      split <;> omega
  · omega

-- This comparison needs no assumption about the sorting constant.
-- oldRest and newRest must exclude any already common charges.
theorem saves (p : Rate) (limit : Nat) (cap : Capped p limit)
    (n : Nat) (a b out : List Event) (ok : EventOrder.close n a b = some out)
    (unit oldRest newRest : Nat) (positive : 1 ≤ unit)
    (size : slope p limit + (p.setup + newRest) < a.length+b.length) :
    (run p n a b).2 + newRest < PairBill.old unit oldRest a b := by
  apply PairBill.strict n a b out ok unit oldRest (slope p limit) (p.setup+newRest)
    _ positive size
  have := linear p limit cap n a b
  omega

end SlotMeter
