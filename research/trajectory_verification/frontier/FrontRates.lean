import FrontResult

namespace FrontRates
open CutScan CutBill WorkUnion

variable {α : Type}

private theorem rateCap (f : Nat → Nat) (xs : List Nat) (r : Nat) (h : ∀ i, f i ≤ r) :
    bill f xs ≤ xs.length * r := by
  induction xs with
  | nil => simp [bill]
  | cons x xs ih =>
    have z := h x
    simp only [bill,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
    omega

-- The price caps can vary across runs. Bounds on the cost of evaluating
-- the actual live predicate must be supplied, never inferred from row count.
theorem cap (p : Price α) (t : List (α × List Nat)) (a b : Nat)
    (row : ∀ x, p.row x ≤ a) (read : ∀ x i, p.query x i ≤ b) :
    invoice p t ≤ t.length * a + (hits t).length * b := by
  induction t with
  | nil => simp [invoice,hits,bill]
  | cons z t ih =>
    obtain ⟨x,js⟩ := z
    have u := rateCap _ js b (read x)
    have v := row x
    simp only [invoice,bill,hits,List.flatMap_cons,List.map_cons,List.sum_cons,
      List.length_cons,List.length_append,Nat.succ_mul,Nat.add_mul] at *
    omega

theorem guarded (p : Price DispatchBook.Line) (t : TaskBridge.Task)
    (w : Frontier17.World) (d : BookClosure.Packet) (a b g : Nat)
    (guard : DispatchBook.Line → Nat) (limit : ∀ x, guard x ≤ g)
    (row : ∀ x, p.row x ≤ a) (read : ∀ x i, p.query x i ≤ b) :
    let check := ScanCost.guardFee guard d.last d.statement
    let work := if FrontGate.within d then
      invoice p (log (FrontGate.query t w) true 0 d.statement) else 0
    check + work ≤ d.statement.length * (g+a) + d.last * b := by
  have u : bill guard d.statement ≤ d.statement.length*g := by
    generalize d.statement = ls
    induction ls with
    | nil => simp [bill]
    | cons x xs ih =>
      have z := limit x
      simp only [bill,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at *
      omega
  have v := (ScanCost.guardBound guard d.last d.statement).1
  rw [Nat.mul_add]
  cases l : FrontGate.within d with
  | false => simp only [Bool.false_eq_true,if_false]; omega
  | true =>
    have c := FrontGate.bounded t w d l
    have e := Nat.mul_le_mul_right a c.2.1
    have f := Nat.mul_le_mul_right b c.2.2.2.1
    have r := cap p (log (FrontGate.query t w) true 0 d.statement) a b row read
    simp only [if_true]
    omega

private theorem unit (xs : List Nat) : bill (fun _ => 1) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [bill] at *; omega

def flat : Price Nat := ⟨fun _ => 1,fun _ _ => 1⟩

private theorem plain (xs : List (Nat × List Nat)) :
    invoice flat xs = xs.length + (hits xs).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have u := unit x.2
    simp only [invoice,bill,flat,hits,List.map_cons,List.sum_cons,List.length_cons,
      List.flatMap_cons,List.length_append] at *
    omega

-- Charge one extra check and one cursor unit per input row, plus setup.
-- This is a family of prefix scans only, outside the receipt stage.
theorem strictFamily (n : Nat) (h : 5 ≤ n) :
    let old := log test false 0 (ladder n)
    let fresh := log test true 0 (ladder n)
    invoice flat fresh + (2*n+1) < invoice flat old := by
  intro old fresh
  have a := coverage test (ladder n)
  obtain ⟨_,_,u,v⟩ := scale n
  have e : fresh.length = old.length := by simpa using congrArg List.length a.1
  have f : (hits fresh).length = 2*n-1 := by
    unfold fresh
    rw [a.2.1,List.length_range,v]
  have j : (hits old).length = n*n := a.2.2.1.trans u
  have low := Nat.mul_le_mul_left n h
  rw [plain,plain,e,f,j]
  omega

end FrontRates
