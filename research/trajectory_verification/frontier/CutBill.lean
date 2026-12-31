import CutScan

namespace CutBill
open CutScan WorkUnion

variable {α : Type}

def high : List (α × Nat) → Nat
  | [] => 0
  | (_,n)::xs => max n (high xs)

def hits (t : List (α × List Nat)) := t.flatMap Prod.snd

-- A marker for each reached row survives, even when no probe was needed.
theorem rows (ds : List (α × Nat)) (warm : Bool) (i : Nat) :
    (allocate warm i ds).map Prod.fst = ds.map Prod.fst := by
  induction ds generalizing i with
  | nil => rfl
  | cons x ds ih => simp [allocate,ih]

theorem continuous (ds : List (α × Nat)) (i : Nat) :
    hits (allocate true i ds) = List.range' i (high ds - i) := by
  induction ds generalizing i with
  | nil => simp [allocate,hits,high]
  | cons x ds ih =>
    obtain ⟨x,n⟩ := x
    simp only [allocate,high,if_true,hits,List.flatMap_cons] at *
    rw [ih,show max i n = i+(n-i) by omega, List.range'_append_1]
    congr 1
    omega

theorem visits (ds : List (α × Nat)) :
    (hits (allocate false 0 ds)).length = bill Prod.snd ds := by
  induction ds with
  | nil => rfl
  | cons x ds ih => simp [hits,allocate,bill] at *; exact ih

theorem domain (ds : List (α × Nat)) (j : Nat) :
    j ∈ hits (allocate false 0 ds) ↔ j < high ds := by
  induction ds with
  | nil => simp [hits,allocate,high]
  | cons x ds ih =>
    simp only [allocate,Bool.false_eq_true,if_false,hits,List.flatMap_cons,
      List.mem_append,high] at *
    rw [ih,Nat.sub_zero,← List.range_eq_range',List.mem_range]
    omega

theorem coverage (q : Query α) (xs : List α) :
    (log q true 0 xs).map Prod.fst = (log q false 0 xs).map Prod.fst ∧
    hits (log q true 0 xs) = List.range (high (demands q xs)) ∧
    (hits (log q false 0 xs)).length = bill Prod.snd (demands q xs) ∧
    ∀ j, j ∈ hits (log q false 0 xs) ↔ j ∈ hits (log q true 0 xs) := by
  have h : Ready q.read 0 := by intro j e; omega
  rw [recorded _ _ _ _ h,recorded _ _ _ _ h,rows,rows,continuous,Nat.sub_zero,
    ← List.range_eq_range',visits]
  exact ⟨rfl,rfl,rfl,fun j => by rw [domain,List.mem_range]⟩

theorem work (q : Query α) (xs : List α) (limit : Nat)
    (bound : ∀ x ∈ xs, q.width x ≤ limit) :
    (demands q xs).length ≤ xs.length ∧ high (demands q xs) ≤ limit ∧
    bill Prod.snd (demands q xs) ≤ xs.length * limit := by
  induction xs with
  | nil => simp [high,demands,bill]
  | cons x xs ih =>
    have c := Nat.le_trans (split q 0 x (by intro j l; omega)).2.2.1 (bound x List.mem_cons_self)
    have t := ih (fun y m => bound y (.tail _ m))
    cases e : (step q 0 x).1 <;>
      simp [e,demands,high,bill,Nat.succ_mul] at * <;> omega

structure Price (α : Type) where
  row : α → Nat
  query : α → Nat → Nat

def invoice (p : Price α) (t : List (α × List Nat)) :=
  bill (fun z => p.row z.1 + bill (p.query z.1) z.2) t

-- Prices may vary both by sending record and by observed cut.
def omitted (p : Price α) (i : Nat) : List (α × Nat) → Nat
  | [] => 0
  | (x,n)::xs => bill (p.query x) (List.range (min i n)) + omitted p (max i n) xs

private theorem fragment (i n : Nat) :
    List.range' 0 (n-0) = List.range (min i n) ++ List.range' i (n-i) := by
  by_cases h : i ≤ n
  · rw [Nat.min_eq_left h,List.range_eq_range',Nat.sub_zero]
    have a := List.range'_append_1 (s:=0) (m:=i) (n:=n-i)
    rwa [Nat.zero_add,Nat.add_sub_of_le h,eq_comm] at a
  · simp [Nat.min_eq_right (by omega : n ≤ i),show n-i = 0 by omega,List.range_eq_range']

theorem partition (p : Price α) (ds : List (α × Nat)) (i : Nat) :
    invoice p (allocate true i ds) + omitted p i ds = invoice p (allocate false 0 ds) := by
  induction ds generalizing i with
  | nil => rfl
  | cons x ds ih =>
    obtain ⟨x,n⟩ := x
    have t := ih (max i n)
    simp only [invoice,allocate,omitted,if_true,Bool.false_eq_true,if_false,
      bill,List.map_cons,List.sum_cons] at t ⊢
    rw [fragment i n]
    simp only [List.map_append,List.sum_append]
    omega

-- Other costs are independent, including all loop, index and storage charges.
theorem threshold (q : Query α) (xs : List α) (p : Price α) (oldExtra newExtra : Nat) :
    invoice p (log q true 0 xs) + newExtra < invoice p (log q false 0 xs) + oldExtra ↔
    newExtra < omitted p 0 (demands q xs) + oldExtra := by
  have h : Ready q.read 0 := by intro j e; omega
  rw [recorded _ _ _ _ h,recorded _ _ _ _ h,← partition p _ 0]
  omega

-- A family of scan requests at 0,2,...,2n-2 in reverse order.
def ladder : Nat → List Nat
  | 0 => []
  | n+1 => (2*n)::ladder n

def test : Query Nat := ⟨fun _ => true,fun x => x+1,fun _ => true⟩

theorem scale (n : Nat) :
    (ladder n).length = n ∧ baseline test (ladder n) = true ∧
    bill Prod.snd (demands test (ladder n)) = n*n ∧
    high (demands test (ladder n)) = 2*n-1 := by
  induction n with
  | zero => simp [ladder,baseline,demands,high,bill]
  | succ n ih =>
    have a : step test 0 (2*n) = (true,2*n+1) := by
      have p := span (fun _ => true) (2*n+1) 0
      have v : (probe (fun _ => true) 0 (2*n+1)).1 = true := by rw [p.1]; simp
      apply Prod.ext
      · exact v
      · exact (p.2.2.2.1 v).trans (Nat.zero_add _)
    simp only [ladder,demands,a,if_true,high,List.length_cons,bill,List.map_cons,List.sum_cons] at ih ⊢
    rw [Nat.succ_mul n (n+1),Nat.mul_succ n n]
    refine ⟨by omega,?_,by omega,by omega⟩
    simp [baseline,test] at *

end CutBill
