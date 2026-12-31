import BatchCases

namespace CutScan

-- Both loops are tail calls. A failed query is counted at its own position.
def probe (f : Nat → Bool) (i : Nat) : Nat → Bool × Nat
  | 0 => (true,i)
  | n+1 => if f i then probe f (i+1) n else (false,i+1)

def Ready (f : Nat → Bool) (i : Nat) := ∀ j, j < i → f j = true

theorem span (f : Nat → Bool) (n i : Nat) :
    (probe f i n).1 = (List.range' i n).all f ∧
    i ≤ (probe f i n).2 ∧ (probe f i n).2 ≤ i+n ∧
    ((probe f i n).1 = true → (probe f i n).2 = i+n) ∧
    ((probe f i n).1 = false → (probe f i n).2 > i ∧
      f ((probe f i n).2-1) = false) := by
  induction n generalizing i with
  | zero => simp [probe]
  | succ n ih =>
    have a := ih (i+1)
    cases h : f i
    · simp [probe,h]
      exact ⟨i,⟨by omega,by omega⟩,h⟩
    · simp only [probe,h,if_true,List.range'_succ,List.all_cons,Bool.true_and]
      exact ⟨a.1,by omega,by omega,fun e => by have := a.2.2.2.1 e; omega,
        fun e => ⟨by have := (a.2.2.2.2 e).1; omega,(a.2.2.2.2 e).2⟩⟩

private theorem skipped (f : Nat → Bool) (k n i : Nat)
    (h : ∀ j, i ≤ j → j < i+k → f j = true) :
    probe f i (k+n) = probe f (i+k) n := by
  induction k generalizing i with
  | zero => simp
  | succ k ih =>
    rw [Nat.succ_add,probe,if_pos (h i (by omega) (by omega)),ih (i+1)
      (fun j a b => h j (by omega) (by omega)),show i+1+k = i+k.succ by omega]

theorem advance (f : Nat → Bool) (i n : Nat) (ready : Ready f i) :
    probe f i (n-i) = ((probe f 0 n).1, max i (probe f 0 n).2) := by
  by_cases h : i ≤ n
  · have a := skipped f i (n-i) 0 (fun j _ b => ready j (by omega))
    rw [Nat.add_sub_of_le h,Nat.zero_add] at a
    have z := (span f (n-i) i).2.1
    rw [a,Nat.max_eq_right z]
  · have a := skipped f n 0 0 (fun j _ b => ready j (by omega))
    rw [Nat.add_zero,Nat.zero_add] at a
    simp [a,show n-i = 0 by omega,probe,Nat.max_eq_left (show n ≤ i by omega)]

structure Query (α : Type) where
  key : α → Bool
  width : α → Nat
  read : Nat → Bool

variable {α : Type}

def step (q : Query α) (i : Nat) (x : α) :=
  if q.key x then probe q.read i (q.width x-i) else (false,i)

def baseline (q : Query α) (xs : List α) :=
  xs.all fun x => q.key x && (List.range (q.width x)).all q.read

def run (q : Query α) (i : Nat) : List α → Bool
  | [] => true
  | x::xs => let r := step q i x
             if r.1 then run q r.2 xs else false

theorem split (q : Query α) (i : Nat) (x : α) (h : Ready q.read i) :
    step q i x = ((step q 0 x).1,max i (step q 0 x).2) ∧
    (step q 0 x).1 = (q.key x && (List.range (q.width x)).all q.read) ∧
    (step q 0 x).2 ≤ q.width x ∧
    ((step q 0 x).1 = true → Ready q.read (max i (step q 0 x).2)) := by
  cases b : q.key x
  · simp [step,b]
  · have a := span q.read (q.width x) 0
    have c : (probe q.read 0 (q.width x)).1 = (List.range (q.width x)).all q.read :=
      by rw [a.1,List.range_eq_range']
    simp only [step,b,if_true,Nat.sub_zero,Bool.true_and]
    refine ⟨advance _ _ _ h,c,by omega,?_⟩
    intro e j hj
    by_cases l : j < i
    · exact h j l
    · exact List.all_eq_true.mp (c.symm.trans e) j (List.mem_range.mpr (by omega))

theorem identical (q : Query α) (xs : List α) (i : Nat) (h : Ready q.read i) :
    run q i xs = baseline q xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,b,_,more⟩ := split q i x h
    rw [run,a,baseline,List.all_cons,← b]
    cases e : (step q 0 x).1
    · rfl
    · exact ih _ (more e)

-- Auditing only. Production of the Boolean above never constructs this log.
def log (q : Query α) (warm : Bool) (i : Nat) : List α → List (α × List Nat)
  | [] => []
  | x::xs =>
    let r := step q i x
    (x,List.range' i (r.2-i)) ::
      (if r.1 then log q warm (if warm then r.2 else 0) xs else [])

-- Exact width demanded in each row, stopping at the first failed key or read.
def demands (q : Query α) : List α → List (α × Nat)
  | [] => []
  | x::xs =>
    let r := step q 0 x
    (x,r.2) :: (if r.1 then demands q xs else [])

def allocate (warm : Bool) (i : Nat) : List (α × Nat) → List (α × List Nat)
  | [] => []
  | (x,n)::xs =>
    (x,List.range' i (n-i)) :: allocate warm (if warm then max i n else 0) xs

theorem recorded (q : Query α) (xs : List α) (warm : Bool) (i : Nat) (h : Ready q.read i) :
    log q warm i xs = allocate warm i (demands q xs) := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨a,_,_,more⟩ := split q i x h
    simp only [log,a,demands,allocate,show max i (step q 0 x).2-i = (step q 0 x).2-i by omega]
    cases e : (step q 0 x).1
    · rfl
    · cases warm
      · exact congrArg (List.cons _) (ih 0 (by intro j m; omega))
      · exact congrArg (List.cons _) (ih _ (more e))

end CutScan
