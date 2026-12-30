import Requests

namespace Blind

-- The controller sees only past addresses and actual replies.
-- none in a log entry is a failed reading, not an observed integer.
abbrev Log := List (Nat × Option Int)
abbrev Reader := Nat → Option Int
abbrev Policy (A : Type) := Log → Sum A Nat

variable {A : Type}

def run (p : Policy A) (f : Reader) : Nat → Log → List Nat × Option A
  | 0, _ => ([],none)
  | k+1, s =>
      match p s with
      | .inl x => ([],some x)
      | .inr j =>
          let r := run p f k ((j,f j)::s)
          (j::r.1,r.2)

theorem replay (p : Policy A) (f g : Reader) (k : Nat) (s : Log)
    (e : ∀ j ∈ (run p f k s).1, f j = g j) :
    run p f k s = run p g k s := by
  induction k generalizing s with
  | zero => rfl
  | succ k ih =>
    cases test : p s with
    | inl a => simp [run,test]
    | inr j =>
      simp only [run,test] at e ⊢
      have head := e j (by simp)
      have tail := ih ((j,f j)::s)
        (fun i m => e i (List.mem_cons_of_mem _ m))
      rw [← head,tail]

-- Remove one occurrence of the greatest required address. Other
-- addresses are retained even when the execution repeats a query.
private theorem trim (n : Nat) (l : List Nat) (h : n ∈ l) :
    ∃ r : List Nat, r.length + 1 = l.length ∧ ∀ j, j < n → j ∈ l → j ∈ r := by
  induction l with
  | nil => simp at h
  | cons a l ih =>
    rcases List.mem_cons.mp h with b | b
    · refine ⟨l,rfl,?_⟩
      intro j lt m
      exact (List.mem_cons.mp m).resolve_left (by omega)
    · obtain ⟨r,len,mem⟩ := ih b
      refine ⟨a::r,by simp only [List.length_cons]; omega,?_⟩
      intro j lt m
      exact List.mem_cons.mpr ((List.mem_cons.mp m).imp_right (mem j lt))

private theorem count (n : Nat) (l : List Nat) (h : ∀ j, j < n → j ∈ l) :
    n ≤ l.length := by
  induction n generalizing l with
  | zero => omega
  | succ n ih =>
    obtain ⟨r,len,mem⟩ := trim n l (h n (by omega))
    have a := ih r (fun j lt => mem j lt (h j (by omega)))
    omega

def edit (f : Reader) (i : Nat) (v : Option Int) : Reader :=
  fun j => if j = i then v else f j

theorem hidden (p : Policy A) (f : Reader) (n k : Nat)
    (short : (run p f k []).1.length < n+1) :
    ∃ i, i ≤ n ∧ i ∉ (run p f k []).1 ∧
      ∀ v, run p f k [] = run p (edit f i v) k [] := by
  have miss : ∃ i, i ≤ n ∧ i ∉ (run p f k []).1 := by
    apply Classical.byContradiction
    intro h
    have cover : ∀ j, j < n+1 → j ∈ (run p f k []).1 := by
      intro j hj
      by_cases a : j ∈ (run p f k []).1
      · exact a
      · exact False.elim (h ⟨j,by omega,a⟩)
    exact (Nat.not_le_of_lt short) (count _ _ cover)
  obtain ⟨i,b,absent⟩ := miss
  refine ⟨i,b,absent,?_⟩
  intro v
  apply replay
  intro j hit
  have ne : j ≠ i := fun e => absent (e ▸ hit)
  simp [edit,ne]

def flat : Reader := fun _ => some 0

-- Completeness is needed on just one valid oracle. Soundness is tested
-- on just the n+1 oracles whose sole defect is a missing reading.
theorem safetyFloor (p : Policy Bool) (n k : Nat)
    (pass : (run p flat k []).2 = some true)
    (safe : ∀ i, i ≤ n → (run p (edit flat i none) k []).2 ≠ some true) :
    n+1 ≤ (run p flat k []).1.length := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨i,le,_,same⟩ := hidden p flat n k short
  rw [same none] at pass
  exact safe i le pass

def rect (x : Int) := if x ≤ 0 then 0 else x
def tent (i j : Nat) : Int :=
  let x := (j:Int) - (i:Int)
  rect (x+1) - 2 * rect x + rect (x-1)

theorem peak (i j : Nat) : tent i j = if j = i then 1 else 0 := by
  simp only [tent,rect]
  split <;> split <;> split <;> split <;> omega

def pulse (e : Int) (i : Nat) : Reader :=
  fun j => some ((2*e+1)*tent i j)

theorem spike (e : Int) (i : Nat) : pulse e i = edit flat i (some (2*e+1)) := by
  funext j
  by_cases h : j = i <;> simp [pulse,peak,edit,flat,h]

-- A is any returned artifact. Decoding is fixed before the choice of
-- reader. Uniform absolute error e implies these two one-sided tests.
theorem pulseFloor (p : Policy A) (decode : A → Nat → Int) (n k : Nat)
    (e : Int) (x : A) (built : (run p flat k []).2 = some x)
    (base : ∀ i, i ≤ n → decode x i ≤ e)
    (fits : ∀ i, i ≤ n → ∀ y, (run p (pulse e i) k []).2 = some y →
      2*e+1 - decode y i ≤ e) :
    n+1 ≤ (run p flat k []).1.length := by
  apply Nat.le_of_not_gt
  intro short
  obtain ⟨i,le,_,same⟩ := hidden p flat n k short
  have eq : (run p (pulse e i) k []).2 = some x := by
    rw [spike,← same]
    exact built
  have a := base i le
  have b := fits i le x eq
  omega

theorem geometric (r : Nat) (l : List Int) :
    r^l.length ≤ (r-1)*Bridge.digits r l + 1 := by
  induction l with
  | nil => simp [Bridge.digits]
  | cons a l ih =>
    rw [List.length_cons,Nat.pow_succ,Nat.mul_comm (r^l.length),Bridge.digits]
    have b := Nat.mul_le_mul_left r ih
    rw [Nat.mul_add,Nat.mul_one,Nat.mul_left_comm r (r-1)] at b
    rw [Nat.mul_add (r-1),Nat.mul_add (r-1) 1,Nat.mul_one]
    omega

theorem binaryFloor (r : Nat) (l : List Int) (hr : 2 ≤ r) :
    2^l.length ≤ Bridge.digits r l + 1 := by
  induction l with
  | nil => simp [Bridge.digits]
  | cons a l ih =>
    rw [List.length_cons,Nat.pow_succ,Bridge.digits]
    have b := Nat.mul_le_mul_right (Bridge.digits r l) hr
    omega

theorem zeroTrace (l : List Int) (h : ∀ a ∈ l, a = 0) :
    Bridge.digits 2 l + 1 = 2^l.length := by
  induction l with
  | nil => simp [Bridge.digits]
  | cons a l ih =>
    have e := h a (by simp)
    have t := ih (fun x m => h x (List.mem_cons_of_mem _ m))
    rw [List.length_cons,Nat.pow_succ,Bridge.digits,e,show Bridge.zig 0 = 0 by rfl]
    omega

theorem axisCharge {f : Origin.Image} {J : Type} (d : Bridge.Rig f J) (a : Bridge.Slice f) :
    a.c.n+1 ≤ Requests.extra d a := by
  have pos (w : Nat) : 0 < Binary.fee w := by
    unfold Binary.fee Binary.scanFee Binary.frameBits
    exact Nat.mul_pos (by omega) (by omega)
  have b := Nat.mul_le_mul_left (a.c.n+1)
    (show 1 ≤ d.ceiling.work*2 +
      Binary.fee (Requests.precision d + d.width + a.coordinate + a.c.width) from
      Nat.le_trans (pos _) (Nat.le_add_left _ _))
  rw [Nat.mul_one] at b
  unfold Requests.extra
  omega

theorem legacy {f : Origin.Image} {J : Type} (d : Bridge.Rig f J) (a : Bridge.Slice f)
    (z : Clocked.Input f) (hr : 1 ≤ a.coordinate) (legal : Bridge.pos a z ≤ a.c.n) :
    2^z.val.seen.length ≤ a.c.n+1 ∧ a.c.n+1 ≤ Requests.extra d a := by
  refine ⟨?_,axisCharge d a⟩
  have b := binaryFloor (2^a.coordinate) z.val.seen
    (show 2^1 ≤ 2^a.coordinate from Nat.pow_le_pow_right (by decide : 0 < 2) hr)
  unfold Bridge.pos at legal
  cases h : z.val.seen with
  | nil => simp
  | cons x l =>
    rw [h] at b legal
    exact Nat.le_trans b (Nat.succ_le_succ legal)

private theorem linear (k : Nat) : k+1 ≤ 2^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [Nat.pow_succ]; omega

-- An explicit unbounded family of lengths separating every fixed
-- polynomial allowance from the old axis term alone.
theorem separation (c d t : Nat) (ht : c*(d+1)^d ≤ t) :
    c*((d+1)*t+1)^d < 2^((d+1)*t) := by
  have b := Nat.mul_le_mul_left (d+1) (linear t)
  rw [Nat.mul_succ] at b
  have u : (d+1)*t+1 ≤ (d+1)*2^t := by omega
  calc
    _ ≤ c*((d+1)*2^t)^d := Nat.mul_le_mul_left c (Nat.pow_le_pow_left u d)
    _ = c*(d+1)^d*(2^t)^d := by rw [Nat.mul_pow,Nat.mul_assoc]
    _ < 2^t*(2^t)^d := Nat.mul_lt_mul_of_pos_right
      (Nat.lt_of_le_of_lt ht (linear t)) (Nat.pow_pos (Nat.pow_pos (by decide : 0 < 2)))
    _ = 2^((d+1)*t) := by
      rw [Nat.mul_comm (d+1) t,Nat.pow_mul,Nat.pow_succ,Nat.mul_comm (2^t)]

-- A checked division, not the totalized quotient at zero.
def hole (i : Nat) : Reader := fun j =>
  let d := 1 - tent i j
  if d = 0 then none else some (0 / d)

theorem missing (i : Nat) : hole i = edit flat i none := by
  funext j
  by_cases e : j = i <;> simp [hole,peak,edit,flat,e]

theorem divisionFloor (p : Policy Bool) (n k : Nat)
    (pass : (run p flat k []).2 = some true)
    (safe : ∀ i, i ≤ n → (run p (hole i) k []).2 ≠ some true) :
    n+1 ≤ (run p flat k []).1.length := by
  exact safetyFloor p n k pass (by simpa only [missing] using safe)

end Blind
