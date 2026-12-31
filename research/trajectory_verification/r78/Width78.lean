import Inverse34

namespace Width78

-- There are w enumerated wires and one last, solved wire. Per-row
-- routes, when free, form an additional product, not one shared choice.
def choices (f : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | k+1 => (List.range f).flatMap fun i => (choices f k).map (i :: ·)

private theorem table {α β : Type} (xs : List α) (g : α → List β)
    (k : Nat) (eq : ∀ a, (g a).length = k) :
    (xs.flatMap g).length = xs.length*k := by
  induction xs with
  | nil => simp
  | cons x xs h => simp [h,eq,Nat.succ_mul,Nat.add_comm]

theorem count (f w : Nat) : (choices f w).length = f^w := by
  induction w with
  | zero => rfl
  | succ w h =>
    rw [choices,table _ _ (f^w) (by intro i; rw [List.length_map,h]),
      List.length_range,Nat.pow_succ,Nat.mul_comm]

theorem membership (f w : Nat) (zs : List Nat) :
    zs ∈ choices f w ↔ zs.length = w ∧ ∀ z ∈ zs, z < f := by
  induction w generalizing zs with
  | zero => simp [choices]; exact fun e => by simp [e]
  | succ w h =>
    cases zs with
    | nil => simp [choices]
    | cons z zs =>
      simp [choices,List.mem_flatMap,h]
      grind

def jobs (tops f w routes rows : Nat) :=
  (List.range tops).flatMap fun t =>
    (choices f w).flatMap fun p => (choices routes rows).map fun r => (t,p,r)

theorem scheduleSize (t f w b n : Nat) :
    (jobs t f w b n).length = t * (f^w * b^n) := by
  unfold jobs
  rw [table _ _ (f^w*b^n) (by
    intro i
    rw [table _ _ (b^n) (by intro p; rw [List.length_map,count]),count]),List.length_range]

-- Even two choices per row suffice to encode any binary label table.
theorem labelLeak (labels : List Nat) (binary : ∀ i ∈ labels, i < 2) :
    ∃ r ∈ choices 2 labels.length, (r.map (fun i => if i = 0 then 0 else 1)) = labels := by
  refine ⟨labels,(membership _ _ _).mpr ⟨rfl,binary⟩,?_⟩
  induction labels with
  | nil => rfl
  | cons x xs h =>
    have v := binary x (by simp)
    have e : (if x = 0 then 0 else 1) = x := by split <;> omega
    rw [List.map_cons,e,h (fun i hi => binary i (List.mem_cons_of_mem _ hi))]

structure Ticket where
  -- Per-prefix work includes the inverse solve, projecting the right
  -- key, directory lookup and testing the permitted routing structure.
  setup : Nat
  bucket : Nat
  survivors : Nat
  deriving DecidableEq

def work (n test copy : Nat) (r : Ticket) :=
  r.setup + r.bucket * (n*test) + r.survivors * copy

def total (n test copy : Nat) (xs : List Ticket) := (xs.map (work n test copy)).sum

theorem variableCost (n test copy : Nat) (xs : List Ticket) :
    total n test copy xs = (xs.map Ticket.setup).sum +
      (xs.map Ticket.bucket).sum * (n*test) + (xs.map Ticket.survivors).sum * copy := by
  induction xs with
  | nil => simp [total]
  | cons x xs h =>
    simp only [total,List.map_cons,List.sum_cons,Nat.add_mul] at *
    rw [h,work]
    omega

theorem bounded (n test copy : Nat) (xs : List Ticket) (u b : Nat)
    (ok : ∀ r ∈ xs, r.setup ≤ u ∧ r.bucket ≤ b) :
    total n test copy xs ≤ xs.length * (u + b * (n*test)) +
      (xs.map Ticket.survivors).sum * copy := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have a := ok x (by simp)
    have hb := Nat.mul_le_mul_right (n*test) a.2
    have h := ih fun r hr => ok r (List.mem_cons_of_mem _ hr)
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,
      Nat.add_mul] at h ⊢
    rw [work]
    omega


open Inverse34

def counted (x : Row 1) : List (Frame .ticks 1) → Region → Region × Nat
  | [],r => (r,0)
  | (o,e)::fs,r =>
    let tail := counted x fs (pull o (eval x e) r)
    (tail.1,tail.2+1)

theorem exactInverseCalls (x : Row 1) (fs : List (Frame .ticks 1)) (r : Region) :
    counted x fs r = (backward x fs r,fs.length) := by
  induction fs generalizing r with
  | nil => rfl
  | cons p fs h =>
    cases p
    simp [counted,backward,h]

-- Arbitrarily long selected contexts, identical point keys; no constant
-- bound on inverse work as a function of table cardinalities alone.
def tower (k : Nat) : List (Frame .ticks 1) :=
  List.replicate k (.add,.fixed 0)

theorem noUniformUnit (c : Nat) :
    let r := counted (fun _ => 1) (tower (4*c+1)) (.eq 1)
    r.1 = .eq 1 ∧ c*(1+1*(1+1)+1) < r.2 ∧
    c*(1+1*(1+1)+1) < total 1 1 1 [⟨r.2,1,1⟩] := by
  have ident : ∀ n, backward (fun _ => 1) (tower n) (.eq 1) = .eq 1 := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      unfold tower at *
      rw [List.replicate_succ]
      exact ih
  simp [exactInverseCalls,ident,total,work,show ∀ n, (tower n).length = n from
    fun n => by simp [tower]]
  omega

end Width78
