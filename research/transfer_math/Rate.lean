import Capacity

/- One use of a code with a fixed decoder. A row is what the encoder sees.
   A center can be an entire response function on decoder-side information.
   Costs include row masses, in common integer units. -/
namespace Rate

variable {X C : Type}

def total (xs : List X) (f : X → Int) : Int :=
  match xs with
  | [] => 0
  | i :: restTail => f i + total restTail f

private theorem addTotal (xs : List X) (f g : X → Int) :
    total xs (fun x => f x + g x) = total xs f + total xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [total, ih]; omega

private theorem mulTotal (xs : List X) (f : X → Int) (k : Int) :
    total xs (fun x => k * f x) = k * total xs f := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih => simp only [total, ih, Int.mul_add]

private theorem mono (xs : List X) (f g : X → Int)
    (h : ∀ x, x ∈ xs → f x ≤ g x) : total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons x xs ih =>
    have a := h x (by simp)
    have b := ih (fun i hi => h i (by simp [hi]))
    simp only [total]
    omega

private theorem constant (xs : List X) (k : Int) :
    total xs (fun _ => k) = (xs.length : Int) * k := by
  induction xs with
  | nil => simp [total]
  | cons x xs ih =>
    have cast : ((xs.length + 1 : Nat) : Int) = (xs.length : Int) + 1 := by omega
    simp only [total, ih, List.length_cons, cast, Int.add_mul, Int.one_mul]
    omega

private theorem transpose (xs : List X) (cs : List C) (g : X → C → Int) :
    total xs (fun x => total cs (g x)) = total cs (fun c => total xs (fun x => g x c)) := by
  induction xs with
  | nil =>
    simp only [total]
    exact (by simpa using (constant cs 0).symm)
  | cons x xs ih =>
    simp only [total, ih]
    exact (addTotal cs (g x) (fun c => total xs (fun y => g y c))).symm

def saving (price loss : Int) := if loss ≤ price then price-loss else 0

private theorem covers (price : Int) (cost : C → Int) (cs : List C) (c : C)
    (inside : c ∈ cs) :
    price ≤ cost c + total cs (fun d => saving price (cost d)) := by
  have free (q : Int) : 0 ≤ saving price q := by
    unfold saving
    split <;> omega
  have credit (q : Int) : price ≤ q + saving price q := by
    unfold saving
    split <;> omega
  have nn (ls : List C) : 0 ≤ total ls (fun d => saving price (cost d)) := by
    induction ls with
    | nil => exact Int.le_refl _
    | cons i restTail ih =>
      have h := free (cost i)
      rw [total]
      omega
  induction cs with
  | nil => simp at inside
  | cons i restTail ih =>
    have rest := nn restTail
    rw [total]
    rcases List.mem_cons.mp inside with eq | tail
    · subst i
      have h := credit (cost c)
      omega
    · have step := ih tail
      have h := free (cost i)
      omega

/-- Finite-distortion converse. Test one center at a time, independently
    of the encoder and of any competing book. Repetitions do not help. -/
theorem dualBound (xs : List X) (cs : List C) (cost : X → C → Int)
    (price : X → Int) (cap : Int) (assignment : X → C)
    (inside : ∀ x, x ∈ xs → assignment x ∈ cs)
    (one : ∀ c, c ∈ cs → total xs (fun x => saving (price x) (cost x c)) ≤ cap) :
    total xs price ≤ total xs (fun x => cost x (assignment x)) + (cs.length : Int) * cap := by
  let g := fun x c => saving (price x) (cost x c)
  have row := mono xs price
    (fun x => cost x (assignment x) + total cs (g x))
    (fun x hx => covers (price x) (cost x) cs (assignment x) (inside x hx))
  rw [addTotal xs (fun x => cost x (assignment x)) (fun x => total cs (g x)),
      transpose xs cs g] at row
  have col := mono cs (fun c => total xs (fun x => g x c)) (fun _ => cap) one
  rw [constant] at col
  omega

/-- A frozen interpreter and all files expressible by the layout.
    Count every variable bit, including structure and side assets. -/
theorem parameterFloor (teachers : List X) (files : List C) (loss : X → C → Int)
    (price : X → Int) (cap budget : Int) (install : X → C) (bits minimum : Nat)
    (legal : ∀ f, f ∈ teachers → install f ∈ files)
    (single : ∀ file, file ∈ files →
      total teachers (fun f => saving (price f) (loss f file)) ≤ cap)
    (size : files.length ≤ 2^bits) (nn : 0 ≤ cap)
    (fit : total teachers (fun f => loss f (install f)) ≤ budget)
    (barrier : ∀ j : Nat, j < minimum →
      budget + (↑(2^j : Nat) : Int) * cap < total teachers price) :
    minimum ≤ bits := by
  have bound := dualBound teachers files loss price cap install legal single
  have order : (files.length : Int) ≤ (↑(2^bits : Nat) : Int) := by omega
  have widen := Int.mul_le_mul_of_nonneg_right order nn
  by_cases low : bits < minimum
  · have bad := barrier bits low
    omega
  · omega

/-- A constructive upper bound for any nonempty list of centers.
    The choice depends only on the observable row and the public loss table. -/
def pick (cost : X → C → Int) (x : X) (first : C) : List C → C
  | [] => first
  | c :: cs =>
    let p := pick cost x first cs
    if cost x c ≤ cost x p then c else p

theorem pickBest (cost : X → C → Int) (x : X) (first : C) (rest : List C) :
    let p := pick cost x first rest
    p ∈ first :: rest ∧ ∀ c, c ∈ first :: rest → cost x p ≤ cost x c := by
  induction rest with
  | nil => simp [pick]
  | cons i restTail ih =>
    let p := pick cost x first restTail
    have prev : p ∈ first :: restTail ∧ ∀ c, c ∈ first :: restTail → cost x p ≤ cost x c := ih
    change (if cost x i ≤ cost x p then i else p) ∈ first :: i :: restTail ∧
      ∀ c, c ∈ first :: i :: restTail → cost x (if cost x i ≤ cost x p then i else p) ≤ cost x c
    constructor
    · split
      · simp
      · have h := prev.1
        simp only [List.mem_cons] at h ⊢
        exact Or.imp_right Or.inr h
    · intro c hc
      by_cases eq : c = i
      · subst c
        split <;> omega
      · have old : c ∈ first :: restTail := by
          simp only [List.mem_cons] at hc ⊢
          exact hc.elim Or.inl (fun h => Or.inr (h.resolve_left eq))
        have b := prev.2 c old
        split <;> omega

theorem attainable (xs : List X) (cost : X → C → Int) (first : C) (rest : List C) :
    ∃ choose : X → C, (∀ x, choose x ∈ first :: rest) ∧
      ∀ other : X → C, (∀ x, x ∈ xs → other x ∈ first :: rest) →
        total xs (fun x => cost x (choose x)) ≤ total xs (fun x => cost x (other x)) := by
  refine ⟨fun x => pick cost x first rest, fun x => (pickBest cost x first rest).1, ?_⟩
  intro other legal
  exact mono xs _ _ (fun x hx => (pickBest cost x first rest).2 _ (legal x hx))

open LegalAnonymizer.Spec.DistillationBound

/-- For one fixed teacher, use an independently justified cover of a layout.
    Centers are legal files. The bound controls the gap to the unknown optimum
    by the sum of response radii. No optimization over all files is assumed. -/
theorem singleTeacher (xs : List X) (teacher : X → Int) (run : C → X → Int)
    (legal : C → Prop) (first : C) (rest : List C) (radius : C → X → Int)
    (validCenter : ∀ p, p ∈ first :: rest → legal p)
    (cover : ∀ file, legal file → ∃ p, p ∈ first :: rest ∧
      ∀ x, x ∈ xs → iabs (run p x - run file x) ≤ radius p x)
    (budget : Int) (limit : ∀ p, p ∈ first :: rest → total xs (radius p) ≤ budget) :
    let loss := fun p => total xs (fun x => iabs (run p x - teacher x))
    ∃ best, legal best ∧ ∀ file, legal file → loss best ≤ loss file + budget := by
  let loss := fun p => total xs (fun x => iabs (run p x - teacher x))
  let best := pick (fun _ : Unit => loss) () first rest
  have h : best ∈ first :: rest ∧ ∀ p, p ∈ first :: rest → loss best ≤ loss p :=
    pickBest (fun _ : Unit => loss) () first rest
  refine ⟨best, validCenter _ h.1, ?_⟩
  intro file ok
  obtain ⟨p, hp, bound⟩ := cover file ok
  have le := mono xs (fun x => iabs (run p x - teacher x))
    (fun x => radius p x + iabs (run file x - teacher x))
    (fun x hx => distillation_pointwise_triangle _ _ _ _ _ (bound x hx) (Int.le_refl _))
  rw [addTotal xs (radius p) (fun x => iabs (run file x - teacher x))] at le
  change loss p ≤ total xs (radius p) + loss file at le
  change loss best ≤ loss file + budget
  have m := h.2 p hp
  have b := limit p hp
  omega

/-- Forward recurrence and backward shadow cost in the same layer units. -/
def spend (w η : Nat → Int) : Nat → Int
  | 0 => 0
  | j+1 => spend w η j + w (j+1) * η j

theorem backwardBudget (L η w : Nat → Int) (initial : Int)
    (n : Nat) (adjoint : ∀ j, j < n → w j = w (j+1) * L j) :
    w n * Capacity.propagate L η initial n = w 0 * initial + spend w η n := by
  induction n with
  | zero => simp [Capacity.propagate, spend]
  | succ j ih =>
    rw [Capacity.propagate, Int.mul_add, ← Int.mul_assoc, ← adjoint j (by omega), ih (fun k hk => adjoint k (by omega)),
        spend, Int.add_assoc]

/-- Certify all marginal choices by monotonicity of successive differences. -/
theorem discreteMin (f : Nat → Int) (p : Nat)
    (convex : ∀ i j, i ≤ j → f (i+1) - f i ≤ f (j+1) - f j)
    (before : ∀ j, p = j+1 → f p ≤ f j) (after : f p ≤ f (p+1)) :
    ∀ q, f p ≤ f q := by
  have left : ∀ j, j ≤ p → f p ≤ f (p-j) := by
    intro j
    induction j with
    | zero => intro _; rw [Nat.sub_zero]; exact Int.le_refl _
    | succ j ih =>
      intro hj
      have z := convex (p-(j+1)) (p-1) (by omega)
      have e : p = p-1+1 := by omega
      have u : p-(j+1)+1 = p-j := by omega
      rw [← e, u] at z
      have b := before (p-1) e
      have prev := ih (by omega)
      omega
  intro q
  by_cases lo : q ≤ p
  · have r := left (p-q) (by omega)
    rw [show p-(p-q) = q by omega] at r
    exact r
  · have right : ∀ j, f p ≤ f (p+j) := by
      intro j
      induction j with
      | zero => exact Int.le_refl _
      | succ j ih =>
        have z := convex p (p+j) (by omega)
        change f p ≤ f (p+j+1)
        omega
    have r := right (q-p)
    rw [show p+(q-p) = q by omega] at r
    exact r

/-- Lower bound on the bit bill among schedules satisfying the same
    additive error certificate. Equality of the chosen error and budget
    closes the gap if the chosen schedule is itself feasible. -/
theorem allocationFloor (blocks : List X) (bits err : X → Nat → Int)
    (rate budget : Int) (plan other : X → Nat)
    (pos : 0 ≤ rate)
    (objective : X → Nat → Int)
    (formula : ∀ x j, objective x j = bits x j + rate * err x j)
    (convex : ∀ x i j, i ≤ j →
      objective x (i+1) - objective x i ≤ objective x (j+1) - objective x j)
    (before : ∀ x j, plan x = j+1 → objective x (plan x) ≤ objective x j)
    (after : ∀ x, objective x (plan x) ≤ objective x (plan x+1))
    (feasible : total blocks (fun x => err x (other x)) ≤ budget) :
    total blocks (fun x => bits x (plan x)) +
        rate * (total blocks (fun x => err x (plan x)) - budget)
        ≤ total blocks (fun x => bits x (other x)) := by
  have h := mono blocks (fun x => bits x (plan x) + rate * err x (plan x))
      (fun x => bits x (other x) + rate * err x (other x))
      (by
        intro x _
        dsimp only
        rw [← formula, ← formula]
        exact discreteMin (objective x) (plan x) (convex x) (before x) (after x) (other x))
  rw [addTotal blocks (fun x => bits x (plan x)) (fun x => rate * err x (plan x)),
      addTotal blocks (fun x => bits x (other x)) (fun x => rate * err x (other x)),
      mulTotal, mulTotal] at h
  have k := Int.mul_le_mul_of_nonneg_left feasible pos
  rw [Int.mul_sub]
  omega

end Rate
