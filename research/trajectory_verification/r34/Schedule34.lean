import Init
namespace Schedule34
structure Block where
  id : Nat
  p : Rat
  c : Rat
  lo : 0 ≤ p
  hi : p ≤ 1
  pos : 0 < c
  deriving DecidableEq

/-- The Boolean that terminates the parent. OR stops on success, AND on failure. -/
inductive Gate where
  | any
  | all

def stop : Gate → Block → Rat
  | .any, x => x.p
  | .all, x => 1 - x.p

def key (g : Gate) (x : Block) : Rat := stop g x / x.c

def mean (g : Gate) : List Block → Rat
  | [] => 0
  | x :: xs => x.c + (1 - stop g x) * mean g xs

def prior (g : Gate) (x y : Block) : Bool := decide (key g y ≤ key g x)

def arrange (g : Gate) (xs : List Block) : List Block := xs.mergeSort (prior g)

private theorem keepNonneg (g : Gate) (x : Block) : 0 ≤ 1 - stop g x := by
  have a := x.lo
  have b := x.hi
  cases g <;> simp only [stop] <;> grind

private theorem lessTail (g : Gate) (x : Block) {xs ys : List Block}
    (h : mean g xs ≤ mean g ys) : mean g (x :: xs) ≤ mean g (x :: ys) :=
  Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left h (keepNonneg g x))

private theorem positiveFactor {a b c : Rat} (p : 0 < c) :
    a ≤ b ↔ a * c ≤ b * c :=
  ⟨fun h => Rat.mul_le_mul_of_nonneg_right h (Rat.le_of_lt p),
   fun h => Rat.le_of_mul_le_mul_right h p⟩

private theorem quotientOrder (g : Gate) (x y : Block) :
    key g y ≤ key g x ↔ stop g y * x.c ≤ stop g x * y.c := by
  unfold key
  rw [positiveFactor (Rat.mul_pos x.pos y.pos)]
  have hL : stop g y / y.c * (x.c * y.c) = stop g y * x.c := by
    rw [Rat.mul_comm x.c y.c, ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt y.pos)]
  rw [hL, ← Rat.mul_assoc, Rat.div_mul_cancel (Rat.ne_of_gt x.pos)]

/-- Exact two-block comparison, with the same arbitrary suffix. -/
theorem exchange (g : Gate) (x y : Block) (tail : List Block) :
    mean g (x :: y :: tail) ≤ mean g (y :: x :: tail) ↔ key g y ≤ key g x := by
  rw [quotientOrder]
  simp only [mean]
  grind

private theorem moveFirst (g : Gate) (x : Block) (xs : List Block)
    (mem : x ∈ xs) (best : ∀ z ∈ xs, key g z ≤ key g x) :
    mean g (x :: xs.erase x) ≤ mean g xs := by
  induction xs with
  | nil => cases mem
  | cons y ys ih =>
    by_cases e : y = x
    · subst y
      rw [List.erase_cons_head]
      exact Rat.le_refl
    · have ey : ¬ (y == x) = true := fun h => e (eq_of_beq h)
      rw [List.erase_cons_tail ey]
      have sel := (exchange g x y (ys.erase x)).mpr (best y List.mem_cons_self)
      have hm := (List.mem_cons.mp mem).resolve_left (Ne.symm e)
      exact Rat.le_trans sel
        (lessTail g y (ih hm (fun z hz => best z (List.mem_cons_of_mem _ hz))))

private theorem optimalSorted (g : Gate) (xs ys : List Block)
    (s : xs.Pairwise (fun a b => key g b ≤ key g a)) (p : xs.Perm ys) :
    mean g xs ≤ mean g ys := by
  induction xs generalizing ys with
  | nil =>
    cases p.symm.eq_nil
    exact Rat.le_refl
  | cons x rest ih =>
    obtain ⟨first, tail⟩ := List.pairwise_cons.mp s
    obtain ⟨m, r⟩ := List.cons_perm_iff_perm_erase.mp p
    apply Rat.le_trans (lessTail g x (ih _ tail r))
    apply moveFirst g x ys m
    intro z hz
    rcases List.mem_cons.mp (p.mem_iff.mpr hz) with h | h
    · rw [h]
      exact Rat.le_refl
    · exact first z h

/-- Optimal for permutations of complete fixed blocks with prefix-invariant laws. -/
theorem optimal (g : Gate) (xs : List Block) :
    (arrange g xs).Perm xs ∧
    (arrange g xs).Pairwise (fun a b => key g b ≤ key g a) ∧
    ∀ ys, xs.Perm ys → mean g (arrange g xs) ≤ mean g ys := by
  have pt : ∀ a b c, prior g a b → prior g b c → prior g a c := by
    intro a b c h k
    exact decide_eq_true (Rat.le_trans (of_decide_eq_true k) (of_decide_eq_true h))
  have tot : ∀ a b, (prior g a b || prior g b a) = true := by
    intro a b
    rcases Rat.le_total (a := key g b) (b := key g a) with h | h
    · simp [prior, h]
    · simp [prior, h]
  have pair := (List.pairwise_mergeSort pt tot xs).imp
    (S := fun a b => key g b ≤ key g a) (fun h => of_decide_eq_true h)
  have perm := List.mergeSort_perm xs (prior g)
  exact ⟨perm, pair, fun ys h => optimalSorted g _ ys pair (perm.trans h)⟩

/- A finite law for the cost and result of one whole child. Within a child
   the two may be correlated. Across children the product semantics below
   always uses the unchanged law of the next selected child. -/
structure Trial where
  result : Bool
  paid : Rat
  mass : Rat
  weightOK : 0 ≤ mass
  chargeOK : 0 ≤ paid

def avg (f : Trial → Rat) : List Trial → Rat
  | [] => 0
  | t :: ts => t.mass * f t + avg f ts

def Faithful (tab : Block → List Trial) (b : Block) : Prop :=
  avg (fun _ => 1) (tab b) = 1 ∧
  avg Trial.paid (tab b) = b.c ∧
  avg (fun t => if t.result then 1 else 0) (tab b) = b.p

def cuts (g : Gate) (t : Trial) : Bool :=
  match g with
  | .any => t.result
  | .all => !t.result

def pay (g : Gate) (k : Trial → Rat) (t : Trial) : Rat :=
  t.paid + (if cuts g t then 0 else k t)

private theorem splitBill (g : Gate) (s : Rat) (ts : List Trial) :
    avg (pay g (fun _ => s)) ts =
      avg Trial.paid ts +
      (match g with
       | .any => avg (fun _ => 1) ts - avg (fun t => if t.result then 1 else 0) ts
       | .all => avg (fun t => if t.result then 1 else 0) ts) * s := by
  induction ts with
  | nil => cases g <;> simp only [avg] <;> grind
  | cons t ts ih =>
    rw [avg, ih]
    cases g <;> cases h : t.result <;> simp [avg, pay, cuts, h] <;> grind

private theorem constantContinuation {tab : Block → List Trial}
    (g : Gate) (s : Rat) (x : Block) (hx : Faithful tab x) :
    avg (pay g (fun _ => s)) (tab x) = x.c + (1 - stop g x) * s := by
  obtain ⟨mass, cost, prob⟩ := hx
  rw [splitBill, mass, cost, prob]
  cases g <;> simp only [stop] <;> grind

private theorem lowerTail (g : Gate) (s : Rat) (k : Trial → Rat)
    (ts : List Trial) (bounds : ∀ t ∈ ts, cuts g t = false → s ≤ k t) :
    avg (pay g (fun _ => s)) ts ≤ avg (pay g k) ts := by
  induction ts with
  | nil => exact Rat.le_refl
  | cons t ts ih =>
    have tail := ih (fun u hu => bounds u (List.mem_cons_of_mem _ hu))
    have head : pay g (fun _ => s) t ≤ pay g k t := by
      unfold pay
      apply Rat.add_le_add_left.mpr
      cases e : cuts g t with
      | true => exact Rat.le_refl
      | false => exact bounds t List.mem_cons_self e
    exact Rat.le_trans
      (Rat.add_le_add_right.mpr (Rat.mul_le_mul_of_nonneg_left head t.weightOK))
      (Rat.add_le_add_left.mpr tail)

/-- Probability that no child stops the parent. -/
def survive (g : Gate) : List Block → Rat
  | [] => 1
  | x :: xs => (1 - stop g x) * survive g xs

private theorem survivalPerm (g : Gate) {xs ys : List Block}
    (perm : xs.Perm ys) : survive g xs = survive g ys := by
  induction perm with
  | nil => rfl
  | cons _ _ h => rw [survive, survive, h]
  | swap => simp only [survive]; grind
  | trans _ _ h k => exact h.trans k

def uncaught (g : Gate) (r : Trial → Rat) (t : Trial) : Rat :=
  if cuts g t then 0 else r t

private theorem noStopMass (g : Gate) (s : Rat) (r : Trial → Rat)
    (ts : List Trial) (h : ∀ t ∈ ts, cuts g t = false → r t = s) :
    avg Trial.paid ts + avg (uncaught g r) ts = avg (pay g (fun _ => s)) ts := by
  induction ts with
  | nil => simp [avg, Rat.zero_add]
  | cons t ts ih =>
    have hh := ih (fun u hu => h u (List.mem_cons_of_mem _ hu))
    have e : t.paid + uncaught g r t = pay g (fun _ => s) t := by
      unfold uncaught pay
      cases eq : cuts g t with
      | true => rfl
      | false => simp [h t List.mem_cons_self eq]
    simp only [avg, ← hh, ← e]
    grind

private theorem probability {tab : Block → List Trial} (g : Gate) (s : Rat)
    (r : Trial → Rat) (x : Block) (hx : Faithful tab x)
    (h : ∀ t ∈ tab x, cuts g t = false → r t = s) :
    avg (uncaught g r) (tab x) = (1 - stop g x) * s := by
  have he := noStopMass g s r (tab x) h
  rw [constantContinuation g s x hx, hx.2.1] at he
  exact Rat.add_left_cancel x.c he

/-- Select one complete child, then allow a different continuation for
    every nonterminal outcome (including any observed cost). The last two
    indices are the expected bill and the probability of no cut. -/
inductive Policy (g : Gate) (tab : Block → List Trial) : List Block → Rat → Rat → Prop where
  | done : Policy g tab [] 0 1
  | step {xs x rest} (choose : (x :: rest).Perm xs) (k r : Trial → Rat)
      (next : ∀ t ∈ tab x, cuts g t = false → Policy g tab rest (k t) (r t)) :
      Policy g tab xs (avg (pay g k) (tab x)) (avg (uncaught g r) (tab x))

private theorem possible (g : Gate) {tab : Block → List Trial} (xs : List Block)
    (h : ∀ x ∈ xs, Faithful tab x) : Policy g tab xs (mean g xs) (survive g xs) := by
  induction xs with
  | nil => exact .done
  | cons x xs ih =>
    have hx := h x List.mem_cons_self
    rw [mean, ← constantContinuation g _ x hx, survive,
        ← probability g (survive g xs) (fun _ => survive g xs) x hx (fun _ _ _ => rfl)]
    exact .step (List.Perm.refl _) (fun _ => mean g xs) (fun _ => survive g xs)
      (fun _ _ _ => ih (fun y hy => h y (List.mem_cons_of_mem _ hy)))

private theorem runPerm {g : Gate} {tab : Block → List Trial} {xs ys : List Block}
    {v r : Rat} (hp : Policy g tab xs v r) (perm : xs.Perm ys) : Policy g tab ys v r := by
  cases hp with
  | done =>
    cases perm.symm.eq_nil
    exact .done
  | step choose k r next => exact .step (choose.trans perm) k r next

/-- No outcome-adaptive permutation of complete children of this product
    experiment beats the sorted fixed order. The bound is attained. -/
theorem productOptimum (g : Gate) {tab : Block → List Trial} (xs : List Block)
    (h : ∀ x ∈ xs, Faithful tab x) :
    Policy g tab xs (mean g (arrange g xs)) (survive g xs) ∧
    ∀ v r, Policy g tab xs v r → mean g (arrange g xs) ≤ v ∧ r = survive g xs := by
  constructor
  · have perm := (optimal g xs).1
    have hp := possible g (arrange g xs) (fun x hx => h x (perm.mem_iff.mp hx))
    rw [survivalPerm g perm] at hp
    exact runPerm hp perm
  · intro v r run
    induction run with
    | done => rw [(optimal g []).1.eq_nil]; exact ⟨Rat.le_refl, rfl⟩
    | @step xs x rest choose k r _ ih =>
      have hh : ∀ y ∈ x :: rest, Faithful tab y :=
        fun y hy => h y (choose.mem_iff.mp hy)
      have hr : ∀ y ∈ rest, Faithful tab y :=
        fun y hy => hh y (List.mem_cons_of_mem _ hy)
      have sorted := (optimal g rest).1
      constructor
      · apply Rat.le_trans ((optimal g xs).2.2 (x :: arrange g rest)
          (choose.symm.trans (List.Perm.cons x sorted.symm)))
        rw [mean, ← constantContinuation g _ x (hh x List.mem_cons_self)]
        exact lowerTail g _ _ _ (fun t ht e => (ih t ht e hr).1)
      · rw [← survivalPerm g choose, survive]
        exact probability g _ r x (hh x List.mem_cons_self) (fun t ht e => (ih t ht e hr).2)

private theorem liftChildren (g : Gate) (f : Block → Block) (xs : List Block)
    (hf : ∀ x ∈ xs, (f x).p = x.p ∧ (f x).c ≤ x.c) :
    survive g (xs.map f) = survive g xs ∧ mean g (xs.map f) ≤ mean g xs := by
  induction xs with
  | nil => exact ⟨rfl, Rat.le_refl⟩
  | cons x xs ih =>
    obtain ⟨p,c⟩ := hf x List.mem_cons_self
    obtain ⟨s,r⟩ := ih (fun y hy => hf y (List.mem_cons_of_mem _ hy))
    have e : stop g (f x) = stop g x := by cases g <;> simp only [stop, p]
    simp only [List.map_cons, mean, survive, e, s]
    exact ⟨True.intro, Rat.le_trans (Rat.add_le_add_right.mpr c)
      (Rat.add_le_add_left.mpr (Rat.mul_le_mul_of_nonneg_left r (keepNonneg g x)))⟩

/-- Bottom-up composition. A child replacement preserving its success
    probability and reducing its expected bill cannot increase the best
    parent bill. The survival product, hence the Boolean result law, is unchanged. -/
theorem subtreeReplacement (g : Gate) (f : Block → Block) (xs ys : List Block)
    (hf : ∀ x ∈ xs, (f x).p = x.p ∧ (f x).c ≤ x.c) (perm : xs.Perm ys) :
    survive g (arrange g (xs.map f)) = survive g ys ∧
    mean g (arrange g (xs.map f)) ≤ mean g ys := by
  obtain ⟨s, r⟩ := liftChildren g f ys (fun y hy => hf y (perm.mem_iff.mpr hy))
  have perm' := perm.map f
  exact ⟨(survivalPerm g ((optimal g (xs.map f)).1.trans perm')).trans s,
         Rat.le_trans ((optimal g _).2.2 _ perm') r⟩

/- Small synthetic tests use explicit observable decision trees. An ask
   depends only on replies along its path. Each expectation sums execution
   costs over the full product measure, not over successful paths alone. -/
inductive Slot where
  | a | b | c | d

inductive Plan where
  | endAt (value : Bool)
  | ask (slot : Slot) (yes no : Plan)

private def env (a b c d : Bool) : Slot → Bool
  | .a => a
  | .b => b
  | .c => c
  | .d => d

def evaluate (w : Slot → Bool) (price : Slot → Nat) : Plan → Bool × Nat
  | .endAt v => (v, 0)
  | .ask x y n =>
    let r := if w x then evaluate w price y else evaluate w price n
    (r.1, price x + r.2)

private def two (flip : Bool) (x y : Slot) (g : Gate) (yes no : Plan) : Plan :=
  let u := if flip then y else x
  let v := if flip then x else y
  match g with
  | .all => .ask u (.ask v yes no) no
  | .any => .ask u yes (.ask v yes no)

private def answer (x : Slot) : Plan := .ask x (.endAt true) (.endAt false)

def z1First (flip : Bool) : Plan :=
  .ask .a (.endAt true) (two flip .b .c .all (.endAt true) (.endAt false))

def z2First (flip : Bool) : Plan :=
  .ask .b (two flip .a .c .any (.endAt true) (.endAt false)) (answer .a)

def z3First (flip : Bool) : Plan :=
  .ask .c (two flip .a .b .any (.endAt true) (.endAt false)) (answer .a)

private def fees3 : Slot → Nat
  | .a => 3
  | .b => 1
  | .c => 20
  | .d => 0

def correct3 (p : Plan) (a b c : Bool) : Bool :=
  (evaluate (env a b c false) fees3 p).1 == (a || (b && c))

private def both (f : Bool → Nat) : Nat := f true + f false

/-- Denominator 20. First bit has weights 3 and 2. Other bits are fair. -/
def total3 (p : Plan) : Nat :=
  both fun b => both fun c =>
    3 * (evaluate (env true b c false) fees3 p).2 +
    2 * (evaluate (env false b c false) fees3 p).2

/-- For each first query the only nontrivial continuation is a two-leaf
    short circuit. Check both orders of that continuation. -/
theorem threeLeafOrders :
    (∀ a b c flip : Bool,
      correct3 (z1First flip) a b c = true ∧
      correct3 (z2First flip) a b c = true ∧
      correct3 (z3First flip) a b c = true) ∧
    total3 (z1First false) = 148 ∧ total3 (z1First true) = 224 ∧
    total3 (z2First false) = 160 ∧ total3 (z2First true) = 265 ∧
    total3 (z3First true) = 455 ∧ total3 (z3First false) = 464 := by
  decide +kernel

private def fees4 : Slot → Nat
  | .a => 5
  | .b => 1
  | .c => 1
  | .d => 8

/-- All eight fixed depth-first orders of a OR (b AND (c OR d)). -/
def whole (rightFirst pairFirst dFirst : Bool) : Plan :=
  let yes := Plan.endAt true
  let no := Plan.endAt false
  let right := fun bad =>
    if pairFirst then two dFirst .c .d .any (.ask .b yes bad) bad
    else Plan.ask .b (two dFirst .c .d .any yes bad) bad
  if rightFirst then right (answer .a) else .ask .a yes (right no)

/-- After c is false, leave the unfinished right child and ask a. -/
def interleaved : Plan :=
  .ask .c (.ask .b (.endAt true) (answer .a))
    (.ask .a (.endAt true) (.ask .b (answer .d) (.endAt false)))

def correct4 (p : Plan) (a b c d : Bool) : Bool :=
  (evaluate (env a b c d) fees4 p).1 == (a || (b && (c || d)))

/-- Denominator 16, four independent fair bits. -/
def total4 (p : Plan) : Nat :=
  both fun a => both fun b => both fun c => both fun d =>
    (evaluate (env a b c d) fees4 p).2

theorem interleavingBeatsWhole :
    (∀ a b c d : Bool, correct4 interleaved a b c d = true ∧
      ∀ x y z : Bool, correct4 (whole x y z) a b c d = true) ∧
    total4 interleaved = 104 ∧
    total4 (whole true false false) = 106 ∧
    (∀ x y z : Bool, 106 ≤ total4 (whole x y z)) := by
  decide +kernel

end Schedule34
