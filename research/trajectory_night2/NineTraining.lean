import NineBand

namespace NineTraining
open Lean.Grind Std ProperFibres ConditionalBits NineSampling NineBand
open scoped Classical
variable {K X S : Type} [Field K] [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K]
attribute [local instance] Semiring.natCast

variable (P : Law X K)

noncomputable def prob (P : Law X K) (A : X → Prop) := avg P (fun x => mark (A x))

theorem bounds (A : X → Prop) : 0 ≤ prob P A ∧ prob P A ≤ 1 := by
  have l := avgLE P (fun _ => 0) (fun x => mark (A x))
    (fun _ => by dsimp only [mark]; split <;> grind)
  have h := avgLE P (fun x => mark (A x)) (fun _ => 1)
    (fun _ => by dsimp only [mark]; split <;> grind)
  rw [constant] at l h
  exact ⟨l,h⟩

theorem unionBound (A B : X → Prop) :
    prob P (fun x => A x ∨ B x) ≤ prob P A + prob P B := by
  have add := combine P (fun x => mark (A x)) (fun x => mark (B x)) 1 1
  simp only [Semiring.one_mul] at add
  unfold prob
  rw [←add]
  apply avgLE
  intro x
  dsimp only [mark]
  split <;> split <;> split <;> grind

theorem unionList (core : List S) (A : S → X → Prop) (t : K)
    (small : ∀ s ∈ core, prob P (A s) ≤ t) :
    prob P (fun x => ∃ s ∈ core, A s x) ≤ (core.length:K)*t := by
  induction core with
  | nil =>
    simp only [prob,List.not_mem_nil, false_and, exists_false, mark, if_neg, not_false_eq_true,
      constant, List.length_nil,Semiring.natCast_zero,Semiring.zero_mul]
    exact le_refl _
  | cons s core ih =>
    have union := unionBound P (A s) (fun x => ∃ i ∈ core, A i x)
    have bound := OrderedAdd.add_le_add (small s (by simp))
      (ih (fun i hi => small i (List.mem_cons_of_mem _ hi)))
    rw [List.length_cons,Semiring.natCast_succ,Semiring.right_distrib,Semiring.one_mul,
      AddCommMonoid.add_comm]
    apply le_trans _ (le_trans union bound)
    apply avgLE
    intro x
    apply markMono
    rintro ⟨i,hi,h⟩
    rcases List.mem_cons.mp hi with rfl|m
    · exact Or.inl h
    · exact Or.inr ⟨i,m,h⟩

omit [LE K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
theorem unvisited (A : X → Prop) (n : Nat) :
    draws P n (fun d => mark (∀ x ∈ d, ¬ A x)) = (1-prob P A)^n := by
  induction n with
  | zero => simp [draws,mark,Semiring.pow_zero]
  | succ n ih =>
    let y := (1-prob P A)^n
    have pt (x : X) :
        draws P n (fun d => mark (∀ a ∈ x::d, ¬ A a)) = y*(1-mark (A x)) := by
      by_cases h : A x
      · simp only [List.forall_mem_cons,h,not_true_eq_false,false_and,mark,
          if_neg,not_false_eq_true,if_pos, fixed]
        grind
      · simp only [List.forall_mem_cons, h, not_false_eq_true, true_and, ih]
        rw [show (mark False : K) = 0 by exact if_neg id]
        unfold y
        grind
    rw [draws,congrArg (avg P) (funext pt),Semiring.pow_succ]
    have eq := combine P (fun _ => 1) (fun x => mark (A x)) y (-y)
    rw [constant] at eq
    rw [show (fun x => y * (1-mark (A x))) =
        (fun x => y*1 + -y*mark (A x)) by funext x; grind,eq]
    unfold y prob
    grind

private theorem logarithmPower (b : Bits K) (n : Nat) {x : K} (hx : 0 < x) :
    0 < x^n ∧ b.log (x^n) = (n:K)*b.log x := by
  induction n with
  | zero =>
    rw [Semiring.pow_zero,logOne,Semiring.natCast_zero,Semiring.zero_mul]
    exact ⟨OrderedRing.zero_lt_one,rfl⟩
  | succ n ih =>
    rw [Semiring.pow_succ,b.mul _ _ ih.1 hx,ih.2,Semiring.natCast_succ]
    exact ⟨OrderedRing.mul_pos ih.1 hx,by grind⟩

/-- Base-two log and its tangent coefficient are the old Bits interface.
    For the usual log the threshold is N*t >= ln(1/alpha). -/
theorem rareOmission (b : Bits K) {n : Nat} (hn : 0 < n)
    {α q t : K} (ha : 0 < α) (q1 : q ≤ 1) (heavy : t < q)
    (cut : -b.log α ≤ (n:K)*b.gain*t) : (1-q)^n ≤ α := by
  by_cases z : 1-q = 0
  · cases n with
    | zero => omega
    | succ n =>
      rw [Semiring.pow_succ,z,Semiring.mul_zero]
      exact le_of_lt ha
  have pos : 0 < 1-q := by grind
  have pn := OrderedRing.pos_natCast_of_pos (R:=K) n hn
  have lt := OrderedRing.mul_lt_mul_of_pos_left heavy (OrderedRing.mul_pos pn b.pos)
  have bound := OrderedRing.mul_le_mul_of_nonneg_left (b.line _ pos) (le_of_lt pn)
  have eq := (logarithmPower b n pos).2
  apply LinearOrder.le_of_not_lt
  intro bad
  have := b.inc _ _ ha bad
  grind

omit [LE K] [LT K] [IsLinearOrder K] [LawfulOrderLT K] [OrderedRing K] in
private theorem totalConstant (xs : List X) (a : K) : total xs (fun _ => a) = (xs.length:K)*a := by
  induction xs with
  | nil => simp only [total,List.map_nil,List.sum_nil,List.length_nil,
      Semiring.natCast_zero,Semiring.zero_mul]
  | cons x xs ih =>
    change a + total xs (fun _ => a) = _
    rw [ih,List.length_cons,Semiring.natCast_succ]
    grind

/-- A miss not in the tail requires some core signature visited on this
    case and absent from every training case. This is implied by covering
    the union of training visits and freezing the extraction policy. -/
def Guard (core : List S) (visit : S → X → Prop)
    (miss : List X → X → Prop) (tail : X → Prop) : Prop :=
  ∀ d x, miss d x → tail x ∨ ∃ i ∈ core, visit i x ∧ ∀ y ∈ d, ¬visit i y

variable {core : List S} {visit : S → X → Prop} {miss : List X → X → Prop} {tail : X → Prop}

private theorem lowMass (guard : Guard core visit miss tail) (d : List X) (t : K)
    (ht : 0 ≤ t)
    (low : ∀ i ∈ core, (∀ y ∈ d, ¬visit i y) → prob P (visit i) ≤ t) :
    prob P (miss d) ≤ (core.length:K)*t + prob P tail := by
  let A := fun i x => visit i x ∧ ∀ y ∈ d, ¬visit i y
  have small : ∀ i ∈ core, prob P (A i) ≤ t := by
    intro i hi
    by_cases no : ∀ y ∈ d, ¬visit i y
    · apply le_trans _ (low i hi no)
      exact avgLE P _ _ (fun _ => markMono (fun h => h.1))
    · have eq : (fun x => (mark (A i x) : K)) = (fun _ => 0) := by
        funext x
        exact if_neg fun h => no h.2
      unfold prob
      rw [eq,constant]
      exact ht
  have u := unionList P core A t small
  have both := unionBound P (fun x => ∃ i ∈ core, A i x) tail
  refine le_trans ?_ (le_trans both (OrderedAdd.add_le_add u (le_refl _)))
  apply avgLE
  intro x
  exact markMono (fun h => (guard d x h).symm)

theorem training (b : Bits K) (guard : Guard core visit miss tail)
    {n : Nat} (hn : 0 < n) {t α : K} (ht : 0 ≤ t) (ha : 0 < α)
    (cut : -b.log α ≤ (n:K)*b.gain*t) :
    draws P n (fun d => mark (prob P (miss d) > (core.length:K)*t + prob P tail))
      ≤ (core.length:K)*α := by
  let A := fun i d => t < prob P (visit i) ∧ ∀ y ∈ (d : List X), ¬visit i y
  have control : ∀ i ∈ core, draws P n (fun d => mark (A i d)) ≤ α := by
    intro i _
    by_cases high : t < prob P (visit i)
    · have h := rareOmission b hn ha (bounds P (visit i)).2 high cut
      rw [←unvisited] at h
      apply le_trans _ h
      exact monotone P n _ _ (fun _ => markMono (fun e => e.2))
    · have eq : (fun d => (mark (A i d) : K)) = (fun _ => 0) := by
        funext d
        exact if_neg fun h => high h.1
      rw [eq,fixed]
      exact le_of_lt ha
  have u := anyEvent P n core A (fun _ => α) control
  rw [totalConstant] at u
  apply le_trans _ u
  apply monotone
  intro d
  apply markMono
  intro bad
  apply Classical.byContradiction
  intro none
  have small (i) (hi : i ∈ core) (away : ∀ y ∈ d, ¬visit i y) : prob P (visit i) ≤ t :=
    LinearOrder.le_of_not_lt (fun g => none ⟨i,hi,g,away⟩)
  exact Preorder.not_ge_of_lt bad (lowMass P guard d t ht small)

/-- The confidence statement for the actual held-out fractions. The first
    budget is K*alpha for training. Each validation budget uses m, not N. -/
theorem empirical (b : Bits K) (guard : Guard core visit miss tail)
    {n m : Nat} (hn : 0 < n) (hm : 0 < m)
    {t α e a δ η : K} (ht : 0 ≤ t) (ha : 0 < α)
    (cut : -b.log α ≤ (n:K)*b.gain*t)
    (he : 0 < e) (ha' : 0 < a) (pe : 1 ≤ 4*((m:K)*e*e*δ)) (pa : 1 ≤ 4*((m:K)*a*a*η)) :
    draws P n (fun d => draws P m (fun u =>
      mark (rate m (fun x => mark (miss d x)) u >
        (core.length:K)*t + rate m (fun x => mark (tail x)) u + e + a))) ≤
        (core.length:K)*α + (δ+η) :=
  NineBand.joint P n m hm _ _ (fun d => binaryMark (miss d)) (binaryMark tail)
    (training P b guard hn ht ha cut) he ha' pe pa

end NineTraining
