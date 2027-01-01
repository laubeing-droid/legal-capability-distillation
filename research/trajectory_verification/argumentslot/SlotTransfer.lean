import Init

namespace SlotTransfer

-- The denominator is the product of squared row norms. The reported
-- magnitude is checked against the integer quotient, not trusted as a root.
structure Entry where
  dot : Int
  den : Nat
  mag : Nat

def numerator (a : Entry) := 1000000000000 * a.dot.natAbs * a.dot.natAbs
def valid (a : Entry) : Prop :=
  0 < a.den ∧ a.mag*a.mag ≤ numerator a / a.den ∧
  numerator a / a.den < (a.mag+1)*(a.mag+1)
def score (a : Entry) : Int := if a.dot < 0 then -(a.mag : Int) else a.mag

-- Sign and squared cross-products compare the unrounded scaled ratios.
def before (a b : Entry) : Prop :=
  if a.dot < 0 then
    if b.dot < 0 then numerator b * a.den < numerator a * b.den else True
  else if b.dot < 0 then False else numerator a * b.den < numerator b * a.den

theorem exactOrder (a b : Entry) (ca : valid a) (cb : valid b) (lt : score a < score b) :
    before a b := by
  have step : ∀ x y : Entry, valid x → valid y → x.mag < y.mag →
      numerator x * y.den < numerator y * x.den := by
    intro x y hx hy smaller
    have low := (Nat.le_div_iff_mul_le hy.1).mp hy.2.1
    have high := (Nat.div_lt_iff_lt_mul hx.1).mp hx.2.2
    have next : x.mag+1 ≤ y.mag := smaller
    have u := Nat.mul_lt_mul_of_pos_right high hy.1
    rw [Nat.mul_right_comm _ x.den y.den] at u
    have v := Nat.mul_le_mul_right y.den (Nat.mul_le_mul next next)
    exact Nat.lt_of_lt_of_le u (Nat.mul_le_mul_right x.den (Nat.le_trans v low))
  unfold score at lt
  unfold before
  by_cases l : a.dot < 0
  · by_cases r : b.dot < 0
    · simp only [l,r,if_true] at lt ⊢
      exact step b a cb ca (by omega)
    · simp only [l,r,if_true,if_false]
  · by_cases r : b.dot < 0
    · simp only [l,r,if_false,if_true] at lt
      omega
    · simp only [l,r,if_false] at lt ⊢
      exact step a b ca cb (by omega)

abbrev Index := Fin 10
abbrev Mapping := Index → Index
abbrev Table := Index → Index → Int

-- Distinct selected columns and a gap against every unselected column.
def check (s : Table) (f : Mapping) (gap : Int) : Bool :=
  (List.finRange 10).all fun i => (List.finRange 10).all fun j =>
    decide ((f i = f j → i = j) ∧ (j ≠ f i → s i j + gap ≤ s i (f i)))

def total (s : Table) (f : Mapping) : List Index → Int
  | [] => 0
  | i::is => s i (f i) + total s f is

def value (s : Table) (f : Mapping) := total s f (List.finRange 10)

theorem stable (s t : Table) (f : Mapping) (gap e : Int) (ok : check s f gap = true)
    (room : e+e < gap) (localError : ∀ i j, s i j - e ≤ t i j ∧ t i j ≤ s i j + e) :
    (∀ i j, f i = f j → i = j) ∧ (∀ g, g ≠ f → value t g < value t f) := by
  have cert := fun i j => of_decide_eq_true (List.all_eq_true.mp
    (List.all_eq_true.mp ok i (List.mem_finRange i)) j (List.mem_finRange j))
  refine ⟨fun i j => (cert i j).1,?_⟩
  intro g different
  have compare : ∀ is, total t g is ≤ total t f is ∧
      (total t f is ≤ total t g is → ∀ i ∈ is, g i = f i) := by
    intro is
    induction is with
    | nil => simp [total]
    | cons i is ih =>
      obtain ⟨le,same⟩ := ih
      simp only [total]
      by_cases h : g i = f i
      · rw [h]
        refine ⟨by omega,?_⟩
        intro back j mem
        rcases List.mem_cons.mp mem with rfl | tail
        · exact h
        · exact same (by omega) _ tail
      · have bound := (cert i (g i)).2 h
        have lo := (localError i (f i)).1
        have hi := (localError i (g i)).2
        exact ⟨by omega, fun back => by omega⟩
  obtain ⟨le,same⟩ := compare (List.finRange 10)
  unfold value
  by_cases back : total t f (List.finRange 10) ≤ total t g (List.finRange 10)
  · exact False.elim (different (funext fun i => same back i (List.mem_finRange i)))
  · omega

-- Tokenization and the three place values are external fixed conventions.
inductive Place where
  | ten | hundred | thousand

def factor : Place → Nat
  | .ten => 10
  | .hundred => 100
  | .thousand => 1000

inductive Token where
  | glyph (i : Index)
  | place (u : Place)
  | unknown

def scan (f : Mapping) (acc : Nat) (pending : Option Nat) : List Token → Option Nat
  | [] => some (acc + pending.getD 0)
  | .glyph i :: more => scan f acc (some (pending.getD 0 * 10 + (f i).val)) more
  | .place u :: more => scan f (acc + pending.getD 1 * factor u) none more
  | .unknown :: _ => none

def decimal (f : Mapping) : List Index → Nat
  | [] => 0
  | i::is => (f i).val * 10^is.length + decimal f is

theorem digits (f : Mapping) (xs : List Index) (tail : List Token) (a b : Nat) :
    scan f a (some b) (xs.map Token.glyph ++ tail) =
    scan f a (some (b * 10^xs.length + decimal f xs)) tail := by
  induction xs generalizing b with
  | nil => simp [decimal]
  | cons i xs ih =>
    simp only [List.map_cons,List.cons_append,scan,Option.getD_some,ih,List.length_cons,decimal,
      Nat.pow_succ,Nat.add_mul,Nat.add_assoc]
    rw [Nat.mul_right_comm b 10,Nat.mul_assoc b]

abbrev Part := List Index × Place

def encode : List Part → List Index → List Token
  | [],last => last.map Token.glyph
  | (xs,u)::parts,last => xs.map Token.glyph ++ .place u :: encode parts last

def expanded (f : Mapping) : List Part → List Index → Nat
  | [],last => decimal f last
  | (xs,u)::parts,last =>
    (if xs.isEmpty then 1 else decimal f xs) * factor u + expanded f parts last

theorem transfer (s t : Table) (f g : Mapping) (gap e : Int) (ok : check s f gap = true)
    (room : e+e < gap) (localError : ∀ i j, s i j - e ≤ t i j ∧ t i j ≤ s i j + e)
    (competitive : value t f ≤ value t g) (parts : List Part) (last : List Index) :
    g = f ∧ scan g 0 none (encode parts last) = some (expanded f parts last) := by
  have unique := (stable s t f gap e ok room localError).2
  have eq : g = f := by
    by_cases eq : g = f
    · exact eq
    · have bad := unique g eq
      omega
  subst g
  have whole : ∀ a, scan f a none (encode parts last) = some (a + expanded f parts last) := by
    intro a
    induction parts generalizing a with
    | nil =>
      cases last with
      | nil => simp [scan,encode,expanded,decimal]
      | cons i is =>
        simp only [encode,List.map_cons,scan,Option.getD_none,Nat.zero_mul,Nat.zero_add]
        rw [← List.append_nil (is.map Token.glyph),digits]
        simp [scan,expanded,decimal]
    | cons part parts ih =>
      obtain ⟨xs,u⟩ := part
      cases xs with
      | nil => simp [encode,scan,ih,expanded,Nat.add_assoc]
      | cons i is =>
        simp only [encode,List.map_cons,List.cons_append,scan,Option.getD_none,
          Nat.zero_mul,Nat.zero_add]
        rw [digits]
        simp [scan,ih,expanded,decimal,Nat.add_assoc]
  exact ⟨rfl,by simpa using whole 0⟩

end SlotTransfer
