namespace Inverse34

-- Exact integer sets, including the unbounded plateaux of min and max.
inductive Region where
  | empty | all | eq (v : Int) | lower (v : Int) | upper (v : Int)
  deriving DecidableEq

def hit (x : Int) : Region → Bool
  | .empty => false
  | .all => true
  | .eq v => decide (x = v)
  | .lower v => decide (v ≤ x)
  | .upper v => decide (x ≤ v)

-- invSub denotes b-a. The other subtraction is a-b. b is the cut value.
inductive Op where
  | add | sub | invSub | cap | floor
  deriving DecidableEq

def applyOp : Op → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .invSub, a, b => b - a
  | .cap, a, b => min a b
  | .floor, a, b => max a b

def pull : Op → Int → Region → Region
  | _, _, .empty => .empty
  | _, _, .all => .all
  | .add, a, .eq y => .eq (y-a)
  | .add, a, .lower y => .lower (y-a)
  | .add, a, .upper y => .upper (y-a)
  | .sub, a, .eq y => .eq (a-y)
  | .sub, a, .lower y => .upper (a-y)
  | .sub, a, .upper y => .lower (a-y)
  | .invSub, a, .eq y => .eq (a+y)
  | .invSub, a, .lower y => .lower (a+y)
  | .invSub, a, .upper y => .upper (a+y)
  | .cap, a, .eq y => if y < a then .eq y else if y = a then .lower a else .empty
  | .cap, a, .lower y => if y ≤ a then .lower y else .empty
  | .cap, a, .upper y => if a ≤ y then .all else .upper y
  | .floor, a, .eq y => if a < y then .eq y else if y = a then .upper a else .empty
  | .floor, a, .lower y => if y ≤ a then .all else .lower y
  | .floor, a, .upper y => if a ≤ y then .upper y else .empty

theorem inverse (op : Op) (a b : Int) (r : Region) :
    hit b (pull op a r) = true ↔ hit (applyOp op a b) r = true := by
  cases op <;> cases r <;> simp only [pull,applyOp]
  all_goals repeat' split
  all_goals simp [hit] <;> omega

inductive Measure where
  | fifthOfMinor | dayIndex | ticks

-- Each route has one unit and a finite slot schema. There is no callback in a node.
inductive Expr (u : Measure) (n : Nat) where
  | read (slot : Fin n)
  | fixed (k : Int)
  | bin (op : Op) (left right : Expr u n)
  deriving DecidableEq

variable {u : Measure} {n : Nat}
abbrev Row (n : Nat) := Fin n → Int
abbrev Frame (u : Measure) (n : Nat) := Op × Expr u n
abbrev Route (u : Measure) (n : Nat) := Expr u n × List (Frame u n)

def eval (x : Row n) : Expr u n → Int
  | .read i => x i
  | .fixed k => k
  | .bin op l r => applyOp op (eval x l) (eval x r)

-- Context is stored outside first. The sibling may read the same input slots.
def plug (e : Expr u n) : List (Frame u n) → Expr u n
  | [] => e
  | (op,l)::fs => .bin op l (plug e fs)

def backward (x : Row n) : List (Frame u n) → Region → Region
  | [],r => r
  | (op,l)::fs,r => backward x fs (pull op (eval x l) r)

theorem cut (x : Row n) (e : Expr u n) (fs : List (Frame u n)) (r : Region) :
    hit (eval x e) (backward x fs r) = true ↔ hit (eval x (plug e fs)) r = true := by
  induction fs generalizing r with
  | nil => rfl
  | cons f fs ih =>
    rcases f with ⟨op,l⟩
    simp only [backward,plug,eval,ih,inverse]

-- Rows bind the slot vector to the independently checked result of the same case.
abbrev Anchor (n : Nat) := Row n × Int

def passRow (p : Route u n) (row : Anchor n) : Bool :=
  hit (eval row.1 p.1) (backward row.1 p.2 (.eq row.2))

theorem rowExact (p : Route u n) (row : Anchor n) :
    passRow p row = true ↔ eval row.1 (plug p.1 p.2) = row.2 := by
  unfold passRow
  rw [cut]
  simp [hit]

-- Strict scan. Every anchor is visited, even after a mismatch. Count these
-- comparisons only. Tree traversal, bit operations and retrieval are separate.
def checkRows (p : Route u n) : List (Anchor n) → Bool × Nat
  | [] => (true,0)
  | r::rs =>
    let tail := checkRows p rs
    (passRow p r && tail.1, tail.2+1)

theorem checked (p : Route u n) (rs : List (Anchor n)) :
    ((checkRows p rs).1 = true ↔ ∀ r ∈ rs, eval r.1 (plug p.1 p.2) = r.2) ∧
    (checkRows p rs).2 = rs.length := by
  induction rs with
  | nil => simp [checkRows]
  | cons r rs ih => simp [checkRows,rowExact,ih.1,ih.2]

def scan (rs : List (Anchor n)) : List (Route u n) → List (Route u n) × Nat
  | [] => ([],0)
  | p::ps =>
    let test := checkRows p rs
    let tail := scan rs ps
    (if test.1 then p::tail.1 else tail.1, test.2+tail.2)

theorem scanExact (rs : List (Anchor n)) (ps : List (Route u n)) (q : Route u n) :
    (q ∈ (scan rs ps).1 ↔ q ∈ ps ∧ ∀ r ∈ rs, eval r.1 (plug q.1 q.2) = r.2) ∧
    (scan rs ps).2 = ps.length * rs.length := by
  induction ps with
  | nil => simp [scan]
  | cons p ps ih =>
    constructor
    · simp only [scan,List.mem_cons]
      split
      · rename_i h
        have hp := (checked p rs).1.mp h
        simp only [List.mem_cons,ih.1]
        constructor
        · rintro (rfl|⟨hq,hv⟩)
          · exact ⟨Or.inl rfl,hp⟩
          · exact ⟨Or.inr hq,hv⟩
        · rintro ⟨h,hv⟩
          exact h.elim Or.inl (fun hq => Or.inr ⟨hq,hv⟩)
      · rename_i h
        rw [ih.1]
        constructor
        · exact fun z => ⟨Or.inr z.1,z.2⟩
        · rintro ⟨hmem,hv⟩
          rcases hmem with rfl|hmem
          · exact False.elim (h ((checked _ _).1.mpr hv))
          · exact ⟨hmem,hv⟩
    · simp only [scan,(checked p rs).2,ih.2,List.length_cons,Nat.succ_mul,Nat.add_comm]

-- A cross product is legitimate only after the structural allow-list.
def pairs (es : List (Expr u n)) (fs : List (List (Frame u n))) :=
  es.flatMap fun e => fs.map fun f => (e,f)

def routes (es : List (Expr u n)) (fs : List (List (Frame u n))) (legal : List (Route u n)) :=
  (pairs es fs).filter (fun p => decide (p ∈ legal))

theorem pairWork (es : List (Expr u n)) (fs : List (List (Frame u n)))
    (legal : List (Route u n)) :
    (pairs es fs).length = es.length * fs.length ∧
    (routes es fs legal).length ≤ es.length * fs.length := by
  have eq : (pairs es fs).length = es.length * fs.length := by
    induction es with
    | nil => simp [pairs]
    | cons a es ih =>
      change ((fs.map fun f => (a,f)) ++ pairs es fs).length = _
      rw [List.length_append,List.length_map,ih,List.length_cons,Nat.succ_mul,Nat.add_comm]
  exact ⟨eq,by rw [← eq]; exact List.length_filter_le _ _⟩

theorem joined (es : List (Expr u n)) (fs : List (List (Frame u n)))
    (legal : List (Route u n)) (rs : List (Anchor n)) (p : Route u n) :
    p ∈ (scan rs (routes es fs legal)).1 ↔
      p.1 ∈ es ∧ p.2 ∈ fs ∧ p ∈ legal ∧ ∀ r ∈ rs, eval r.1 (plug p.1 p.2) = r.2 := by
  rw [(scanExact rs _ p).1]
  rcases p with ⟨e,f⟩
  simp [routes,pairs,and_assoc]

-- Calendar fragment of JC calendar_shift, with the destination month fixed.
def days (sourceLast targetLast y : Nat) :=
  (List.range sourceLast).map Nat.succ |>.filter fun (b : Nat) => hit (b : Int) (pull .cap targetLast (.eq y))

theorem calendarPreimage (s t y d : Nat) :
    d ∈ days s t y ↔ 1 ≤ d ∧ d ≤ s ∧ min t d = y := by
  simp only [days,List.mem_filter,List.mem_map,List.mem_range]
  rw [inverse]
  simp only [hit,applyOp,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨i,hi,rfl⟩,h⟩
    omega
  · rintro ⟨h₁,h₂,h₃⟩
    exact ⟨⟨d-1,by omega,by omega⟩,by omega⟩

theorem calendarCollision :
    days 31 28 28 = [28,29,30,31] ∧ days 31 28 29 = [] ∧ days 31 28 27 = [27] := by
  decide

-- A machine-width check for every evaluated value, including backward cutoffs.
def weight (x : Row n) : Expr u n → Nat
  | .fixed k => k.natAbs
  | .read i => (x i).natAbs
  | .bin _ a b => weight x a + weight x b

def peak (x : Row n) : Expr u n → Nat
  | .fixed k => k.natAbs
  | .read i => (x i).natAbs
  | .bin op a b => max (eval x (.bin op a b)).natAbs (max (peak x a) (peak x b))

theorem forwardLimit (x : Row n) (e : Expr u n) :
    (eval x e).natAbs ≤ peak x e ∧ peak x e ≤ weight x e := by
  induction e with
  | fixed k => simp [eval,weight,peak]
  | read i => simp [eval,weight,peak]
  | bin op l r hl hr =>
    cases op <;> simp only [peak,eval,applyOp,weight] <;> omega

def magnitude : Region → Nat
  | .empty | .all => 0
  | .eq k | .lower k | .upper k => k.natAbs

private theorem growth (o : Op) (k : Int) (s : Region) :
    magnitude (pull o k s) ≤ magnitude s + k.natAbs := by
  cases o <;> cases s <;> simp only [pull]
  all_goals repeat' split
  all_goals simp only [magnitude] <;> omega

def costPeak (x : Row n) : List (Frame u n) → Region → Nat
  | [], s => magnitude s
  | (op,l)::fs,s =>
    max (magnitude s) (max (peak x l) (costPeak x fs (pull op (eval x l) s)))

theorem backwardLimit (x : Row n) (e : Expr u n) (fs : List (Frame u n)) (r : Region) :
    max (peak x e) (costPeak x fs r) ≤ magnitude r + weight x (plug e fs) := by
  induction fs generalizing r with
  | nil =>
    have h := forwardLimit x e
    simp only [costPeak,plug]
    omega
  | cons f fs ih =>
    obtain ⟨op,l⟩ := f
    have h := ih (pull op (eval x l) r)
    have v := forwardLimit x l
    have g := growth op (eval x l) r
    simp only [costPeak,plug,weight]
    omega

-- w magnitude bits and a sign. This does not bound indices or aggregate counters.
theorem signedFit (x : Row n) (e : Expr u n) (fs : List (Frame u n))
    (target : Int) (w : Nat)
    (ok : target.natAbs + weight x (plug e fs) < 2^w) :
    peak x (plug e fs) < 2^w ∧
    max (peak x e) (costPeak x fs (.eq target)) < 2^w := by
  have h := backwardLimit x e fs (.eq target)
  have g := forwardLimit x (plug e fs)
  simp only [magnitude] at h
  omega

end Inverse34
