import Joint

namespace Closure
open Joint Controlled Contracts

/-- Exact inverse in a finite alphabet. The code is for the cut *before*
    the two reads. The actual implementation stores an expanded tape. -/
def digits (x : X) := (x.a+8).toNat + 17*(x.b+8).toNat + 289*(x.c+8).toNat
def pack (x : X) : Fin 8192 := ⟨digits x % 8192, Nat.mod_lt _ (by decide)⟩
def expand (i : Fin 8192) : X :=
  ⟨(i.val % 17 : Nat) - (8 : Int), ((i.val / 17) % 17 : Nat) - (8 : Int),
   (i.val / 289 : Nat) - (8 : Int)⟩

theorem roundtrip (x : X) (hx : inside x) : expand (pack x) = x := by
  have fit : digits x < 8192 := by
    simp only [inside] at hx
    unfold digits
    omega
  simp only [expand, pack, Nat.mod_eq_of_lt fit]
  cases x
  simp only [inside] at hx
  simp only [digits, X.mk.injEq]
  omega

theorem bothReads (x : X) (hx : inside x) :
    ask (expand (pack x)) = ask x := congrArg ask (roundtrip x hx)

def absGap (x : Int) : Int := if x < 0 then -x else x
def loss (x : X) (z : Int × Int) := 2 * absGap (gap z - gap (fresh x))

/-- A nonzero unresolved relation moves the true signed margin by at least
    its magnitude. This is proved for all inputs, including a switch of cell. -/
theorem gainBound (x : X) :
    2 * absGap x.c ≤ loss x (old (encode x)) := by
  simp only [loss, old, gap, encode, heads, fresh]
  by_cases a : x.a - x.b < 0 <;> by_cases b : x.a + x.c - x.b < 0 <;>
    simp [relu, a, b, absGap] <;> split <;> split <;> omega

/-- Unit-cost integer schedule with an append-only audit arena. Each primitive
    (including each comparison) deposits one scalar. Three input slots persist.
    Code and literal operands are fixed, not charged as dynamic data. -/
def beginLog (x : X) : List Int :=
  let d := x.a - x.b
  let h := relu d
  let k := 2*h
  [d, h, k, x.a + k, x.b - h, if x.c = 0 then 1 else 0]

def changeLog (s : Tape) : List Int :=
  if s.c = 0 then [] else
    let r := s.u - s.v
    let k := 3*s.h
    let d := r - k
    let y := d + s.c
    let h := relu y
    let dh := h - s.h
    let a := s.u + s.c
    let b := 2*dh
    [r, k, d, y, h, dh, a, b, a + b, s.v - dh]

def endLog (s : Tape) : List Int :=
  let y := evaluate s
  let dh := if s.c = 0 then 0 else delta s
  let neg := -s.v
  let weighted := 3*dh
  let r := s.u + neg
  let t := r + s.c
  let g := t + weighted
  let h := relu g
  let k := 4*y.2
  [neg, weighted, r, t, g, h, k, k+h,
    if g > 4 then 1 else 0, if g < -4 then 1 else 0]

def trace (x : X) (s : Tape) := beginLog x ++ changeLog s ++ endLog s

def readChoice (tail : List Int) : Option Bool :=
  if tail[8]? = some 1 then some true else
  if tail[9]? = some 1 then some false else none

/-- Prepayment includes the mandatory suffix. When appending the optional
    middle block, ten extra slots are live through the end of the suffix. -/
def pre : Stage := ⟨6+10, 6+10, 16⟩
def extra : Stage := ⟨10, 10, 26⟩
def limit : Stage := ⟨26,26,29⟩
def used (s : Tape) := if s.c = 0 then pre else Serial pre extra
def rounds (s : Tape) : Nat := if s.c = 0 then 1 else 2
def gate (s : Tape) (j : Nat) :=
  Retry j 3 (s.c ≠ 0) (ready s) limit pre extra (2 * absGap s.c) 0 1

/-- The bill is tied to the same recorded branch as the compared outputs. -/
theorem bill (x : X) (s : Tape) :
    let n := (trace x s).length
    used s = (⟨n,n,n⟩ : Stage) := by
  by_cases h : s.c = 0 <;>
    simp [trace, beginLog, changeLog, endLog, used, h, Serial, pre, extra]

/-- The retained prefix and the two output slots on each executed branch. -/
def Links (x : X) (s : Tape) : Prop :=
  (beginLog x)[1]? = some s.h ∧
  (beginLog x)[3]? = some s.u ∧ (beginLog x)[4]? = some s.v ∧
  (if s.c = 0 then
    (beginLog x)[5]? = some 1 ∧ changeLog s = [] ∧ evaluate s = old s
   else
    (beginLog x)[5]? = some 0 ∧ (changeLog s)[5]? = some (delta s) ∧
    (changeLog s)[8]? = some (evaluate s).1 ∧ (changeLog s)[9]? = some (evaluate s).2)

theorem linked (x : X) : Links x (encode x) := by
  by_cases h : x.c = 0 <;>
    simp [Links, beginLog, changeLog, encode, evaluate, incremental, delta, h, heads]

theorem readLog (s : Tape) :
    (endLog s)[4]? = some (terms s).sum ∧
    (endLog s)[7]? = some (protect (evaluate s)) ∧
    readChoice (endLog s) = decideGap (terms s).sum := by
  let g := s.u + (-s.v) + s.c + 3*(if s.c = 0 then 0 else delta s)
  have eq : g = (terms s).sum := by
    by_cases h : s.c = 0 <;> simp [g, terms, h] <;> omega
  have same : g = gap (evaluate s) := eq.trans (account s)
  rw [← eq]
  unfold protect
  rw [← same]
  change some g = some g ∧
    some (4*(evaluate s).2 + relu g) = some (4*(evaluate s).2 + relu g) ∧
    (if some (if g > 4 then (1 : Int) else 0) = some 1 then some true else
     if some (if g < -4 then (1 : Int) else 0) = some 1 then some false else none)
        = decideGap g
  by_cases p : g > 4 <;> by_cases q : g < -4 <;> simp [decideGap, p, q]

theorem charge (s : Tape) (ok : ready s) :
    Fits 3 limit (used s) ∧ rounds s ≤ 2 ∧
    (gate s 1 ↔ s.c ≠ 0) ∧ ¬ gate s (rounds s + 1) := by
  have covered : Fits 3 limit (Serial pre extra) := by
    simp [Fits, limit, Serial, extra, pre]
  have single : Fits 3 limit pre := by simp [Fits, limit, pre]
  by_cases zero : s.c = 0
  · rw [used, if_pos zero, rounds, if_pos zero]
    exact ⟨single, by decide, ⟨fun h => h.2.1, fun h => False.elim (h zero)⟩,
      fun h => h.2.1 zero⟩
  · have lt : (0 : Int) + 1 < 2 * absGap s.c := by unfold absGap; split <;> omega
    rw [used, if_neg zero, rounds, if_neg zero]
    refine ⟨covered, by decide, ⟨fun h => h.2.1, fun h => ⟨rfl, h, ok, lt, covered⟩⟩, ?_⟩
    intro h
    have impossible : (2 : Nat)+1 = 1 := h.1
    omega

def entry : Spec X Tape :=
  ⟨inside, fun x s => unpack s = x ∧ ready s⟩
def exitSpec : Spec Tape (Int × Int) :=
  ⟨ready, fun s z => z = fresh (unpack s)⟩

/-- Non-identity interface composition: on an invalid tape the postcondition
    is not available. On the image the second module never needs raw x. -/
theorem compose (x : X) (hx : inside x) :
    ready (encode x) ∧ evaluate (encode x) = fresh x := by
  have a : Implements entry encode := interfaceFacts
  have b : Implements exitSpec evaluate := updateExact
  have result := replacePair entry entry exitSpec exitSpec encode evaluate a b
    (fun _ h => ⟨h, fun _ q => q⟩) (fun _ h => ⟨h, fun _ q => q⟩)
    (fun _ _ _ h => h.2) x hx
  have back : unpack (encode x) = x := result.1.1
  have eq : evaluate (encode x) = fresh (unpack (encode x)) := result.2.2
  exact ⟨result.2.1, eq.trans (congrArg fresh back)⟩

/-- A single set of postconditions. No assumption about an achieved fit,
    a winner, a protected result, a matching cache or a measured device. -/
structure Result (x : X) (s : Tape) : Prop where
  observed : unpack s = x
  storage : expand (pack x) = x
  bridge : ready s
  recomputed : evaluate s = fresh x
  explanation : (terms s).sum = gap (fresh x)
  protectedHead : protect (evaluate s) = protect (old s)
  strict : Robust x s
  linkedTrace : Links x s
  logged : (endLog s)[4]? = some (terms s).sum ∧
    (endLog s)[7]? = some (protect (evaluate s)) ∧
    readChoice (endLog s) = decideGap (terms s).sum
  measured : let n := (trace x s).length
             used s = (⟨n,n,n⟩ : Stage)
  work : Fits 3 limit (used s)
  stopped : rounds s ≤ 2 ∧ ¬ gate s (rounds s + 1)
  selected : gate s 1 ↔ s.c ≠ 0
  useful : gate s 1 → loss x (evaluate s) + 1 < loss x (old s)

theorem joint (x : X) (hx : inside x) : Result x (encode x) := by
  obtain ⟨ok, same⟩ := compose x hx
  obtain ⟨cost, boundedRounds, selected, finalStop⟩ := charge (encode x) ok
  have protectedEq : protect (evaluate (encode x)) = protect (old (encode x)) := by
    rw [same]
    change protect (heads (x.a+x.c) x.b) = protect (heads x.a x.b)
    rw [invariant, invariant]
  refine ⟨(interfaceFacts x hx).1, roundtrip x hx, ok, same,
    (account _).trans (congrArg gap same), protectedEq, stable x _ same, linked x, readLog _, bill x _, cost,
    ⟨boundedRounds, finalStop⟩, selected, ?_⟩
  intro trigger
  have zero : loss x (evaluate (encode x)) ≤ 0 := by
    rw [same]
    simp [loss, absGap]
  exact (fundedRetry 1 3 ((encode x).c ≠ 0) (ready (encode x))
    limit pre extra extra (2 * absGap (encode x).c) 0 1
    (loss x (old (encode x))) (loss x (evaluate (encode x))) trigger
    (Nat.le_refl _) (Nat.le_refl _) (Nat.le_refl _) (gainBound x) zero).2.1

/-- Both branches and both strict outcomes occur. A tie is not released. -/
theorem witnesses :
    let a : X := ⟨0, 1, 3⟩
    let b : X := ⟨0, 6, 0⟩
    let t : X := ⟨1, 3, 2⟩
    (inside a ∧ inside b ∧ inside t) ∧
    rounds (encode a) = 2 ∧ rounds (encode b) = 1 ∧
    decideGap (terms (encode a)).sum = some true ∧
    decideGap (terms (encode b)).sum = some false ∧
    decideGap (terms (encode t)).sum = none := by
  simp [inside, rounds, encode, heads, relu, decideGap, terms, delta]

end Closure
