import Std

namespace PointerConsistency

/-- Read at a position.  Out-of-bounds reads return `none`. -/
def readAt : List Nat → Nat → Option Nat
  | [], _ => none
  | x :: _, 0 => some x
  | _ :: xs, Nat.succ n => readAt xs n

@[simp] theorem readAt_nil (i : Nat) : readAt [] i = none := rfl

@[simp] theorem readAt_zero (x : Nat) (xs : List Nat) :
    readAt (x :: xs) 0 = some x := rfl

@[simp] theorem readAt_succ (x : Nat) (xs : List Nat) (i : Nat) :
    readAt (x :: xs) (Nat.succ i) = readAt xs i := rfl

/-- Overwrite a readable position; out-of-bounds positions are left unchanged. -/
def setAt : List Nat → Nat → Nat → List Nat
  | [], _, _ => []
  | _ :: xs, 0, y => y :: xs
  | x :: xs, Nat.succ n, y => x :: setAt xs n y

theorem readAt_setAt_self (xs : List Nat) :
    ∀ (i y : Nat), readAt xs i ≠ none →
      readAt (setAt xs i y) i = some y := by
  induction xs with
  | nil =>
      intro i y h
      exfalso
      exact h (readAt_nil i)
  | cons x xs ih =>
      intro i y h
      cases i with
      | zero =>
          simp [setAt]
      | succ i' =>
          have h' : readAt xs i' ≠ none := by
            simpa using h
          have hrec := ih i' y h'
          simpa [setAt] using hrec

theorem readAt_setAt_other (xs : List Nat) :
    ∀ (i p y : Nat), p ≠ i →
      readAt (setAt xs i y) p = readAt xs p := by
  induction xs with
  | nil =>
      intro i p y hp
      simp [setAt]
  | cons x xs ih =>
      intro i p y hp
      cases i with
      | zero =>
          cases p with
          | zero =>
              exact absurd rfl hp
          | succ p' =>
              simp [setAt]
      | succ i' =>
          cases p with
          | zero =>
              simp [setAt]
          | succ p' =>
              have hp' : p' ≠ i' := by
                intro hpi
                exact hp (congrArg Nat.succ hpi)
              simpa [setAt] using ih i' p' y hp'

/-- One training row. -/
structure Row where
  input : List Nat
  target : Nat

/-- A position is valid on one training row when reading succeeds and equals
the target. -/
def rowOK (r : Row) (c : Nat) : Bool :=
  match readAt r.input c with
  | some x => decide (x = r.target)
  | none => false

theorem rowOK_iff (r : Row) (c : Nat) :
    rowOK r c = true ↔ readAt r.input c = some r.target := by
  unfold rowOK
  cases h : readAt r.input c with
  | none => simp
  | some x => simp

/-- A candidate position is good when it is valid on every training row. -/
def GoodCandidate (rows : List Row) (c : Nat) : Prop :=
  ∀ r ∈ rows, readAt r.input c = some r.target

def candidateOK (rows : List Row) (c : Nat) : Bool :=
  match rows with
  | [] => true
  | r :: rs => rowOK r c && candidateOK rs c

theorem candidateOK_iff (rows : List Row) (c : Nat) :
    candidateOK rows c = true ↔ GoodCandidate rows c := by
  induction rows with
  | nil =>
      simp [candidateOK, GoodCandidate]
  | cons r rs ih =>
      change (rowOK r c && candidateOK rs c) = true ↔ GoodCandidate (r :: rs) c
      rw [Bool.and_eq_true, rowOK_iff, ih]
      unfold GoodCandidate
      constructor
      · intro h x hx
        cases List.mem_cons.mp hx with
        | inl hxr =>
            rw [hxr]
            exact h.1
        | inr hxrs =>
            exact h.2 x hxrs
      · intro h
        constructor
        · exact h r (List.mem_cons.mpr (Or.inl rfl))
        · intro x hx
          exact h x (List.mem_cons.mpr (Or.inr hx))

/-- A no-duplicate predicate for natural-number lists. -/
def NoDupNat : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDupNat xs

def addIfNew (x : Nat) (xs : List Nat) : List Nat :=
  if x ∈ xs then xs else x :: xs

theorem mem_addIfNew (x y : Nat) (xs : List Nat) :
    y ∈ addIfNew x xs ↔ y = x ∨ y ∈ xs := by
  unfold addIfNew
  by_cases h : x ∈ xs
  · rw [if_pos h]
    constructor
    · intro hy
      exact Or.inr hy
    · intro hy
      cases hy with
      | inl hyx =>
          rw [hyx]
          exact h
      | inr hyxs =>
          exact hyxs
  · rw [if_neg h]
    simp

/-- Remove duplicate candidate positions. -/
def dedup : List Nat → List Nat
  | [] => []
  | x :: xs => addIfNew x (dedup xs)

theorem mem_dedup (x : Nat) (xs : List Nat) :
    x ∈ dedup xs ↔ x ∈ xs := by
  induction xs with
  | nil => simp [dedup]
  | cons y ys ih =>
      change x ∈ addIfNew y (dedup ys) ↔ x ∈ y :: ys
      rw [mem_addIfNew, ih]
      simp

theorem nodup_addIfNew (x : Nat) {xs : List Nat} (h : NoDupNat xs) :
    NoDupNat (addIfNew x xs) := by
  unfold addIfNew
  by_cases hx : x ∈ xs
  · rw [if_pos hx]
    exact h
  · rw [if_neg hx]
    change x ∉ xs ∧ NoDupNat xs
    exact ⟨hx, h⟩

theorem nodup_dedup (xs : List Nat) : NoDupNat (dedup xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih =>
      simpa [dedup] using nodup_addIfNew x ih

/-- Retain the positions valid on every training row. -/
def retain (rows : List Row) : List Nat → List Nat
  | [] => []
  | c :: cs =>
      if candidateOK rows c = true then
        c :: retain rows cs
      else
        retain rows cs

theorem mem_retain_iff (rows : List Row) (cs : List Nat) (c : Nat) :
    c ∈ retain rows cs ↔ c ∈ cs ∧ candidateOK rows c = true := by
  induction cs with
  | nil => simp [retain]
  | cons a as ih =>
      change (c ∈
          (if candidateOK rows a = true then
            a :: retain rows as
          else
            retain rows as)) ↔
        c ∈ a :: as ∧ candidateOK rows c = true
      by_cases ha : candidateOK rows a = true
      · rw [if_pos ha]
        constructor
        · intro hmem
          cases List.mem_cons.mp hmem with
          | inl hca =>
              exact ⟨List.mem_cons.mpr (Or.inl hca), by simpa [hca] using ha⟩
          | inr htail =>
              have ht := ih.mp htail
              exact ⟨List.mem_cons.mpr (Or.inr ht.1), ht.2⟩
        · intro hcon
          rcases hcon with ⟨hmem, hcok⟩
          cases List.mem_cons.mp hmem with
          | inl hca =>
              exact List.mem_cons.mpr (Or.inl hca)
          | inr htail =>
              exact List.mem_cons.mpr (Or.inr (ih.mpr ⟨htail, hcok⟩))
      · rw [if_neg ha]
        constructor
        · intro hmem
          have ht := ih.mp hmem
          exact ⟨List.mem_cons.mpr (Or.inr ht.1), ht.2⟩
        · intro hcon
          rcases hcon with ⟨hmem, hcok⟩
          cases List.mem_cons.mp hmem with
          | inl hca =>
              rw [hca] at hcok
              exact absurd hcok ha
          | inr htail =>
              exact ih.mpr ⟨htail, hcok⟩

theorem retain_nodup (rows : List Row) (cs : List Nat) :
    NoDupNat cs → NoDupNat (retain rows cs) := by
  induction cs with
  | nil =>
      intro h
      trivial
  | cons a as ih =>
      intro h
      change a ∉ as ∧ NoDupNat as at h
      have hnot : a ∉ as := h.1
      have htail : NoDupNat as := h.2
      change NoDupNat
        (if candidateOK rows a = true then
          a :: retain rows as
        else
          retain rows as)
      by_cases ha : candidateOK rows a = true
      · rw [if_pos ha]
        change a ∉ retain rows as ∧ NoDupNat (retain rows as)
        refine ⟨?_, ih htail⟩
        intro hmem
        have hp := (mem_retain_iff rows as a).mp hmem
        exact hnot hp.1
      · rw [if_neg ha]
        exact ih htail

/-- The retained candidates, with duplicate table entries removed. -/
def retained (rows : List Row) (cands : List Nat) : List Nat :=
  retain rows (dedup cands)

theorem mem_retained_iff (rows : List Row) (cands : List Nat) (c : Nat) :
    c ∈ retained rows cands ↔ c ∈ cands ∧ candidateOK rows c = true := by
  unfold retained
  rw [mem_retain_iff]
  constructor
  · intro h
    exact ⟨(mem_dedup c cands).mp h.1, h.2⟩
  · intro h
    exact ⟨(mem_dedup c cands).mpr h.1, h.2⟩

theorem nodup_retained (rows : List Row) (cands : List Nat) :
    NoDupNat (retained rows cands) := by
  unfold retained
  exact retain_nodup rows (dedup cands) (nodup_dedup cands)

theorem exists_mem_nat (xs : List Nat) (h : xs ≠ []) : ∃ x, x ∈ xs := by
  cases xs with
  | nil => exact absurd rfl h
  | cons x xs => exact ⟨x, List.mem_cons.mpr (Or.inl rfl)⟩

/-- The specification of a positive answer for retained positions `R`. -/
def SpecValue (R : List Nat) (input : List Nat) (v : Nat) : Prop :=
  R ≠ [] ∧ ∀ c ∈ R, readAt input c = some v

/-- Correctness of an answer or a rejection. -/
def IsCorrect (R : List Nat) (input : List Nat) (ans : Option Nat) : Prop :=
  match ans with
  | none => ∀ v : Nat, SpecValue R input v → False
  | some v => SpecValue R input v

/-- Collect one read per retained position, in order. -/
def gather (input : List Nat) : List Nat → List (Option Nat)
  | [] => []
  | c :: cs => readAt input c :: gather input cs

@[simp] theorem gather_nil (input : List Nat) : gather input [] = [] := rfl

@[simp] theorem gather_cons (input : List Nat) (c : Nat) (cs : List Nat) :
    gather input (c :: cs) = readAt input c :: gather input cs := rfl

def optEq (v : Nat) (r : Option Nat) : Bool :=
  match r with
  | none => false
  | some x => decide (x = v)

theorem optEq_iff (v : Nat) (r : Option Nat) :
    optEq v r = true ↔ r = some v := by
  cases r with
  | none => simp [optEq]
  | some x => simp [optEq]

def agreeTail (v : Nat) : List (Option Nat) → Bool
  | [] => true
  | r :: rs => optEq v r && agreeTail v rs

theorem agreeTail_iff (v : Nat) (rs : List (Option Nat)) :
    agreeTail v rs = true ↔ ∀ r ∈ rs, r = some v := by
  induction rs with
  | nil => simp [agreeTail]
  | cons r rs ih =>
      change (optEq v r && agreeTail v rs) = true ↔
        ∀ x ∈ r :: rs, x = some v
      rw [Bool.and_eq_true, optEq_iff, ih]
      constructor
      · intro h x hx
        cases List.mem_cons.mp hx with
        | inl hxr =>
            rw [hxr]
            exact h.1
        | inr hxrs =>
            exact h.2 x hxrs
      · intro h
        constructor
        · exact h r (List.mem_cons.mpr (Or.inl rfl))
        · intro x hx
          exact h x (List.mem_cons.mpr (Or.inr hx))

/-- Decide nonempty agreement from the collected reads. -/
def evaluate : List (Option Nat) → Option Nat
  | [] => none
  | r :: rs =>
      match r with
      | none => none
      | some v => if agreeTail v rs = true then some v else none

theorem agreeTail_gather_iff (input : List Nat) (v : Nat) (cs : List Nat) :
    agreeTail v (gather input cs) = true ↔
      ∀ c ∈ cs, readAt input c = some v := by
  induction cs with
  | nil => simp [gather, agreeTail]
  | cons c cs ih =>
      rw [gather_cons]
      change (optEq v (readAt input c) && agreeTail v (gather input cs)) = true ↔
        ∀ d ∈ c :: cs, readAt input d = some v
      rw [Bool.and_eq_true, optEq_iff, ih]
      constructor
      · intro h d hd
        cases List.mem_cons.mp hd with
        | inl hdc =>
            rw [hdc]
            exact h.1
        | inr hdmem =>
            exact h.2 d hdmem
      · intro h
        constructor
        · exact h c (List.mem_cons.mpr (Or.inl rfl))
        · intro d hd
          exact h d (List.mem_cons.mpr (Or.inr hd))

theorem evaluate_gather_iff (input : List Nat) (R : List Nat) (v : Nat) :
    evaluate (gather input R) = some v ↔ SpecValue R input v := by
  unfold SpecValue
  cases R with
  | nil =>
      simp [gather, evaluate]
  | cons c cs =>
      simp only [gather]
      cases hc : readAt input c with
      | none =>
          have heval : evaluate (none :: gather input cs) = none := by
            simp [evaluate]
          rw [heval]
          constructor
          · intro hnone
            cases hnone
          · intro hspec
            have hhead : readAt input c = some v :=
              hspec.2 c (List.mem_cons.mpr (Or.inl rfl))
            rw [hc] at hhead
            cases hhead
      | some x =>
          by_cases hx : agreeTail x (gather input cs) = true
          · have htail : ∀ d ∈ cs, readAt input d = some x :=
              (agreeTail_gather_iff input x cs).mp hx
            have heval : evaluate (some x :: gather input cs) = some x := by
              simp [evaluate, hx]
            rw [heval]
            constructor
            · intro hxv
              constructor
              · intro hnil
                cases hnil
              · intro d hd
                cases List.mem_cons.mp hd with
                | inl hdc =>
                    rw [hdc, hc]
                    exact hxv
                | inr hdmem =>
                    rw [htail d hdmem]
                    exact hxv
            · intro hspec
              have hhead : readAt input c = some v :=
                hspec.2 c (List.mem_cons.mpr (Or.inl rfl))
              rw [hc] at hhead
              exact hhead
          · have hf : agreeTail x (gather input cs) = false := by
              cases hv : agreeTail x (gather input cs) with
              | false => rfl
              | true => exact absurd hv hx
            have heval : evaluate (some x :: gather input cs) = none := by
              simp [evaluate, hf]
            rw [heval]
            constructor
            · intro hnone
              cases hnone
            · intro hspec
              have hhead : readAt input c = some v :=
                hspec.2 c (List.mem_cons.mpr (Or.inl rfl))
              rw [hc] at hhead
              have hxv : x = v := by
                injection hhead
              have htailv : ∀ d ∈ cs, readAt input d = some v := by
                intro d hd
                exact hspec.2 d (List.mem_cons.mpr (Or.inr hd))
              have htailx : ∀ d ∈ cs, readAt input d = some x := by
                intro d hd
                rw [htailv d hd]
                simp [hxv]
              have htrue : agreeTail x (gather input cs) = true :=
                (agreeTail_gather_iff input x cs).mpr htailx
              rw [hf] at htrue
              cases htrue

/-- Filter the training rows, then check the new row by one read per retained
position. -/
def answer (rows : List Row) (cands : List Nat) (input : List Nat) : Option Nat :=
  evaluate (gather input (retained rows cands))

theorem answer_some_iff (rows : List Row) (cands : List Nat) (input : List Nat) (v : Nat) :
    answer rows cands input = some v ↔
      (∃ c ∈ cands, GoodCandidate rows c) ∧
      (∀ c ∈ cands, GoodCandidate rows c → readAt input c = some v) := by
  unfold answer
  rw [evaluate_gather_iff]
  unfold SpecValue
  constructor
  · intro h
    constructor
    · rcases exists_mem_nat (retained rows cands) h.1 with ⟨c, hcR⟩
      have hc := (mem_retained_iff rows cands c).mp hcR
      refine ⟨c, ?_⟩
      constructor
      · exact hc.1
      · exact (candidateOK_iff rows c).mp hc.2
    · intro c hcand hgood
      have hcR : c ∈ retained rows cands :=
        (mem_retained_iff rows cands c).mpr
          ⟨hcand, (candidateOK_iff rows c).mpr hgood⟩
      exact h.2 c hcR
  · intro h
    constructor
    · rcases h.1 with ⟨c, hrest⟩
      rcases hrest with ⟨hcand, hgood⟩
      have hcR : c ∈ retained rows cands :=
        (mem_retained_iff rows cands c).mpr
          ⟨hcand, (candidateOK_iff rows c).mpr hgood⟩
      intro hnil
      rw [hnil] at hcR
      cases hcR
    · intro c hcR
      have hc := (mem_retained_iff rows cands c).mp hcR
      exact h.2 c hc.1 ((candidateOK_iff rows c).mp hc.2)

theorem answer_correct_or_reject (rows : List Row) (cands : List Nat) (input : List Nat) :
    (∃ v, answer rows cands input = some v ∧
      (∃ c ∈ cands, GoodCandidate rows c) ∧
      (∀ c ∈ cands, GoodCandidate rows c → readAt input c = some v))
    ∨ (answer rows cands input = none ∧
      ¬ ∃ v, (∃ c ∈ cands, GoodCandidate rows c) ∧
        (∀ c ∈ cands, GoodCandidate rows c → readAt input c = some v)) := by
  cases h : answer rows cands input with
  | none =>
      right
      constructor
      · simp
      · intro hex
        rcases hex with ⟨v, hv⟩
        have hsome := (answer_some_iff rows cands input v).mpr hv
        rw [h] at hsome
        cases hsome
  | some v =>
      left
      refine ⟨v, ?_⟩
      constructor
      · simp
      · exact (answer_some_iff rows cands input v).mp h

theorem answer_reject_if_empty (rows : List Row) (cands : List Nat) (input : List Nat)
    (h : retained rows cands = []) :
    answer rows cands input = none := by
  unfold answer
  rw [h]
  simp [gather, evaluate]

theorem answer_reject_out_of_bounds (rows : List Row) (cands : List Nat) (input : List Nat)
    (c : Nat) (hc : c ∈ retained rows cands) (hread : readAt input c = none) :
    answer rows cands input = none := by
  cases h : answer rows cands input with
  | none => simp
  | some v =>
      unfold answer at h
      have hspec := (evaluate_gather_iff input (retained rows cands) v).mp h
      unfold SpecValue at hspec
      have hcRead : readAt input c = some v := hspec.2 c hc
      rw [hread] at hcRead
      cases hcRead

theorem answer_reject_ambiguity (rows : List Row) (cands : List Nat) (input : List Nat)
    (c d : Nat) (v w : Nat) (hc : c ∈ retained rows cands) (hd : d ∈ retained rows cands)
    (hcr : readAt input c = some v) (hdr : readAt input d = some w) (hvw : v ≠ w) :
    answer rows cands input = none := by
  cases h : answer rows cands input with
  | none => simp
  | some z =>
      unfold answer at h
      have hspec := (evaluate_gather_iff input (retained rows cands) z).mp h
      unfold SpecValue at hspec
      have hcz : readAt input c = some z := hspec.2 c hc
      have hdz : readAt input d = some z := hspec.2 d hd
      rw [hcr] at hcz
      rw [hdr] at hdz
      have hvz : v = z := by
        injection hcz
      have hwz : w = z := by
        injection hdz
      exact absurd (hvz.trans hwz.symm) hvw

/-- A deterministic query-only checker: it either finishes with an answer or
reads one position and continues according to the returned value. -/
inductive Strategy where
  | finish : Option Nat → Strategy
  | query : Nat → (Option Nat → Strategy) → Strategy

/-- Execute a strategy against positional reads only. -/
def runStrategy (s : Strategy) (input : List Nat) : List Nat × Option Nat :=
  match s with
  | .finish a => ([], a)
  | .query c k =>
    let rest := runStrategy (k (readAt input c)) input
    (c :: rest.1, rest.2)
termination_by structural s

@[simp] theorem runStrategy_finish (a : Option Nat) (input : List Nat) :
    runStrategy (Strategy.finish a) input = ([], a) := rfl

@[simp] theorem runStrategy_query (c : Nat) (k : Option Nat → Strategy)
    (input : List Nat) :
    runStrategy (Strategy.query c k) input =
      let rest := runStrategy (k (readAt input c)) input
      (c :: rest.1, rest.2) := rfl

theorem run_congr_of_agree (s : Strategy) :
    ∀ (xs ys : List Nat),
      (∀ p ∈ (runStrategy s xs).1, readAt xs p = readAt ys p) →
      (runStrategy s ys).1 = (runStrategy s xs).1 ∧
      (runStrategy s ys).2 = (runStrategy s xs).2 := by
  induction s with
  | finish a =>
      intro xs ys h
      simp
  | query p k ih =>
      intro xs ys h
      have hp : readAt xs p = readAt ys p := h p (by simp)
      have htail : ∀ q ∈ (runStrategy (k (readAt xs p)) xs).1,
          readAt xs q = readAt ys q := by
        intro q hq
        apply h q
        simp [hq]
      have hk := ih (readAt xs p) xs ys htail
      have hpy : readAt ys p = readAt xs p := hp.symm
      constructor
      · simp [hpy, hk.1]
      · simp [hpy, hk.2]

/-- Query every position in `cs` once, collecting the answers, then hand the
collected answers to a continuation. -/
def queryAll (cs : List Nat) (k : List (Option Nat) → Strategy) : Strategy :=
  match cs with
  | [] => k []
  | c :: cs =>
      Strategy.query c (fun res => queryAll cs (fun rest => k (res :: rest)))

@[simp] theorem queryAll_nil (k : List (Option Nat) → Strategy) :
    queryAll [] k = k [] := rfl

@[simp] theorem queryAll_cons (c : Nat) (cs : List Nat)
    (k : List (Option Nat) → Strategy) :
    queryAll (c :: cs) k =
      Strategy.query c (fun res => queryAll cs (fun rest => k (res :: rest))) := rfl

theorem run_queryAll (cs : List Nat) :
    ∀ (k : List (Option Nat) → Strategy) (input : List Nat),
      runStrategy (queryAll cs k) input =
        let rest := runStrategy (k (gather input cs)) input
        (cs ++ rest.1, rest.2) := by
  induction cs with
  | nil =>
      intro k input
      simp [queryAll_nil, gather_nil]
  | cons c cs ih =>
      intro k input
      simp only [queryAll_cons, runStrategy_query]
      rw [ih (fun rest => k (readAt input c :: rest)) input]
      simp [gather]

/-- The actual checker as a per-position query strategy. -/
def checkStrategy (R : List Nat) : Strategy :=
  queryAll R (fun results => Strategy.finish (evaluate results))

theorem checkStrategy_run (R : List Nat) (input : List Nat) :
    runStrategy (checkStrategy R) input = (R, evaluate (gather input R)) := by
  unfold checkStrategy
  rw [run_queryAll R (fun results => Strategy.finish (evaluate results)) input]
  simp [runStrategy_finish]

theorem checkStrategy_exact_trace (R : List Nat) (input : List Nat) :
    (runStrategy (checkStrategy R) input).1 = R := by
  simp [checkStrategy_run]

theorem checkStrategy_answer (R : List Nat) (input : List Nat) :
    (runStrategy (checkStrategy R) input).2 = evaluate (gather input R) := by
  simp [checkStrategy_run]

def StrategyCorrect (s : Strategy) (R : List Nat) : Prop :=
  ∀ input : List Nat, IsCorrect R input (runStrategy s input).2

def StrategyNoRepeat (s : Strategy) : Prop :=
  ∀ input : List Nat, NoDupNat (runStrategy s input).1

theorem evaluate_correct (R : List Nat) (input : List Nat) :
    IsCorrect R input (evaluate (gather input R)) := by
  unfold IsCorrect
  cases h : evaluate (gather input R) with
  | none =>
      intro v hv
      have hsome := (evaluate_gather_iff input R v).mpr hv
      rw [h] at hsome
      cases hsome
  | some v =>
      exact (evaluate_gather_iff input R v).mp h

theorem checkStrategy_correct (R : List Nat) :
    StrategyCorrect (checkStrategy R) R := by
  unfold StrategyCorrect
  intro input
  rw [checkStrategy_run R input]
  change IsCorrect R input (evaluate (gather input R))
  exact evaluate_correct R input

theorem checkStrategy_no_repeat (R : List Nat) (h : NoDupNat R) :
    StrategyNoRepeat (checkStrategy R) := by
  unfold StrategyNoRepeat
  intro input
  rw [checkStrategy_exact_trace R input]
  exact h

theorem answer_via_strategy (rows : List Row) (cands : List Nat) (input : List Nat) :
    (runStrategy (checkStrategy (retained rows cands)) input).2 =
      answer rows cands input := by
  unfold answer
  exact checkStrategy_answer (retained rows cands) input

theorem answer_strategy_trace (rows : List Row) (cands : List Nat) (input : List Nat) :
    (runStrategy (checkStrategy (retained rows cands)) input).1 =
      retained rows cands :=
  checkStrategy_exact_trace (retained rows cands) input

theorem answer_strategy_correct (rows : List Row) (cands : List Nat) :
    StrategyCorrect (checkStrategy (retained rows cands)) (retained rows cands) :=
  checkStrategy_correct (retained rows cands)

theorem answer_strategy_no_repeat (rows : List Row) (cands : List Nat) :
    StrategyNoRepeat (checkStrategy (retained rows cands)) :=
  checkStrategy_no_repeat (retained rows cands) (nodup_retained rows cands)

/-- If a correct answer exists, any correct response must be that value. -/
theorem correct_answer_eq_of_spec {R : List Nat} {input : List Nat}
    {ans : Option Nat} {v : Nat}
    (hcorr : IsCorrect R input ans) (hspec : SpecValue R input v) :
    ans = some v := by
  cases ans with
  | none =>
      change (∀ w : Nat, SpecValue R input w → False) at hcorr
      exact absurd hspec (hcorr v)
  | some w =>
      change SpecValue R input w at hcorr
      have hw : SpecValue R input w := hcorr
      unfold SpecValue at hw hspec
      rcases exists_mem_nat R hw.1 with ⟨c, hcR⟩
      have h1 : readAt input c = some w := hw.2 c hcR
      have h2 : readAt input c = some v := hspec.2 c hcR
      rw [h1] at h2
      have hwv : w = v := by
        injection h2
      exact congrArg Option.some hwv

/-- Lower bound: whenever the retained set is nonempty and all retained
positions are readable with the same value on a row, every correct
query-only checker must read every retained position on that row.  This
argument does not even need a no-repetition assumption. -/
theorem must_read_all_distinct (s : Strategy) (R : List Nat) (input0 : List Nat)
    (v : Nat) (hR : R ≠ [])
    (hAll : ∀ c ∈ R, readAt input0 c = some v)
    (hCorrect : StrategyCorrect s R) :
    ∀ c ∈ R, c ∈ (runStrategy s input0).1 := by
  intro c hcR
  by_cases hmem : c ∈ (runStrategy s input0).1
  · exact hmem
  · exfalso
    let input1 : List Nat := setAt input0 c (v + 1)
    have hagree : ∀ p ∈ (runStrategy s input0).1,
        readAt input0 p = readAt input1 p := by
      intro p hp
      have hpne : p ≠ c := by
        intro hpc
        apply hmem
        rw [hpc] at hp
        exact hp
      have hother : readAt input1 p = readAt input0 p := by
        simpa [input1] using readAt_setAt_other input0 c p (v + 1) hpne
      exact hother.symm
    have hcongr := run_congr_of_agree s input0 input1 hagree
    have hspec0 : SpecValue R input0 v := ⟨hR, hAll⟩
    have hans0 : (runStrategy s input0).2 = some v :=
      correct_answer_eq_of_spec (hCorrect input0) hspec0
    have hans1 : (runStrategy s input1).2 = some v := by
      rw [hcongr.2]
      exact hans0
    have hcorr1 := hCorrect input1
    rw [hans1] at hcorr1
    change R ≠ [] ∧ ∀ d ∈ R, readAt input1 d = some v at hcorr1
    have hread1 : readAt input1 c = some v := hcorr1.2 c hcR
    have hreadable : readAt input0 c ≠ none := by
      rw [hAll c hcR]
      intro hnone
      cases hnone
    have hself : readAt input1 c = some (v + 1) := by
      simpa [input1] using readAt_setAt_self input0 c (v + 1) hreadable
    rw [hself] at hread1
    have hv : v + 1 = v := by
      injection hread1
    omega

theorem must_read_all_distinct_no_repeat (s : Strategy) (R : List Nat)
    (input0 : List Nat) (v : Nat) (_hNoRepeat : StrategyNoRepeat s)
    (hR : R ≠ [])
    (hAll : ∀ c ∈ R, readAt input0 c = some v)
    (hCorrect : StrategyCorrect s R) :
    ∀ c ∈ R, c ∈ (runStrategy s input0).1 :=
  must_read_all_distinct s R input0 v hR hAll hCorrect

/-- Changing one retained position from `v` to `v + 1` changes the required
response, so the position cannot be skipped. -/
theorem setAt_breaks_answer (rows : List Row) (cands : List Nat) (input0 : List Nat)
    (c v : Nat) (hc : c ∈ retained rows cands)
    (hAll : ∀ d ∈ retained rows cands, readAt input0 d = some v) :
    answer rows cands (setAt input0 c (v + 1)) ≠ some v := by
  intro h
  unfold answer at h
  have hspec :=
    (evaluate_gather_iff (setAt input0 c (v + 1)) (retained rows cands) v).mp h
  unfold SpecValue at hspec
  have hcRead : readAt (setAt input0 c (v + 1)) c = some v := hspec.2 c hc
  have hreadable : readAt input0 c ≠ none := by
    rw [hAll c hc]
    intro hnone
    cases hnone
  have hself := readAt_setAt_self input0 c (v + 1) hreadable
  rw [hself] at hcRead
  have hv : v + 1 = v := by
    injection hcRead
  omega

/-- Generic two-row construction: `input0` and the row obtained by moving
one retained position from `v` to `v + 1`. -/
theorem two_rows_answer_changes (rows : List Row) (cands : List Nat)
    (input0 : List Nat) (c v : Nat) (hc : c ∈ retained rows cands)
    (hAll : ∀ d ∈ retained rows cands, readAt input0 d = some v) :
    answer rows cands input0 = some v ∧
    answer rows cands (setAt input0 c (v + 1)) ≠ some v := by
  constructor
  · unfold answer
    rw [evaluate_gather_iff]
    unfold SpecValue
    constructor
    · intro hnil
      rw [hnil] at hc
      cases hc
    · exact hAll
  · exact setAt_breaks_answer rows cands input0 c v hc hAll

/-- Concrete example: positions 0 and 1 survive training, position 2 is
filtered out. -/
def exampleRows : List Row :=
  [ { input := [3, 3, 9], target := 3 },
    { input := [3, 3, 7], target := 3 } ]

def exampleCandidates : List Nat := [0, 1, 2]

def exampleNewRowAgree : List Nat := [4, 4]
def exampleNewRowAmbiguous : List Nat := [4, 5]
def exampleNewRowOutOfBounds : List Nat := [4]

theorem example_retained :
    retained exampleRows exampleCandidates = [0, 1] := by
  decide

theorem example_two_rows_change :
    answer exampleRows exampleCandidates exampleNewRowAgree = some 4 ∧
    answer exampleRows exampleCandidates exampleNewRowAmbiguous = none := by
  constructor <;> decide

theorem example_out_of_bounds :
    answer exampleRows exampleCandidates exampleNewRowOutOfBounds = none := by
  decide

end PointerConsistency
