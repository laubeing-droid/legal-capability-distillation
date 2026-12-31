import Init

namespace ChainPages

-- One externally frozen query, including its scope, access epoch and parent.
structure Query where
  source : Nat
  subject : Nat
  predicate : Nat
  version : Nat
  permit : Nat
  parent : Nat
  deriving DecidableEq

structure Page where
  bound : Query
  cursor : Nat
  hits : List Nat
  last : Bool
  deriving DecidableEq

-- The service contract used here has an explicit terminal empty page.
-- The authoritative view is distinct from the transcript being checked.
structure View where
  active : Query
  allowed : Bool
  buckets : List (List Nat)

def pages (q : Query) : Nat → List (List Nat) → List Page
  | i, [] => [⟨q,i,[],true⟩]
  | i, x::xs => ⟨q,i,x,false⟩ :: pages q (i+1) xs

def scan (q : Query) : Nat → List (List Nat) → List Page → Option (List Nat)
  | i, [], [p] => if p = ⟨q,i,[],true⟩ then some [] else none
  | i, x::xs, p::ps =>
    if p = ⟨q,i,x,false⟩ then (scan q (i+1) xs ps).map (x ++ ·) else none
  | _, _, _ => none

theorem exactScan (q : Query) (i : Nat) (xs : List (List Nat)) (ps : List Page) (out : List Nat) :
    scan q i xs ps = some out ↔ ps = pages q i xs ∧ out = xs.flatten := by
  induction xs generalizing i ps out with
  | nil =>
    match ps with
    | [] | _::_::_ => simp [scan,pages]
    | [p] => simp [scan,pages]
  | cons x xs ih =>
    cases ps with
    | nil => simp [scan,pages]
    | cons p ps =>
      simp only [scan,pages,List.cons.injEq,List.flatten_cons]
      split
      · next h =>
        cases e : scan q (i+1) xs ps with
        | none =>
          have no : ps ≠ pages q (i+1) xs := by
            intro eq
            have yes := (ih (i+1) ps xs.flatten).mpr ⟨eq,rfl⟩
            rw [e] at yes
            contradiction
          simp [no]
        | some ys =>
          obtain ⟨eq,rfl⟩ := (ih _ _ _).mp e
          simp [h,eq,eq_comm]
      · next h => simp [h]

def read (q : Query) (v : View) (ps : List Page) :=
  if v.allowed ∧ v.active = q then scan q 0 v.buckets ps else none

def absent (q : Query) (v : View) (a : Nat) (ps : List Page) : Bool :=
  (read q v ps).any fun ys => decide (a ∉ ys)

theorem negative (q : Query) (v : View) (a : Nat) (ps : List Page) :
    absent q v a ps = true ↔
    v.allowed = true ∧ v.active = q ∧ ps = pages q 0 v.buckets ∧
      ∀ ys ∈ v.buckets, a ∉ ys := by
  unfold absent read
  split
  · next h =>
    obtain ⟨ok,key⟩ := h
    simp only [ok,key,true_and]
    cases e : scan q 0 v.buckets ps with
    | none =>
      have no : ps ≠ pages q 0 v.buckets := by
        intro eq
        have yes := (exactScan q 0 v.buckets ps _).mpr ⟨eq,rfl⟩
        rw [e] at yes
        contradiction
      simp [no]
    | some ys =>
      obtain ⟨eq,rfl⟩ := (exactScan _ _ _ _ _).mp e
      simp [eq,List.mem_flatten]
  · next h => simp; grind

theorem size (q : Query) (i : Nat) (xs : List (List Nat)) :
    (pages q i xs).length = xs.length + 1 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih => simp [pages,ih]

theorem noTruncation (q : Query) (v : View) (a : Nat) (ps : List Page)
    (short : ps.length ≤ v.buckets.length) : absent q v a ps = false := by
  apply Bool.eq_false_iff.mpr
  intro yes
  rw [((negative _ _ _ _).mp yes).2.2.1,size] at short
  omega

def sample : Query := ⟨8,13,5,4,2,40⟩
def view : View := ⟨sample,true,[[7]]⟩
def transcript := pages sample 0 view.buckets

theorem tailChecks :
    absent sample view 9 transcript = true ∧
    absent sample view 9 (transcript.take 1) = false ∧
    absent sample {view with allowed := false} 9 transcript = false ∧
    absent sample {view with active := {sample with version := 5}} 9 transcript = false ∧
    absent sample {view with active := {sample with permit := 3}} 9 transcript = false ∧
    absent sample {view with active := {sample with parent := 41}} 9 transcript = false ∧
    absent sample {view with buckets := [[7],[9]]} 9 transcript = false ∧
    absent sample {view with buckets := [[7],[9]]} 9 (pages sample 0 [[7],[9]]) = false := by
  decide +kernel

end ChainPages
