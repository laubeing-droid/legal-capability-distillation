import Receipt78
import Bill78
import Cal78

namespace Score78
open Bill78

-- The reference slot is used only by the auditor. The primary decision
-- cannot read the reference or any result of the rescue.
structure Input where
  missing : Bool
  lo : Int
  hi : Int
  threshold : Int

def primary (i : Input) :=
  if i.missing then none else Receipt78.checkThreshold (i.lo,i.hi) i.threshold

def calibrated (center r : Nat) : Input :=
  ⟨false, (center:Int) - r, center+r, 200⟩

theorem sameGate (center r : Nat) :
    primary (calibrated center r) = Cal78.gate center r := by
  simp only [primary,calibrated,Bool.false_eq_true,if_false,Receipt78.checkThreshold,
    Cal78.gate]
  repeat' first | rfl | omega | split

structure Audit where
  input : Input
  truth : Option Int
  -- outer option indicates an actual callback, inner option may be missing
  callback : Option (Option Bool)
  direct : Axis → Nat
  initial : Axis → Nat
  increment : Axis → Nat

def verdict (a : Audit) := a.truth.map (fun x => decide (x ≤ a.input.threshold))
def solved (a : Audit) := a.truth.isSome
def absent (a : Audit) := !solved a
def correct (a : Audit) := solved a && (primary a.input == verdict a)
def refused (a : Audit) := solved a && (primary a.input).isNone
def wrong (a : Audit) := solved a && (primary a.input).isSome && !(primary a.input == verdict a)
def fabricated (a : Audit) := absent a && (primary a.input).isSome
def rescued (a : Audit) :=
  refused a && (a.callback == some (verdict a))
def missed (a : Audit) := solved a && a.input.missing
def calledMissing (a : Audit) := absent a && a.callback.isSome

def uncovered (a : Audit) : Bool :=
  match a.truth with
  | none => false
  | some z => decide (z < a.input.lo ∨ a.input.hi < z)

def near (a : Audit) (w : Nat) : Bool :=
  match a.truth with
  | none => false
  | some z => decide ((z - a.input.threshold).natAbs ≤ w)

def wide (a : Audit) (w : Nat) :=
  solved a && decide (w < a.input.hi - a.input.lo)

def tick (b : Bool) := if b then 1 else 0
def count (p : Audit → Bool) (xs : List Audit) := (xs.map (fun a => tick (p a))).sum

def rate (p q : Audit → Bool) (xs : List Audit) : Option (Nat × Nat) :=
  if count q xs = 0 then none else some (count p xs,count q xs)

def book (a : Audit) : Case :=
  ⟨1,a.callback.isSome,a.direct,a.initial,a.increment⟩

private theorem classes (a : Audit) :
    tick (correct a) + tick (wrong a) + tick (refused a) = tick (solved a) := by
  simp only [correct,wrong,refused,solved,verdict]
  cases a.truth <;> cases primary a.input <;> simp [tick] <;> split <;> simp_all <;> omega

theorem partition (xs : List Audit) :
    count correct xs + count wrong xs + count refused xs = count solved xs ∧
    count rescued xs ≤ count refused xs := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons a xs ih =>
    have h := classes a
    have sub : tick (rescued a) ≤ tick (refused a) := by
      unfold rescued tick
      cases refused a <;> simp <;> split <;> omega
    simp only [count,List.map_cons,List.sum_cons] at *
    omega

def risk (a : Audit) (w : Nat) :=
  tick (missed a) + tick (uncovered a) + tick (wide a w) + tick (near a w)

private theorem pointwise (a : Audit) (w : Nat) :
    tick (solved a) ≤ tick (correct a) + risk a w := by
  rcases a with ⟨⟨miss,l,u,t⟩,gold,rest,base,init,extra⟩
  cases gold with
  | none => exact Nat.zero_le _
  | some z =>
    simp only [risk,missed,correct,verdict,solved,uncovered,wide,near,Option.isSome_some,
      Bool.true_and,Option.map_some,primary,Receipt78.checkThreshold,tick]
    by_cases m : miss = true
    · simp [m]; omega
    by_cases outside : z < l ∨ u < z
    · simp [m,outside]; omega
    by_cases big : (w : Int) < u-l
    · simp [m,big]; omega
    by_cases close : (z-t).natAbs ≤ w
    · simp [m,close]; omega
    have ok : ¬ l > u := by omega
    by_cases inside : z ≤ t
    · have lo : u ≤ t := by omega
      simp [m,ok,lo,inside]
    · have hi : t < l := by omega
      have farther : ¬ u ≤ t := by omega
      simp [m,ok,hi,farther,inside]

def limit (xs : List Audit) (w : Nat) :=
  count missed xs + count uncovered xs +
  count (fun a => wide a w) xs + count (fun a => near a w) xs

theorem exposure (xs : List Audit) (w : Nat) :
    count solved xs ≤ count correct xs + limit xs w ∧
    count refused xs + count wrong xs ≤ limit xs w := by
  have h : count solved xs ≤ count correct xs + limit xs w := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons a xs ih =>
      have e := pointwise a w
      simp only [count,limit,risk,List.map_cons,List.sum_cons] at *
      omega
  have k := (partition xs).1
  omega

theorem callBound (xs : List Audit) (w : Nat)
    (policy : ∀ a ∈ xs, a.callback.isSome = true → primary a.input = none) :
    called (xs.map book) ≤ limit xs w + count calledMissing xs := by
  have h : called (xs.map book) ≤ count refused xs + count calledMissing xs := by
    induction xs with
    | nil => exact Nat.zero_le _
    | cons a xs ih =>
      have t := ih (fun x hx => policy x (List.mem_cons_of_mem _ hx))
      have p := policy a (by simp)
      have q : (if a.callback.isSome then 1 else 0) ≤
          tick (refused a) + tick (calledMissing a) := by
        unfold refused calledMissing absent tick
        cases eq : a.callback.isSome
        · exact Nat.zero_le _
        · cases solved a <;> simp [p eq]
      simp only [called,total,count,List.map_cons,List.sum_cons,book,Nat.one_mul] at *
      omega
  have e := (exposure xs w).2
  omega

theorem sufficient (xs : List Audit) (w : Nat) (k : Axis → Nat)
    (policy : ∀ a ∈ xs, a.callback.isSome = true → primary a.input = none)
    (billed : ∀ a ∈ xs, a.callback.isSome = true → ∀ d, a.increment d ≤ k d)
    (slack : ∀ d, first (xs.map book) d +
      (limit xs w + count calledMissing xs) * k d < refBill (xs.map book) d) :
    ∀ fixed, ∃ N, ∀ n, N ≤ n → amortized (xs.map book) fixed n := by
  intro fixed
  apply (finiteBatches _ fixed).mpr
  apply (joint _).mp
  intro d
  have one := capped (xs.map book) d (k d) (by
    intro x hx
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hx
    exact fun cb => billed a ha cb d)
  have two := Nat.mul_le_mul_right (k d) (callBound xs w policy)
  rw [Bill78.split]
  exact Nat.lt_of_le_of_lt (Nat.add_le_add_left (Nat.le_trans one two) _) (slack d)

def sample (miss : Bool) : Audit :=
  ⟨⟨miss,100,100,200⟩,some 100,if miss then some (some true) else none,
    fun _ => 10,fun _ => 5,fun _ => 10⟩

def group := [sample true,sample true,sample true,sample false,sample false]

theorem falseMissing :
    rate correct solved group = some (2,5) ∧ rate refused solved group = some (3,5) ∧
    count rescued group = 3 ∧ rate fabricated absent group = none ∧
    count uncovered group = 0 ∧ limit group 0 = 3 ∧
    run (group.map book) .ops = 55 ∧ refBill (group.map book) .ops = 50 := by
  decide +kernel

end Score78
