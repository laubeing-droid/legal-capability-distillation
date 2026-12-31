import PairBill

namespace FirstBill
open ActionBank (Event)
open WorkUnion (valid merge takeNew)

-- Cost of the membership test in the most-recent-insertion-first list.
def probe (k : Nat) : List Nat → Bool × Nat
  | [] => (false,0)
  | i::s =>
    if k = i then (true,1)
    else let r := probe k s
         (r.1,r.2+1)

theorem position (k : Nat) (s : List Nat) :
    probe k s = if k ∈ s then (true,s.idxOf k + 1) else (false,s.length) := by
  induction s with
  | nil => simp [probe]
  | cons i s ih =>
    by_cases h : k = i
    · subst i
      simp [probe]
    · by_cases m : k ∈ s <;> simp [probe,ih,h,m,List.idxOf_cons,show (i == k) = false by simp [Ne.symm h]]

structure Counts where
  kept : List Event
  miss : Nat
  hit : Nat
  deriving DecidableEq

def scan (s : List Nat) : List Event → Counts
  | [] => ⟨[],0,0⟩
  | x::xs =>
    let q := probe x.serial s
    if q.1 then
      let t := scan s xs
      ⟨t.kept,t.miss,t.hit+q.2⟩
    else
      let t := scan (x.serial::s) xs
      ⟨x::t.kept,t.miss+q.2,t.hit⟩

theorem count (s : List Nat) (xs : List Event) :
    let t := scan s xs
    let u := t.kept.length
    let v := xs.length-u
    t.kept = takeNew Event.serial s xs ∧ u ≤ xs.length ∧
      2*t.miss = u*(u-1) + 2*s.length*u ∧ v ≤ t.hit ∧ t.hit ≤ v*(s.length+u) := by
  induction xs generalizing s with
  | nil => simp [scan,takeNew]
  | cons x xs ih =>
    by_cases h : x.serial ∈ s
    · have ht := ih s
      have m := List.idxOf_lt_length_iff.mpr h
      let u := (scan s xs).kept.length
      have eq : (xs.length+1 - u)*(s.length+u) =
          (xs.length-u)*(s.length+u)+(s.length+u) := by
        rw [show xs.length+1-u = (xs.length-u)+1 by unfold u; omega,Nat.succ_mul]
      unfold u at eq
      simp only [scan,position,h,if_true,takeNew,List.length_cons]
      exact ⟨ht.1,by omega,ht.2.2.1,by omega,by omega⟩
    · have ht := ih (x.serial::s)
      let u := (scan (x.serial::s) xs).kept.length
      have id : u*(u-1) + u = u*u := by
        cases u with
        | zero => rfl
        | succ n => rw [Nat.succ_sub_one,Nat.mul_succ]
      have eq : s.length+1+u = s.length+(u+1) := by omega
      simp only [List.length_cons] at ht
      rw [eq] at ht
      simp only [scan,position,h,if_false,Bool.false_eq_true,takeNew,List.length_cons,
        Nat.add_sub_add_right,Nat.succ_sub_one]
      refine ⟨congrArg (List.cons x) ht.1,by omega,?_,ht.2.2.2.1,ht.2.2.2.2⟩
      change 2 * ((scan (x.serial::s) xs).miss + s.length) =
        (u+1)*u + 2*s.length*(u+1)
      have z := ht.2.2.1
      change 2*(scan (x.serial::s) xs).miss = u*(u-1)+2*(s.length+1)*u at z
      rw [Nat.succ_mul u u,Nat.mul_succ (2*s.length) u]
      rw [Nat.mul_succ 2 s.length,Nat.add_mul (2*s.length) 2 u] at z
      omega

-- Failure of the pair check prevents construction of the first list.
def pass (a b : List Event) : Option (List Event) × Nat :=
  let xs := a++b
  if valid Event.serial xs then
    let t := scan [] xs
    (some t.kept,t.miss+t.hit)
  else (none,0)

theorem exact (a b : List Event) :
    (pass a b).1 = merge Event.serial a b ∧
    ((pass a b).1 = none → (pass a b).2 = 0) := by
  cases h : valid Event.serial (a++b) <;>
    simp [pass,h,merge,WorkUnion.pack,WorkUnion.first,(count [] (a++b)).1]

theorem closed (n : Nat) (a b out : List Event) (h : EventOrder.close n a b = some out) :
    n*(n-1)/2 + (a.length+b.length-n) ≤ (pass a b).2 ∧
    (pass a b).2 ≤ n*(n-1)/2 + (a.length+b.length-n)*n := by
  have v := (WorkUnion.exactCheck Event.serial (a++b)).mpr
    (((EventOrder.criterion _ _ _).mp ⟨out,h⟩).1)
  have len : (scan [] (a++b)).kept.length = n := by
    have z := (EventOrder.ledger _ _ _ _ h Event.overhead).1
    have c : out.length = n := by simpa using congrArg List.length z
    simp only [EventOrder.close,merge,WorkUnion.pack,WorkUnion.first,v,if_true,
      bind,Option.bind] at h
    split at h
    · have e := Option.some.inj h
      rw [(count [] (a++b)).1,← c,← e,List.length_mergeSort]
    · contradiction
  have t := count [] (a++b)
  simp only [len,List.length_append,List.length_nil,Nat.zero_add,Nat.mul_zero,
    Nat.zero_mul,Nat.add_zero] at t
  simp only [pass,v,if_true]
  omega

def charge (unit lookup other : Nat) (a b : List Event) :=
  PairBill.old unit other a b + lookup * (pass a b).2

theorem lower (n : Nat) (a b out : List Event) (h : EventOrder.close n a b = some out)
    (unit lookup other : Nat) :
    unit*((a.length+b.length)*(a.length+b.length))+other+
      lookup*(n*(n-1)/2+(a.length+b.length-n)) ≤ charge unit lookup other a b := by
  rw [charge,PairBill.old,PairBill.closed _ _ _ _ h]
  exact Nat.add_le_add_left (Nat.mul_le_mul_left _ (closed _ _ _ _ h).1) _

open BatchCases (packet firstTry other)

theorem checks :
    let bad := {firstTry with worker := 99}
    let cheap := [firstTry,other,other]
    let dear := [firstTry,other,firstTry]
    scan [] (packet.left ++ packet.right) = ⟨packet.left,28,11⟩ ∧
    (pass packet.left packet.right).2 = 39 ∧
    pass [firstTry,bad] packet.left = (none,0) ∧
    pass cheap [] = (some [firstTry,other],2) ∧
    pass dear [] = (some [firstTry,other],3) := by
  decide +kernel

end FirstBill
