import FrontRates

namespace PairBill
open ActionBank (Event)
open WorkUnion (valid)

-- Traverse in the exact order of List.all. The failing call is paid.
def walk (f : Event → Bool × Nat) : List Event → Bool × Nat
  | [] => (true,0)
  | x::xs =>
    let a := f x
    if a.1 then
      let b := walk f xs
      (b.1,a.2+b.2)
    else (false,a.2)

private theorem allRows (f : Event → Bool × Nat) (lim : Nat)
    (cap : ∀ x, (f x).2 ≤ lim)
    (full : ∀ x, (f x).1 = true → (f x).2 = lim)
    (xs : List Event) :
    (walk f xs).1 = xs.all (fun x => (f x).1) ∧
    (walk f xs).2 ≤ xs.length * lim ∧
    ((walk f xs).1 = true → (walk f xs).2 = xs.length * lim) := by
  induction xs with
  | nil => simp [walk]
  | cons x xs ih =>
    have h := cap x
    have g := full x
    cases e : (f x).1 <;>
      simp only [walk,e,if_true,Bool.false_eq_true,if_false,List.all_cons,
        Bool.false_and,Bool.true_and,List.length_cons,Nat.succ_mul] at * <;> grind

def dual (p : Event → Event → Nat) (xs : List Event) :=
  walk (fun x => walk (fun y =>
    (decide (x.serial = y.serial → x = y), p x y)) xs) xs

def audit (xs : List Event) := dual (fun _ _ => 1) xs

theorem exact (xs : List Event) :
    (audit xs).1 = valid Event.serial xs ∧
    (audit xs).2 ≤ xs.length * xs.length ∧
    (valid Event.serial xs = true → (audit xs).2 = xs.length * xs.length) := by
  let test := fun x y : Event => decide (x.serial = y.serial → x = y)
  let f := fun x : Event => walk (fun y => (test x y,1)) xs
  have row (x : Event) : (f x).1 = xs.all (test x) ∧
      (f x).2 ≤ xs.length ∧ ((f x).1 = true → (f x).2 = xs.length) := by
    simpa only [Nat.mul_one] using
      allRows (fun y => (test x y,1)) 1 (fun _ => Nat.le_refl _) (fun _ _ => rfl) xs
  obtain ⟨a,b,c⟩ := allRows f xs.length (fun x => (row x).2.1) (fun x => (row x).2.2) xs
  have h : (audit xs).1 = valid Event.serial xs := by
    exact a.trans (congrArg xs.all (funext fun x => (row x).1))
  exact ⟨h,b,fun ok => c (h.trans ok)⟩

-- Allow an arbitrary nonnegative extra price at each ordered pair.
private theorem combine (k : Nat) (a b c : Event → Bool × Nat)
    (rel : ∀ x, (b x).1 = (a x).1 ∧ c x = ((a x).1, k*(a x).2 + (b x).2))
    (xs : List Event) :
    (walk b xs).1 = (walk a xs).1 ∧
    walk c xs = ((walk a xs).1,k*(walk a xs).2 + (walk b xs).2) := by
  induction xs with
  | nil => simp [walk]
  | cons x xs ih =>
    obtain ⟨u,v⟩ := rel x
    cases h : (a x).1 <;> simp [walk,u,v,h,ih.1,ih.2,Nat.mul_add] <;> omega

theorem weighted (k : Nat) (p : Event → Event → Nat) (xs : List Event) :
    dual (fun x y => k+p x y) xs =
      (valid Event.serial xs,k*(audit xs).2 + (dual p xs).2) := by
  let test := fun x y : Event => decide (x.serial = y.serial → x = y)
  let inner := fun (u : Event → Event → Nat) x => walk (fun y => (test x y,u x y)) xs
  have t := combine k (inner (fun _ _ => 1)) (inner p) (inner (fun x y => k+p x y))
    (fun x => combine k (fun y => (test x y,1)) (fun y => (test x y,p x y))
      (fun y => (test x y,k+p x y)) (fun _ => by simp) xs) xs
  rw [← (exact xs).1]
  exact t.2

theorem closed (n : Nat) (a b out : List Event) (h : EventOrder.close n a b = some out) :
    (audit (a++b)).2 = (a.length+b.length)*(a.length+b.length) := by
  have ok := ((EventOrder.criterion _ _ _).mp ⟨out,h⟩).1
  rw [(exact _).2.2 ((WorkUnion.exactCheck _ _).mpr ok),List.length_append]

-- other covers pair surcharges and all remaining work on the reached path.
def old (unit other : Nat) (a b : List Event) :=
  unit * (audit (a++b)).2 + other

theorem cheaper (n : Nat) (a b out : List Event) (h : EventOrder.close n a b = some out)
    (unit other fast : Nat) :
    fast < old unit other a b ↔
    fast < unit * ((a.length+b.length)*(a.length+b.length)) + other := by
  rw [old,closed _ _ _ _ h]

-- A sufficient range from an independently derived full linear charge.
theorem strict (n : Nat) (a b out : List Event) (h : EventOrder.close n a b = some out)
    (unit other slope setup fast : Nat) (u : 1 ≤ unit)
    (size : slope + setup < a.length + b.length)
    (cap : fast ≤ slope * (a.length+b.length) + setup) :
    fast < old unit other a b := by
  rw [cheaper _ _ _ _ h]
  let m := a.length + b.length
  have high : (slope+1)*m ≤ m*m :=
    Nat.mul_le_mul_right m (show slope+1 ≤ m by omega)
  have low := Nat.mul_le_mul_right (m*m) u
  rw [Nat.succ_mul] at high
  rw [Nat.one_mul] at low
  change fast ≤ slope*m+setup at cap
  change slope+setup < m at size
  change fast < unit * (m*m) + other
  omega

-- An arbitrary positive number of identical deliveries of one event.
theorem repeated (m : Nat) (pos : 0 < m) (e : Event) (start : e.serial = 0) :
    (∃ out, EventOrder.close 1 (List.replicate m e) [] = some out) ∧
    (audit (List.replicate m e)).2 = m*m := by
  have a : ∃ out, EventOrder.close 1 (List.replicate m e) [] = some out := by
    apply (EventOrder.criterion _ _ _).mpr
    constructor
    · simp [WorkUnion.Clean,List.mem_replicate]
    · intro i
      simp [List.mem_replicate,Nat.ne_of_gt pos,start]
      omega
  obtain ⟨out,h⟩ := a
  exact ⟨⟨out,h⟩,by simpa using closed _ _ _ _ h⟩

-- An initial serial collision can end the old check before any sorting.
open BatchCases (packet firstTry)

theorem rivals :
    let bad := {firstTry with worker := 99}
    audit (firstTry::bad::packet.left) = (false,2) ∧
    audit (packet.left++packet.right) = (true,144) ∧
    old 1 10 [firstTry,bad] packet.left < 20 ∧
    110 < old 1 30 packet.left packet.right ∧ old 1 30 packet.left packet.right < 180 := by
  decide +kernel

end PairBill
