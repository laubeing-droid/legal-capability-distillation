import EchoFold

namespace EchoBill
open EchoFold
open ActionBank
open Protocol11 (Key)
open BookClosure (roster)

structure Rate where
  oldRow : Nat
  copy : Nat
  replay : Nat
  probe : Nat
  newRow : Nat
  push : Nat
  read : Nat

def unit : Rate := ⟨1,1,1,1,1,1,1⟩

-- Count the actual short-circuit search among selected settlements.
def find (e : Event) : List Event → Bool × Nat
  | [] => (false,0)
  | a::xs =>
    if a.gen = e.gen ∧ a.op = e.op then (true,1)
    else
      let q := find e xs
      (q.1,q.2+1)

theorem search (e : Event) (xs : List Event) :
    (find e xs).1 = xs.any (fun a => decide (a.gen = e.gen ∧ a.op = e.op)) ∧
    (find e xs).2 ≤ xs.length ∧ ((find e xs).1 = false → (find e xs).2 = xs.length) := by
  induction xs with
  | nil => simp [find]
  | cons x xs ih =>
    by_cases h : x.gen = e.gen ∧ x.op = e.op
    · simp [find,h]
    · simp only [find,if_neg h,List.any_cons,decide_eq_false h,Bool.false_or,List.length_cons]
      grind

def query (r : Rate) (pre : List Event) (e : Event) (m : Mark) : Bool × Nat :=
  let base := r.oldRow + r.replay * pre.length
  if decideStep e.key (stop e.key {} pre) e = m then (true,base)
  else if e.valid then
    let a := find e (picks e.key m {} pre)
    (a.1,base + r.replay * pre.length + r.probe * a.2)
  else (false,base)

def row (r : Rate) (pre : List Event) (e : Event) : Bool × Nat :=
  match claim e with
  | some m => query r pre e m
  | none => (true,r.oldRow)

def prior (r : Rate) (pre : List Event) : List Event → Bool × Nat
  | [] => (true,0)
  | e::xs =>
    let q := row r pre e
    if q.1 then
      let t := prior r (pre ++ [e]) xs
      (t.1,q.2+r.copy*pre.length+t.2)
    else (false,q.2)

def reads (r : Rate) (e : Event) (m : Mark) : Nat :=
  match claim e with
  | none => 0
  | some a => if m ≠ a ∧ e.valid = true then r.read else 0

def post (r : Rate) (k : Key) (t : Cache) : List Event → Bool × Nat
  | [] => (true,0)
  | e::xs =>
    let m := decideStep k t.slot e
    let cost := r.newRow + reads r e m
    if allow t e m then
      let z := post r k (step t e m) xs
      (z.1,cost + (if settled m then r.push else 0) + z.2)
    else (false,cost)

-- Only the inspection inside the singleton book check is priced here.
def old (r : Rate) (k : Key) (xs : List Event) :=
  if roster [k] xs then (prior r [] xs).2 else 0

def fresh (r : Rate) (k : Key) (xs : List Event) :=
  if roster [k] xs then (post r k {} xs).2 else 0

private theorem test (r : Rate) (pre : List Event) (e : Event) (m : Mark) :
    (query r pre e m).1 = ReceiptGate.known pre e m ∧
    r.oldRow + r.replay * pre.length ≤ (query r pre e m).2 := by
  by_cases h : decideStep e.key (stop e.key {} pre) e = m
  · simp [query,h,ReceiptGate.known]
  · cases v : e.valid <;> simp [query,h,v,ReceiptGate.known,ReceiptGate.echoes,(search _ _).1] <;> omega

private theorem matchRow (r : Rate) (pre : List Event) (e : Event) :
    (row r pre e).1 = ReceiptGate.accept pre e ∧
      r.oldRow + (if (claim e).isSome then r.replay * pre.length else 0) ≤
        (row r pre e).2 := by
  cases z : e.op with
  | clear => simpa only [row,claim,z,ReceiptGate.accept,Option.isSome_some,if_true] using
               (test r pre e .failed)
  | confirm => simpa only [row,claim,z,ReceiptGate.accept,Option.isSome_some,if_true] using
                 (test r pre e .success)
  | _ => simp [row,claim,z,ReceiptGate.accept]

theorem original (r : Rate) (pre xs : List Event) :
    (prior r pre xs).1 = ReceiptGate.inspect pre xs := by
  induction xs generalizing pre with
  | nil => rfl
  | cons e xs ih =>
    cases z : ReceiptGate.accept pre e <;> simp [prior,(matchRow _ _ _).1,ReceiptGate.inspect,z,ih]

theorem changed (r : Rate) (k : Key) (t : Cache) (xs : List Event) :
    (post r k t xs).1 = scan k t xs ∧
    (post r k t xs).2 ≤ (r.newRow+r.read+r.push)*xs.length := by
  induction xs generalizing t with
  | nil => simp [post,scan]
  | cons e xs ih =>
    have cap : reads r e (decideStep k t.slot e) ≤ r.read := by
      unfold reads
      split <;> try split
      all_goals omega
    have sub := ih (step t e (decideStep k t.slot e))
    cases h : allow t e (decideStep k t.slot e) <;>
      simp only [post,scan,h,Bool.false_eq_true,if_false,if_true,List.length_cons,Nat.mul_succ,sub.1,
        true_and] <;> (try split) <;> omega

theorem reject (r : Rate) (k : Key) (t : Cache) (pre : List Event) (e : Event)
    (xs : List Event) (h : Exact k pre t) (hk : e.key = k)
    (bad : ReceiptGate.accept pre e = false) :
    prior r pre (e::xs) = (false,(row r pre e).2) ∧
    post r k t (e::xs) = (false,r.newRow + reads r e (decideStep k t.slot e)) := by
  simp [prior,post,(matchRow _ _ _).1,valid _ _ _ _ h hk,bad]

-- Visits paid for a list of n consecutive extensions starting at p.
def triangle (p : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => p + triangle (p+1) n

def replays (p : Nat) : List Event → Nat
  | [] => 0
  | e::xs => (if (claim e).isSome then p else 0) + replays (p+1) xs

theorem quadratic (p n : Nat) :
    2 * triangle p n = n*(n-1) + 2*p*n := by
  induction n generalizing p with
  | zero => simp [triangle]
  | succ n ih =>
    have a : n*(n-1) + n = n*n := by
      cases n with
      | zero => rfl
      | succ i => rw [Nat.succ_sub_one,← Nat.mul_succ]
    rw [triangle,Nat.mul_add,ih,Nat.succ_sub_one,Nat.succ_mul n n,
      Nat.mul_succ 2 p,Nat.mul_succ (2*p) n,Nat.add_mul (2*p) 2 n]
    omega

theorem fullReplay (p : Nat) (xs : List Event) (h : ∀ e ∈ xs, (claim e).isSome = true) :
    replays p xs = triangle p xs.length := by
  induction xs generalizing p with
  | nil => rfl
  | cons e xs ih =>
    simp only [replays,h e (.head _),if_true,triangle,
      ih (p+1) (fun a m => h a (.tail e m))]

theorem lower (r : Rate) (pre xs : List Event) (ok : ReceiptGate.inspect pre xs = true) :
    r.oldRow * xs.length + r.copy * triangle pre.length xs.length +
      r.replay * replays pre.length xs ≤ (prior r pre xs).2 := by
  induction xs generalizing pre with
  | nil => simp [triangle,replays,prior]
  | cons e xs ih =>
    have u := matchRow r pre e
    rw [ReceiptGate.inspect,Bool.and_eq_true] at ok
    have z := ih _ ok.2
    simp only [List.length_append,List.length_singleton] at z
    simp only [prior,u.1,ok.1,if_true,List.length_cons,replays,triangle,Nat.mul_succ,Nat.mul_add]
    cases q : (claim e).isSome <;>
      simp only [q,if_true,Bool.false_eq_true,if_false,Nat.mul_zero] at u ⊢ <;> omega

theorem interval (r : Rate) (k : Key) (xs : List Event)
    (h : roster [k] xs = true) (ok : ReceiptGate.inspect [] xs = true)
    (gap : (r.newRow+r.read+r.push)*xs.length <
      r.oldRow*xs.length+r.copy*triangle 0 xs.length+r.replay*replays 0 xs) :
    fresh r k xs < old r k xs := by
  have a := (changed r k {} xs).2
  have b := lower r [] xs ok
  simp only [old,fresh,h,if_true]
  exact Nat.lt_of_le_of_lt a (Nat.lt_of_lt_of_le gap b)

open BatchCases (k events echo revoke firstTry)
theorem prices :
    let wrong := {echo with op := .confirm 99}
    let xs := events.take 7 ++ [wrong,revoke]
    old unit k events = 60 ∧ fresh unit k events = 11 ∧
    (prior unit [] xs) = (false,53) ∧ (post unit k {} xs) = (false,11) ∧
    old unit k [revoke,firstTry] = 1 ∧ fresh unit k [revoke,firstTry] = 2 ∧
    old {unit with copy := 0} k events = 32 ∧ fresh {unit with push := 26} k events = 61 := by
  decide +kernel

def later (i : Nat) := {echo with serial := 8+i}

private theorem tailOk (pre : List Event) (ids : List Nat)
    (seen : BatchCases.yes5 ∈ picks k .success {} pre) :
    ReceiptGate.inspect pre (ids.map later) = true := by
  induction ids generalizing pre with
  | nil => rfl
  | cons i ids ih =>
    have hit : ReceiptGate.echoes pre (later i) .success = true :=
      List.any_eq_true.mpr ⟨BatchCases.yes5,seen,rfl⟩
    have ok : ReceiptGate.accept pre (later i) = true := by
      change (_ || true && ReceiptGate.echoes pre (later i) .success) = true
      simp [hit]
    rw [List.map_cons,ReceiptGate.inspect,ok,Bool.true_and]
    apply ih
    rw [(ActionBank.append k .success {} pre [later i]).2]
    exact List.mem_append_left _ seen

private theorem join (pre xs ys : List Event) :
    ReceiptGate.inspect pre (xs++ys) =
      (ReceiptGate.inspect pre xs && ReceiptGate.inspect (pre++xs) ys) := by
  induction xs generalizing pre with
  | nil => simp [ReceiptGate.inspect]
  | cons e xs ih => simp [ReceiptGate.inspect,ih,Bool.and_assoc]

-- No repeated serial, invented history or mandatory copy fee is needed.
theorem family (n : Nat) :
    let xs := events ++ (List.range n).map later
    xs.map Event.serial = List.range (8+n) ∧ roster [k] xs = true ∧
    ReceiptGate.inspect [] xs = true ∧ replays 0 xs = 16 + triangle 8 n := by
  intro xs
  have h := tailOk events (List.range n) (by decide +kernel)
  have a : ReceiptGate.inspect [] events = true := by decide +kernel
  have b : roster [k] events = true := by decide +kernel
  have c : replays 8 ((List.range n).map later) = triangle 8 n := by
    rw [fullReplay,List.length_map,List.length_range]
    intro e m
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp m
    rfl
  refine ⟨?_,?_,?_,?_⟩
  · rw [List.range_add]
    simp only [xs,List.map_append,List.map_map]
    rfl
  · simp [roster] at b ⊢
    intro e m
    rcases List.mem_append.mp m with y|y
    · exact b e y
    · obtain ⟨i,_,rfl⟩ := List.mem_map.mp y
      rfl
  · simp [xs,join,a,h]
  · have id (ys : List Event) : replays 0 (events ++ ys) = 16 + replays 8 ys := by
      change 0 + (0 + (0 + (3 + (0 + (0 + (6 + (7 + replays 8 ys))))))) = _
      omega
    rw [id,c]

end EchoBill
