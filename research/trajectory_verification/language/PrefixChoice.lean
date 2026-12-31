import LayerTransfer

namespace PrefixChoice
open Mat8Calc LayerTransfer
variable {n t d v h m : Nat}

structure Pair (n t : Nat) where
  full : Mat t n
  lite : Mat t n
  err : Vec t

def ok (p : Pair n t) := Encloses p.full p.lite p.err
def step (s : Layer n t d v h) (p : Pair n t) : Pair n t :=
  ⟨run s false p.full,run s true p.lite,next s p.full p.lite p.err⟩
def walk (ss : List (Layer n t d v h)) (p : Pair n t) := ss.foldl (fun u s => step s u) p

def ready : List (Layer n t d v h) → Pair n t → Prop
  | [],_ => True
  | s::ss,p => (∀ i j, Legal (s.heads j) p.full p.lite i ∧
      AttnBound.usable (stored s p.lite i j) = true) ∧ ready ss (step s p)

theorem chain (ss : List (Layer n t d v h)) (p : Pair n t)
    (start : ok p) (pass : ready ss p) : ok (walk ss p) := by
  induction ss generalizing p with
  | nil => exact start
  | cons a ss ih =>
    rw [ready] at pass
    exact ih (step a p) (advance a _ _ _ start pass.1) pass.2

-- One request at a supplied finite context. The language port has m+1 tokens.
structure Request (n t d v h m : Nat) where
  layers : List (Layer n t d v h)
  initial : Pair n t
  last : Fin t
  head : Port n (m+1)

variable (r : Request n t d v h m)

def pair := walk r.layers r.initial
-- The executed branch need not compute the other leg or the audit trace.
def single (ss : List (Layer n t d v h)) (lite : Bool) (x : Mat t n) :=
  ss.foldl (fun z s => run s lite z) x

theorem legs (ss : List (Layer n t d v h)) (p : Pair n t) :
    (walk ss p).full = single ss false p.full ∧
    (walk ss p).lite = single ss true p.lite := by
  induction ss generalizing p with
  | nil => exact ⟨rfl,rfl⟩
  | cons s ss ih => exact ih (step s p)

def original := port r.head (single r.layers false r.initial.full r.last)
def reduced := port r.head (single r.layers true r.initial.lite r.last)
def envelope := portErr r.head ((pair r).full r.last) ((pair r).lite r.last) ((pair r).err r.last)

def Valid := ok r.initial ∧ ready r.layers r.initial

theorem logits (pr : Valid r) : box (minus (original r) (reduced r)) (envelope r) := by
  have b := chain r.layers r.initial pr.1 pr.2 r.last
  have u := legs r.layers r.initial
  unfold original reduced
  rw [← u.1,← u.2]
  exact projection r.head _ _ _ b.1 b.2

-- Greedy decoding with stable order, before the external transition.
def best (x : Vec (m+1)) (a : Fin (m+1)) : List (Fin (m+1)) → Fin (m+1)
  | [] => a
  | j::js => best x (if x a < x j then j else a) js

private theorem dominates (x : Vec (m+1)) (a : Fin (m+1)) (js : List (Fin (m+1))) :
    x a ≤ x (best x a js) ∧ ∀ j ∈ js, x j ≤ x (best x a js) := by
  induction js generalizing a with
  | nil => exact ⟨Rat.le_refl, by simp⟩
  | cons b js ih =>
    rw [best]
    split
    · have p := ih b
      simp only [List.mem_cons]
      grind
    · have p := ih a
      simp only [List.mem_cons]
      grind

def greedy (x : Vec (m+1)) := best x 0 (List.finRange (m+1))
def independent (y : Vec (m+1)) (e : Rat) :=
  let w := greedy y
  (List.finRange (m+1)).all fun j => decide (j = w ∨ y j + (e+e) < y w)

-- The test uses the candidate winner, not the teacher winner.
theorem agreement (x y : Vec (m+1)) (e : Rat) (bound : box (minus x y) e)
    (passed : independent y e = true) : greedy y = greedy x := by
  have largest : x (greedy y) ≤ x (greedy x) :=
    (dominates x 0 _).2 _ (List.mem_finRange _)
  unfold independent at passed
  dsimp only at passed
  have q := of_decide_eq_true (List.all_eq_true.mp passed (greedy x) (List.mem_finRange _))
  have a := bound (greedy x)
  have b := bound (greedy y)
  simp only [minus,Rat.abs] at a b
  split at a <;> split at b <;> grind

-- Only certified requests use the compact winner. An absent proof is a
-- separate reason to defer. The audit itself may need both forward runs.
def chosen : Option Rat → Fin (m+1)
  | none => greedy (original r)
  | some bound =>
    let y := reduced r
    if independent y bound then greedy y else greedy (original r)

def Verified : Option Rat → Prop
  | none => True
  | some bound => Valid r ∧ envelope r ≤ bound

theorem one (cap : Option Rat) (check : Verified r cap) :
    chosen r cap = greedy (original r) := by
  cases cap with
  | none => rfl
  | some bound =>
    rw [Verified] at check
    simp only [chosen]
    split
    · next passed => exact agreement _ _ bound (fun i => Rat.le_trans (logits r check.1 i) check.2) passed
    · rfl

-- A state contains the actual text prefix, guard state and receipts so far.
-- The reply stream is quantified over, not passed to the decision function.
variable {S R : Type}

def trace (choose : S → Fin (m+1)) (external : S → Fin (m+1) → R → Option S) :
    S → List R → List (S × Fin (m+1) × R × Option S)
  | _,[] => []
  | s,b::bs =>
    let a := choose s
    let z := external s a b
    (s,a,b,z) :: match z with
      | none => []
      | some s' => trace choose external s' bs

variable (ask : S → Request n t d v h m) (cap : S → Option Rat)
  (external : S → Fin (m+1) → R → Option S)

def Conditions : S → List R → Prop
  | _,[] => True
  | s,b::bs => Verified (ask s) (cap s) ∧
      match external s (chosen (ask s) (cap s)) b with
      | none => True
      | some s' => Conditions s' bs

-- No conditions on the unexplored branches of the reply tree. Valuation,
-- failed tool responses, refusals and termination all remain observable.
theorem joint (s : S) (replies : List R) (checks : Conditions ask cap external s replies) :
    trace (fun u => chosen (ask u) (cap u)) external s replies =
    trace (fun u => greedy (original (ask u))) external s replies := by
  induction replies generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [Conditions] at checks
    obtain ⟨valid,tail⟩ := checks
    have eq := one (ask s) (cap s) valid
    simp only [trace,← eq]
    cases f : external s (chosen (ask s) (cap s)) b with
    | none => rfl
    | some z =>
      rw [f] at tail
      exact congrArg (List.cons _) (ih z tail)

theorem tieUnsafe :
    let x : Vec 2 := fun _ => 1
    let y : Vec 2 := fun i => if i.val = 0 then 0 else 2
    box (minus x y) 1 ∧ y 1 - y 0 = 2 ∧ greedy x ≠ greedy y ∧ independent y 1 = false := by
  refine ⟨?_,by decide +kernel⟩
  intro i
  have : i = 0 ∨ i = 1 := by omega
  rcases this with h|h <;> subst i <;> decide +kernel

end PrefixChoice
