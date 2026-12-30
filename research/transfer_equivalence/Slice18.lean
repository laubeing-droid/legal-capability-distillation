import Graph18

namespace Slice18
open Cell18 Graph18
variable {A V : Type}

-- Slots are distances from the newest entry, as in Graph18.eval.
def older : List Nat → List Nat
  | [] => []
  | 0::l => older l
  | (i+1)::l => i :: older l

theorem olderMem (i : Nat) (l : List Nat) (h : i+1 ∈ l) : i ∈ older l := by
  induction l with
  | nil => simp at h
  | cons j l ih =>
    cases j with
    | zero =>
      simp only [List.mem_cons] at h
      exact ih (h.resolve_left (Nat.succ_ne_zero i))
    | succ j =>
      rcases List.mem_cons.mp h with e|m
      · have he : j = i := by omega
        subst j
        exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih m)

inductive Tag (A : Type) where
  | keep (n : Node A)
  | omitOp (n : Node A)

-- A single reverse pass. The tags are a build artifact, not deployed code.
def mark (roots : List Nat) : List (Node A) → List Nat × List (Tag A)
  | [] => (roots,[])
  | n::l =>
    let z := mark roots l
    if 0 ∈ z.1 then
      (n.lhs :: n.rhs :: older z.1, Tag.keep n :: z.2)
    else (older z.1, Tag.omitOp n :: z.2)

abbrev Addr := Nat → Nat

def push (r : Addr) : Addr
  | 0 => 0
  | i+1 => r i + 1

-- No demanded read can use case zero after an omission.
def bypass (r : Addr) : Addr
  | 0 => 0
  | i+1 => r i

def emit (r : Addr) : List (Tag A) → List (Node A)
  | [] => []
  | .keep n::l => ⟨r n.lhs,r n.rhs,n.op⟩ :: emit (push r) l
  | .omitOp _::l => emit (bypass r) l

def finish (r : Addr) : List (Tag A) → Addr
  | [] => r
  | .keep _::l => finish (push r) l
  | .omitOp _::l => finish (bypass r) l

def thin (g : List (Node A)) (roots : List Nat) := emit id (mark roots g).2
def port (g : List (Node A)) (roots : List Nat) := finish id (mark roots g).2

def Agree (ds : List Nat) (r : Addr) (xs zs : List V) :=
  ∀ i ∈ ds, ∀ v, xs[i]? = some v → zs[r i]? = some v

theorem kept (ds : List Nat) (r : Addr) (xs zs : List V) (v : V)
    (eq : Agree (older ds) r xs zs) : Agree ds (push r) (v::xs) (v::zs) := by
  intro i h x atx
  cases i with
  | zero => simpa [push] using atx
  | succ i =>
    have t := eq i (olderMem i ds h) x (by simpa using atx)
    simpa [push] using t

theorem omitted (ds : List Nat) (r : Addr) (xs zs : List V) (v : V)
    (dead : 0 ∉ ds) (eq : Agree (older ds) r xs zs) :
    Agree ds (bypass r) (v::xs) zs := by
  intro i h x atx
  cases i with
  | zero => exact False.elim (dead h)
  | succ i => exact eq i (olderMem i ds h) x (by simpa using atx)

-- The same op with two relocated reads. No postulated equality of either output.
theorem relocate (f : A → V → V → V) (roots : List Nat) (g : List (Node A))
    (r : Addr) (xs zs ys : List V) (eq : Agree (mark roots g).1 r xs zs)
    (ok : eval f g xs = some ys) :
    ∃ ws, eval f (emit r (mark roots g).2) zs = some ws ∧
      Agree roots (finish r (mark roots g).2) ys ws := by
  induction g generalizing r xs zs with
  | nil =>
    simp only [eval,Option.some.injEq] at ok
    subst ys
    exact ⟨zs,rfl,eq⟩
  | cons n l ih =>
    cases a : xs[n.lhs]? with
    | none => simp [eval,a] at ok
    | some x =>
      cases b : xs[n.rhs]? with
      | none => simp [eval,a,b] at ok
      | some y =>
        simp only [eval,a,b] at ok
        by_cases h : 0 ∈ (mark roots l).1
        · simp only [mark,if_pos h] at eq
          have u := eq n.lhs List.mem_cons_self x a
          have w := eq n.rhs (List.mem_cons_of_mem _ List.mem_cons_self) y b
          have old : Agree (older (mark roots l).1) r xs zs :=
            fun i t => eq i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ t))
          obtain ⟨ws,go,hit⟩ := ih (push r) _ (f n.op x y :: zs)
            (kept _ _ _ _ _ old) ok
          refine ⟨ws,?_,?_⟩
          · simpa only [mark,if_pos h,emit,eval,u,w] using go
          · simpa only [mark,if_pos h,finish] using hit
        · simp only [mark,if_neg h] at eq
          obtain ⟨ws,go,hit⟩ := ih (bypass r) _ zs (omitted _ _ _ _ _ h eq) ok
          refine ⟨ws,?_,?_⟩
          · simpa only [mark,if_neg h,emit] using go
          · simpa only [mark,if_neg h,finish] using hit

def Retained (roots : List Nat) (g : Graph) (xs ys : List Int) :=
  ∃ zs, play (thin (lower g) roots) xs = some zs ∧
    ∀ i ∈ roots, ∀ v, ys[i]? = some v → zs[port (lower g) roots i]? = some v

theorem sliceCorrect (roots : List Nat) (g : Graph) (xs ys : List Int)
    (ok : play (lower g) xs = some ys) : Retained roots g xs ys := by
  exact relocate (fun (c : Code) x y => run x y c) roots (lower g)
    id xs xs ys (fun _ _ _ h => h) ok

-- Payload fees may charge every hinge and coefficient. Address sizes must
-- be uniform here, or their differences included in the separate overhead.
def charge (fee : A → Nat) : List (Node A) → Nat
  | [] => 0
  | n::l => fee n.op + charge fee l

def freed (fee : A → Nat) : List (Tag A) → Nat
  | [] => 0
  | .keep _::l => freed fee l
  | .omitOp n::l => fee n.op + freed fee l

theorem ledger (fee : A → Nat) (roots : List Nat) (g : List (Node A)) (r : Addr) :
    charge fee (emit r (mark roots g).2) + freed fee (mark roots g).2 = charge fee g := by
  induction g generalizing r with
  | nil => rfl
  | cons n l ih =>
    by_cases h : 0 ∈ (mark roots l).1
    · simp only [mark,if_pos h,emit,charge,freed]
      have t := ih (push r)
      omega
    · simp only [mark,if_neg h,emit,charge,freed]
      have t := ih (bypass r)
      omega

theorem slots (roots : List Nat) (g : List (Node A)) :
    (thin g roots).length + freed (fun _ => 1) (mark roots g).2 = g.length := by
  have one (l : List (Node A)) : charge (fun _ => 1) l = l.length := by
    induction l with
    | nil => rfl
    | cons n l ih =>
      simp only [charge,List.length_cons,ih]
      omega
  simpa only [thin,one] using ledger (fun _ => 1) roots g id

theorem strictSaving (fee : A → Nat) (roots : List Nat) (g : List (Node A)) (extra : Nat)
    (ok : extra < freed fee (mark roots g).2) :
    charge fee (thin g roots) + extra < charge fee g := by
  unfold thin
  have t := ledger fee roots g id
  omega

end Slice18
