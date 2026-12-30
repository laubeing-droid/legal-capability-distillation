import Cell18

namespace Graph18
open Cell18

-- Distances from the newest immutable slot. Appending a result never writes
-- into a referenced cache line. The two loads precede each append.
structure Node (A : Type) where
  lhs : Nat
  rhs : Nat
  op : A

def mapOp {A B : Type} (f : A → B) (n : Node A) : Node B :=
  ⟨n.lhs,n.rhs,f n.op⟩

abbrev Graph := List (Node Rule)

def source (g : Graph) := g.map (mapOp Rule.src)
def lower (g : Graph) := g.map (mapOp Rule.code)

def eval {A V : Type} (f : A → V → V → V) :
    List (Node A) → List V → Option (List V)
  | [], s => some s
  | n::l,s =>
    match s[n.lhs]?, s[n.rhs]? with
    | some a, some b => eval f l (f n.op a b :: s)
    | _,_ => none

def play := eval (fun (op : Code) x y => run x y op)

def audit : Graph → List Band → Option (List Band)
  | [],s => some s
  | n::l,s =>
    match s[n.lhs]?, s[n.rhs]? with
    | some a,some b =>
      if fits n.op.left a && fits n.op.right b then
        audit l (propagate n.op a b :: s)
      else none
    | _,_ => none

variable {X : Type} (m : Sem X)

def encloses (xs : List X) (s : List Band) :=
  ∀ (i : Nat) (p : Band), s[i]? = some p → ∃ x, xs[i]? = some x ∧ close m x p

theorem extend (xs : List X) (s : List Band) (h : encloses m xs s)
    (x : X) (p : Band) (a : close m x p) : encloses m (x::xs) (p::s) := by
  intro i t hit
  cases i with
  | zero =>
    have e : p = t := Option.some.inj hit
    exact ⟨x,rfl,e ▸ a⟩
  | succ i => exact h i t hit

def Valid (g : Graph) := ∀ n ∈ g, Local m n.op

-- Simultaneous refinement and replay. No downstream comparison is assumed.
theorem refineGraph (g : Graph) (valid : Valid m g)
    (xs : List X) (s out : List Band) (base : encloses m xs s)
    (go : audit g s = some out) :
    play (lower g) (s.map Band.center) = some (out.map Band.center) ∧
    out.length = g.length + s.length ∧
    ∃ ends, eval m.atom (source g) xs = some ends ∧ encloses m ends out := by
  induction g generalizing xs s with
  | nil =>
    have e : s = out := Option.some.inj go
    subst out
    exact ⟨rfl,by simp, xs,rfl,base⟩
  | cons n l ih =>
    cases a : s[n.lhs]? with
    | none => simp [audit,a] at go
    | some v =>
      cases b : s[n.rhs]? with
      | none => simp [audit,a,b] at go
      | some w =>
        simp only [audit,a,b] at go
        split at go
        · rename_i ranges
          obtain ⟨x,hx,nx⟩ := base _ _ a
          obtain ⟨y,hy,ny⟩ := base _ _ b
          simp only [Bool.and_eq_true] at ranges
          have validStep := propagateOne m n.op (valid _ List.mem_cons_self) v w x y
            nx ny ranges.1 ranges.2
          obtain ⟨exec,len,zs,ev,rest⟩ := ih (fun i h => valid i (List.mem_cons_of_mem _ h))
            _ _ (extend m xs s base _ _ validStep) go
          refine ⟨?_,?_,zs,?_,rest⟩
          · simp only [play,lower,List.map_cons,mapOp,eval,List.getElem?_map,a,b,Option.map_some]
            exact exec
          · simp only [List.length_cons] at len ⊢
            omega
          · simp only [source,List.map_cons,mapOp,eval,hx,hy]
            exact ev
        · contradiction

end Graph18
