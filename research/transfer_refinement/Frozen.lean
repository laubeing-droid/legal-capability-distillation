import Mixed

namespace Frozen
open Fast
variable {X Z I O K J : Type} [DecidableEq I]

/- A single program for ALL z. Kernel tables, topology, cast range,
   coefficients and cache call sites cannot be selected per example.
   The cache service must be independently bound to the source trace. -/
inductive Plan (I : Type) where
  | input (i : I)
  | weight (k : Int)
  | cache (slot : Nat) (symbol : Teacher.Expr I)
  | unary (g : Lattice.Grid) (symbol : Teacher.Expr I) (t : Plan I)
  | cast (d r lo hi : Int) (symbol : Teacher.Expr I) (t : Plan I)
  | linear (k : Int) (t : Plan I)
  | add (t u : Plan I)
  | product (a b : Nat) (t u : Plan I)
  | relu (t : Plan I)

def proxy : Plan I → Teacher.Expr I
  | .input i => .input i
  | .weight k => .bias (fun _ => k)
  | .cache _ e => e
  | .unary _ e t => Wiring.substExpr (fun _ => proxy t) e
  | .cast _ _ _ _ e t => Wiring.substExpr (fun _ => proxy t) e
  | .linear k t => .scale (fun _ => k) (proxy t)
  | .add t u => .sum (proxy t) (proxy u)
  | .product a b t u => .product a b (proxy t) (proxy u)
  | .relu t => .act (proxy t)

def expand (x : I → Int) (r : Nat → Delta.Run J) : Plan I → Mixed.Expr J
  | .input i => .fixed (x i)
  | .weight k => .fixed k
  | .cache j _ => .cache (r j)
  | .unary g _ t => .lookup g (expand x r t)
  | .cast d b _ _ _ t => .cast d b (expand x r t)
  | .linear k t => .weight k (expand x r t)
  | .add t u => .add (expand x r t) (expand x r u)
  | .product a b t u => .product a b (expand x r t) (expand x r u)
  | .relu t => .relu (expand x r t)

def ports (x : I → Int) (r : Nat → Delta.Run J) : Plan I → Prop
  | .input _ | .weight _ => True
  | .cache j e => Delta.response (r j) false = Teacher.eval true x e
  | .unary g e t => ports x r t ∧
      (∀ k, g.lo ≤ k → k ≤ g.hi → g.approx k = Teacher.eval true (fun _ => k) e)
  | .cast d _ lo hi e t => ports x r t ∧
      (lo ≤ Mixed.eval false (expand x r t) ∧ Mixed.eval false (expand x r t) ≤ hi) ∧
      (∀ k, lo ≤ k → k ≤ hi → Delta.nearest d k = Teacher.eval true (fun _ => k) e)
  | .add t u | .product _ _ t u => ports x r t ∧ ports x r u
  | .linear _ t => ports x r t
  | .relu t => ports x r t

omit [DecidableEq I] in
theorem lower (x : I → Int) (r : Nat → Delta.Run J) (t : Plan I)
    (h : ports x r t) (good : Mixed.ok (expand x r t)) :
    Mixed.eval false (expand x r t) = Teacher.eval true x (proxy t) := by
  induction t with
  | input _ | weight _ => rfl
  | cache j e => exact h
  | unary g e t ih =>
    rw [ports] at h
    rw [expand,Mixed.ok] at good
    have k := ih h.1 good.1
    have b := h.2 _ good.2.2.2.1 good.2.2.2.2
    have c := Wiring.substitution x (fun _ => proxy t)
      (fun _ => Mixed.eval false (expand x r t)) (fun _ => k.symm) e
    exact b.trans c.symm
  | cast d a l m e t ih =>
    rw [ports] at h
    rw [expand,Mixed.ok] at good
    have k := ih h.1 good.1
    have b := h.2.2 _ h.2.1.1 h.2.1.2
    have c := Wiring.substitution x (fun _ => proxy t)
      (fun _ => Mixed.eval false (expand x r t)) (fun _ => k.symm) e
    exact b.trans c.symm
  | add t u ih ik =>
    rw [ports] at h
    rw [expand,Mixed.ok] at good
    simp only [expand,Mixed.eval,proxy,Teacher.eval,ih h.1 good.1,ik h.2 good.2]
  | product a b t u ih ik =>
    rw [ports] at h
    rw [expand,Mixed.ok] at good
    simp only [expand,Mixed.eval,proxy,Teacher.eval,ih h.1 good.1,ik h.2 good.2]
  | linear k t ih =>
    simp only [expand,Mixed.eval,proxy,Teacher.eval,ih h good]
  | relu t ih =>
    simp only [expand,Mixed.eval,proxy,Teacher.eval,ih h good]

variable (p : Subject X Z I O K)
structure Family (Z I J : Type) where
  heads : I → Plan I
  runs : Z → Nat → Delta.Run J

variable (f : Family Z I J)
def signals (z : Z) (i : I) := expand (p.cfg.front z) (f.runs z) (f.heads i)

structure Ground (A : Int) : Prop where
  core : ∀ i, proxy (f.heads i) = (src p).head i
  cacheAndGrid : ∀ z i, ports (p.cfg.front z) (f.runs z) (f.heads i)
  nodes : ∀ z i, Mixed.ok (signals p f z i)
  limit : ∀ z i, Mixed.radius (signals p f z i) ≤ A
  positive : 0 ≤ A

theorem alignment {A : Int} (g : Ground p f A) :
    Mixed.Alignment p (signals p f) A := by
  refine ⟨?_,g.nodes,g.limit,g.positive⟩
  intro z i
  have h := lower _ _ _ (g.cacheAndGrid z i) (g.nodes z i)
  rw [g.core i] at h
  exact h

end Frozen
