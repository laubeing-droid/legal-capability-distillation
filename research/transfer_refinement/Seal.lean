import Unroll

namespace Seal
open Frozen
variable {X Z I J O K : Type}

-- All equalities in the leaf certificates below are syntactic.
def localCheck (s : Kernel.Schema I J) (x : I → Int) : Plan I → Prop
  | .input _ | .weight _ => True
  | .cache n e => ∃ i m, e = Unroll.emit i m (Unroll.formula (s.tapes n)) ∧
      Unroll.room m x (Unroll.formula (s.tapes n))
  | .unary g e t => localCheck s x t ∧
      ∃ i, e = Stair.lower i g.approx g.lo (g.hi-g.lo).toNat
  | .cast d _ lo hi e t => localCheck s x t ∧
      (lo ≤ Mixed.eval false (expand x (fun n => Kernel.run (s.tapes n) x) t) ∧
       Mixed.eval false (expand x (fun n => Kernel.run (s.tapes n) x) t) ≤ hi) ∧
      ∃ i, e = Stair.lower i (Delta.nearest d) lo (hi-lo).toNat
  | .linear _ t | .relu t => localCheck s x t
  | .add u v | .product _ _ u v => localCheck s x u ∧ localCheck s x v

theorem symbols (s : Kernel.Schema I J) (x : I → Int) (t : Plan I) (h : localCheck s x t) :
    ports x (fun n => Kernel.run (s.tapes n) x) t := by
  induction t with
  | input _ | weight _ => trivial
  | cache n e =>
    rw [localCheck] at h
    obtain ⟨i,m,rfl,room⟩ := h
    exact Unroll.exactPort (s.tapes n) i m x room
  | unary g e t ih =>
    rw [localCheck] at h
    obtain ⟨a,i,rfl⟩ := h
    exact ⟨ih a,Stair.primitive i g.approx g.lo g.hi⟩
  | cast d r l u e t ih =>
    rw [localCheck] at h
    obtain ⟨a,b,i,rfl⟩ := h
    exact ⟨ih a,b,Stair.primitive i (Delta.nearest d) l u⟩
  | linear _ _ ih | relu _ ih => exact ih h
  | add _ _ a b | product _ _ _ _ a b =>
    simp only [localCheck] at h
    exact ⟨a h.1,b h.2⟩

variable [DecidableEq I] (p : Fast.Subject X Z I O K) (b : Heads.Bundle I J)

def circuit := Kernel.family p.cfg.front (Heads.schema b)

structure Checks (A : Int) : Prop where
  core : ∀ i, proxy (b.plans i) = (Fast.src p).head i
  localNodes : ∀ z i, localCheck (Heads.schema b) (p.cfg.front z) (b.plans i)
  nodes : ∀ z i, Mixed.ok (signals p (circuit p b) z i)
  limit : ∀ z i, Mixed.radius (signals p (circuit p b) z i) ≤ A
  positive : 0 ≤ A

theorem compile {A : Int} (c : Checks p b A) : Ground p (circuit p b) A :=
  ⟨c.core,fun z i => symbols _ _ _ (c.localNodes z i),c.nodes,c.limit,c.positive⟩

end Seal
