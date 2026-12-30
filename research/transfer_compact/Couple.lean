import Walk
namespace Couple
open Clocked Bridge Fast Walk Flow EndToEnd LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {Y K J : Type} [DecidableEq J]
variable (d : Rig f J) (a : Slice f)
variable (p : Bind.Case f Y K) (init : Input f) (r : Trial (State f Y) (Reg f))

def index (q : Clocked.Task f Y K) (s : State f Y → Prop) := pos a (q.encode s)

-- No reference to an optimum, fitted error or selected action here.
structure Domain (q : Clocked.Task f Y K) (B : Int) : Prop where
  surface : Surface.Auth a.c (response d a)
  sparse : thin a
  docket : Requests.Docket d a B
  menus : ∀ s, Reach q s → (Flow.menu q s).length ≤ a.c.heads.length
  radix : ∀ s, Reach q s → ∀ x, s x → ∀ y ∈ x.1.val.seen, zig y < 2^a.coordinate
  coordinates : ∀ s, Reach q s → ∀ x, s x →
    pos a x.1 ≤ a.c.n ∧ a.axis (pos a x.1) = x.1
  localRuns : ∀ s, Reach q s → ∀ x, s x → ∀ i, Local d B x.1 i

theorem records (good : Check d) {B : Int} {q : Clocked.Task f Y K} (h : Domain d a q B) :
    Evidence d q B :=
  fun s rs x hx i => certified d good _ _ (h.localRuns s rs x hx i)

theorem transfer {A B E : Int} {cap : Nat}
    (law : OriginLaw p.base init)
    (h : Domain d a (machine p init r) B)
    (evidence : Evidence d (machine p init r) B)
    (valid : Limits (machine p init r) cap E)
    (point : ∀ s, Reach (machine p init r) s → funds (machine p init r) s →
       ∀ x, s x → ∀ i, iabs (ideal d x.1 i - Flow.score (machine p init r) s i) ≤
         A + radiusAt (machine p init r) s i) :
    Shadow.Close (machine p init r) a.c (index a (machine p init r)) (a.c.noise+B+A+E) := by
  intro s rs hs i mem
  let q := machine p init r
  obtain ⟨x,hx⟩ := Flow.inhabited q rs
  have eq : q.encode s = x.1 := unique q (z := init) ⟨law.first,law.receipt⟩ s rs x hx
  have legal := ((Flow.offered q s i).mp mem).2.2
  have bound := Int.le_trans (point s rs hs.2 x hx i)
    (Int.add_le_add (Int.le_refl A) (valid.accuracy s rs hs i legal))
  have eqi : index a q s = pos a x.1 := congrArg (pos a) eq
  change iabs (Surface.eval (Surface.extract a.c i) (index a q s) - Flow.score q s i) ≤ _
  rw [eqi]
  exact combine d h.surface _ (h.coordinates s rs x hx) i (evidence s rs x hx i).2.1 bound

def room (d : Rig f J) (a : Slice f) (n : Nat) :=
  Surface.budget a.c + (n+1)*Walk.budget d a

theorem life {B : Int} (evidence : Evidence d (machine p init r) B)
    {x z : State f Y} {t : Log f Y} {u : State f Y → Prop} {N e cap}
    (hx : (machine p init r).start x)
    (rep : Report (machine p init r) cap e N (machine p init r).start x t u z)
    (v : Rival (State f Y) (Reg f)) :
    Surface.cost a.c + spent d a x.1 t ≤ room d a N ∧
    expense d p init r v (machine p init r).start x t ≤
      prior d p init r v (machine p init r).start x t + (N:Int)*(B+B) := by
  have live : Reach (machine p init r) (machine p init r).start := .start ⟨x,hx⟩
  obtain ⟨fee,err⟩ := Walk.history d a p init r evidence v _ x t live hx rep.log
  have posB := Int.le_trans (iabs_nonneg _) (evidence _ live x hx (machine p init r).defaultAct).2.1
  exact ⟨Nat.add_le_add (Surface.metered a.c).2
    (Nat.le_trans fee (Nat.mul_le_mul_right _ (Nat.succ_le_succ rep.length))),
    Int.le_trans err (Int.add_le_add (Int.le_refl _) (Int.mul_le_mul_of_nonneg_right
      (show (t.length:Int) ≤ (N:Int) by have k := rep.length; omega)
      (Int.add_nonneg posB posB)))⟩

end Couple
