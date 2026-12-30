import Cut

namespace Scope
open Clocked Tickets Bridge
variable {f : Origin.Image} {Y : Type} (a : Slice f) (c : Window.Chart f)
variable (qs : Points f) (p : Cut.Plan f)

-- Compare full packets with the independently frozen source at the
-- actual transcript positions only. The search cannot call this reader.
def pinned := qs.all fun r => decide (r.2.val = (a.axis r.1).val)

structure Authority (f : Origin.Image) where
  patch : Panel.Stamp → Input f → List (Reg f) → List Int → Reg f → Prop
  approved : Panel.Stamp → Input f → Reg f → Prop

structure Licensed (g : Panel.Registry f Y) (auth : Authority f) : Prop where
  queries : ∀ b ∈ qs, ∀ i, a.allowed b.2 i ∧ auth.approved g.bound b.2 i
  support : ∀ z ∈ c.rows, ∀ i, a.allowed z i ∧ auth.approved g.bound z i
  edits : ∀ z ∈ c.rows, ∀ v ∈ p.edits, ∀ i, auth.patch g.bound z p.ports v i

theorem bound {g : Panel.Registry f Y} {auth : Authority f}
    (l : Licensed a c qs p g auth) (h : pinned a qs = true) :
    license a qs ∧ ∀ j z, (j,z) ∈ qs → z = a.axis j := by
  refine ⟨fun b m i _ => (l.queries b m i).1,?_⟩
  intro j z m
  exact Subtype.ext (of_decide_eq_true (List.all_eq_true.mp h (j,z) m))

variable {J : Type} [DecidableEq J] (d : Rig f J)

theorem samples {g : Panel.Registry f Y} {auth : Authority f}
    (l : Licensed a c qs p g auth) (h : pinned a qs = true)
    {B : Int} (ck : Tickets.check d a B qs = true) (core : Check d) :
    ∀ j i, Requests.asked (frozen a) j i →
      (j,a.axis j) ∈ qs ∧ pos a (a.axis j) = j ∧ j ≤ a.c.n ∧
      auth.approved g.bound (a.axis j) i ∧ a.allowed (a.axis j) i ∧
      Requests.fetch a j i = some ((frozen a).c.sample j i) ∧
      LegalAnonymizer.Spec.DistillationBound.iabs
        ((frozen a).c.sample j i - score d (a.axis j) i) ≤ a.c.noise ∧
      Interval.prepared d.scale d.format (expr d (a.axis j) i) ∧ Result d B (a.axis j) i := by
  obtain ⟨perm,tied⟩ := bound a c qs p l h
  intro j i asked
  obtain ⟨z,m,pos,rad,ok,t⟩ := audited d a B core ck perm j i asked
  have e := tied j z m
  subst z
  exact ⟨m,pos,rad,(l.queries _ m i).2,ok,t⟩

end Scope
