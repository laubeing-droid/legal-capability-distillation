import Prune18

namespace Protected18
open Cell18 Graph18 Clocked Bridge Flow Choice18 LegalAnonymizer.Spec.DistillationBound
variable {X Y K : Type} {f : Origin.Image}
variable (m : Sem X) (sens : Origin.Packet → List X) (g : Graph) (extra : List Nat)

-- A bound for *every* required observation, including non-action roots.
-- Demanding radius zero then fixes the original projected value.
def Snapshot (f : Origin.Image) (z : Origin.Packet) (r : Nat) :=
  ∃ bs ys zs, audit g (Heads18.seed z r) = some bs ∧
    eval m.atom (source g) (sens z) = some ys ∧
    play (Pack18.pack f extra g).program (Heads18.raw z) = some zs ∧
    ∀ i ∈ Pack18.roots f extra, ∃ (p : Band) (y : X),
      bs[i]? = some p ∧ ys[i]? = some y ∧
      zs[Slice18.port (Zero18.shrink (lower g)) (Pack18.roots f extra) i]? = some p.center ∧
      iabs (m.project y - p.center) ≤ p.rad ∧ (p.rad = 0 → p.center = m.project y)

theorem snapshot (a : Slice f) (c : Window.Chart f) (q : Clocked.Task f Y K)
    {r : Nat} {E : Int} (safe : Pack18.gate f extra g = true)
    (pair : Paired a c m sens g r q E) :
    ∀ s, Reach q s → ∀ y, s y → Snapshot m sens g extra f (Window.trim c.k y.1.val) r := by
  intro s rs y hy
  obtain ⟨bs,ys,us,check,run,real,centers,_,bound,_⟩ := pair.2.2 _ rs _ hy
  obtain ⟨zs,go,kept,_⟩ := Pack18.preserve extra g f _ _ safe run
  refine ⟨bs,ys,zs,check,real,go,?_⟩
  intro i mem
  obtain ⟨_,v,index,out⟩ := kept i mem
  rw [centers,List.getElem?_map] at index
  cases read : bs[i]? with
  | none => simp [read] at index
  | some p =>
    simp only [read,Option.map_some,Option.some.injEq] at index
    subst v
    obtain ⟨z,orig,diff⟩ := bound i p read
    refine ⟨p,z,rfl,orig,out,diff,?_⟩
    intro zero
    have gap := (iabs_le_iff _ _).mp diff
    omega

end Protected18
