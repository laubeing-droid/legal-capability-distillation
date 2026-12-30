import Attach

namespace Replay
open Clocked Bridge Tickets LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {J : Type} (d : Rig f J) (a : Slice f) (c : Window.Chart f)

abbrev Reading (f : Origin.Image) := Input f × Reg f × Option Int

-- A score-only checker. Test all declared observation classes, in order,
-- against a separate log that is never an input to Surface.sweep.
def inventory := c.rows.flatMap fun z => a.c.heads.map (fun i => (z,i))
def test (r : Reading f) :=
  match r.2.2 with
  | none => false
  | some u => decide (iabs (Cut.score a (pos a r.1) r.2.1 - u) ≤ a.c.noise)

def accept (l : List (Reading f)) :=
  decide (l.map (fun x => (x.1.val,x.2.1)) =
    (inventory a c).map (fun x => (x.1.val,x.2))) && l.all (test a)

def material (e : Input f × Reg f) : Reading f :=
  (e.1,e.2,some (score d e.1 e.2))

def measure := (inventory a c).map (material d)

theorem noDefault (l : List (Reading f)) (h : accept a c l = true)
    (r : Reading f) (m : r ∈ l) :
    ∃ u, r.2.2 = some u ∧ iabs (Cut.score a (pos a r.1) r.2.1 - u) ≤ a.c.noise := by
  simp only [accept,Bool.and_eq_true,List.all_eq_true] at h
  have t := h.2 r m
  unfold test at t
  cases k : r.2.2 with
  | none => rw [k] at t; contradiction
  | some v =>
    rw [k] at t
    exact ⟨v,rfl,of_decide_eq_true t⟩

variable [DecidableEq J]
theorem compare (qs : Points f) (init : Input f) (p : Cut.Plan f) (B E : Int)
    (v : Panel.verify d a c qs init B E = true)
    (hd : full a = true) (active : Cut.test d a c p = true) :
    accept a c (measure d a c) = true := by
  simp only [Panel.verify,Bool.and_eq_true,List.all_eq_true] at v
  simp only [accept,Bool.and_eq_true,measure,List.map_map,List.all_eq_true,decide_eq_true_eq]
  refine ⟨rfl,?_⟩
  intro r m
  obtain ⟨⟨z,i⟩,hit,rfl⟩ := List.mem_map.mp m
  obtain ⟨w,mem,wi⟩ := List.mem_flatMap.mp hit
  obtain ⟨j,mj,e⟩ := List.mem_map.mp wi
  cases e
  have check := v.2 z mem
  simp only [Panel.row,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at check
  simp only [material,test,decide_eq_true_eq,(Cut.realized d a c p active hd i _).1]
  exact (check.2 i mj).2

end Replay
