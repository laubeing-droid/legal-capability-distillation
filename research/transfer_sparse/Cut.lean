import Panel
import Capacity16
import Prune

namespace Cut
open Clocked Bridge Tickets LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {J Y : Type} [DecidableEq J]
variable (d : Rig f J) (a : Slice f) (c : Window.Chart f)

structure Plan (f : Origin.Image) where
  ports : List (Reg f)
  edits : List (List Int)
  tol : Int

variable (p : Plan f)
def vector (v : List Int) (i : Reg f) := v[i.val]?.getD 0

def read (x : Reg f → Int) (i : Reg f) :=
  (Engine.drive d.net (d.book i) d.width x true [] (d.net.plans i)).map Prod.fst

def spec : Prune.Spec (Reg f) :=
  ⟨c.rows.map front,a.c.heads,p.edits.map vector,p.ports,read d,p.tol⟩

def model (i : Reg f) := Surface.extract (frozen a).c i
def score (j : Nat) (i : Reg f) := Capacity16.run (model a i) j

def test :=
  decide (0 ≤ p.tol ∧ p.edits ≠ [] ∧ p.ports.Nodup) &&
  p.edits.all (fun v => decide (v.length = f.code.length)) &&
  Prune.start (spec d a c p) && a.c.heads.all (fun i => Capacity16.check (model a i))

def Reduced (z : Input f) (F : Int) :=
  ∀ v ∈ p.edits, ∀ i, ∃ w,
    read d (Prune.patch p.ports (Prune.selected (spec d a c p)) (front z) (vector v)) i = some w ∧
    iabs (w - ideal d z i) ≤ p.tol ∧
    iabs (w - Bridge.score d z i) ≤ p.tol + F ∧
    iabs (w - score a (Panel.coordinate a c.k z) i) ≤ p.tol + F + a.c.noise

theorem realized (ok : test d a c p = true) (hd : full a = true) (i : Reg f) (j : Nat) :
    score a j i = Panel.value a j i ∧
    (Capacity16.build 0 (model a i).origin (model a i).sent).length ≤ a.c.fuel := by
  simp only [test,Bool.and_eq_true,List.all_eq_true] at ok
  exact ⟨Capacity16.exactCurve _ (ok.2 i (allHeads a hd i)) j,
         Capacity16.capacity (frozen a).c i⟩

theorem transfer (ok : test d a c p = true) (hd : full a = true)
    {F E : Int} {g : Panel.Registry f Y} {x : State f Y} (h : Panel.Hit d a c g F E x) :
    Reduced d a c p x.1 F := by
  intro v hv i
  have start : Prune.start (spec d a c p) = true := by
    simp only [test,Bool.and_eq_true] at ok
    exact ok.1.2
  obtain ⟨z,m,_,eq,_⟩ := h.witness
  obtain ⟨u,w,hx,hw,near⟩ := Prune.retained (spec d a c p) start (front x.1)
    (List.mem_map.mpr ⟨z,m,eq⟩) (vector v) (List.mem_map.mpr ⟨v,hv,rfl⟩) i (allHeads a hd i)
  obtain ⟨⟨_,err,both⟩,gap⟩ := h.result i
  obtain ⟨r,live,matches',_⟩ := both true
  change (execute d x.1 i true).map Prod.fst = some u at hx
  rw [live] at hx
  have e : u = ideal d x.1 i := (Option.some.inj hx).symm.trans matches'
  rw [e] at near
  have mid := distillation_pointwise_triangle _ _ _ _ _ near
    (show iabs (ideal d x.1 i - Bridge.score d x.1 i) ≤ F by rw [iabs_sub_comm]; exact err)
  refine ⟨w,hw,near,mid,?_⟩
  rw [(realized d a c p ok hd i _).1]
  rw [iabs_sub_comm] at gap
  exact distillation_pointwise_triangle _ _ _ _ _ mid gap

end Cut
