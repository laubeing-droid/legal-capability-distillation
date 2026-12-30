import Validate
import Requests
import Dispatch

namespace Tickets
open Clocked Bridge LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {J : Type} (d : Rig f J) (a : Slice f)
abbrev Points (f : Origin.Image) := List (Nat × Input f)
def frozen := {a with c := Surface.replaceSample a.c (Requests.recall a)}
def cuts := Surface.sweep (frozen a).c a.c.fuel 0
def keys :=
  (cuts a).2.flatMap (fun j => [(j,a.c.marker),(j+1,a.c.marker)]) ++
  (0::(cuts a).1).flatMap (fun j => a.c.heads.map (fun i => (j,i)))

def bounds :=
  decide (a.c.fuel ≤ a.c.width ∧ a.c.depth ≤ a.c.width ∧ a.c.fuel+1 < a.c.n ∧
    a.c.heads.Nodup ∧ Surface.cap a.c < a.c.n+1 ∧
    a.c.n ≤ 2^a.c.depth ∧ (a.c.n:Int) < 2^a.c.width ∧
    0 ≤ a.c.noise ∧ a.c.noise < 2^a.c.width ∧
    0 ≤ a.c.peak ∧ (a.c.n:Int)*a.c.peak < 2^a.c.width ∧
    a.c.fuel+a.c.depth+a.c.heads.length < 2^a.c.width ∧
    0 < a.c.probeFee ∧ 0 < a.auditWork ∧ (cuts a).1.getLast? = some a.c.n)

def full :=
  (List.range f.code.length).all fun j => a.c.heads.any fun i => decide (i.val = j)

theorem allHeads (ok : full a = true) (i : Reg f) : i ∈ a.c.heads := by
  obtain ⟨u,h,t⟩ := List.any_eq_true.mp (List.all_eq_true.mp ok i.val (List.mem_range.mpr i.isLt))
  have eq : u = i := Fin.ext (of_decide_eq_true t)
  exact eq ▸ h

theorem used (ok : full a = true) {j : Nat} {i : Reg f} (u : Requests.asked (frozen a) j i) :
    (j,i) ∈ keys a := by
  rcases u with ⟨t,h,x,rfl⟩|h
  · apply List.mem_append.mpr
    left
    apply List.mem_flatMap.mpr
    refine ⟨t,h,?_⟩
    rcases x with rfl|rfl <;> simp [frozen,Surface.replaceSample]
  · exact List.mem_append.mpr (Or.inr (List.mem_flatMap.mpr
      ⟨j,h,List.mem_map.mpr ⟨i,allHeads a ok i,rfl⟩⟩))

def demand (qs : Points f) (key : Nat × Reg f) :=
  decide (key.1 ≤ a.c.n ∧ key.1 ∈ qs.map Prod.fst) &&
    (Requests.fetch a key.1 key.2).isSome

def exactKeys (qs : Points f) :=
  decide ((qs.map Prod.fst).Nodup ∧ (a.readings.map (fun r => (r.1,r.2.1))).Nodup) &&
  (keys a).all (demand a qs) &&
  a.readings.all (fun r => decide ((r.1,r.2.1) ∈ keys a ∧ iabs r.2.2 ≤ a.c.peak))

variable [DecidableEq J] (B : Int)
def validatePoint (b : Nat × Input f) :=
  decide (pos a b.2 = b.1 ∧ b.1 ≤ a.c.n) && a.c.heads.all fun i =>
    Validate.check d B b.2 i &&
      decide (iabs (Requests.recall a b.1 i - score d b.2 i) ≤ a.c.noise ∨
        Requests.fetch a b.1 i = none)

def check (qs : Points f) := bounds a && full a && exactKeys a qs && qs.all (validatePoint d a B)

def license (qs : Points f) :=
  ∀ b ∈ qs, ∀ i, (b.1,i) ∈ keys a → a.allowed b.2 i

def Actual (qs : Points f) :=
  ∀ j i, Requests.asked (frozen a) j i →
    ∃ z, (j,z) ∈ qs ∧ pos a z = j ∧ j ≤ a.c.n ∧ a.allowed z i ∧
      Requests.fetch a j i = some ((frozen a).c.sample j i) ∧
      iabs ((frozen a).c.sample j i - score d z i) ≤ a.c.noise ∧
      Interval.prepared d.scale d.format (expr d z i) ∧ Result d B z i

theorem audited {qs : Points f} (c : Check d) (ok : check d a B qs = true)
    (perm : license a qs) : Actual d a B qs := by
  simp only [check,exactKeys,Bool.and_eq_true,List.all_eq_true] at ok
  intro j i asked
  have heads := ok.1.1.2
  have h := used a heads asked
  have got := ok.1.2.1.2 (j,i) h
  simp only [demand,Bool.and_eq_true,decide_eq_true_eq,List.mem_map] at got
  obtain ⟨⟨l,⟨⟨t,z⟩,m,e⟩⟩,live⟩ := got
  change t = j at e
  subst t
  have v := ok.2 (j,z) m
  simp only [validatePoint,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at v
  have p := v.2 i (allHeads a heads i)
  have loc := (Validate.reflects d B z i).mp p.1
  refine ⟨z,m,v.1.1,l,perm (j,z) m i h,?_,?_,loc.valid,certified d c z i loc⟩
  · change (Requests.fetch a j i).isSome = true at live
    change Requests.fetch a j i = some (Requests.recall a j i)
    unfold Requests.recall
    cases eq : Requests.fetch a j i with
    | none => rw [eq] at live; contradiction
    | some x => rfl
  · exact p.2.resolve_right (fun mis => by
      change (Requests.fetch a j i).isSome = true at live
      change Requests.fetch a j i = none at mis
      rw [mis] at live
      contradiction)

omit [DecidableEq J] in
theorem readBack (good : full a = true) (i : Reg f) :
    Dispatch.find i (Dispatch.image a) = some (Surface.extract (frozen a).c i) := by
  let g := Surface.extract (frozen a).c
  have proof (l : List (Reg f)) (t : i ∈ l) :
      Dispatch.find i (l.map (fun j => (j,g j))) = some (g i) := by
    induction l with
    | nil => simp at t
    | cons j l ih =>
      rw [List.map_cons,Dispatch.find]
      split
      · next e => rw [e]
      · next ne => exact ih ((List.mem_cons.mp t).resolve_left (Ne.symm ne))
  exact proof _ (allHeads a good i)

omit [DecidableEq J] in
theorem dispatch (good : full a = true) (j : Nat) (l : List (Reg f)) :
    Dispatch.run (Dispatch.image a) a.c.heads j l =
      some (Shadow.chooseAt (Surface.extract (frozen a).c) j l) := by
  have h := readBack a good
  have present : a.c.heads.all (fun i => (Dispatch.find i (Dispatch.image a)).isSome) = true := by
    exact List.all_eq_true.mpr (fun i _ => by rw [h]; rfl)
  have eq : (fun i => (Dispatch.find i (Dispatch.image a)).getD (⟨0,0,[]⟩ : Surface.Model)) =
      Surface.extract (frozen a).c := by
    funext i
    rw [h]
    rfl
  rw [Dispatch.run,if_pos present,eq]

end Tickets
