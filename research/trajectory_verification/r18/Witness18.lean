import Frontier17

namespace Witness18
open Frontier17

-- An offline test on a frozen finite model. Only the key list in
-- the permit can be queried. A timeout is distinct from a false reply.
structure Probe where
  allowed : List Nat
  requested : List Nat
  port : World → Nat → Option Bool

def observe (q : Probe) (w : World) : Option (List Bool) :=
  if q.requested.all (fun k => decide (k ∈ q.allowed)) then
    q.requested.mapM (q.port w)
  else none

theorem lawful (q : Probe) (w : World) (o : List Bool) (ok : observe q w = some o) :
    q.requested ⊆ q.allowed ∧
    ∀ k ∈ q.requested, ∃ b, q.port w k = some b := by
  unfold observe at ok
  split at ok
  · rename_i a
    refine ⟨fun i h => of_decide_eq_true (List.all_eq_true.mp a i h),?_⟩
    generalize q.requested = ks at ok ⊢
    induction ks generalizing o with
    | nil => simp
    | cons k ks ih =>
      cases e : q.port w k with
      | none => simp [e] at ok
      | some b =>
        cases r : ks.mapM (q.port w) with
        | none => simp [e,r] at ok
        | some bs =>
          intro j m
          rcases List.mem_cons.mp m with rfl|h
          · exact ⟨b,e⟩
          · exact ih _ r j h
  · contradiction

structure Task where
  g : Graph
  p : Premises
  depth : Nat
  ids : List Nat
  worlds : List World

def valid (t : Task) (w : World) (i : Nat) := truth t.g t.p w t.depth i

-- Policy compiled over equivalence classes, not over the hidden
-- identity of the current world. A class must have real members.
def choose (t : Task) (q : Probe) (o : List Bool) :=
  let ws := t.worlds.filter (fun w => decide (observe q w = some o))
  if ws.isEmpty then none else t.ids.find? (fun i => ws.all fun w => valid t w i)

def admits (t : Task) (q : Probe) :=
  !t.worlds.isEmpty && t.worlds.all fun w =>
    ((observe q w).bind (choose t q)).isSome

def works (t : Task) (q : Probe) (f : List Bool → Option Nat) :=
  ∀ w ∈ t.worlds, ∃ o i, observe q w = some o ∧ f o = some i ∧
    i ∈ t.ids ∧ valid t w i = true

private theorem foldTrue (t : Task) (q : Probe) (w : World) (m : w ∈ t.worlds)
    (o : List Bool) (e : observe q w = some o) :
    (choose t q o).isSome = true ↔
    ∃ i ∈ t.ids, ∀ v ∈ t.worlds, observe q v = some o → valid t v i = true := by
  have z : (t.worlds.filter (fun v => decide (observe q v = some o))).isEmpty = false := by
    have h : w ∈ t.worlds.filter (fun v => decide (observe q v = some o)) := by simp [m,e]
    generalize t.worlds.filter _ = ws at h ⊢
    cases ws <;> simp_all
  unfold choose
  simp only [z,Bool.false_eq_true,if_false]
  generalize hx : t.worlds.filter _ = ws
  have spec (x : World) : x ∈ ws ↔ x ∈ t.worlds ∧ observe q x = some o := by
    rw [← hx]; simp
  cases a : t.ids.find? (fun i => ws.all fun v => valid t v i) with
  | none =>
    constructor
    · intro bad; contradiction
    · rintro ⟨i,hi,h⟩
      exact False.elim ((List.find?_eq_none.mp a i hi)
        (List.all_eq_true.mpr (fun v hv => by
          obtain ⟨m',e'⟩ := (spec v).mp hv
          exact h v m' e')))
  | some i =>
    refine ⟨fun _ => ⟨i,List.mem_of_find?_eq_some a,?_⟩,fun _ => rfl⟩
    intro v hv ev
    have hi := List.find?_some a
    exact List.all_eq_true.mp hi v ((spec _).mpr ⟨hv,ev⟩)

theorem constructed (t : Task) (q : Probe) (pass : admits t q = true) :
    t.worlds ≠ [] ∧ works t q (choose t q) := by
  have h := Bool.and_eq_true_iff.mp pass
  refine ⟨by intro z; simp [z] at h,?_⟩
  intro w hw
  have b := List.all_eq_true.mp h.2 w hw
  cases e : observe q w with
  | none => simp [e] at b
  | some o =>
    cases a : choose t q o with
    | none => simp [e,a] at b
    | some i =>
      refine ⟨o,i,rfl,a,?_⟩
      simp only [choose] at a
      split at a
      · contradiction
      · have hi := List.find?_some a
        exact ⟨List.mem_of_find?_eq_some a,List.all_eq_true.mp hi w (by simp [hw,e])⟩

theorem implementable (t : Task) (q : Probe) :
    admits t q = true ↔ t.worlds ≠ [] ∧ ∃ f, works t q f := by
  constructor
  · intro pass
    have h := constructed _ _ pass
    exact ⟨h.1,_,h.2⟩
  · rintro ⟨nonempty,f,h⟩
    unfold admits
    apply Bool.and_eq_true_iff.mpr
    refine ⟨by simp [nonempty], List.all_eq_true.mpr ?_⟩
    intro w hw
    obtain ⟨o,i,e,a,m,_⟩ := h w hw
    simp only [e,Option.bind_some]
    apply (foldTrue t q w hw o e).mpr
    refine ⟨i,m,?_⟩
    intro v hv ev
    obtain ⟨u,j,r,s,_,g⟩ := h v hv
    have eq : i = j := by grind
    exact eq.symm ▸ g

theorem replayable (t : Task) (q : Probe) (ok : admits t q = true) :
    ∃ ys, evidence t.g t.p t.depth t.ids t.worlds = some ys ∧
      verify t.g t.p t.depth t.ids t.worlds ys = true := by
  obtain ⟨ne,h⟩ := constructed _ _ ok
  obtain ⟨ys,e⟩ := (complete t.g t.p t.depth t.ids t.worlds).mpr
    ⟨ne,fun w hw => by
      obtain ⟨_,i,_,_,m,g⟩ := h w hw
      exact ⟨i,m,g⟩⟩
  exact ⟨ys,e,(replay _ _ _ _ _ _ e).2⟩

-- When one defense is already certified on the admitted facts, no
-- additional probe is necessary for this limited support-ID interface.
def silent : Probe := ⟨[],[],fun _ _ => none⟩

theorem fixed (t : Task) (s : Info) (i : Nat) (hi : i ∈ t.ids)
    (ne : t.worlds ≠ []) (ext : ∀ w ∈ t.worlds, extendsInfo s w)
    (cert : secure t.g t.p s t.depth i = true) : admits t silent = true := by
  apply (implementable _ _).mpr
  exact ⟨ne,fun _ => some i,fun w hw =>
    ⟨[],i,rfl,rfl,hi,sufficient _ _ _ _ (ext w hw) _ _ cert⟩⟩

private def cube : Task :=
  ⟨fun _ => [],fun i => [(0,i > 1),(1,i%2 == 1)],1,[0,1,2,3],
    [fun _ => false,fun k => k == 1,fun k => k == 0,fun _ => true]⟩
private def readBoth : Probe := ⟨[0,1],[0,1],fun w k => some (w k)⟩

-- Every world has a witness. One bit still cannot select it.
theorem hiddenBit :
    admits cube silent = false ∧
    admits cube {readBoth with requested := [0]} = false ∧
    admits cube {readBoth with allowed := [0]} = false ∧
    admits cube {readBoth with port := fun w k => if w 0 then none else some (w k)} = false ∧
    admits cube readBoth = true ∧
    admits {cube with worlds := []} readBoth = false ∧
    choose cube readBoth [true] = none := by decide +kernel

theorem omittedAttack :
    let t : Task := ⟨fun _ => [],fun _ => [],1,[0],[fun _ => true]⟩
    admits t silent = true ∧
    admits {t with g := fun i => if i = 0 then [1] else []} silent = false := by
  decide +kernel

end Witness18
