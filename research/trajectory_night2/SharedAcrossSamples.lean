import TypedSharedGraph

namespace SharedAcrossSamples
open TypedSharedGraph

abbrev Mask (S : List Nat) := H (fun _ => Bool) S

def sameMask {D : Nat → Type} : Mask S → Assignment D S → Assignment D S → Prop
  | .nil,.nil,.nil => True
  | .cons b bm,.cons a as,.cons c cs => (b = true → a = c) ∧ sameMask bm as cs

def sameMaskB {D : Nat → Type} (eqD : ∀ t, DecidableEq (D t)) :
    Mask S → Assignment D S → Assignment D S → Bool
  | .nil,.nil,.nil => true
  | @H.cons _ t _ b bm,.cons a as,.cons c cs =>
      letI := eqD t
      (!b || decide (a=c)) && sameMaskB eqD bm as cs

theorem sameMaskB_iff {D : Nat → Type} (eqD : ∀ t, DecidableEq (D t))
    (m : Mask S) (a c : Assignment D S) :
    sameMaskB eqD m a c = true ↔ sameMask m a c := by
  induction m with
  | nil => cases a; cases c; simp [sameMaskB,sameMask]
  | cons b bm ih =>
      cases a with
      | cons av as =>
        cases c with
        | cons cv cs =>
          cases b <;> simp [sameMaskB,sameMask,ih]

def Actual {D : Nat → Type} {S Z O : List Nat} (m : Mask S) (g : Graph D S Z O)
    (global : Assignment D S) (s : TypedSharedGraph.Sample D S Z O) (a : Assignment D S) : Prop :=
  sameMask m global a ∧ Allowed s.allowed a ∧ s.anchor a = true ∧
     actualOutputs g s.input a = s.expected

def findCompatible {D : Nat → Type} {S Z O : List Nat} (eqD : ∀ t, DecidableEq (D t))
    (m : Mask S) (g : Graph D S Z O) (global : Assignment D S)
    (s : TypedSharedGraph.Sample D S Z O) :
    Option (Assignment D S) :=
  (solve eqD g s).find? (sameMaskB eqD m global)

theorem compatible_sound {D : Nat → Type} {S Z O : List Nat}
    (eqD : ∀ t, DecidableEq (D t)) (m : Mask S) (g : Graph D S Z O)
    (global : Assignment D S) (s : TypedSharedGraph.Sample D S Z O) (a : Assignment D S)
    (h : findCompatible eqD m g global s = some a) : Actual m g global s a := by
  exact ⟨(sameMaskB_iff _ _ _ _).mp (List.find?_some h),
    (solve_exact _ _ _ _).mp (List.mem_of_find?_eq_some h)⟩

theorem compatible_exists {D : Nat → Type} {S Z O : List Nat}
    (eqD : ∀ t, DecidableEq (D t)) (m : Mask S) (g : Graph D S Z O)
    (global : Assignment D S) (s : TypedSharedGraph.Sample D S Z O) :
    (findCompatible eqD m g global s).isSome = true ↔ ∃ a, Actual m g global s a := by
  constructor
  · intro h
    cases he : findCompatible eqD m g global s with
    | none => simp [he] at h
    | some a => exact ⟨a,compatible_sound _ _ _ _ _ _ he⟩
  · rintro ⟨a,ha⟩
    have hm := (solve_exact eqD g s a).mpr ha.2
    have hb := (sameMaskB_iff eqD m global a).mpr ha.1
    cases he : findCompatible eqD m g global s with
    | none =>
        have hnone := List.find?_eq_none.mp he a hm
        simp [hb] at hnone
    | some _ => simp [he]

def chooseRows {D : Nat → Type} {S Z O : List Nat}
    (eqD : ∀ t, DecidableEq (D t)) (m : Mask S) (g : Graph D S Z O)
    (global : Assignment D S) :
    List (TypedSharedGraph.Sample D S Z O) → Option (List (Assignment D S))
  | [] => some []
  | s::ss => do
      let a ← findCompatible eqD m g global s
      let rest ← chooseRows eqD m g global ss
      pure (a::rest)

def RowsValid {D : Nat → Type} {S Z O : List Nat} (m : Mask S) (g : Graph D S Z O)
    (global : Assignment D S) : List (TypedSharedGraph.Sample D S Z O) →
    List (Assignment D S) → Prop
  | [],[] => True
  | s::ss,a::as => Actual m g global s a ∧ RowsValid m g global ss as
  | _,_ => False

theorem chooseRows_sound {D : Nat → Type} {S Z O : List Nat}
    (eqD : ∀ t, DecidableEq (D t)) (m : Mask S) (g : Graph D S Z O)
    (global : Assignment D S) (ss : List (TypedSharedGraph.Sample D S Z O))
    (as : List (Assignment D S)) (h : chooseRows eqD m g global ss = some as) :
    RowsValid m g global ss as := by
  induction ss generalizing as with
  | nil => simp [chooseRows] at h; subst as; trivial
  | cons s ss ih =>
      cases he : findCompatible eqD m g global s with
      | none => simp [chooseRows,he] at h
      | some a =>
          cases hr : chooseRows eqD m g global ss with
          | none => simp [chooseRows,he,hr] at h
          | some rest =>
              simp [chooseRows,he,hr] at h
              subst as
              exact ⟨compatible_sound _ _ _ _ _ _ he,ih rest hr⟩

theorem rows_exist_iff {D : Nat → Type} {S Z O : List Nat}
    (eqD : ∀ t, DecidableEq (D t)) (m : Mask S) (g : Graph D S Z O)
    (global : Assignment D S) (ss : List (TypedSharedGraph.Sample D S Z O)) :
    (chooseRows eqD m g global ss).isSome = true ↔
    ∀ s ∈ ss, ∃ a, Actual m g global s a := by
  induction ss with
  | nil => simp [chooseRows]
  | cons s ss ih =>
      cases hc : findCompatible eqD m g global s <;>
      cases hr : chooseRows eqD m g global ss <;>
      simp [chooseRows,hc,hr,← compatible_exists eqD m g global s,← ih]

theorem rows_length {D : Nat → Type} {S Z O : List Nat}
    (eqD : ∀ t, DecidableEq (D t)) (m : Mask S) (g : Graph D S Z O)
    (global : Assignment D S) (ss : List (TypedSharedGraph.Sample D S Z O))
    (as : List (Assignment D S)) (h : chooseRows eqD m g global ss = some as) :
    as.length = ss.length := by
  have hv := chooseRows_sound _ _ _ _ _ _ h
  clear h
  induction ss generalizing as with
  | nil => cases as <;> simp [RowsValid] at hv ⊢
  | cons s ss ih =>
      cases as with
      | nil => simp [RowsValid] at hv
      | cons a as => simpa using ih _ hv.2

def jointAssignments {D : Nat → Type} {S Z O : List Nat}
    (eqD : ∀ t, DecidableEq (D t)) (m : Mask S) (g : Graph D S Z O)
    (base : Domains D S) (ss : List (TypedSharedGraph.Sample D S Z O)) :
    List (Assignment D S × List (Assignment D S)) :=
  (enumerate base).filterMap fun a => (chooseRows eqD m g a ss).map (fun rows => (a,rows))

theorem joint_sound {D : Nat → Type} {S Z O : List Nat}
    (eqD : ∀ t, DecidableEq (D t)) (m : Mask S) (g : Graph D S Z O)
    (base : Domains D S) (ss : List (TypedSharedGraph.Sample D S Z O))
    (a : Assignment D S) (rows : List (Assignment D S))
    (h : (a,rows) ∈ jointAssignments eqD m g base ss) :
    Allowed base a ∧ RowsValid m g a ss rows := by
  obtain ⟨b,hb,hres⟩ := List.mem_filterMap.mp h
  cases hr : chooseRows eqD m g b ss with
  | none => simp [hr] at hres
  | some rs =>
      simp [hr] at hres
      obtain ⟨rfl,rfl⟩ := hres
      exact ⟨(enumerate_exact _ _).mp hb,chooseRows_sound _ _ _ _ _ _ hr⟩

theorem joint_exists_exact {D : Nat → Type} {S Z O : List Nat}
    (eqD : ∀ t, DecidableEq (D t)) (m : Mask S) (g : Graph D S Z O)
    (base : Domains D S) (ss : List (TypedSharedGraph.Sample D S Z O))
    (global : Assignment D S) :
    (∃ rows, (global,rows) ∈ jointAssignments eqD m g base ss) ↔
    Allowed base global ∧ ∀ s ∈ ss, ∃ a, Actual m g global s a := by
  constructor
  · rintro ⟨rows,hm⟩
    obtain ⟨a,ha,hf⟩ := List.mem_filterMap.mp hm
    cases hc : chooseRows eqD m g a ss with
    | none => simp [hc] at hf
    | some rs =>
        simp [hc] at hf
        obtain ⟨haeq,hreq⟩ := hf
        subst a
        subst rs
        have hnon : (chooseRows eqD m g global ss).isSome = true := by rw [hc]; rfl
        exact ⟨(enumerate_exact _ _).mp ha,
          (rows_exist_iff eqD m g global ss).mp hnon⟩
  · rintro ⟨hglobal,hs⟩
    have hnon := (rows_exist_iff eqD m g global ss).mpr hs
    cases hr : chooseRows eqD m g global ss with
    | none => simp [hr] at hnon
    | some rows =>
        exact ⟨rows,List.mem_filterMap.mpr ⟨global,(enumerate_exact _ _).mpr hglobal,by rw [hr];rfl⟩⟩

structure GroupRow (D : Nat → Type) (S Z O : List Nat) where
  group : Nat
  sample : TypedSharedGraph.Sample D S Z O

def members (gid : Nat) (rs : List (GroupRow D S Z O)) :
    List (TypedSharedGraph.Sample D S Z O) :=
  (rs.filter fun r => r.group == gid).map GroupRow.sample

theorem member_group (gid : Nat) (rs : List (GroupRow D S Z O))
    (s : TypedSharedGraph.Sample D S Z O) :
    s ∈ members gid rs ↔ ∃ r ∈ rs, r.group = gid ∧ r.sample = s := by
  simp [members,List.mem_map,List.mem_filter,and_assoc]

def joinGroup {D : Nat → Type} {S Z O : List Nat} (eqD : ∀ t, DecidableEq (D t))
    (m : Mask S) (g : Graph D S Z O) (base : Domains D S) (gid : Nat)
    (rs : List (GroupRow D S Z O)) :=
  jointAssignments eqD m g base (members gid rs)

theorem group_exact {D : Nat → Type} {S Z O : List Nat} (eqD : ∀ t, DecidableEq (D t))
    (m : Mask S) (g : Graph D S Z O) (base : Domains D S) (gid : Nat)
    (rs : List (GroupRow D S Z O)) (global : Assignment D S) :
    (∃ rows, (global,rows) ∈ joinGroup eqD m g base gid rs) ↔
    Allowed base global ∧ ∀ r ∈ rs, r.group = gid → ∃ a, Actual m g global r.sample a := by
  rw [joinGroup,joint_exists_exact]
  constructor
  · rintro ⟨ha,h⟩
    exact ⟨ha,fun r hr hg => h r.sample ((member_group _ _ _).mpr ⟨r,hr,hg,rfl⟩)⟩
  · rintro ⟨ha,h⟩
    refine ⟨ha,?_⟩
    intro s hs
    obtain ⟨r,hr,hg,rfl⟩ := (member_group _ _ _).mp hs
    exact h r hr hg

abbrev D (_ : Nat) : Type := Nat
def eqD (_ : Nat) : DecidableEq (D 0) := inferInstanceAs (DecidableEq Nat)
def decideD (n : Nat) : DecidableEq (D n) := inferInstanceAs (DecidableEq Nat)

def graph : Graph D [0] [] [0] :=
  ⟨[0],.step (.source (.here)) .done,.cons .here .nil⟩

def sample (target : Nat) : TypedSharedGraph.Sample D [0] [] [0] :=
  ⟨.nil,.cons [1,2] .nil,fun _ => true,.cons (some target) .nil⟩

def basis : Domains D [0] := .cons [1,2] .nil

theorem each_sample_possible_shared_impossible :
    survives decideD graph [sample 1,sample 2] = true ∧
    (jointAssignments decideD (.cons true .nil) graph basis [sample 1,sample 2]).isEmpty = true := by decide

theorem independent_sample_sources_remain_possible :
    (jointAssignments decideD (.cons false .nil) graph basis [sample 1,sample 2]).isEmpty = false := by decide

def twoSourceGraph : Graph D [0,0] [] [0,0] :=
  ⟨[0,0],.step (.source .here) (.step (.source (.there .here)) .done),
    .cons (.there .here) (.cons .here .nil)⟩

def twoSample (shared localValue : Nat) : TypedSharedGraph.Sample D [0,0] [] [0,0] :=
  ⟨.nil,.cons [1,2] (.cons [3,4] .nil),fun _ => true,
    .cons (some shared) (.cons (some localValue) .nil)⟩

def twoBase : Domains D [0,0] := .cons [1,2] (.cons [3,4] .nil)

theorem common_route_local_amount_separate :
    (jointAssignments decideD (.cons true (.cons false .nil)) twoSourceGraph twoBase
      [twoSample 1 3,twoSample 1 4]).isEmpty = false ∧
    (jointAssignments decideD (.cons true (.cons true .nil)) twoSourceGraph twoBase
      [twoSample 1 3,twoSample 1 4]).isEmpty = true := by decide

end SharedAcrossSamples
