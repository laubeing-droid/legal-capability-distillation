import Increment18
namespace JointDefense207
open Frontier17 Increment18

structure Exhibit where
  id : Nat
  literals : List Lit
deriving DecidableEq
def facts (xs : List Exhibit) : List Lit := xs.flatMap Exhibit.literals

def coherent (base : Info) (fs : List Lit) : Bool :=
  fs.all (fun l => decide (base l.1 = none ∨ base l.1 = some l.2) &&
      !(fs.contains (l.1,!l.2)))

def merged (base : Info) (fs : List Lit) : Info := fun k =>
  match base k with
  | some b => some b
  | none => if (k,true) ∈ fs then some true else if (k,false) ∈ fs then some false else none

theorem merged_adds (base : Info) (fs : List Lit) : Adds base (merged base fs) := by
  intro k b hb; simp [merged,hb]

theorem merged_carries (base : Info) (fs : List Lit) (h : coherent base fs = true)
    (l : Lit) (hl : l ∈ fs) : merged base fs l.1 = some l.2 := by
  have hh := List.all_eq_true.mp h l hl
  simp only [Bool.and_eq_true,decide_eq_true_eq,Bool.not_eq_true'] at hh
  rcases l with ⟨k,b⟩
  rcases hh.1 with hbase | hbase
  · cases b
    · have hy : (k,true) ∉ fs := by simpa using hh.2
      simp [merged,hbase,hy,hl]
    · simp [merged,hbase,hl]
  · simp [merged,hbase]

def requiredIncluded (required : List Nat) (xs : List Exhibit) : Bool :=
  required.all (fun id => decide (id ∈ xs.map Exhibit.id))

def accepted (base : Info) (required : List Nat) (xs : List Exhibit) : Bool :=
  decide ((xs.map Exhibit.id).Nodup) && requiredIncluded required xs &&
    coherent base (facts xs)

structure Delta where
  supports : List Nat
  defenses : List Nat
deriving DecidableEq

def checkBundle (base : Info) (required : List Nat) (xs : List Exhibit)
    (support defense : Premises) (supportIds defenseIds : List Nat) : Option Delta :=
  if accepted base required xs then
    let t := merged base (facts xs)
    some ⟨unlock (alternatives support base supportIds) t,
          unlock (alternatives defense base defenseIds) t⟩
  else none

theorem bundle_exact (base : Info) (required : List Nat) (xs : List Exhibit)
    (support defense : Premises) (supportIds defenseIds : List Nat) (d : Delta)
    (h : checkBundle base required xs support defense supportIds defenseIds = some d) :
    (∀ r ∈ required, r ∈ xs.map Exhibit.id) ∧
    d.supports = supportIds.filter (gained support base (merged base (facts xs))) ∧
    d.defenses = defenseIds.filter (gained defense base (merged base (facts xs))) := by
  rw [checkBundle] at h
  split at h
  · rename_i ok
    have ad := merged_adds base (facts xs)
    injection h with he
    subst d
    simp only [accepted,Bool.and_eq_true,requiredIncluded,List.all_eq_true,decide_eq_true_eq] at ok
    exact ⟨ok.1.2, exactDelta support base (merged base (facts xs)) ad supportIds,
      exactDelta defense base (merged base (facts xs)) ad defenseIds⟩
  · contradiction

theorem mandatory_missing_blocks (base : Info) (required : List Nat) (xs : List Exhibit)
    (support defense : Premises) (supportIds defenseIds : List Nat)
    (m : Nat) (hm : m ∈ required) (hx : m ∉ xs.map Exhibit.id) :
    checkBundle base required xs support defense supportIds defenseIds = none := by
  cases h : accepted base required xs
  · simp [checkBundle,h]
  · have hh := h
    simp only [accepted,Bool.and_eq_true,requiredIncluded,List.all_eq_true,decide_eq_true_eq] at hh
    exact False.elim (hx (hh.1.2 m hm))

def noInfo : Info := fun _ => none
def supportExample : Premises := fun _ => [(1,true)]
def defenseExample : Premises := fun _ => [(1,true),(2,true)]
def e1 : Exhibit := ⟨1,[(1,true)]⟩
def e2 : Exhibit := ⟨2,[(2,true)]⟩

theorem joint_defense_activation :
    checkBundle noInfo [] [e1] supportExample defenseExample [3] [4] = some ⟨[3],[]⟩ ∧
    checkBundle noInfo [] [e2] supportExample defenseExample [3] [4] = some ⟨[],[]⟩ ∧
    checkBundle noInfo [1,2] [e1,e2] supportExample defenseExample [3] [4] =
      some ⟨[3],[4]⟩ := by decide +kernel

theorem contradictory_evidence_held :
    checkBundle noInfo [] [e1,⟨2,[(1,false)]⟩] supportExample defenseExample [3] [4] = none := by decide +kernel

structure BundleReport where
  allSupports : List Nat
  allDefenses : List Nat
  newlyActivated : Delta
deriving DecidableEq

def completeBundle (base : Info) (required : List Nat) (xs : List Exhibit)
    (support defense : Premises) (supportIds defenseIds : List Nat) : Option BundleReport :=
  (checkBundle base required xs support defense supportIds defenseIds).map (fun d =>
    let t := merged base (facts xs)
    ⟨supportIds.filter (ready support t),defenseIds.filter (ready defense t),d⟩)

theorem complete_bundle_iff (base : Info) (required : List Nat) (xs : List Exhibit)
    (support defense : Premises) (supportIds defenseIds : List Nat) (r : BundleReport)
    (h : completeBundle base required xs support defense supportIds defenseIds = some r) :
    (∀ i, i ∈ r.allSupports ↔ i ∈ supportIds ∧ ready support (merged base (facts xs)) i = true) ∧
    (∀ i, i ∈ r.allDefenses ↔ i ∈ defenseIds ∧ ready defense (merged base (facts xs)) i = true) ∧
    (∀ id ∈ required, id ∈ xs.map Exhibit.id) ∧
    r.newlyActivated.defenses = defenseIds.filter (gained defense base (merged base (facts xs))) := by
  unfold completeBundle at h
  cases hd : checkBundle base required xs support defense supportIds defenseIds with
  | none => simp [hd] at h
  | some d =>
    rw [hd,Option.map_some] at h
    injection h with e
    subst r
    have old := bundle_exact base required xs support defense supportIds defenseIds d hd
    exact ⟨fun i => by simp,fun i => by simp,old.1,old.2.2⟩

theorem complete_bundle_positive :
    completeBundle noInfo [1,2] [e1,e2] supportExample defenseExample [3] [4] =
      some ⟨[3],[4],⟨[3],[4]⟩⟩ := by decide +kernel

end JointDefense207
