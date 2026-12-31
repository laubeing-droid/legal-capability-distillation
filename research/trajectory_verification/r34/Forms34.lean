import Identify34
import Scale34

namespace Forms34
open Inverse34

-- Schema order is (M,5D,5p1,5p2). M is read as the scaled cap.
abbrev T := Expr .fifthOfMinor 4
abbrev F := List (Frame .fifthOfMinor 4)
abbrev Pair := Route .fifthOfMinor 4

def row (m d p q : Int) : Row 4 := fun i =>
  match i.val with
  | 0 => m
  | 1 => 5*d
  | 2 => 5*p
  | _ => 5*q

def c : T := .bin .cap (.read 1) (.read 0)
def e : T := .bin .sub (.read 1) c
def front : T := .bin .sub (.bin .add c c) (.read 2)
def surplus : T := .bin .sub e (.read 3)

def left : F := [(.add,.bin .floor (.fixed 0) surplus),(.floor,.fixed 0)]
def pool : F := [(.floor,.fixed 0),(.add,surplus)]
def alternatives : List Pair := [(front,left),(front,pool)]

theorem denotation (m d p q : Int) :
    (Identify34.value (front,left) (row m d p q),
     Identify34.value (front,pool) (row m d p q)) = Scale34.results m d p q := by
  let c5 := Scale34.cap5 m d
  let e5 := Scale34.extra5 m d
  change (max 0 (e5-5*q) + max 0 (c5+c5-5*p),
    max 0 (e5-5*q+(c5+c5-5*p))) =
    (Scale34.separate c5 e5 (5*p) (5*q), Scale34.pooled c5 e5 (5*p) (5*q))
  simp only [Scale34.separate,Scale34.pooled,Prod.mk.injEq]
  omega

-- The supplied rows and responses are external. The resulting expression
-- depends on them. No constants representing predicted amounts occur in it.
def infer (rs : List (Anchor 4)) (asks : List (Row 4)) (reply : Row 4 → Option Int) :=
  Identify34.identify [front] [left,pool] alternatives rs asks reply

theorem separated (m d p q : Int)
    (low : 5*p < 2*Scale34.cap5 m d) (high : Scale34.extra5 m d < 5*q)
    (rs : List (Anchor 4)) (reply : Row 4 → Option Int) (target : Pair)
    (library : target ∈ alternatives)
    (anchors : ∀ a ∈ rs, Identify34.value target a.1 = a.2)
    (obs : reply (row m d p q) = some (Identify34.value target (row m d p q))) :
    let out := infer rs [row m d p q] reply
    out.1 = some target ∧ out.2.1.length ≤ 1 ∧ out.2.2 = 2 * rs.length := by
  have neq : Identify34.value (front,left) (row m d p q) ≠
      Identify34.value (front,pool) (row m d p q) := by
    have h := denotation m d p q
    unfold Scale34.results at h
    obtain ⟨l,r⟩ := Prod.mk.inj h
    rw [l,r]
    have pos := (Scale34.distinguish _ _ _ _ low high).2
    omega
  have sep : (routes [front] [left,pool] alternatives).Pairwise
      (fun a b => ∃ x ∈ [row m d p q], Identify34.value a x ≠ Identify34.value b x) := by
    change alternatives.Pairwise _
    simp only [alternatives,List.pairwise_cons,List.mem_singleton]
    exact ⟨fun _ eq => ⟨_,rfl,eq.symm ▸ neq⟩,fun _ h => False.elim (List.not_mem_nil h),.nil⟩
  have mem : target.1 ∈ [front] ∧ target.2 ∈ [left,pool] := by
    simp [alternatives] at library
    rcases library with rfl|rfl <;> simp
  have main := Identify34.recovered [front] [left,pool] alternatives rs [row m d p q] reply
    target mem.1 mem.2 library anchors (fun x hx => by rw [List.eq_of_mem_singleton hx]; exact obs) sep
  have le : (scan rs alternatives).1.length ≤ alternatives.length := by
    have aux : ∀ ps : List Pair, (scan rs ps).1.length ≤ ps.length := by
      intro ps
      induction ps with
      | nil => exact Nat.le_refl _
      | cons a ps ih =>
        simp only [scan,List.length_cons]
        split
        · exact Nat.succ_le_succ ih
        · exact Nat.le_succ_of_le ih
    exact aux alternatives
  have hle : (scan rs alternatives).1.length - 1 ≤ 1 := by
    change (scan rs alternatives).1.length ≤ 2 at le
    omega
  exact ⟨main.1, Nat.le_trans main.2.1 hle, main.2.2.2⟩

-- Synthetic test inputs only. A mismatched, absent or nondistinguishing
-- receipt must not select a route in the two-candidate test.
def sample := row 100 25 3 7
def base : List (Anchor 4) := [(row 100 25 3 3, 5*39)]
def observe (y : Option Int) := infer base [sample] (fun _ => y)

theorem responseTest :
    scan base alternatives = (alternatives,2) ∧
    (observe (some (5*37))).1 = some (front,left) ∧
    (observe (some (5*35))).1 = some (front,pool) ∧
    (observe (some 37)).1 = none ∧ (observe none).1 = none ∧
    (infer base [row 100 25 3 3] (fun _ => some (5*39))).1 = none := by
  decide +kernel

end Forms34
