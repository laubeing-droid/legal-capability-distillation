import Spine19
namespace StrictArray
open Spine19
theorem full (g : MultiDAG19) (x : Array Int) (y : Array Int) :
    evalMultiArrayChecked19 g x = some y ↔
    WellFormedDAG19 x.size g = true ∧ AllNodesInDomainBox19 g x.toList = true ∧
    y.toList = evalMulti19 g x.toList := by
  constructor
  · intro h
    obtain ⟨p,q,r⟩ := evalMultiArrayChecked19_sound h
    exact ⟨p,q,r.trans (evalMultiArray19_toList_eq g x)⟩
  · rintro ⟨p,q,r⟩
    have t := evalMultiArrayChecked19_toList_eq g x
    rw [wellFormedDAG_evalChecked_eq_some g x.toList p q,←r] at t
    cases e : evalMultiArrayChecked19 g x with
    | none => rw [e] at t;contradiction
    | some z =>
      rw [e] at t
      have hz : z.toList = y.toList := Option.some.inj t
      cases z;cases y;simp_all

theorem reject (g : MultiDAG19) (x : Array Int) :
    evalMultiArrayChecked19 g x = none ↔
    WellFormedDAG19 x.size g = false ∨ AllNodesInDomainBox19 g x.toList = false := by
  have r := full g x (evalMulti19 g x.toList).toArray
  simp only [and_true] at r
  cases e : evalMultiArrayChecked19 g x with
  | none => grind
  | some z => have := evalMultiArrayChecked19_sound e;grind

theorem embed (g : Graph18.Graph) (x : Array Int) (z : List Int)
    (hp : Graph18.play (Graph18.lower g) x.toList = some z) :
    let a := embedGraph18WithInputs x.size g
    (∃ y, evalMultiArrayChecked19 a x = some y ∧
      StackAligned19 x.size g.length z y.toList) ↔
      WellFormedDAG19 x.size a = true ∧ AllNodesInDomainBox19 a x.toList = true := by
  dsimp only
  constructor
  · rintro ⟨y,h,_⟩
    obtain ⟨l,r,_⟩ := (full _ _ _).mp h
    exact ⟨l,r⟩
  · rintro ⟨l,r⟩
    refine ⟨(evalMulti19 _ x.toList).toArray,(full _ _ _).mpr ⟨l,r,List.toList_toArray⟩,?_⟩
    rw [List.toList_toArray]
    exact evalMulti19_embedGraph18WithInputs _ _ _ hp
end StrictArray
