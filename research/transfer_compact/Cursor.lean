import Clocked

namespace Cursor
open Origin Clocked

/- Forward dual of a traversal cut: de Bruijn offset in the actual
   newest-first store vs. forward topological id in the recipe. -/
def At (v : Nat) (s : Bank) :=
  ∀ j t x, s[j]? = some (t,x) → t.version = v ∧ t.site+j+1 = s.length

theorem cons {v : Nat} {s : Bank} (base : At v s) (t : Tag) (x : Int)
    (label : t.version = v ∧ t.site = s.length) : At v ((t,x)::s) := by
  intro i tag val read
  cases i with
  | zero =>
    have pair : (t,x) = (tag,val) := Option.some.inj read
    have eq : t = tag := congrArg Prod.fst pair
    subst tag
    exact ⟨label.1,by simp [label.2]⟩
  | succ i =>
    obtain ⟨ver,pos⟩ := base i tag val read
    exact ⟨ver,by rw [List.length_cons]; omega⟩

theorem traversal {f : Image} {x : Packet} {ns : List Node} {s t : Bank}
    (steps : Trace f x ns s t) (cut : At f.version s)
    (plan : valid f.version s.length ns = true) : At f.version t := by
  induction steps with
  | done => exact cut
  | @write n ns s t a b _ _ _ _ _ _ ih =>
    simp only [valid,Bool.and_eq_true] at plan
    have gate := plan.1
    simp only [issued,Bool.and_eq_true,decide_eq_true_eq] at gate
    exact ih (cons cut n.tag _ gate.1.1.1.1) plan.2

theorem registered {f : Image} (z : Input f) (i : Reg f) :
    ∃ t, (memory z)[i.val]? = some (t,front z i) ∧
      t.version = f.version ∧ t.site + i.val + 1 = f.code.length := by
  have ok : load f z.val f.code = some (memory z) :=
    (Option.some_get (show (load f z.val f.code).isSome = true from z.property)).symm
  obtain ⟨_,h,a,len⟩ := checked ok
  have cut := traversal a (by intro i tag val e; simp at e) h
  obtain ⟨t,read⟩ := (derived z).2.2 i
  obtain ⟨v,pos⟩ := cut _ _ _ read
  exact ⟨t,read,v,pos.trans len⟩

theorem noAlias {v : Nat} {s : Bank} (ok : At v s)
    {i j : Nat} {t : Tag} {a b : Int}
    (r : s[i]? = some (t,a)) (u : s[j]? = some (t,b)) : i = j ∧ a = b := by
  have x := (ok _ _ _ r).2
  have y := (ok _ _ _ u).2
  have p : i = j := by omega
  subst j
  exact ⟨rfl,congrArg Prod.snd (Option.some.inj (r.symm.trans u))⟩

end Cursor
