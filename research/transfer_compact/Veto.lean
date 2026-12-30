import Clocked

namespace Veto
open Clocked Origin

-- Original differential injection before binding the source.
theorem splitAttack (F G R : Int) (bound : -R ≤ F-G ∧ F-G ≤ R) :
    G+(F-G) = F ∧ G+(2*R+1)*Delta.nearest (2*R+1) (F-G) = G := by
  have z : Delta.nearest (2*R+1) (F-G) = 0 := by
    unfold Delta.nearest
    exact (Binary.recover (2*R+1) (F-G+(2*R+1)/2) 0 (F-G+(2*R+1)/2) (by omega)
      (by rw [Int.mul_zero,Int.zero_add]) (by omega) (by omega)).symm
  rw [z,Int.mul_zero]
  omega

theorem member {n : Node} {ns : List Node} {v d : Nat}
    (ok : valid v d ns = true) (h : n ∈ ns) : ∃ k, issued v k n = true := by
  induction ns generalizing d with
  | nil => simp at h
  | cons m l ih =>
    simp only [valid,Bool.and_eq_true] at ok
    rcases List.mem_cons.mp h with e | r
    · subst m
      exact ⟨d,ok.1⟩
    · exact ih ok.2 r

theorem reject (f : Image) (x : Packet) (ns : List Node)
    (fraud : ns ≠ f.code ∨ ∃ n ∈ ns, n.left = .answer ∨ n.left = .table ∨
      n.left = .rerun ∨ n.left = .future) : load f x ns = none := by
  cases k : load f x ns with
  | none => rfl
  | some s =>
    obtain ⟨eq,test,_⟩ := checked k
    obtain ⟨n,m,bad⟩ := fraud.resolve_left (fun ne => ne eq)
    obtain ⟨d,t⟩ := member test m
    rw [blockAnswer n _ _ bad] at t
    contradiction

-- Even an alternative full trace cannot assign a different pair of
-- activations via the checked loader if the image and packet are fixed.
theorem determined {f : Image} (z : Input f) (ns : List Node) (s : Bank)
    (check : load f z.val ns = some s) :
    ns = f.code ∧ s = memory z := by
  have e := (checked check).1
  rw [e] at check
  exact ⟨e,Option.some.inj (check.symm.trans (Option.some_get (show (load f z.val f.code).isSome = true from z.property)).symm)⟩

end Veto
