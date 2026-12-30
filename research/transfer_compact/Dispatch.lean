import Shadow
import Requests

namespace Dispatch
open Clocked Bridge
variable {I : Type} [DecidableEq I]

def find (i : I) : List (I × Surface.Model) → Option Surface.Model
  | [] => none
  | (k,x)::rest => if k = i then some x else find i rest

private theorem lookup (g : I → Surface.Model) (l : List I) (i : I) (mem : i ∈ l) :
    find i (l.map (fun j => (j,g j))) = some (g i) := by
  induction l with
  | nil => simp at mem
  | cons j l ih =>
    rw [List.map_cons,find]
    split
    · next e => rw [e]
    · next ne => exact ih ((List.mem_cons.mp mem).resolve_left (Ne.symm ne))

-- Install only if every declared model actually has a row.
def run (rows : List (I × Surface.Model)) (heads : List I) (t : Nat) (menu : List I) :=
  if heads.all (fun i => (find i rows).isSome) then
    some (Shadow.chooseAt (fun i => (find i rows).getD ⟨0,0,[]⟩) t menu)
  else none

variable {f : Origin.Image} {J : Type} [DecidableEq J]
variable (d : Rig f J) (a : Slice f)

def image := Surface.book (Surface.replaceSample a.c (Requests.recall a))

theorem fromReads {B : Int} (v : Requests.Verified d a B)
    (auth : Surface.Auth a.c (response d a)) (t : Nat) (menu : List (Reg f)) :
    run (image a) a.c.heads t menu =
      some (Shadow.chooseAt (Surface.extract a.c) t menu) := by
  have h (i : Reg f) : find i (image a) = some (Surface.extract a.c i) := by
    rw [v.2.2 i]
    exact lookup (Surface.extract (Surface.replaceSample a.c (Requests.recall a)))
      a.c.heads i (auth.heads i)
  have present : a.c.heads.all (fun i => (find i (image a)).isSome) = true := by
    apply List.all_eq_true.mpr
    intro i _
    rw [h]
    rfl
  have same : (fun i => (find i (image a)).getD (⟨0,0,[]⟩ : Surface.Model)) =
      Surface.extract a.c := by
    funext i
    rw [h]
    rfl
  rw [run,if_pos present,same]

end Dispatch
