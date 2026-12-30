import Gate
import Heads

namespace Batch
open Gate
variable {J : Type}

abbrev Vec (J : Type) := List (J × Int)

def get [DecidableEq J] : Vec J → J → Int
  | [], _ => 0
  | (i,v)::s, j => if i = j then v else get s j

def freeze (js : List J) (x : J → Int) := js.map (fun j => (j,x j))

theorem index [DecidableEq J] (js : List J) (x : J → Int) (i : J) (h : i ∈ js) :
    get (freeze js x) i = x i := by
  induction js with
  | nil => contradiction
  | cons j js ih =>
    by_cases e : j = i
    · subst j
      simp [freeze,get]
    · have mem : i ∈ js := (List.mem_cons.mp h).resolve_left (Ne.symm e)
      change get ((j,x j)::freeze js x) i = _
      rw [get,if_neg e]
      exact ih mem

def write (w : Nat) (row : J → Expr) : List J → Option (Vec J × Nat)
  | [] => some ([],0)
  | j::js => do
    let p ← run w (row j)
    let q ← write w row js
    pure ((j,p.1)::q.1,p.2+q.2)

theorem parallel (w : Nat) (row : J → Expr) (js : List J) {p : Vec J × Nat}
    (ok : write w row js = some p) :
    p.1 = freeze js (fun i => value (row i)) ∧
    p.2 = (js.map (fun i => size (row i))).sum ∧
    ∀ i, i ∈ js → safe w (row i) := by
  induction js generalizing p with
  | nil =>
    have h : ([],0) = p := Option.some.inj ok
    subst p
    simp [freeze]
  | cons j js ih =>
    cases a : run w (row j) with
    | none => simp [write,a] at ok
    | some u =>
      cases b : write w row js with
      | none => simp [write,a,b] at ok
      | some v =>
        obtain ⟨eq,hs⟩ := measured _ _ a
        obtain ⟨co,steps,rest⟩ := ih b
        have hp : ((j,u.1)::v.1,u.2+v.2) = p := by simpa [write,a,b] using ok
        subst p
        refine ⟨by simp [eq,co,freeze],by simp [eq,steps],?_⟩
        intro i hi
        rcases List.mem_cons.mp hi with e|e
        · subst i
          exact hs
        · exact rest i e

theorem bound (w : Nat) (row : J → Expr) (js : List J) {p : Vec J × Nat}
    (ok : write w row js = some p) (k : Nat) (h : ∀ i, size (row i) ≤ k) :
    p.1.length = js.length ∧ p.2 ≤ js.length*k := by
  obtain ⟨a,b,ready⟩ := parallel w row js ok
  rw [a,b]
  refine ⟨by simp [freeze],?_⟩
  clear ok a b ready
  induction js with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
    have t := h j
    rw [Nat.add_comm (js.length*k)]
    exact Nat.add_le_add t ih

theorem retained [DecidableEq J] (js : List J) (v : J → Int) (i : J)
    (h : i ∈ js) (replacement : Int) :
    get ((i,replacement)::freeze js v) i = replacement ∧
      get (freeze js v) i = v i :=
  ⟨by simp [get],index js v i h⟩

end Batch
