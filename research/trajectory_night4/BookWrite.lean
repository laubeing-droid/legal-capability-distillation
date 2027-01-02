import FieldWitness
namespace BookWrite
open FieldWitness RightsSlices
variable {m n : Nat}

def remove (r : Row) := if target r then {r with block := false} else r

theorem canonical (r s : Row) : localGate r s = true ↔ s = remove r := by
  constructor
  · intro e
    simp only [localGate,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at e
    obtain ⟨⟨⟨⟨⟨⟨⟨a, _⟩,c⟩,u⟩,o⟩,p⟩,f⟩,b⟩ := e
    cases t : target r
    · simp only [remove,t,Bool.false_eq_true,↓reduceIte]
      exact c.resolve_left (by simp [t])
    · have h := a.resolve_left (by simp [t])
      simp only [target,Bool.and_eq_true,beq_iff_eq] at t
      have z : s.block = false := by simp [target,p,u,t] at h;exact h
      cases r;cases s
      simp_all [remove,target]
  · rintro rfl
    cases r with
    | mk f a b l w p =>
      cases a <;> cases b <;> cases p <;> simp [remove,target,localGate]

-- Each index is an independently writable permission/obstacle pair.
abbrev Book (n m : Nat) := Fin n → Fin m → Row

def edit (r : Book n m) (j : Fin m) (f : Row → Row) : Book n m :=
  fun i k => if k = j then f (r i k) else r i k

def accept (r s : Book n m) (j : Fin m) :=
  decide (∀ i k, if k = j then localGate (r i k) (s i k) = true else s i k = r i k)

theorem sole (r s : Book n m) (j : Fin m) :
    accept r s j = true ↔ s = edit r j remove := by
  simp only [accept,decide_eq_true_eq,funext_iff]
  apply forall_congr';intro i
  apply forall_congr';intro k
  by_cases h : k = j <;> simp [h,edit,canonical]

def column (r : Book n m) (j : Fin m) := (List.finRange n).map fun i => r i j

theorem sameScreen (r : Book n m) (j : Fin m) (ks : List Nat) :
    accept r (edit r j (patch ks)) j = screen (column r j) ks := by
  apply Bool.eq_iff_iff.mpr
  simp only [accept,decide_eq_true_eq,screen,column,List.all_eq_true,List.mem_map,
    List.mem_finRange,true_and]
  constructor
  · rintro h _ ⟨i,rfl⟩
    simpa [edit] using h i j
  · intro h i k
    by_cases e : k = j
    · simpa [edit,e] using h _ ⟨i,rfl⟩
    · simp [edit,e]

theorem noCascade (r s : Book n m) (j : Fin m) (ok : accept r s j = true)
    (i : Fin n) (k : Fin m) :
    (k ≠ j ∨ (r i k).priority ≠ .competing ∨ target (r i k) = false → s i k = r i k) ∧
    (target (s i k) = true → k ≠ j ∧ target (r i k) = true) := by
  rw [(sole _ _ _).mp ok]
  by_cases e : k = j
  · subst k
    cases t : target (r i j)
    · simp [edit,remove,t]
    · have p : (r i j).priority = .competing := by simpa [target] using
          (show ((r i j).priority == .competing) = true from (Bool.and_eq_true _ _).mp t |>.2)
      simp only [edit,remove,t,↓reduceIte]
      simp [target,p] at *
  · simp [edit,e]

-- Overwriting a second cell is observable even if it has the very same content.
def twin : Book 1 2 := fun _ _ => worker

theorem aliasRefused :
    accept twin (edit twin 0 (patch [1])) 0 = true ∧
    accept twin (fun _ _ => patch [1] worker) 0 = false ∧
    accept twin (fun _ k => if k = 0 then {patch [1] worker with priority := .first} else worker) 0 = false := by
  decide +kernel
end BookWrite
