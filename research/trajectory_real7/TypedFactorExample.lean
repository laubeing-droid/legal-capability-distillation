import TypedFactor
import Mathlib.Tactic.FinCases
open scoped BigOperators
namespace TypedFactorExample
open TypedFactor

def D (i : Fin 3) := Fin (i.val+2)

instance (i : Fin 3) : Fintype (D i) := inferInstanceAs (Fintype (Fin (i.val+2)))

def gate : Gate D (2:Fin 3) where
  ports := [0,1,0]
  topo := by intro k; fin_cases k <;> decide
  op := fun x=>⟨((x ⟨0,by decide⟩).val+(x ⟨1,by decide⟩).val+(x ⟨2,by decide⟩).val)%4,by omega⟩

theorem distinct_mixed_card : (localTable D gate).card=6 := by
  rw [local_card]
  have he := Finset.prod_coe_sort (parents D gate) (fun p=>Fintype.card (D p))
  rw [he]
  have h : parents D gate = ({0,1}:Finset (Fin 3)) := by decide
  rw [h]
  simp [D,Finset.prod_insert]

theorem repeated_mixed_port (r : Row D gate) :
    HEq (orderedPorts D gate r ⟨0,by decide⟩) (orderedPorts D gate r ⟨2,by decide⟩) :=
  repeated_ports_shared D gate r _ _ (by decide)

end TypedFactorExample
