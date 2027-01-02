import RuleQueueJoin

namespace DirectAddresses
open RuleGate28
variable {p r : Nat}

def offset : Node p r → Nat
  | .hard q => q.val
  | .soft q => p+q.val
  | .backed q => 2*p+q.val
  | .pass q => 3*p+q.val
  | .strictBody i => 4*p+i.val
  | .body i => 4*p+r+i.val
  | .shield i => 4*p+2*r+i.val

theorem offset_bound (u : Node p r) : offset u < 4*p+3*r := by
  cases u <;> simp only [offset] <;> rename_i i <;> have h := i.isLt <;> omega

def direct (z : Pin p r) : Addr p r :=
  ⟨offset z.1 + if z.2 then 0 else 4*p+3*r, by
    rw [size]
    have h := offset_bound z.1
    cases z.2 <;> simp <;> omega⟩

theorem finRange_at (i : Fin n) : (List.finRange n)[i.val]? = some i := by
  rw [List.getElem?_eq_getElem (by simpa using i.isLt),List.getElem_finRange]
  rfl

theorem node_at_offset (u : Node p r) : (nodes p r)[offset u]? = some u := by
  cases u with
  | hard i =>
      have hi := i.isLt
      simp only [nodes,offset,List.append_assoc,List.getElem?_append,List.length_map,List.length_finRange,List.getElem?_map]
      rw [if_pos (by omega)]
      rw [finRange_at]
      rfl
  | soft i =>
      have hi := i.isLt
      simp only [nodes,offset,List.append_assoc,List.getElem?_append,List.length_map,List.length_finRange,List.getElem?_map]
      rw [if_neg (by omega)]
      rw [if_pos (by omega)]
      rw [show (p+i.val) - p = i.val by omega]
      rw [finRange_at]
      rfl
  | backed i =>
      have hi := i.isLt
      simp only [nodes,offset,List.append_assoc,List.getElem?_append,List.length_map,List.length_finRange,List.getElem?_map]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [if_pos (by omega)]
      rw [show ((2*p+i.val) - p) - p = i.val by omega]
      rw [finRange_at]
      rfl
  | pass i =>
      have hi := i.isLt
      simp only [nodes,offset,List.append_assoc,List.getElem?_append,List.length_map,List.length_finRange,List.getElem?_map]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [if_pos (by omega)]
      rw [show (((3*p+i.val) - p) - p) - p = i.val by omega]
      rw [finRange_at]
      rfl
  | strictBody i =>
      have hi := i.isLt
      simp only [nodes,offset,List.append_assoc,List.getElem?_append,List.length_map,List.length_finRange,List.getElem?_map]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [if_pos (by omega)]
      rw [show ((((4*p+i.val) - p) - p) - p) - p = i.val by omega]
      rw [finRange_at]
      rfl
  | body i =>
      have hi := i.isLt
      simp only [nodes,offset,List.append_assoc,List.getElem?_append,List.length_map,List.length_finRange,List.getElem?_map]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [if_pos (by omega)]
      rw [show (((((4*p+r+i.val) - p) - p) - p) - p) - r = i.val by omega]
      rw [finRange_at]
      rfl
  | shield i =>
      have hi := i.isLt
      simp only [nodes,offset,List.append_assoc,List.getElem?_append,List.length_map,List.length_finRange,List.getElem?_map]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [if_neg (by omega)]
      rw [show ((((((4*p+2*r+i.val) - p) - p) - p) - p) - r) - r = i.val by omega]
      rw [finRange_at]
      rfl

theorem nodes_length (p r : Nat) : (nodes p r).length = 4*p+3*r := by
  simp [nodes]
  omega

theorem direct_read (z : Pin p r) : readPin (direct z) = z := by
  rcases z with ⟨u,d⟩
  have ho := offset_bound u
  have hh := node_at_offset u
  apply Option.some.inj
  change some (pins p r)[(direct (u,d)).val] = some (u,d)
  rw [← List.getElem?_eq_getElem]
  cases d with
  | true =>
      simp only [direct,if_true,Nat.add_zero,pins,List.getElem?_append,List.length_map,nodes_length,List.getElem?_map]
      rw [if_pos ho,hh]; rfl
  | false =>
      simp only [direct,Bool.false_eq_true,if_false,pins,List.getElem?_append,List.length_map,nodes_length,List.getElem?_map]
      rw [if_neg (by omega)]
      rw [show offset u+(4*p+3*r)-(4*p+3*r) = offset u by omega,hh]; rfl

theorem nodup_map_inj (f : α → β) (h : ∀ {a b}, f a = f b → a = b)
    (xs : List α) (hx : xs.Nodup) : (xs.map f).Nodup := by
  induction xs with
  | nil => simp
  | cons a as ih =>
      rw [List.nodup_cons] at hx
      simp only [List.map_cons,List.nodup_cons]
      refine ⟨?_,ih hx.2⟩
      intro hm
      obtain ⟨b,hb,he⟩ := List.mem_map.mp hm
      exact hx.1 (h he ▸ hb)

theorem nodes_nodup (p r : Nat) : (nodes p r).Nodup := by
  have hp : (List.finRange p).Nodup := by simp [List.Nodup,List.pairwise_iff_getElem]; grind
  have hr : (List.finRange r).Nodup := by simp [List.Nodup,List.pairwise_iff_getElem]; grind
  have h1 := nodup_map_inj (@Node.hard p r) (by simp) _ hp
  have h2 := nodup_map_inj (@Node.soft p r) (by simp) _ hp
  have h3 := nodup_map_inj (@Node.backed p r) (by simp) _ hp
  have h4 := nodup_map_inj (@Node.pass p r) (by simp) _ hp
  have h5 := nodup_map_inj (@Node.strictBody p r) (by simp) _ hr
  have h6 := nodup_map_inj (@Node.body p r) (by simp) _ hr
  have h7 := nodup_map_inj (@Node.shield p r) (by simp) _ hr
  simp [nodes,List.nodup_append,h1,h2,h3,h4,h5,h6,h7,List.mem_map]
  grind

theorem pins_nodup (p r : Nat) : (pins p r).Nodup := by
  have hn := nodes_nodup p r
  have h1 := nodup_map_inj (fun u : Node p r => (u,true)) (by simp) _ hn
  have h2 := nodup_map_inj (fun u : Node p r => (u,false)) (by simp) _ hn
  simp [pins,List.nodup_append,h1,h2,List.mem_map]

theorem direct_reference (z : Pin p r) : direct z = addr z := by
  apply Fin.ext
  by_cases hh : (direct z).val = (addr z).val
  · exact hh
  · exfalso
    have hp := pins_nodup p r
    have hnd := List.pairwise_iff_getElem.mp hp
    have he : readPin (direct z) = readPin (addr z) := (direct_read z).trans (back z).symm
    rcases Nat.lt_or_gt_of_ne hh with h|h
    · exact hnd _ _ (direct z).isLt (addr z).isLt h he
    · exact hnd _ _ (addr z).isLt (direct z).isLt h he.symm

end DirectAddresses
