import SlotTable

namespace SlotOrder
open SlotTable ActionBank

-- Iterate over the fixed address domain, refusing holes before emission.
def collect (t : Slots) : Option (List Event) :=
  let cells := t.toList
  if cells.all Option.isSome then some (cells.filterMap id) else none

-- Consume the two lists in order, without constructing their concatenation.
def close (n : Nat) (a b : List Event) : Option (List Event) := do
  if n ≤ a.length + b.length then
    let t ← fill (Array.replicate n none) a
    let u ← fill t b
    collect u
  else none

private theorem dense (es : List (Option Event)) (h : es.all Option.isSome = true) :
    (es.filterMap id).map some = es := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    cases e <;> simp at h
    simp [ih (List.all_eq_true.mpr h)]

theorem readout (t : Slots) (xs : List Event) :
    collect t = some xs ↔ t.toList = xs.map some := by
  constructor
  · simp only [collect]
    split
    · next ok =>
      intro eq
      rw [← Option.some.inj eq,dense _ ok]
    · simp
  · intro eq
    have full : (xs.map some).all Option.isSome = true := by simp
    simp only [collect,eq,full,if_true,List.filterMap_map,Function.id_comp,List.filterMap_some]

theorem capacity (n : Nat) (a b out : List Event) (ok : EventOrder.close n a b = some out) :
    n ≤ a.length + b.length := by
  have cov := ((EventOrder.criterion _ _ _).mp ⟨out,ok⟩).2
  obtain ⟨ys,h⟩ := (WorkUnion.criterion Event.serial a b).mpr
    ((EventOrder.criterion _ _ _).mp ⟨out,ok⟩).1
  obtain ⟨_,s,m,nd,_⟩ := WorkUnion.accounts _ Event.serial _ _ _ h
  have perm : (ys.map Event.serial).Perm (List.range n) := by
    rw [List.perm_iff_count]
    intro i
    rw [nd.count,List.nodup_range.count]
    have same : i ∈ ys.map Event.serial ↔ i ∈ List.range n := by
      simp only [List.mem_range,cov i,List.mem_map,m]
    simp only [same]
  have z := s.length_le
  have k := perm.length_eq
  simp only [List.length_map,List.length_range,List.length_append] at k z
  omega

theorem accepts (n : Nat) (a b out : List Event) (ok : EventOrder.close n a b = some out) :
    close n a b = some out := by
  obtain ⟨clean,cover⟩ := (EventOrder.criterion _ _ _).mp ⟨out,ok⟩
  have bound (e : Event) (m : e ∈ a ++ b) : e.serial < n :=
    (cover _).mpr ⟨_,List.mem_append.mp m,rfl⟩
  obtain ⟨t,h⟩ := (build n (a++b)).mpr ⟨clean,bound⟩
  have r : Represents n (a++b) t := by
    simpa using extendsLog _ _ _ _ _ (start n) h
  obtain ⟨seq,_,mem,_⟩ := EventOrder.ledger _ _ _ _ ok Event.overhead
  have answer : collect t = some out := by
    rw [readout]
    have len : out.length = n := by simpa using congrArg List.length seq
    apply List.ext_getElem
    · simp [r.1,len]
    intro i l z
    have li : i < out.length := by simpa using z
    have atI : out[i].serial = i := by
      have u := congrArg (fun x : List Nat => x[i]?) seq
      simpa [List.getElem?_map,List.getElem?_eq_getElem li,
        List.getElem?_range (show i < n by omega)] using u
    have present := (r.2 i out[i]).mpr
      ⟨List.mem_append.mpr ((mem _).mp (List.getElem_mem li)),atI⟩
    rw [← Array.getElem?_toList,List.getElem?_eq_getElem l] at present
    rw [List.getElem_map,Option.some.inj present]
  rw [segment] at h
  unfold close
  rw [if_pos (capacity n a b out ok)]
  cases e : fill (Array.replicate n none) a with
  | none => simp [e] at h
  | some s =>
    have q : fill s b = some t := by simpa [e] using h
    simp [q,answer]

theorem sound (n : Nat) (a b out : List Event) (ok : close n a b = some out) :
    ∃ xs, EventOrder.close n a b = some xs := by
  have full : ∃ u, fill (Array.replicate n none) (a++b) = some u ∧ collect u = some out := by
    simp only [close] at ok
    split at ok
    · rw [segment]
      cases t : fill (Array.replicate n none) a with
      | none => simp [t] at ok
      | some v =>
        cases r : fill v b with
        | none => simp [t,r] at ok
        | some u => exact ⟨u,by simp [r],by simpa [t,r] using ok⟩
    · contradiction
  obtain ⟨t,h,v⟩ := full
  have r : Represents n (a++b) t := by
    simpa using extendsLog _ _ _ _ _ (start n) h
  obtain ⟨clean,bound⟩ := (build _ _).mp ⟨_,h⟩
  refine (EventOrder.criterion n a b).mpr ⟨clean,fun i => ⟨?_,?_⟩⟩
  · intro hi
    have table := (readout t out).mp v
    have z := congrArg List.length table
    simp only [Array.length_toList,List.length_map,r.1] at z
    have lt : i < out.length := by omega
    have hit : t[i]? = some (some out[i]) := by
      rw [← Array.getElem?_toList,table,List.getElem?_map,List.getElem?_eq_getElem lt]
      rfl
    have u := (r.2 i _).mp hit
    exact ⟨_,List.mem_append.mp u.1,u.2⟩
  · rintro ⟨e,m,rfl⟩
    exact bound e (List.mem_append.mpr m)

theorem equivalent (n : Nat) (a b : List Event) :
    close n a b = EventOrder.close n a b := by
  cases e : EventOrder.close n a b with
  | some out => exact accepts _ _ _ _ e
  | none =>
    cases h : close n a b with
    | none => rfl
    | some out =>
      obtain ⟨ys,c⟩ := sound _ _ _ _ h
      rw [e] at c
      contradiction

end SlotOrder
