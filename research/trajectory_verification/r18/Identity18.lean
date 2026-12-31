import Privacy16

namespace Identity18

-- Resolve an external record to its canonical entity first. Unknown
-- resolution is a hold. The view is fixed per entity, not per row.
def unique : List Nat → List Nat
  | [] => []
  | i::is =>
    let xs := unique is
    if i ∈ xs then xs else i::xs

private theorem canon (is : List Nat) :
    (unique is).Nodup ∧ ∀ i, i ∈ unique is ↔ i ∈ is := by
  induction is with
  | nil => simp [unique]
  | cons j js ih =>
    rw [unique]
    split
    · exact ⟨ih.1,by intro i; rw [ih.2,List.mem_cons]; grind⟩
    · exact ⟨List.nodup_cons.mpr ⟨by assumption,ih.1⟩,
        by intro i; simp only [List.mem_cons,ih.2]⟩

private theorem same (a b : List Nat) (da : a.Nodup) (db : b.Nodup)
    (mem : ∀ i, i ∈ a ↔ i ∈ b) : a.Perm b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => exact .nil
    | cons x xs => have := mem x; simp at this
  | cons x xs ih =>
    have h : x ∈ b := (mem x).mp (by simp)
    apply List.Perm.trans _ (List.perm_cons_erase h).symm
    apply List.Perm.cons
    obtain ⟨no,tail⟩ := List.nodup_cons.mp da
    apply ih _ tail (db.erase x)
    intro y
    rw [List.Nodup.mem_erase_iff db,← mem,List.mem_cons]
    grind

variable {O : Type} [DecidableEq O]

def support (ids : List Nat) (view : Nat → O) (t : Nat) :=
  Privacy16.people (unique ids) view t

theorem exactSupport (ids : List Nat) (view : Nat → O) (t : Nat) :
    (support ids view t).Nodup ∧
    ∀ i, i ∈ support ids view t ↔ i ∈ ids ∧ view i = view t := by
  constructor
  · exact (canon ids).1.sublist List.filter_sublist
  · intro i
    rw [support,Privacy16.supportIff,(canon ids).2 i]

theorem invariant (a b : List Nat) (view : Nat → O) (t : Nat)
    (sameRoster : ∀ i, i ∈ a ↔ i ∈ b) :
    (support a view t).Perm (support b view t) ∧
    (support a view t).length = (support b view t).length := by
  have p := exactSupport a view t
  have q := exactSupport b view t
  have h := same _ _ p.1 q.1 fun i => by rw [p.2,q.2,sameRoster]
  exact ⟨h,h.length_eq⟩

def count (rows : List (Option Nat)) (view : Nat → O) (t : Nat) : Option Nat := do
  let ids ← rows.mapM id
  if t ∈ ids then return (support ids view t).length else none

private theorem resolved (rows : List (Option Nat)) (ids : List Nat) :
    rows.mapM id = some ids ↔ rows = ids.map some := by
  induction rows generalizing ids with
  | nil => cases ids <;> simp
  | cons x xs ih =>
    cases x with
    | none => cases ids <;> simp
    | some i =>
      cases ids with
      | nil => cases e : xs.mapM id <;> simp [e]
      | cons j js =>
        cases e : xs.mapM id with
        | none =>
          have z : xs ≠ js.map some := fun h => by have := (ih js).mpr h; grind
          simp [e,z]
        | some ys =>
          have z := ih js
          simp [e] at z
          simp [e,← z]

theorem countIff (rows : List (Option Nat)) (view : Nat → O) (t n : Nat) :
    count rows view t = some n ↔ ∃ ids : List Nat, rows = ids.map some ∧ t ∈ ids ∧
      ∃ witnesses : List Nat, witnesses.Nodup ∧ witnesses.length = n ∧
        ∀ i, i ∈ witnesses ↔ i ∈ ids ∧ view i = view t := by
  constructor
  · intro h
    cases e : rows.mapM id with
    | none => simp [count,e] at h
    | some ids =>
      by_cases yes : t ∈ ids
      · have a := exactSupport ids view t
        exact ⟨ids,(resolved _ _).mp e,yes,support ids view t,a.1,by
          simpa [count,e,yes] using h,a.2⟩
      · simp [count,e,yes] at h
  · rintro ⟨ids,h,ht,w,d,size,prop⟩
    have a := exactSupport ids view t
    have p := same _ _ a.1 d (fun i => (a.2 i).trans (prop i).symm)
    have e := (resolved _ _).mpr h
    simp [count,e,ht,p.length_eq,size]

theorem linkage (ids : List Nat) (v : Nat → O) (z : Nat → Nat) (t : Nat) :
    (support ids (fun i => (v i,z i)) t).length ≤ (support ids v t).length :=
  (Privacy16.linkage (unique ids) v z t).2

-- Many distinct identities do not imply uncertainty about a sensitive
-- attribute. The adversary learns the parity bit from this release.
theorem homogeneous (ids : List Nat) (t : Nat) :
    ∀ i ∈ support ids (fun j => j%2) t, i%2 = t%2 :=
  fun i hi => ((exactSupport ids (fun j => j%2) t).2 i |>.mp hi).2

theorem aliases :
    let v := fun i : Nat => i%2
    count [some 2,some 2,some 2] v 2 = some 1 ∧
    count [some 2,some 4,some 6,some 3] v 2 = some 3 ∧
    count [some 2,none] v 2 = none ∧ count [some 4] v 2 = none ∧
    count [some 2,some 4,some 6,some 3] (fun i => (v i,i/2)) 2 = some 1 := by
  decide +kernel

end Identity18
