import FrontRates

namespace SlotTable
open ActionBank

abbrev Slots := Array (Option Event)

-- No occupied cell is overwritten. Array ownership follows the tail call.
def put (t : Slots) (e : Event) : Option Slots :=
  match t[e.serial]? with
  | none => none
  | some none => some (t.setIfInBounds e.serial (some e))
  | some (some u) => if u = e then some t else none

def fill (t : Slots) : List Event → Option Slots
  | [] => some t
  | e::es => match put t e with
    | none => none
    | some u => fill u es

-- 'seen' is only a proof index, never an array of earlier snapshots.
def Represents (n : Nat) (seen : List Event) (t : Slots) :=
  t.size = n ∧ ∀ i e, t[i]? = some (some e) ↔ e ∈ seen ∧ e.serial = i

theorem start (n : Nat) : Represents n [] (Array.replicate n none) := by
  refine ⟨by simp,fun i e => ?_⟩
  simp only [Array.getElem?_replicate]
  split <;> simp

private theorem inBounds (t : Slots) (i : Nat) (x : Option Event) (h : t[i]? = some x) :
    i < t.size := by
  cases Nat.lt_or_ge i t.size with
  | inl good => exact good
  | inr bad => rw [Array.getElem?_eq_none bad] at h; contradiction

theorem update (n : Nat) (seen : List Event) (t u : Slots) (e : Event)
    (r : Represents n seen t) (ok : put t e = some u) :
    Represents n (seen ++ [e]) u := by
  unfold put at ok
  split at ok
  · contradiction
  · next h =>
    have b := inBounds _ _ _ h
    injection ok with eq
    subst u
    refine ⟨by simpa using r.1,fun i x => ?_⟩
    rw [Array.getElem?_setIfInBounds,List.mem_append,List.mem_singleton]
    by_cases a : e.serial = i
    · subst i
      have missing : ¬(x ∈ seen ∧ x.serial = e.serial) :=
        fun hx => by have := (r.2 _ x).mpr hx; simp [h] at this
      rw [if_pos rfl,if_pos b]
      simp only [Option.some.injEq]
      grind
    · rw [if_neg a,r.2]
      grind
  · next v h =>
    split at ok
    · next same =>
      subst v
      injection ok with eq
      subst u
      have mem := ((r.2 _ _).mp h).1
      refine ⟨r.1,fun i x => ?_⟩
      rw [r.2,List.mem_append,List.mem_singleton]
      grind
    · contradiction

theorem extendsLog (n : Nat) (seen xs : List Event) (t u : Slots)
    (r : Represents n seen t) (ok : fill t xs = some u) :
    Represents n (seen ++ xs) u := by
  induction xs generalizing seen t with
  | nil => simpa [fill] using (show Represents n seen u from (Option.some.inj ok ▸ r))
  | cons e es ih =>
    cases h : put t e with
    | none => simp [fill,h] at ok
    | some v =>
      have z : fill v es = some u := by simpa [fill,h] using ok
      simpa using ih _ _ (update _ _ _ _ _ r h) z

private theorem progress (n : Nat) (seen xs : List Event) (t : Slots)
    (r : Represents n seen t)
    (consistent : WorkUnion.Clean Event.serial (seen ++ xs))
    (bound : ∀ x ∈ xs, x.serial < n) : ∃ u, fill t xs = some u := by
  induction xs generalizing seen t with
  | nil => exact ⟨t,rfl⟩
  | cons e es ih =>
    have good : e.serial < t.size := by rw [r.1]; exact bound e List.mem_cons_self
    have has : ∃ v, put t e = some v := by
      cases h : t[e.serial]? with
      | none => simp [good] at h
      | some z =>
        cases z with
        | none => simp [put,h]
        | some x =>
          have a := (r.2 _ _).mp h
          have eq := consistent x (List.mem_append_left _ a.1) e (by simp) a.2
          simp [put,h,eq]
    obtain ⟨v,h⟩ := has
    obtain ⟨u,ok⟩ := ih _ _ (update _ _ _ _ _ r h) (by simpa using consistent)
      (fun x m => bound x (.tail _ m))
    exact ⟨u,by simpa [fill,h] using ok⟩

theorem build (n : Nat) (xs : List Event) :
    (∃ u, fill (Array.replicate n none) xs = some u) ↔
    WorkUnion.Clean Event.serial xs ∧ ∀ e ∈ xs, e.serial < n := by
  constructor
  · rintro ⟨u,ok⟩
    have r : Represents n xs u := by simpa using extendsLog _ _ _ _ _ (start n) ok
    have get (e) (m : e ∈ xs) := (r.2 e.serial e).mpr ⟨m,rfl⟩
    constructor
    · intro x a y b eq
      have h := get x a
      rw [eq,get y b] at h
      exact (Option.some.inj (Option.some.inj h)).symm
    · intro x a
      rw [← r.1]
      exact inBounds _ _ _ (get x a)
  · rintro ⟨clean,b⟩
    exact progress n [] xs _ (start n) (by simpa using clean) b

-- Batch extension consumes the table only for an unchanged numbering
-- domain. No changed epoch or edited past is reused implicitly.
theorem segment (t : Slots) (xs ys : List Event) :
    fill t (xs ++ ys) = (fill t xs).bind (fun u => fill u ys) := by
  induction xs generalizing t with
  | nil => rfl
  | cons x xs ih =>
    cases h : put t x <;> simp [fill,h,ih]

end SlotTable
