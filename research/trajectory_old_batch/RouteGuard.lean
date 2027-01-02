import Std

namespace RouteGuard

abbrev Entry := Nat
abbrev Role := Nat
abbrev Op := Nat
abbrev Perm := Nat

/-- Direct operation routes of one entry. -/
def directOps : List (Entry × Op) → Entry → List Op
  | [], _ => []
  | (e0, o) :: rest, e =>
      if e0 = e then o :: directOps rest e else directOps rest e

/-- One-step alias targets of one entry. -/
def aliasNexts : List (Entry × Entry) → Entry → List Entry
  | [], _ => []
  | (a, b) :: rest, e =>
      if a = e then b :: aliasNexts rest e else aliasNexts rest e

def flatMapOps (f : Entry → List Op) : List Entry → List Op
  | [] => []
  | e :: es => f e ++ flatMapOps f es

/-- Operations reachable from an entry within at most the given number of
steps. A direct route costs one step; each alias hop costs one additional step. -/
def reachOps (routes : List (Entry × Op)) (aliases : List (Entry × Entry)) :
    Nat → Entry → List Op
  | 0, _ => []
  | k + 1, e =>
      directOps routes e ++
        flatMapOps (fun e' => reachOps routes aliases k e') (aliasNexts aliases e)

/-- Semantic reachability within a step bound. -/
inductive ReachWithin
    (routes : List (Entry × Op)) (aliases : List (Entry × Entry)) :
    Nat → Entry → Op → Prop
  | direct {k : Nat} {e : Entry} {o : Op} :
      (e, o) ∈ routes → ReachWithin routes aliases (k + 1) e o
  | via {k : Nat} {e e' : Entry} {o : Op} :
      (e, e') ∈ aliases →
      ReachWithin routes aliases k e' o →
      ReachWithin routes aliases (k + 1) e o

theorem mem_directOps (routes : List (Entry × Op)) (e : Entry) (o : Op) :
    o ∈ directOps routes e ↔ (e, o) ∈ routes := by
  induction routes with
  | nil => simp [directOps]
  | cons head rest ih =>
      rcases head with ⟨e0, o0⟩
      by_cases h : e0 = e
      · cases h
        simp [directOps, ih]
      · have h' : e ≠ e0 := by
          intro he
          exact h he.symm
        simp [directOps, h, h', ih]

theorem mem_aliasNexts (aliases : List (Entry × Entry)) (e e' : Entry) :
    e' ∈ aliasNexts aliases e ↔ (e, e') ∈ aliases := by
  induction aliases with
  | nil => simp [aliasNexts]
  | cons head rest ih =>
      rcases head with ⟨a, b⟩
      by_cases h : a = e
      · cases h
        simp [aliasNexts, ih]
      · have h' : e ≠ a := by
          intro he
          exact h he.symm
        simp [aliasNexts, h, h', ih]

theorem mem_flatMapOps (f : Entry → List Op) (xs : List Entry) (o : Op) :
    o ∈ flatMapOps f xs ↔ ∃ e, e ∈ xs ∧ o ∈ f e := by
  induction xs with
  | nil => simp [flatMapOps]
  | cons x rest ih =>
      change o ∈ f x ++ flatMapOps f rest ↔ ∃ e, e ∈ x :: rest ∧ o ∈ f e
      rw [List.mem_append, ih]
      simp only [List.mem_cons]
      constructor
      · intro h
        cases h with
        | inl hx => exact ⟨x, Or.inl rfl, hx⟩
        | inr hrest =>
            rcases hrest with ⟨e, he, ho⟩
            exact ⟨e, Or.inr he, ho⟩
      · intro h
        rcases h with ⟨e, he, ho⟩
        cases he with
        | inl heq =>
            cases heq
            exact Or.inl ho
        | inr hmem =>
            exact Or.inr ⟨e, hmem, ho⟩

theorem mem_reachOps (routes : List (Entry × Op))
    (aliases : List (Entry × Entry)) (k : Nat) (e : Entry) (o : Op) :
    o ∈ reachOps routes aliases k e ↔ ReachWithin routes aliases k e o := by
  induction k generalizing e with
  | zero =>
      constructor
      · intro h
        have hfalse : False := by simp [reachOps] at h
        exact hfalse.elim
      · intro h
        cases h
  | succ k ih =>
      change o ∈ directOps routes e ++
          flatMapOps (fun e' => reachOps routes aliases k e') (aliasNexts aliases e) ↔
        ReachWithin routes aliases (k + 1) e o
      rw [List.mem_append, mem_flatMapOps]
      constructor
      · intro h
        cases h with
        | inl hd =>
            exact ReachWithin.direct ((mem_directOps routes e o).mp hd)
        | inr hm =>
            rcases hm with ⟨e', he', ho'⟩
            exact ReachWithin.via ((mem_aliasNexts aliases e e').mp he')
              ((ih e').mp ho')
      · intro h
        cases h with
        | direct hd =>
            exact Or.inl ((mem_directOps routes e o).mpr hd)
        | via ha hr =>
            exact Or.inr ⟨_,
              (mem_aliasNexts aliases e _).mpr ha,
              (ih _).mpr hr⟩

/-- First registered permission requirement of an operation. -/
def lookupPerm : List (Op × Perm) → Op → Option Perm
  | [], _ => none
  | (op, p) :: rest, o =>
      if op = o then some p else lookupPerm rest o

def rolePermits (rolePerms : List (Role × Perm)) (r : Role) (p : Perm) : Bool :=
  decide ((r, p) ∈ rolePerms)

/-- An operation is authorized for a role exactly when the operation is
registered and the role has its required permission. -/
def authorized (opReq : List (Op × Perm))
    (rolePerms : List (Role × Perm)) (r : Role) (o : Op) : Bool :=
  match lookupPerm opReq o with
  | none => false
  | some p => rolePermits rolePerms r p

theorem authorized_true_iff (opReq : List (Op × Perm))
    (rolePerms : List (Role × Perm)) (r : Role) (o : Op) :
    authorized opReq rolePerms r o = true ↔
      ∃ p, lookupPerm opReq o = some p ∧ (r, p) ∈ rolePerms := by
  unfold authorized
  cases h : lookupPerm opReq o with
  | none => simp
  | some p => simp [rolePermits]

theorem unregistered_rejected (opReq : List (Op × Perm))
    (rolePerms : List (Role × Perm)) (r : Role) (o : Op)
    (h : lookupPerm opReq o = none) :
    authorized opReq rolePerms r o = false := by
  simp [authorized, h]

/-- First unauthorized operation in a list, if one exists. -/
def firstBadOp (opReq : List (Op × Perm))
    (rolePerms : List (Role × Perm)) (r : Role) : List Op → Option Op
  | [] => none
  | o :: os =>
      if authorized opReq rolePerms r o then
        firstBadOp opReq rolePerms r os
      else
        some o

theorem firstBadOp_none_iff (opReq : List (Op × Perm))
    (rolePerms : List (Role × Perm)) (r : Role) (ops : List Op) :
    firstBadOp opReq rolePerms r ops = none ↔
      ∀ x, x ∈ ops → authorized opReq rolePerms r x = true := by
  induction ops with
  | nil =>
      simp [firstBadOp]
  | cons o os ih =>
      cases hb : authorized opReq rolePerms r o with
      | true =>
          have hstep : firstBadOp opReq rolePerms r (o :: os) =
              firstBadOp opReq rolePerms r os := by
            simp [firstBadOp, hb]
          rw [hstep, ih]
          constructor
          · intro hall x hx
            rw [List.mem_cons] at hx
            cases hx with
            | inl hxo =>
                cases hxo
                exact hb
            | inr hxos =>
                exact hall x hxos
          · intro hall x hxos
            exact hall x (by
              rw [List.mem_cons]
              exact Or.inr hxos)
      | false =>
          have hstep : firstBadOp opReq rolePerms r (o :: os) = some o := by
            simp [firstBadOp, hb]
          rw [hstep]
          constructor
          · intro hsome
            cases hsome
          · intro hall
            have htrue : authorized opReq rolePerms r o = true :=
              hall o (by
                rw [List.mem_cons]
                exact Or.inl rfl)
            rw [hb] at htrue
            cases htrue

theorem firstBadOp_eq_some_spec (opReq : List (Op × Perm))
    (rolePerms : List (Role × Perm)) (r : Role) (ops : List Op) (o : Op) :
    firstBadOp opReq rolePerms r ops = some o →
      o ∈ ops ∧ authorized opReq rolePerms r o = false := by
  induction ops with
  | nil =>
      intro h
      have hfalse : False := by simp [firstBadOp] at h
      exact hfalse.elim
  | cons x xs ih =>
      intro h
      cases hb : authorized opReq rolePerms r x with
      | true =>
          have hstep : firstBadOp opReq rolePerms r (x :: xs) =
              firstBadOp opReq rolePerms r xs := by
            simp [firstBadOp, hb]
          rw [hstep] at h
          have hrec := ih h
          exact ⟨by simp [hrec.1], hrec.2⟩
      | false =>
          have hstep : firstBadOp opReq rolePerms r (x :: xs) = some x := by
            simp [firstBadOp, hb]
          rw [hstep] at h
          cases h
          exact ⟨by simp, hb⟩

/-- Convention: `check` returns a concrete violating triple
(entry, role, operation); `none` means that every reachable operation is
registered and permitted for every allowed role. -/
def check (opReq : List (Op × Perm))
    (rolePerms : List (Role × Perm))
    (routes : List (Entry × Op)) (aliases : List (Entry × Entry))
    (steps : Nat) : List (Entry × Role) → Option (Entry × Role × Op)
  | [] => none
  | (e, r) :: rest =>
      match firstBadOp opReq rolePerms r (reachOps routes aliases steps e) with
      | some o => some (e, r, o)
      | none => check opReq rolePerms routes aliases steps rest

theorem check_none_iff (opReq : List (Op × Perm))
    (rolePerms : List (Role × Perm))
    (routes : List (Entry × Op)) (aliases : List (Entry × Entry))
    (steps : Nat) (allowed : List (Entry × Role)) :
    check opReq rolePerms routes aliases steps allowed = none ↔
      ∀ e r o, (e, r) ∈ allowed →
        o ∈ reachOps routes aliases steps e →
        authorized opReq rolePerms r o = true := by
  induction allowed with
  | nil =>
      simp [check]
  | cons p rest ih =>
      rcases p with ⟨e0, r0⟩
      cases h : firstBadOp opReq rolePerms r0
          (reachOps routes aliases steps e0) with
      | some o =>
          have hcheck : check opReq rolePerms routes aliases steps ((e0, r0) :: rest) =
              some (e0, r0, o) := by
            simp [check, h]
          have hspec := firstBadOp_eq_some_spec opReq rolePerms r0
            (reachOps routes aliases steps e0) o h
          rw [hcheck]
          constructor
          · intro hnone
            cases hnone
          · intro hall
            have hauth : authorized opReq rolePerms r0 o = true :=
              hall e0 r0 o (by simp) hspec.1
            have hfalse : authorized opReq rolePerms r0 o = false := hspec.2
            rw [hfalse] at hauth
            cases hauth
      | none =>
          have hfirst : ∀ x, x ∈ reachOps routes aliases steps e0 →
              authorized opReq rolePerms r0 x = true :=
            (firstBadOp_none_iff opReq rolePerms r0
              (reachOps routes aliases steps e0)).mp h
          have hcheck : check opReq rolePerms routes aliases steps ((e0, r0) :: rest) =
              check opReq rolePerms routes aliases steps rest := by
            simp [check, h]
          rw [hcheck, ih]
          constructor
          · intro hrest e' r' o hmem hreach
            rw [List.mem_cons] at hmem
            cases hmem with
            | inl heq =>
                cases heq
                exact hfirst o hreach
            | inr hmemRest =>
                exact hrest e' r' o hmemRest hreach
          · intro hall e' r' o hmem hreach
            exact hall e' r' o (List.mem_cons.2 (Or.inr hmem)) hreach

theorem check_none_iff_reachWithin (opReq : List (Op × Perm))
    (rolePerms : List (Role × Perm))
    (routes : List (Entry × Op)) (aliases : List (Entry × Entry))
    (steps : Nat) (allowed : List (Entry × Role)) :
    check opReq rolePerms routes aliases steps allowed = none ↔
      ∀ e r o, (e, r) ∈ allowed →
        ReachWithin routes aliases steps e o →
        authorized opReq rolePerms r o = true := by
  rw [check_none_iff]
  constructor
  · intro hall e r o hmem hreach
    exact hall e r o hmem ((mem_reachOps routes aliases steps e o).mpr hreach)
  · intro hall e r o hmem hreach
    exact hall e r o hmem ((mem_reachOps routes aliases steps e o).mp hreach)

theorem check_some_spec (opReq : List (Op × Perm))
    (rolePerms : List (Role × Perm))
    (routes : List (Entry × Op)) (aliases : List (Entry × Entry))
    (steps : Nat) (allowed : List (Entry × Role))
    (e : Entry) (r : Role) (o : Op) :
    check opReq rolePerms routes aliases steps allowed = some (e, r, o) →
      (e, r) ∈ allowed ∧
      o ∈ reachOps routes aliases steps e ∧
      authorized opReq rolePerms r o = false := by
  induction allowed with
  | nil =>
      intro h
      have hfalse : False := by simp [check] at h
      exact hfalse.elim
  | cons p rest ih =>
      intro h
      rcases p with ⟨e0, r0⟩
      cases hbad : firstBadOp opReq rolePerms r0
          (reachOps routes aliases steps e0) with
      | none =>
          have hrest : check opReq rolePerms routes aliases steps rest =
              some (e, r, o) := by
            simpa [check, hbad] using h
          have hrec := ih hrest
          exact ⟨by simp [hrec.1], hrec.2.1, hrec.2.2⟩
      | some o0 =>
          have hsome : check opReq rolePerms routes aliases steps ((e0, r0) :: rest) =
              some (e0, r0, o0) := by
            simp [check, hbad]
          have hspec := firstBadOp_eq_some_spec opReq rolePerms r0
            (reachOps routes aliases steps e0) o0 hbad
          rw [hsome] at h
          cases h
          exact ⟨by simp, hspec.1, hspec.2⟩

theorem check_some_reachable (opReq : List (Op × Perm))
    (rolePerms : List (Role × Perm))
    (routes : List (Entry × Op)) (aliases : List (Entry × Entry))
    (steps : Nat) (allowed : List (Entry × Role))
    (e : Entry) (r : Role) (o : Op)
    (h : check opReq rolePerms routes aliases steps allowed = some (e, r, o)) :
    (e, r) ∈ allowed ∧
      ReachWithin routes aliases steps e o ∧
      authorized opReq rolePerms r o = false := by
  have hs := check_some_spec opReq rolePerms routes aliases steps allowed e r o h
  exact ⟨hs.1, (mem_reachOps routes aliases steps e o).mp hs.2.1, hs.2.2⟩

def insertEntry (seen : List Entry) (e : Entry) : List Entry :=
  if e ∈ seen then seen else e :: seen

def distinctEntries {α : Type} : List (Entry × α) → List Entry
  | [] => []
  | (e, _) :: rest => insertEntry (distinctEntries rest) e

def entryCount {α : Type} (rel : List (Entry × α)) : Nat :=
  (distinctEntries rel).length

/-- Deliberately weak check: it only compares the number of distinct entry
identifiers mentioned by the two relations. -/
def naiveEntryCountOk (allowed : List (Entry × Role))
    (routes : List (Entry × Op)) : Bool :=
  decide (entryCount allowed = entryCount routes)

def badAllowed : List (Entry × Role) := [(1, 1)]
def badRoutes : List (Entry × Op) := [(1, 10)]
def badOpReq : List (Op × Perm) := [(10, 7)]
def badRolePerms : List (Role × Perm) := []
def badAliases : List (Entry × Entry) := []

theorem naive_entry_count_can_misgrant :
    naiveEntryCountOk badAllowed badRoutes = true ∧
      check badOpReq badRolePerms badRoutes badAliases 1 badAllowed =
        some (1, 1, 10) := by
  decide

def aliasAllowed : List (Entry × Role) := [(1, 1)]
def aliasRolePerms : List (Role × Perm) := [(1, 7)]
def aliasOpReq : List (Op × Perm) := [(10, 7), (20, 8)]
def aliasRoutes : List (Entry × Op) := [(1, 10), (2, 20)]
def aliasNone : List (Entry × Entry) := []
def aliasAdded : List (Entry × Entry) := [(1, 2)]

theorem adding_alias_invalidates_old_pass :
    check aliasOpReq aliasRolePerms aliasRoutes aliasNone 2 aliasAllowed = none ∧
      check aliasOpReq aliasRolePerms aliasRoutes aliasAdded 2 aliasAllowed =
        some (1, 1, 20) := by
  decide

theorem alias_old_policy_authorized :
    ∀ e r o, (e, r) ∈ aliasAllowed →
      ReachWithin aliasRoutes aliasNone 2 e o →
      authorized aliasOpReq aliasRolePerms r o = true := by
  exact (check_none_iff_reachWithin aliasOpReq aliasRolePerms aliasRoutes
    aliasNone 2 aliasAllowed).mp adding_alias_invalidates_old_pass.1

theorem alias_added_policy_not_authorized :
    ¬ (∀ e r o, (e, r) ∈ aliasAllowed →
      ReachWithin aliasRoutes aliasAdded 2 e o →
      authorized aliasOpReq aliasRolePerms r o = true) := by
  intro hall
  have hnone : check aliasOpReq aliasRolePerms aliasRoutes aliasAdded 2 aliasAllowed =
      none :=
    (check_none_iff_reachWithin aliasOpReq aliasRolePerms aliasRoutes
      aliasAdded 2 aliasAllowed).mpr hall
  have hsome : check aliasOpReq aliasRolePerms aliasRoutes aliasAdded 2 aliasAllowed =
      some (1, 1, 20) := adding_alias_invalidates_old_pass.2
  rw [hnone] at hsome
  cases hsome

theorem alias_extension_invalidates_old_proof :
    (∀ e r o, (e, r) ∈ aliasAllowed →
      ReachWithin aliasRoutes aliasNone 2 e o →
      authorized aliasOpReq aliasRolePerms r o = true) ∧
    ¬ (∀ e r o, (e, r) ∈ aliasAllowed →
      ReachWithin aliasRoutes aliasAdded 2 e o →
      authorized aliasOpReq aliasRolePerms r o = true) :=
  ⟨alias_old_policy_authorized, alias_added_policy_not_authorized⟩

end RouteGuard
