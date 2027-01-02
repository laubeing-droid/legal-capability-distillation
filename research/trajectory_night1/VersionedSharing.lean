import Std

namespace VersionedSharing

inductive Row where
  | input (src : Nat)
  | op (fn ver : Nat) (args : List Nat)
  deriving DecidableEq

inductive Key where
  | input (src : Nat)
  | op (fn ver : Nat) (args : List Nat)
  deriving DecidableEq

def rowKey : Row -> Key
  | .input src => .input src
  | .op fn ver args => .op fn ver args

def nthOpt {α : Type} (xs : List α) (i : Nat) : Option α :=
  match xs with
  | [] => none
  | a :: as =>
      match i with
      | 0 => some a
      | n + 1 => nthOpt as n

def nthD (xs : List Nat) (i : Nat) : Nat :=
  match nthOpt xs i with
  | some v => v
  | none => 0

def Earlier (idx : Nat) (r : Row) : Prop :=
  match r with
  | .input _ => True
  | .op _ _ args => ∀ a, a ∈ args -> a < idx

def KeyForwardAt (idx : Nat) (k : Key) : Prop :=
  match k with
  | .input _ => True
  | .op _ _ args => ∀ a, a ∈ args -> a < idx

def ValidFrom (base : Nat) : List Row -> Prop
  | [] => True
  | r :: rs => Earlier base r ∧ ValidFrom (base + 1) rs

def mapArgs (tab : List Nat) : List Nat -> Option (List Nat)
  | [] => some []
  | a :: as =>
      match nthOpt tab a with
      | none => none
      | some b =>
          match mapArgs tab as with
          | none => none
          | some bs => some (b :: bs)

def lookupKey (key : Key) : List Key -> Nat -> Option Nat
  | [], _ => none
  | k :: ks, idx =>
      if k = key then some idx else lookupKey key ks (idx + 1)

def Env := Nat -> Nat

def zeroEnv : Env := fun _ => 0

def updateEnv (env : Env) (idx val : Nat) : Env :=
  fun k => if k = idx then val else env k

def evalRow (inp : Nat -> Nat)
    (opEval : Nat -> Nat -> List Nat -> Nat)
    (env : Env) : Row -> Nat
  | .input src => inp src
  | .op fn ver args => opEval fn ver (args.map env)

def evalKey (inp : Nat -> Nat)
    (opEval : Nat -> Nat -> List Nat -> Nat)
    (env : Env) : Key -> Nat
  | .input src => inp src
  | .op fn ver args => opEval fn ver (args.map env)

def runRows (inp : Nat -> Nat)
    (opEval : Nat -> Nat -> List Nat -> Nat) :
    Nat -> Env -> List Row -> Env
  | _, env, [] => env
  | start, env, r :: rs =>
      runRows inp opEval (start + 1)
        (updateEnv env start (evalRow inp opEval env r)) rs

structure BuildState where
  rows : List Row
  keys : List Key
  oldToNew : List Nat

def emptyState : BuildState :=
  { rows := [], keys := [], oldToNew := [] }

def step (st : BuildState) (r : Row) : Option BuildState :=
  match r with
  | .input src =>
      let key := Key.input src
      match lookupKey key st.keys 0 with
      | some j =>
          some { rows := st.rows, keys := st.keys,
                 oldToNew := st.oldToNew ++ [j] }
      | none =>
          let j := st.rows.length
          some { rows := st.rows ++ [Row.input src],
                 keys := st.keys ++ [key],
                 oldToNew := st.oldToNew ++ [j] }
  | .op fn ver args =>
      match mapArgs st.oldToNew args with
      | none => none
      | some args' =>
          let key := Key.op fn ver args'
          match lookupKey key st.keys 0 with
          | some j =>
              some { rows := st.rows, keys := st.keys,
                     oldToNew := st.oldToNew ++ [j] }
          | none =>
              let j := st.rows.length
              some { rows := st.rows ++ [Row.op fn ver args'],
                     keys := st.keys ++ [key],
                     oldToNew := st.oldToNew ++ [j] }

def buildAux (st : BuildState) : List Row -> Option BuildState
  | [] => some st
  | r :: rs =>
      match step st r with
      | none => none
      | some st' => buildAux st' rs

def build (table : List Row) : Option BuildState :=
  buildAux emptyState table

theorem map_congr_pointwise {α β : Type} (f g : α -> β) :
    ∀ (xs : List α), (∀ x ∈ xs, f x = g x) -> xs.map f = xs.map g := by
  intro xs
  induction xs with
  | nil => intro _; rfl
  | cons x xs ih =>
      intro h
      have hx : f x = g x := h x (by simp)
      have hrest : ∀ y ∈ xs, f y = g y := by
        intro y hy
        exact h y (by simp [hy])
      change f x :: xs.map f = g x :: xs.map g
      rw [hx, ih hrest]

theorem map_map_own {α β γ : Type} (g : β -> γ) (f : α -> β) (xs : List α) :
    (xs.map f).map g = xs.map (fun x => g (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      change g (f x) :: (xs.map f).map g = g (f x) :: xs.map (fun x => g (f x))
      rw [ih]

theorem nthOpt_append_left {α : Type} (xs ys : List α) (i : Nat)
    (h : i < xs.length) :
    nthOpt (xs ++ ys) i = nthOpt xs i := by
  induction xs generalizing i with
  | nil =>
      simp at h
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
          have hi : i < xs.length := by simpa using h
          simpa [nthOpt] using ih i hi

theorem nthOpt_append_singleton_self {α : Type} (xs : List α) (x : α) :
    nthOpt (xs ++ [x]) xs.length = some x := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
      simpa [nthOpt] using ih

theorem nthOpt_some_lt_length {α : Type} (xs : List α) (i : Nat) (x : α)
    (h : nthOpt xs i = some x) : i < xs.length := by
  induction xs generalizing i with
  | nil =>
      have hnone : nthOpt ([] : List α) i = none := rfl
      rw [hnone] at h
      cases h
  | cons a as ih =>
      cases i with
      | zero => simp
      | succ i =>
          have h' : nthOpt as i = some x := by simpa [nthOpt] using h
          have hi : i < as.length := ih i h'
          simp only [List.length_cons]
          omega

theorem nthOpt_exists_of_lt {α : Type} (xs : List α) (i : Nat)
    (h : i < xs.length) : ∃ x, nthOpt xs i = some x := by
  induction xs generalizing i with
  | nil =>
      simp at h
  | cons a as ih =>
      cases i with
      | zero => exact ⟨a, rfl⟩
      | succ i =>
          have hi : i < as.length := by simpa using h
          obtain ⟨x, hx⟩ := ih i hi
          exact ⟨x, by simpa [nthOpt] using hx⟩

theorem nthD_append_left {xs ys : List Nat} {i : Nat}
    (h : i < xs.length) :
    nthD (xs ++ ys) i = nthD xs i := by
  simp [nthD, nthOpt_append_left xs ys i h]

theorem nthD_append_singleton_self (xs : List Nat) (x : Nat) :
    nthD (xs ++ [x]) xs.length = x := by
  simp [nthD, nthOpt_append_singleton_self xs x]

theorem updateEnv_same (env : Env) (idx val : Nat) :
    updateEnv env idx val idx = val := by
  unfold updateEnv
  exact if_pos rfl

theorem updateEnv_other (env : Env) (idx val k : Nat) (h : k ≠ idx) :
    updateEnv env idx val k = env k := by
  unfold updateEnv
  exact if_neg h

theorem mapArgs_some_of_all_lt (tab args : List Nat)
    (h : ∀ a ∈ args, a < tab.length) :
    ∃ bs, mapArgs tab args = some bs := by
  induction args with
  | nil => exact ⟨[], rfl⟩
  | cons a as ih =>
      have ha : a < tab.length := h a (by simp)
      obtain ⟨b, hb⟩ := nthOpt_exists_of_lt tab a ha
      have hrest : ∀ x ∈ as, x < tab.length := by
        intro x hx
        exact h x (by simp [hx])
      obtain ⟨bs, hbs⟩ := ih hrest
      refine ⟨b :: bs, ?_⟩
      simp [mapArgs, hb, hbs]

theorem mapArgs_some_eq {tab args bs : List Nat}
    (h : mapArgs tab args = some bs) :
    bs = args.map (nthD tab) := by
  induction args generalizing bs with
  | nil =>
      have h0 : some ([] : List Nat) = some bs := by
        simpa [mapArgs] using h
      injection h0 with hbs
      exact hbs.symm
  | cons a as ih =>
      cases htab : nthOpt tab a with
      | none =>
          have hnone : mapArgs tab (a :: as) = none := by
            simp [mapArgs, htab]
          rw [hnone] at h
          cases h
      | some b =>
          cases htail : mapArgs tab as with
          | none =>
              have hnone : mapArgs tab (a :: as) = none := by
                simp [mapArgs, htab, htail]
              rw [hnone] at h
              cases h
          | some bs' =>
              have hcons : mapArgs tab (a :: as) = some (b :: bs') := by
                simp [mapArgs, htab, htail]
              rw [hcons] at h
              injection h with hbsEq
              have hbs : bs = b :: bs' := hbsEq.symm
              have hb : nthD tab a = b := by
                simp [nthD, htab]
              rw [hbs, ih htail]
              simp [hb]

theorem nthOpt_map {α β : Type} (f : α -> β) (xs : List α) (i : Nat) :
    nthOpt (xs.map f) i = (nthOpt xs i).map f := by
  induction xs generalizing i with
  | nil => simp [nthOpt]
  | cons x xs ih =>
      cases i with
      | zero => rfl
      | succ i =>
          simpa [nthOpt] using ih i

theorem mapArgs_preserves_ports {tab args bs : List Nat}
    (h : mapArgs tab args = some bs) :
    bs.length = args.length ∧
      (∀ i a, nthOpt args i = some a -> nthOpt bs i = some (nthD tab a)) := by
  have hbs : bs = args.map (nthD tab) := mapArgs_some_eq h
  constructor
  · rw [hbs]
    simp
  · intro i a hi
    simp [hbs, nthOpt_map (nthD tab) args i, hi]

theorem mapArgs_duplicate_ports {tab args bs : List Nat}
    (h : mapArgs tab args = some bs) {i j a : Nat}
    (hi : nthOpt args i = some a) (hj : nthOpt args j = some a) :
    nthOpt bs i = some (nthD tab a) ∧
      nthOpt bs j = some (nthD tab a) := by
  have hp := mapArgs_preserves_ports h
  exact ⟨hp.2 i a hi, hp.2 j a hj⟩

theorem mapArgs_bound {tab args bs : List Nat} {bound : Nat}
    (hm : mapArgs tab args = some bs)
    (hargs : ∀ a ∈ args, a < tab.length)
    (hbound : ∀ i, i < tab.length -> nthD tab i < bound) :
    ∀ b ∈ bs, b < bound := by
  intro b hb
  have hbs : bs = args.map (nthD tab) := mapArgs_some_eq hm
  rw [hbs] at hb
  simp only [List.mem_map] at hb
  obtain ⟨a, ha, hab⟩ := hb
  rw [← hab]
  exact hbound a (hargs a ha)

theorem mapArgs_values_eq {tab args bs : List Nat}
    {oldEnv newEnv : Env}
    (hm : mapArgs tab args = some bs)
    (hmatch : ∀ i, i < tab.length -> newEnv (nthD tab i) = oldEnv i)
    (hargs : ∀ a ∈ args, a < tab.length) :
    bs.map newEnv = args.map oldEnv := by
  have hbs : bs = args.map (nthD tab) := mapArgs_some_eq hm
  rw [hbs, map_map_own newEnv (nthD tab) args]
  apply map_congr_pointwise
  intro a ha
  exact hmatch a (hargs a ha)

theorem lookupKey_some_get_aux (key : Key) (keys : List Key) :
    ∀ (idx j : Nat), lookupKey key keys idx = some j ->
      ∃ pos, nthOpt keys pos = some key ∧ j = idx + pos := by
  induction keys with
  | nil =>
      intro idx j h
      have hnone : lookupKey key [] idx = none := rfl
      rw [hnone] at h
      cases h
  | cons k ks ih =>
      intro idx j h
      by_cases hk : k = key
      · have hsome : some idx = some j := by
            simpa [lookupKey, hk] using h
        injection hsome with hji
        refine ⟨0, ?_, ?_⟩
        · simp [nthOpt, hk]
        · omega
      · have hnk : k ≠ key := hk
        have h' : lookupKey key ks (idx + 1) = some j := by
          simpa [lookupKey, hnk] using h
        obtain ⟨pos, hget, hj⟩ := ih (idx + 1) j h'
        refine ⟨pos + 1, ?_, ?_⟩
        · simpa [nthOpt] using hget
        · omega

theorem lookupKey_some_get (key : Key) (keys : List Key) (j : Nat)
    (h : lookupKey key keys 0 = some j) :
    nthOpt keys j = some key := by
  obtain ⟨pos, hget, hj⟩ := lookupKey_some_get_aux key keys 0 j h
  have hj' : j = pos := by omega
  rw [hj']
  exact hget

def RowsForward (rows : List Row) : Prop :=
  ∀ j, j < rows.length -> ∀ r, nthOpt rows j = some r -> Earlier j r

def KeysForward (keys : List Key) : Prop :=
  ∀ j, j < keys.length -> ∀ k, nthOpt keys j = some k -> KeyForwardAt j k

theorem RowsForward_append {rows : List Row} {r : Row}
    (hf : RowsForward rows) (hr : Earlier rows.length r) :
    RowsForward (rows ++ [r]) := by
  intro j hj x hx
  by_cases hlt : j < rows.length
  · have hxOld : nthOpt rows j = some x := by
      have htmp := hx
      rw [nthOpt_append_left rows [r] j hlt] at htmp
      exact htmp
    exact hf j hlt x hxOld
  · have hjlen : j < rows.length + 1 := by simpa using hj
    have hjeq : j = rows.length := by omega
    subst j
    have hget : nthOpt (rows ++ [r]) rows.length = some r :=
      nthOpt_append_singleton_self rows r
    rw [hget] at hx
    cases hx
    exact hr

theorem KeysForward_append {keys : List Key} {key : Key}
    (hf : KeysForward keys) (hk0 : KeyForwardAt keys.length key) :
    KeysForward (keys ++ [key]) := by
  intro j hj x hx
  by_cases hlt : j < keys.length
  · have hxOld : nthOpt keys j = some x := by
      have htmp := hx
      rw [nthOpt_append_left keys [key] j hlt] at htmp
      exact htmp
    exact hf j hlt x hxOld
  · have hjlen : j < keys.length + 1 := by simpa using hj
    have hjeq : j = keys.length := by omega
    subst j
    have hget : nthOpt (keys ++ [key]) keys.length = some key :=
      nthOpt_append_singleton_self keys key
    rw [hget] at hx
    cases hx
    exact hk0

theorem KeyForwardAt_mono {i j : Nat} {k : Key}
    (hij : i ≤ j) (h : KeyForwardAt i k) :
    KeyForwardAt j k := by
  cases k with
  | input src => trivial
  | op fn ver args =>
      change ∀ a, a ∈ args -> a < i at h
      change ∀ a, a ∈ args -> a < j
      intro a ha
      have hai : a < i := h a ha
      omega

theorem evalRow_eq_evalKey (inp : Nat -> Nat)
    (opEval : Nat -> Nat -> List Nat -> Nat)
    (env : Env) (r : Row) :
    evalRow inp opEval env r = evalKey inp opEval env (rowKey r) := by
  cases r with
  | input src => rfl
  | op fn ver args => rfl

theorem evalKey_updateEnv_of_lt (inp : Nat -> Nat)
    (opEval : Nat -> Nat -> List Nat -> Nat)
    (env : Env) (idx val : Nat) (key : Key)
    (hf : KeyForwardAt idx key) :
    evalKey inp opEval (updateEnv env idx val) key =
      evalKey inp opEval env key := by
  cases key with
  | input src => rfl
  | op fn ver args =>
      change ∀ a, a ∈ args -> a < idx at hf
      have hargs : args.map (updateEnv env idx val) = args.map env := by
        apply map_congr_pointwise
        intro a ha
        have hlt : a < idx := hf a ha
        have hne : a ≠ idx := by
          intro hEq
          omega
        exact updateEnv_other env idx val a hne
      change opEval fn ver (args.map (updateEnv env idx val)) =
        opEval fn ver (args.map env)
      rw [hargs]

theorem runRows_append (inp : Nat -> Nat)
    (opEval : Nat -> Nat -> List Nat -> Nat) :
    ∀ (start : Nat) (env : Env) (xs ys : List Row),
      runRows inp opEval start env (xs ++ ys) =
        runRows inp opEval (start + xs.length)
          (runRows inp opEval start env xs) ys := by
  intro start env xs ys
  induction xs generalizing start env with
  | nil => simp [runRows]
  | cons r rs ih =>
      simp only [List.cons_append, runRows, List.length_cons]
      rw [ih (start + 1) (updateEnv env start (evalRow inp opEval env r))]
      have harith : (start + 1) + rs.length = start + (rs.length + 1) := by
        omega
      rw [harith]

theorem runRows_singleton (inp : Nat -> Nat)
    (opEval : Nat -> Nat -> List Nat -> Nat)
    (start : Nat) (env : Env) (r : Row) :
    runRows inp opEval start env [r] =
      updateEnv env start (evalRow inp opEval env r) := by
  simp [runRows]

theorem runRows_append_single (inp : Nat -> Nat)
    (opEval : Nat -> Nat -> List Nat -> Nat)
    (rows : List Row) (r : Row) :
    runRows inp opEval 0 zeroEnv (rows ++ [r]) =
      updateEnv (runRows inp opEval 0 zeroEnv rows) rows.length
        (evalRow inp opEval (runRows inp opEval 0 zeroEnv rows) r) := by
  rw [runRows_append inp opEval, runRows_singleton inp opEval]
  simp

structure Inv (inp : Nat -> Nat)
    (opEval : Nat -> Nat -> List Nat -> Nat)
    (n : Nat) (oldEnv newEnv : Env) (st : BuildState) : Prop where
  lenMap : st.oldToNew.length = n
  keysMap : st.keys = st.rows.map rowKey
  keysLen : st.keys.length = st.rows.length
  rowsFwd : RowsForward st.rows
  keysFwd : KeysForward st.keys
  mapBound : ∀ i, i < st.oldToNew.length -> nthD st.oldToNew i < st.rows.length
  envMatch : ∀ i, i < st.oldToNew.length -> newEnv (nthD st.oldToNew i) = oldEnv i
  keyVal : ∀ j, j < st.keys.length -> ∀ key, nthOpt st.keys j = some key ->
      newEnv j = evalKey inp opEval newEnv key
  newRun : newEnv = runRows inp opEval 0 zeroEnv st.rows

theorem step_spec (inp : Nat -> Nat)
    (opEval : Nat -> Nat -> List Nat -> Nat)
    {n : Nat} {oldEnv newEnv : Env} {st : BuildState} {r : Row}
    (hinv : Inv inp opEval n oldEnv newEnv st)
    (hr : Earlier n r) :
    ∃ st' newEnv',
      step st r = some st' ∧
      Inv inp opEval (n + 1)
        (updateEnv oldEnv n (evalRow inp opEval oldEnv r))
        newEnv' st' := by
  cases r with
  | input src =>
      cases hlook : lookupKey (Key.input src) st.keys 0 with
      | some j =>
          let stHit : BuildState :=
            { rows := st.rows, keys := st.keys,
              oldToNew := st.oldToNew ++ [j] }
          refine ⟨stHit, newEnv, ?_, ?_⟩
          · simp [step, hlook, stHit]
          · have hget : nthOpt st.keys j = some (Key.input src) :=
                lookupKey_some_get (Key.input src) st.keys j hlook
            have hjlt : j < st.keys.length :=
                nthOpt_some_lt_length st.keys j (Key.input src) hget
            have hjrows : j < st.rows.length := by
                rw [← hinv.keysLen]
                exact hjlt
            have hnewj : newEnv j = inp src := by
                have hk := hinv.keyVal j hjlt (Key.input src) hget
                simpa [evalKey] using hk
            have hnEq : st.oldToNew.length = n := hinv.lenMap
            refine {
              lenMap := by
                simp [stHit, hinv.lenMap]
              keysMap := by
                simpa [stHit] using hinv.keysMap
              keysLen := by
                simpa [stHit] using hinv.keysLen
              rowsFwd := by
                simpa [stHit] using hinv.rowsFwd
              keysFwd := by
                simpa [stHit] using hinv.keysFwd
              mapBound := by
                intro i hi
                have hi' : i < st.oldToNew.length + 1 := by
                  simpa [stHit] using hi
                by_cases hlt : i < st.oldToNew.length
                · have hnd : nthD stHit.oldToNew i = nthD st.oldToNew i := by
                    simpa [stHit] using
                      (nthD_append_left (xs := st.oldToNew) (ys := [j]) (i := i) hlt)
                  rw [hnd]
                  simpa [stHit] using hinv.mapBound i hlt
                · have hieq : i = st.oldToNew.length := by omega
                  subst i
                  have hself : nthD stHit.oldToNew st.oldToNew.length = j := by
                    simpa [stHit] using nthD_append_singleton_self st.oldToNew j
                  rw [hself]
                  simpa [stHit] using hjrows
              envMatch := by
                intro i hi
                have hi' : i < st.oldToNew.length + 1 := by
                  simpa [stHit] using hi
                by_cases hlt : i < st.oldToNew.length
                · have hnd : nthD stHit.oldToNew i = nthD st.oldToNew i := by
                    simpa [stHit] using
                      (nthD_append_left (xs := st.oldToNew) (ys := [j]) (i := i) hlt)
                  have hprev := hinv.envMatch i hlt
                  have hiNe : i ≠ n := by
                    intro hEq
                    omega
                  have hupd :
                      updateEnv oldEnv n
                        (evalRow inp opEval oldEnv (Row.input src)) i = oldEnv i :=
                    updateEnv_other oldEnv n
                      (evalRow inp opEval oldEnv (Row.input src)) i hiNe
                  rw [hnd, hupd]
                  exact hprev
                · have hieq : i = st.oldToNew.length := by omega
                  subst i
                  have hself : nthD stHit.oldToNew st.oldToNew.length = j := by
                    simpa [stHit] using nthD_append_singleton_self st.oldToNew j
                  rw [hself]
                  have hupdSame :
                      updateEnv oldEnv n
                        (evalRow inp opEval oldEnv (Row.input src))
                        st.oldToNew.length =
                        evalRow inp opEval oldEnv (Row.input src) := by
                    rw [hnEq]
                    exact updateEnv_same oldEnv n
                      (evalRow inp opEval oldEnv (Row.input src))
                  rw [hupdSame]
                  exact hnewj
              keyVal := by
                intro t ht key0 hget0
                have ht' : t < st.keys.length := by
                  simpa [stHit] using ht
                have hget' : nthOpt st.keys t = some key0 := by
                  simpa [stHit] using hget0
                exact hinv.keyVal t ht' key0 hget'
              newRun := by
                simpa [stHit] using hinv.newRun
            }
      | none =>
          let j := st.rows.length
          let stAdd : BuildState :=
            { rows := st.rows ++ [Row.input src],
              keys := st.keys ++ [Key.input src],
              oldToNew := st.oldToNew ++ [j] }
          let newEnvAdd : Env :=
            updateEnv newEnv j (evalRow inp opEval newEnv (Row.input src))
          refine ⟨stAdd, newEnvAdd, ?_, ?_⟩
          · simp [step, hlook, stAdd, j]
          · have hjDef : j = st.rows.length := rfl
            have hkeyLenJ : st.keys.length = j := by
              rw [hjDef]
              exact hinv.keysLen
            refine {
              lenMap := by
                simp [stAdd, hinv.lenMap]
              keysMap := by
                simp [stAdd, rowKey, hinv.keysMap]
              keysLen := by
                simp [stAdd, hinv.keysLen]
              rowsFwd := by
                have h := RowsForward_append (rows := st.rows)
                  (r := Row.input src) hinv.rowsFwd (by trivial)
                simpa [stAdd] using h
              keysFwd := by
                have h := KeysForward_append (keys := st.keys)
                  (key := Key.input src) hinv.keysFwd (by trivial)
                simpa [stAdd] using h
              mapBound := by
                intro i hi
                have hi' : i < st.oldToNew.length + 1 := by
                  simpa [stAdd] using hi
                by_cases hlt : i < st.oldToNew.length
                · have hnd : nthD stAdd.oldToNew i = nthD st.oldToNew i := by
                    simpa [stAdd] using
                      (nthD_append_left (xs := st.oldToNew) (ys := [j]) (i := i) hlt)
                  rw [hnd]
                  have hb := hinv.mapBound i hlt
                  have hlen : stAdd.rows.length = st.rows.length + 1 := by
                    simp [stAdd]
                  rw [hlen]
                  omega
                · have hieq : i = st.oldToNew.length := by omega
                  subst i
                  have hself : nthD stAdd.oldToNew st.oldToNew.length = j := by
                    simpa [stAdd] using nthD_append_singleton_self st.oldToNew j
                  rw [hself]
                  have hlen : stAdd.rows.length = st.rows.length + 1 := by
                    simp [stAdd]
                  rw [hlen, hjDef]
                  omega
              envMatch := by
                intro i hi
                have hi' : i < st.oldToNew.length + 1 := by
                  simpa [stAdd] using hi
                by_cases hlt : i < st.oldToNew.length
                · have hnd : nthD stAdd.oldToNew i = nthD st.oldToNew i := by
                    simpa [stAdd] using
                      (nthD_append_left (xs := st.oldToNew) (ys := [j]) (i := i) hlt)
                  have hb := hinv.mapBound i hlt
                  have hltj : nthD st.oldToNew i < j := by
                    rw [hjDef]
                    exact hb
                  have hne : nthD st.oldToNew i ≠ j := by
                    intro hEq
                    omega
                  have hupdNew :
                      newEnvAdd (nthD st.oldToNew i) =
                        newEnv (nthD st.oldToNew i) :=
                    updateEnv_other newEnv j
                      (evalRow inp opEval newEnv (Row.input src))
                      (nthD st.oldToNew i) hne
                  have hiNe : i ≠ n := by
                    have hlen := hinv.lenMap
                    intro hEq
                    omega
                  have hupdOld :
                      updateEnv oldEnv n
                        (evalRow inp opEval oldEnv (Row.input src)) i = oldEnv i :=
                    updateEnv_other oldEnv n
                      (evalRow inp opEval oldEnv (Row.input src)) i hiNe
                  rw [hnd, hupdNew, hupdOld]
                  exact hinv.envMatch i hlt
                · have hieq : i = st.oldToNew.length := by omega
                  subst i
                  have hself : nthD stAdd.oldToNew st.oldToNew.length = j := by
                    simpa [stAdd] using nthD_append_singleton_self st.oldToNew j
                  have hnewAddJ : newEnvAdd j = inp src := by
                    simp [newEnvAdd, updateEnv, evalRow]
                  rw [hself, hnewAddJ]
                  have hnEq : st.oldToNew.length = n := hinv.lenMap
                  simp [hnEq, updateEnv_same, evalRow]
              keyVal := by
                intro t ht key0 hget0
                have ht' : t < st.keys.length + 1 := by
                  simpa [stAdd] using ht
                by_cases hlt : t < st.keys.length
                · have hgetOld : nthOpt st.keys t = some key0 := by
                    have htmp := hget0
                    change nthOpt (st.keys ++ [Key.input src]) t = some key0 at htmp
                    rw [nthOpt_append_left st.keys [Key.input src] t hlt] at htmp
                    exact htmp
                  have hkf : KeyForwardAt t key0 := hinv.keysFwd t hlt key0 hgetOld
                  have htj : t < j := by
                    rw [← hkeyLenJ]
                    exact hlt
                  have hkj : KeyForwardAt j key0 :=
                    KeyForwardAt_mono (by omega) hkf
                  have hne : t ≠ j := by
                    intro hEq
                    omega
                  have hupdNew : newEnvAdd t = newEnv t :=
                    updateEnv_other newEnv j
                      (evalRow inp opEval newEnv (Row.input src)) t hne
                  have hupdKey :
                      evalKey inp opEval newEnvAdd key0 =
                        evalKey inp opEval newEnv key0 :=
                    evalKey_updateEnv_of_lt inp opEval newEnv j
                      (evalRow inp opEval newEnv (Row.input src)) key0 hkj
                  rw [hupdNew, hupdKey]
                  exact hinv.keyVal t hlt key0 hgetOld
                · have hteq : t = st.keys.length := by omega
                  subst t
                  have hgetNew :
                      nthOpt stAdd.keys st.keys.length = some (Key.input src) := by
                    have hself := nthOpt_append_singleton_self st.keys (Key.input src)
                    simpa [stAdd] using hself
                  rw [hgetNew] at hget0
                  cases hget0
                  have hnewAddJ : newEnvAdd j = inp src := by
                    simp [newEnvAdd, updateEnv, evalRow]
                  simp [hkeyLenJ, hnewAddJ, evalKey]
              newRun := by
                have hrun := runRows_append_single inp opEval st.rows (Row.input src)
                rw [← hinv.newRun] at hrun
                have hrun' :
                    runRows inp opEval 0 zeroEnv stAdd.rows = newEnvAdd := by
                  simpa [stAdd, newEnvAdd, j] using hrun
                exact hrun'.symm
            }
  | op fn ver args =>
      change ∀ a, a ∈ args -> a < n at hr
      have hargsLen : ∀ a ∈ args, a < st.oldToNew.length := by
        intro a ha
        have h1 : a < n := hr a ha
        have hlen : st.oldToNew.length = n := hinv.lenMap
        omega
      obtain ⟨args', hmargs⟩ := mapArgs_some_of_all_lt st.oldToNew args hargsLen
      have hvalues : args'.map newEnv = args.map oldEnv :=
        mapArgs_values_eq hmargs hinv.envMatch hargsLen
      have hrowValNew :
          evalRow inp opEval newEnv (Row.op fn ver args') =
            evalRow inp opEval oldEnv (Row.op fn ver args) := by
        change opEval fn ver (args'.map newEnv) =
          opEval fn ver (args.map oldEnv)
        rw [hvalues]
      have hvalEq :
          evalRow inp opEval oldEnv (Row.op fn ver args) =
            evalKey inp opEval newEnv (Key.op fn ver args') := by
        change opEval fn ver (args.map oldEnv) =
          opEval fn ver (args'.map newEnv)
        rw [hvalues]
      have hargs'bounds : ∀ b ∈ args', b < st.rows.length :=
        mapArgs_bound (bound := st.rows.length) hmargs hargsLen hinv.mapBound
      cases hlook : lookupKey (Key.op fn ver args') st.keys 0 with
      | some j =>
          let stHit : BuildState :=
            { rows := st.rows, keys := st.keys,
              oldToNew := st.oldToNew ++ [j] }
          refine ⟨stHit, newEnv, ?_, ?_⟩
          · simp [step, hmargs, hlook, stHit]
          · have hget : nthOpt st.keys j = some (Key.op fn ver args') :=
                lookupKey_some_get (Key.op fn ver args') st.keys j hlook
            have hjlt : j < st.keys.length :=
                nthOpt_some_lt_length st.keys j (Key.op fn ver args') hget
            have hjrows : j < st.rows.length := by
                rw [← hinv.keysLen]
                exact hjlt
            have hnewj :
                newEnv j = evalRow inp opEval oldEnv (Row.op fn ver args) := by
                have hk := hinv.keyVal j hjlt (Key.op fn ver args') hget
                exact hk.trans hvalEq.symm
            have hnEq : st.oldToNew.length = n := hinv.lenMap
            refine {
              lenMap := by
                simp [stHit, hinv.lenMap]
              keysMap := by
                simpa [stHit] using hinv.keysMap
              keysLen := by
                simpa [stHit] using hinv.keysLen
              rowsFwd := by
                simpa [stHit] using hinv.rowsFwd
              keysFwd := by
                simpa [stHit] using hinv.keysFwd
              mapBound := by
                intro i hi
                have hi' : i < st.oldToNew.length + 1 := by
                  simpa [stHit] using hi
                by_cases hlt : i < st.oldToNew.length
                · have hnd : nthD stHit.oldToNew i = nthD st.oldToNew i := by
                    simpa [stHit] using
                      (nthD_append_left (xs := st.oldToNew) (ys := [j]) (i := i) hlt)
                  rw [hnd]
                  simpa [stHit] using hinv.mapBound i hlt
                · have hieq : i = st.oldToNew.length := by omega
                  subst i
                  have hself : nthD stHit.oldToNew st.oldToNew.length = j := by
                    simpa [stHit] using nthD_append_singleton_self st.oldToNew j
                  rw [hself]
                  simpa [stHit] using hjrows
              envMatch := by
                intro i hi
                have hi' : i < st.oldToNew.length + 1 := by
                  simpa [stHit] using hi
                by_cases hlt : i < st.oldToNew.length
                · have hnd : nthD stHit.oldToNew i = nthD st.oldToNew i := by
                    simpa [stHit] using
                      (nthD_append_left (xs := st.oldToNew) (ys := [j]) (i := i) hlt)
                  have hprev := hinv.envMatch i hlt
                  have hiNe : i ≠ n := by
                    intro hEq
                    omega
                  have hupd :
                      updateEnv oldEnv n
                        (evalRow inp opEval oldEnv (Row.op fn ver args)) i = oldEnv i :=
                    updateEnv_other oldEnv n
                      (evalRow inp opEval oldEnv (Row.op fn ver args)) i hiNe
                  rw [hnd, hupd]
                  exact hprev
                · have hieq : i = st.oldToNew.length := by omega
                  subst i
                  have hself : nthD stHit.oldToNew st.oldToNew.length = j := by
                    simpa [stHit] using nthD_append_singleton_self st.oldToNew j
                  rw [hself]
                  have hupdSame :
                      updateEnv oldEnv n
                        (evalRow inp opEval oldEnv (Row.op fn ver args))
                        st.oldToNew.length =
                        evalRow inp opEval oldEnv (Row.op fn ver args) := by
                    rw [hnEq]
                    exact updateEnv_same oldEnv n
                      (evalRow inp opEval oldEnv (Row.op fn ver args))
                  rw [hupdSame]
                  exact hnewj
              keyVal := by
                intro t ht key0 hget0
                have ht' : t < st.keys.length := by
                  simpa [stHit] using ht
                have hget' : nthOpt st.keys t = some key0 := by
                  simpa [stHit] using hget0
                exact hinv.keyVal t ht' key0 hget'
              newRun := by
                simpa [stHit] using hinv.newRun
            }
      | none =>
          let j := st.rows.length
          let stAdd : BuildState :=
            { rows := st.rows ++ [Row.op fn ver args'],
              keys := st.keys ++ [Key.op fn ver args'],
              oldToNew := st.oldToNew ++ [j] }
          let newEnvAdd : Env :=
            updateEnv newEnv j
              (evalRow inp opEval newEnv (Row.op fn ver args'))
          refine ⟨stAdd, newEnvAdd, ?_, ?_⟩
          · simp [step, hmargs, hlook, stAdd, j]
          · have hjDef : j = st.rows.length := rfl
            have hkeyLenJ : st.keys.length = j := by
              rw [hjDef]
              exact hinv.keysLen
            have hkeyFwd :
                KeyForwardAt st.keys.length (Key.op fn ver args') := by
              change ∀ b, b ∈ args' -> b < st.keys.length
              intro b hb
              have hbnd : b < st.rows.length := hargs'bounds b hb
              rw [hinv.keysLen]
              exact hbnd
            have hkeyFwdJ : KeyForwardAt j (Key.op fn ver args') := by
              rw [← hkeyLenJ]
              exact hkeyFwd
            have hnewAddJ :
                newEnvAdd j =
                  evalRow inp opEval oldEnv (Row.op fn ver args) := by
              dsimp [newEnvAdd]
              rw [updateEnv_same, hrowValNew]
            have hnewAddKey :
                newEnvAdd j =
                  evalKey inp opEval newEnv (Key.op fn ver args') :=
              hnewAddJ.trans hvalEq
            refine {
              lenMap := by
                simp [stAdd, hinv.lenMap]
              keysMap := by
                simp [stAdd, rowKey, hinv.keysMap]
              keysLen := by
                simp [stAdd, hinv.keysLen]
              rowsFwd := by
                have h := RowsForward_append (rows := st.rows)
                  (r := Row.op fn ver args') hinv.rowsFwd hargs'bounds
                simpa [stAdd] using h
              keysFwd := by
                have h := KeysForward_append (keys := st.keys)
                  (key := Key.op fn ver args') hinv.keysFwd hkeyFwd
                simpa [stAdd] using h
              mapBound := by
                intro i hi
                have hi' : i < st.oldToNew.length + 1 := by
                  simpa [stAdd] using hi
                by_cases hlt : i < st.oldToNew.length
                · have hnd : nthD stAdd.oldToNew i = nthD st.oldToNew i := by
                    simpa [stAdd] using
                      (nthD_append_left (xs := st.oldToNew) (ys := [j]) (i := i) hlt)
                  rw [hnd]
                  have hb := hinv.mapBound i hlt
                  have hlen : stAdd.rows.length = st.rows.length + 1 := by
                    simp [stAdd]
                  rw [hlen]
                  omega
                · have hieq : i = st.oldToNew.length := by omega
                  subst i
                  have hself : nthD stAdd.oldToNew st.oldToNew.length = j := by
                    simpa [stAdd] using nthD_append_singleton_self st.oldToNew j
                  rw [hself]
                  have hlen : stAdd.rows.length = st.rows.length + 1 := by
                    simp [stAdd]
                  rw [hlen, hjDef]
                  omega
              envMatch := by
                intro i hi
                have hi' : i < st.oldToNew.length + 1 := by
                  simpa [stAdd] using hi
                by_cases hlt : i < st.oldToNew.length
                · have hnd : nthD stAdd.oldToNew i = nthD st.oldToNew i := by
                    simpa [stAdd] using
                      (nthD_append_left (xs := st.oldToNew) (ys := [j]) (i := i) hlt)
                  have hb := hinv.mapBound i hlt
                  have hltj : nthD st.oldToNew i < j := by
                    rw [hjDef]
                    exact hb
                  have hne : nthD st.oldToNew i ≠ j := by
                    intro hEq
                    omega
                  have hupdNew :
                      newEnvAdd (nthD st.oldToNew i) =
                        newEnv (nthD st.oldToNew i) :=
                    updateEnv_other newEnv j
                      (evalRow inp opEval newEnv (Row.op fn ver args'))
                      (nthD st.oldToNew i) hne
                  have hiNe : i ≠ n := by
                    have hlen := hinv.lenMap
                    intro hEq
                    omega
                  have hupdOld :
                      updateEnv oldEnv n
                        (evalRow inp opEval oldEnv (Row.op fn ver args)) i = oldEnv i :=
                    updateEnv_other oldEnv n
                      (evalRow inp opEval oldEnv (Row.op fn ver args)) i hiNe
                  rw [hnd, hupdNew, hupdOld]
                  exact hinv.envMatch i hlt
                · have hieq : i = st.oldToNew.length := by omega
                  subst i
                  have hself : nthD stAdd.oldToNew st.oldToNew.length = j := by
                    simpa [stAdd] using nthD_append_singleton_self st.oldToNew j
                  rw [hself, hnewAddJ]
                  have hnEq : st.oldToNew.length = n := hinv.lenMap
                  simp [hnEq, updateEnv_same]
              keyVal := by
                intro t ht key0 hget0
                have ht' : t < st.keys.length + 1 := by
                  simpa [stAdd] using ht
                by_cases hlt : t < st.keys.length
                · have hgetOld : nthOpt st.keys t = some key0 := by
                    have htmp := hget0
                    change nthOpt (st.keys ++ [Key.op fn ver args']) t = some key0 at htmp
                    rw [nthOpt_append_left st.keys [Key.op fn ver args'] t hlt] at htmp
                    exact htmp
                  have hkf : KeyForwardAt t key0 := hinv.keysFwd t hlt key0 hgetOld
                  have htj : t < j := by
                    rw [← hkeyLenJ]
                    exact hlt
                  have hkj : KeyForwardAt j key0 :=
                    KeyForwardAt_mono (by omega) hkf
                  have hne : t ≠ j := by
                    intro hEq
                    omega
                  have hupdNew : newEnvAdd t = newEnv t :=
                    updateEnv_other newEnv j
                      (evalRow inp opEval newEnv (Row.op fn ver args')) t hne
                  have hupdKey :
                      evalKey inp opEval newEnvAdd key0 =
                        evalKey inp opEval newEnv key0 :=
                    evalKey_updateEnv_of_lt inp opEval newEnv j
                      (evalRow inp opEval newEnv (Row.op fn ver args')) key0 hkj
                  rw [hupdNew, hupdKey]
                  exact hinv.keyVal t hlt key0 hgetOld
                · have hteq : t = st.keys.length := by omega
                  subst t
                  have hgetNew :
                      nthOpt stAdd.keys st.keys.length =
                        some (Key.op fn ver args') := by
                    have hself :=
                      nthOpt_append_singleton_self st.keys (Key.op fn ver args')
                    simpa [stAdd] using hself
                  rw [hgetNew] at hget0
                  cases hget0
                  have hupdKeyNew :
                      evalKey inp opEval newEnvAdd (Key.op fn ver args') =
                        evalKey inp opEval newEnv (Key.op fn ver args') :=
                    evalKey_updateEnv_of_lt inp opEval newEnv j
                      (evalRow inp opEval newEnv (Row.op fn ver args'))
                      (Key.op fn ver args') hkeyFwdJ
                  rw [hkeyLenJ, hnewAddKey, hupdKeyNew]
              newRun := by
                have hrun := runRows_append_single inp opEval st.rows
                  (Row.op fn ver args')
                rw [← hinv.newRun] at hrun
                have hrun' :
                    runRows inp opEval 0 zeroEnv stAdd.rows = newEnvAdd := by
                  simpa [stAdd, newEnvAdd, j] using hrun
                exact hrun'.symm
            }

theorem buildAux_spec (inp : Nat -> Nat)
    (opEval : Nat -> Nat -> List Nat -> Nat) :
    ∀ (table : List Row) (st : BuildState) (n : Nat) (oldEnv newEnv : Env),
      Inv inp opEval n oldEnv newEnv st ->
      ValidFrom n table ->
      ∃ st' newEnv',
        buildAux st table = some st' ∧
        Inv inp opEval (n + table.length)
          (runRows inp opEval n oldEnv table) newEnv' st' := by
  intro table
  induction table with
  | nil =>
      intro st n oldEnv newEnv hinv hvalid
      refine ⟨st, newEnv, ?_, ?_⟩
      · rfl
      · simpa [runRows] using hinv
  | cons r rs ih =>
      intro st n oldEnv newEnv hinv hvalid
      change Earlier n r ∧ ValidFrom (n + 1) rs at hvalid
      obtain ⟨hr, hvalidRest⟩ := hvalid
      let oldEnv1 : Env := updateEnv oldEnv n (evalRow inp opEval oldEnv r)
      obtain ⟨st1, newEnv1, hstep, hinv1⟩ :=
        step_spec inp opEval (r := r) hinv hr
      have hinv1' : Inv inp opEval (n + 1) oldEnv1 newEnv1 st1 := hinv1
      obtain ⟨st2, newEnv2, hbuild, hinv2⟩ :=
        ih st1 (n + 1) oldEnv1 newEnv1 hinv1' hvalidRest
      refine ⟨st2, newEnv2, ?_, ?_⟩
      · show (match step st r with
              | none => none
              | some st' => buildAux st' rs) = some st2
        rw [hstep]
        exact hbuild
      · have harith : n + (r :: rs).length = (n + 1) + rs.length := by
          simp only [List.length_cons]
          omega
        have hrunOld : runRows inp opEval n oldEnv (r :: rs) =
            runRows inp opEval (n + 1) oldEnv1 rs := rfl
        rw [harith, hrunOld]
        exact hinv2

theorem build_invariant (inp : Nat -> Nat)
    (opEval : Nat -> Nat -> List Nat -> Nat)
    {table : List Row} {st : BuildState}
    (hvalid : ValidFrom 0 table) (hbuild : build table = some st) :
    Inv inp opEval table.length
      (runRows inp opEval 0 zeroEnv table)
      (runRows inp opEval 0 zeroEnv st.rows) st := by
  have hinit : Inv inp opEval 0 zeroEnv zeroEnv emptyState := by
    refine {
      lenMap := rfl
      keysMap := rfl
      keysLen := rfl
      rowsFwd := ?_
      keysFwd := ?_
      mapBound := ?_
      envMatch := ?_
      keyVal := ?_
      newRun := rfl
    }
    · intro j hj
      change j < 0 at hj
      exact absurd hj (Nat.not_lt_zero j)
    · intro j hj
      change j < 0 at hj
      exact absurd hj (Nat.not_lt_zero j)
    · intro i hi
      change i < 0 at hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro i hi
      change i < 0 at hi
      exact absurd hi (Nat.not_lt_zero i)
    · intro j hj
      change j < 0 at hj
      exact absurd hj (Nat.not_lt_zero j)
  have hbuildAux : buildAux emptyState table = some st := by
    simpa [build] using hbuild
  obtain ⟨st', newEnv, hb, hinv⟩ :=
    buildAux_spec inp opEval table emptyState 0 zeroEnv zeroEnv hinit hvalid
  rw [hbuildAux] at hb
  injection hb with hst
  subst st'
  have hinv' : Inv inp opEval table.length
      (runRows inp opEval 0 zeroEnv table) newEnv st := by
    simpa using hinv
  rw [← hinv'.newRun]
  exact hinv'

theorem build_forward {table : List Row} {st : BuildState}
    (hvalid : ValidFrom 0 table) (hbuild : build table = some st) :
    RowsForward st.rows :=
  (build_invariant (fun _ => 0) (fun _ _ _ => 0) hvalid hbuild).rowsFwd

theorem build_map_length {table : List Row} {st : BuildState}
    (hvalid : ValidFrom 0 table) (hbuild : build table = some st) :
    st.oldToNew.length = table.length :=
  (build_invariant (fun _ => 0) (fun _ _ _ => 0) hvalid hbuild).lenMap

theorem build_map_in_range {table : List Row} {st : BuildState}
    (hvalid : ValidFrom 0 table) (hbuild : build table = some st) :
    ∀ i, i < table.length -> nthD st.oldToNew i < st.rows.length := by
  intro i hi
  have hinv := build_invariant (fun _ => 0) (fun _ _ _ => 0) hvalid hbuild
  have hiMap : i < st.oldToNew.length := by
    rw [hinv.lenMap]
    exact hi
  exact hinv.mapBound i hiMap

theorem build_value_preserved (inp : Nat -> Nat)
    (opEval : Nat -> Nat -> List Nat -> Nat)
    {table : List Row} {st : BuildState}
    (hvalid : ValidFrom 0 table) (hbuild : build table = some st) :
    ∀ i, i < table.length ->
      runRows inp opEval 0 zeroEnv st.rows (nthD st.oldToNew i) =
        runRows inp opEval 0 zeroEnv table i := by
  intro i hi
  have hinv := build_invariant inp opEval hvalid hbuild
  have hiMap : i < st.oldToNew.length := by
    rw [hinv.lenMap]
    exact hi
  exact hinv.envMatch i hiMap

def buildMap (table : List Row) : Option (List Nat) :=
  match build table with
  | none => none
  | some st => some st.oldToNew

def naiveVersionKey : Key -> Key
  | .input s => .input s
  | .op fn _ args => .op fn 0 args

def demoInput : Nat -> Nat := fun s => s + 1

def versionOpEval (_fn ver : Nat) (vals : List Nat) : Nat :=
  match vals with
  | [] => ver
  | v :: _ => ver + v

def versionTable : List Row :=
  [Row.input 0, Row.op 7 1 [0], Row.op 7 2 [0]]

theorem version_counterexample :
    buildMap versionTable = some [0, 1, 2] ∧
    naiveVersionKey (Key.op 7 1 [0]) = naiveVersionKey (Key.op 7 2 [0]) ∧
    runRows demoInput versionOpEval 0 zeroEnv versionTable 1 = 2 ∧
    runRows demoInput versionOpEval 0 zeroEnv versionTable 2 = 3 := by
  decide

def dedupArgs : List Nat -> List Nat
  | [] => []
  | a :: as =>
      if a ∈ as then dedupArgs as else a :: dedupArgs as

def naiveDedupKey : Key -> Key
  | .input s => .input s
  | .op fn ver args => .op fn ver (dedupArgs args)

def sumVals : List Nat -> Nat
  | [] => 0
  | v :: vs => v + sumVals vs

def dedupOpEval (_fn _ver : Nat) (vals : List Nat) : Nat :=
  sumVals vals

def dedupTable : List Row :=
  [Row.input 0, Row.op 9 1 [0], Row.op 9 1 [0, 0]]

theorem dedup_counterexample :
    buildMap dedupTable = some [0, 1, 2] ∧
    naiveDedupKey (Key.op 9 1 [0]) =
      naiveDedupKey (Key.op 9 1 [0, 0]) ∧
    runRows demoInput dedupOpEval 0 zeroEnv dedupTable 1 = 1 ∧
    runRows demoInput dedupOpEval 0 zeroEnv dedupTable 2 = 2 := by
  decide

end VersionedSharing
