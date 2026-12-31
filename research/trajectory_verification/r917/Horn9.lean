import Init

namespace Horn9

structure Rule where
  head : Nat
  body : List Nat
  deriving DecidableEq

abbrev State := Nat → Bool
def le (s t : State) := ∀ i, s i = true → t i = true
def closed (rs : List Rule) (s : State) :=
  ∀ r ∈ rs, (∀ i ∈ r.body, s i = true) → s r.head = true

def step (rs : List Rule) (s : State) : State :=
  fun i => s i || rs.any fun r => decide (r.head = i) && r.body.all s

private theorem how (rs : List Rule) (s : State) (i : Nat) :
    step rs s i = true ↔ s i = true ∨
      ∃ r ∈ rs, r.head = i ∧ ∀ j ∈ r.body, s j = true := by
  simp [step,List.any_eq_true,List.all_eq_true]

def rounds (rs : List Rule) (s : State) : Nat → State
  | 0 => s
  | n+1 => rounds rs (step rs s) n

def deficit (rs : List Rule) (s : State) := (rs.filter fun r => !s r.head).length

theorem contains (rs : List Rule) (s : State) (n : Nat) : le s (rounds rs s n) := by
  induction n generalizing s with
  | zero => exact fun _ h => h
  | succ n ih =>
    intro i h
    exact ih (step rs s) i ((how _ _ _).mpr (.inl h))

theorem minimal (rs : List Rule) (s t : State) (n : Nat) (sub : le s t)
    (cl : closed rs t) : le (rounds rs s n) t := by
  induction n generalizing s with
  | zero => exact sub
  | succ n ih =>
    apply ih
    intro i h
    rcases (how _ _ _).mp h with g | ⟨r,m,rfl,p⟩
    · exact sub _ g
    · exact cl r m fun j hj => sub _ (p j hj)

private theorem drop (rs : List Rule) (s : State) (bad : ¬ closed rs s) :
    deficit rs (step rs s) < deficit rs s := by
  let live := rs.filter (fun r => !s r.head)
  have eq : rs.filter (fun r => ! step rs s r.head) =
      live.filter (fun r => ! step rs s r.head) := by
    unfold live
    rw [List.filter_filter]
    apply List.filter_congr
    intro r _
    cases e : s r.head <;> simp [step,e]
  unfold deficit
  rw [eq]
  apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
  intro same
  have all := List.length_filter_eq_length_iff.mp same
  apply bad
  intro r hr p
  cases e : s r.head with
  | true => rfl
  | false =>
    have h := all r (by simp [live,hr,e])
    have next := (how rs s r.head).mpr (.inr ⟨r,hr,rfl,p⟩)
    simp [next] at h

theorem saturates (rs : List Rule) (s : State) (n : Nat) (h : deficit rs s ≤ n) :
    closed rs (rounds rs s n) := by
  by_cases fixed : closed rs s
  · exact fun r hr body => contains rs s n r.head (fixed r hr
      fun j hj => minimal rs s s n (fun _ t => t) fixed j (body j hj))
  · induction n generalizing s with
    | zero =>
      have z := drop rs s fixed
      omega
    | succ n ih =>
      rw [rounds]
      by_cases ok : closed rs (step rs s)
      · let t := step rs s
        exact fun r hr body => contains rs t n r.head (ok r hr
          fun j hj => minimal rs t t n (fun _ u => u) ok j (body j hj))
      · exact ih _ (by have z := drop rs s fixed; omega) ok

def full (rs : List Rule) (s : State) := rounds rs s rs.length

theorem fixed (rs : List Rule) (s : State) : closed rs (full rs s) :=
  saturates rs s _ (List.length_filter_le _ _)

-- One edge per occurrence. Include inactive old rules and new rules.
def edges (rs : List Rule) :=
  rs.flatMap fun r => r.body.map fun k => Rule.mk r.head [k]

def delta (old new : List Rule) (s t : State) : State :=
  fun i => (s i != t i) ||
    (old ++ new).any fun r => decide (r.head = i ∧ ¬(r ∈ old ↔ r ∈ new))

def affected (old new : List Rule) (s t : State) :=
  full (edges (old ++ new)) (delta old new s t)

variable {old new : List Rule} {s t : State}

private theorem unchanged {k : Nat} (h : affected old new s t k = false) :
    s k = t k ∧ ∀ r : Rule, r.head = k → (r ∈ old ↔ r ∈ new) := by
  have start : delta old new s t k = false := by
    cases e : delta old new s t k with
    | false => rfl
    | true =>
      have y := contains (edges (old ++ new)) (delta old new s t)
        (edges (old ++ new)).length k e
      change affected old new s t k = true at y
      rw [h] at y
      contradiction
  simp [delta] at start
  grind

private theorem parents {r : Rule} (mem : r ∈ old ++ new)
    (out : affected old new s t r.head = false) (i : Nat) (hi : i ∈ r.body) :
    affected old new s t i = false := by
  cases h : affected old new s t i with
  | false => rfl
  | true =>
    have edge : Rule.mk r.head [i] ∈ edges (old ++ new) := by
      exact List.mem_flatMap.mpr ⟨r,mem,List.mem_map.mpr ⟨i,hi,rfl⟩⟩
    have k := fixed (edges (old ++ new)) (delta old new s t) _ edge
      (fun j hj => by rw [List.mem_singleton.mp hj]; exact h)
    exact Bool.noConfusion (out.symm.trans k)

-- Outside the union cone, every finite proof under one snapshot
-- transports to the other, regardless of the number of rounds taken.
private theorem outside (n : Nat) (a : State)
    (init : ∀ i, affected old new s t i = false → a i = true → full new t i = true) :
    ∀ i, affected old new s t i = false →
      rounds old a n i = true → full new t i = true := by
  induction n generalizing a with
  | zero => exact init
  | succ n ih =>
    apply ih
    intro i out yes
    rcases (how _ _ _).mp yes with e | ⟨r,mem,rfl,h⟩
    · exact init i out e
    · exact fixed new t r ((unchanged out).2 r rfl |>.mp mem)
        fun j hj => init j (parents (List.mem_append.mpr (.inl mem)) out j hj) (h j hj)

def seed (old new : List Rule) (s t : State) : State :=
  fun k => if affected old new s t k then t k else full old s k

def localRules (old new : List Rule) (s t : State) :=
  new.filter fun r => affected old new s t r.head

def refresh (old new : List Rule) (s t : State) :=
  full (localRules old new s t) (seed old new s t)

theorem rederived (old new : List Rule) (s t : State) :
    refresh old new s t = full new t := by
  have oldSafe := outside (old:=old) (new:=new) (s:=s) (t:=t) old.length s
    (fun i out h => contains new t _ _ ((unchanged out).1 ▸ h))
  let localR := localRules old new s t
  let init := seed old new s t
  let result := full localR init
  have safe : le init (full new t) := by
    intro i hi
    simp only [init,seed] at hi
    cases e : affected old new s t i
    · exact oldSafe i e (by simpa [e] using hi)
    · exact contains new t _ i (by simpa [e] using hi)
  have below : le result (full new t) :=
    minimal localR init _ _ safe (fun r hr => fixed new t r (List.mem_filter.mp hr).1)
  have untouched : ∀ i, affected old new s t i = false →
      result i = true → full old s i = true := by
    let bound : State := fun i => affected old new s t i || full old s i
    have l : le init bound := by
      intro i h
      cases e : affected old new s t i <;> simp [bound,init,seed,e] at h ⊢
      exact h
    have cl : closed localR bound := by
      intro r hr _
      exact Bool.or_eq_true_iff.mpr (.inl (List.mem_filter.mp hr).2)
    intro i out h
    have y := minimal localR init bound localR.length l cl i h
    simpa [bound,out] using y
  have sub : le t result := by
    intro i h
    apply contains localR init _
    unfold init seed
    cases e : affected old new s t i
    · have a : s i = true := (unchanged e).1.trans h
      exact contains old s _ i a
    · exact h
  have closedAll : closed new result := by
    intro r hr body
    cases e : affected old new s t r.head
    · have was := (unchanged e).2 r rfl |>.mpr hr
      have proof := fixed old s r was fun i hi =>
        untouched i (parents (List.mem_append.mpr (.inr hr)) e i hi) (body i hi)
      apply contains localR init _
      simpa [init,seed,e] using proof
    · exact fixed localR init r (List.mem_filter.mpr ⟨hr,e⟩) body
  have above : le (full new t) result := minimal new t _ _ sub closedAll
  funext i
  exact Bool.eq_iff_iff.mpr ⟨below i,above i⟩


-- A cached call consumes the old closure, not the answer for the new pack.
def withCache (old new : List Rule) (s t cache : State) :=
  let cone := affected old new s t
  full (new.filter (fun r => cone r.head)) (fun k => if cone k then t k else cache k)

theorem cached (old new : List Rule) (s t : State) :
    withCache old new s t (full old s) = full new t := rederived old new s t

private def yes (ns : List Nat) : State := fun k => decide (k ∈ ns)
private def alt : List Rule := [⟨3,[1]⟩,⟨3,[2]⟩]
private def cycle : List Rule := [⟨3,[1]⟩,⟨1,[3]⟩]

theorem challenges :
    affected alt alt (yes [1,2]) (yes [2]) 3 = true ∧
    refresh alt alt (yes [1,2]) (yes [2]) 3 = true ∧
    full cycle (yes [1]) 3 = true ∧
    refresh cycle cycle (yes [1]) (yes []) 3 = false ∧
    refresh [] alt (yes [1]) (yes [1]) 3 = true ∧
    refresh alt [] (yes [1]) (yes [1]) 3 = false := by
  decide +kernel

-- Finite defense approximants under attack edges, independent of Horn.
def defended (att : Nat → List Nat) (s : State) (x : Nat) :=
  (att x).all fun y => (att y).any s

def ground (att : Nat → List Nat) : Nat → State
  | 0 => fun _ => false
  | n+1 => defended att (ground att n)

theorem ancestors (a b : Nat → List Nat) (D : Nat → Prop)
    (same : ∀ i, D i → a i = b i)
    (closedD : ∀ i, D i → ∀ j ∈ a i, D j)
    (n i : Nat) (inside : D i) : ground a n i = ground b n i := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    simp only [ground,defended,← same i inside]
    apply Bool.eq_iff_iff.mpr
    simp only [List.all_eq_true,List.any_eq_true]
    apply forall_congr'
    intro j
    apply forall_congr'
    intro hj
    have dj := closedD i inside j hj
    rw [← same j dj]
    apply exists_congr
    intro k
    exact and_congr_right fun hk => by rw [ih k (closedD j dj k hk)]

-- Under stable semantics membership iff no selected attacker exists.
def stable (nodes : List Nat) (att : Nat → List Nat) (s : State) :=
  ∀ i ∈ nodes, s i = !((att i).any s)

theorem disconnectedAttack :
    let a := fun _ : Nat => ([] : List Nat)
    let b := fun i : Nat => if i = 2 then [2] else []
    a 1 = b 1 ∧ stable [1] a (yes [1]) ∧ ¬∃ s, stable [1,2] b s := by
  refine ⟨rfl,?_,?_⟩
  · intro i h
    rw [List.mem_singleton.mp h]
    rfl
  · rintro ⟨s,h⟩
    have e := h 2 (by simp)
    simp at e

end Horn9
