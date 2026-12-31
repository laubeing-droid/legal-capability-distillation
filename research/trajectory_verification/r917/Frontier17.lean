import Init

namespace Frontier17

-- Fixed signed snapshot. Priority and relevance are resolved before
-- constructing the complete list of incoming defeat edges.
abbrev Info := Nat → Option Bool
abbrev World := Nat → Bool
abbrev Premises := Nat → List (Nat × Bool)
abbrev Graph := Nat → List Nat

def extendsInfo (s : Info) (w : World) := ∀ k b, s k = some b → w k = b

def active (p : Premises) (w : World) (i : Nat) :=
  (p i).all fun q => w q.1 == q.2
def live (p : Premises) (s : Info) (i : Nat) :=
  (p i).all fun q => s q.1 != some (!q.2)
def ready (p : Premises) (s : Info) (i : Nat) :=
  (p i).all fun q => s q.1 == some q.2

theorem sandwich (p : Premises) (s : Info) (w : World) (ext : extendsInfo s w) (i : Nat) :
    (ready p s i = true → active p w i = true) ∧
    (active p w i = true → live p s i = true) := by
  simp only [ready,active,live,List.all_eq_true,beq_iff_eq,bne_iff_ne]
  constructor
  · intro h q m
    exact ext _ _ (h q m)
  · intro h q m bad
    have e := (h q m).symm.trans (ext _ _ bad)
    exact (Bool.not_eq_self _).mp e.symm

-- Lower and upper activity play different roles. Even a formally
-- unproved attacker must be covered if it remains possible.
def stages (g : Graph) (lo hi : World) : Nat → World
  | 0 => fun _ => false
  | n+1 => fun i => lo i && (g i).all fun j =>
    !hi j || (g j).any (stages g lo hi n)

theorem refine (g : Graph) (a b c d : World)
    (low : ∀ i, a i = true → c i = true)
    (high : ∀ i, d i = true → b i = true)
    (n i : Nat) : stages g a b n i = true → stages g c d n i = true := by
  induction n generalizing i with
  | zero => simp [stages]
  | succ n ih =>
    simp only [stages,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,
      Bool.not_eq_true',List.any_eq_true]
    rintro ⟨e,h⟩
    refine ⟨low _ e,?_⟩
    intro j hj
    rcases h j hj with z | ⟨k,hk,h⟩
    · left
      cases r : d j
      · rfl
      · rw [high _ r] at z
        contradiction
    · exact .inr ⟨k,hk,ih _ h⟩

theorem increasing (g : Graph) (a b : World) (n i : Nat) :
    stages g a b n i = true → stages g a b (n+1) i = true := by
  induction n generalizing i with
  | zero => simp [stages]
  | succ n ih =>
    simp only [stages,Bool.and_eq_true,List.all_eq_true,Bool.or_eq_true,List.any_eq_true] at ih ⊢
    rintro ⟨e,h⟩
    refine ⟨e,?_⟩
    intro j hj
    rcases h j hj with z | ⟨k,hk,h⟩
    · exact .inl z
    · exact .inr ⟨k,hk,ih _ h⟩

def truth (g : Graph) (p : Premises) (w : World) := stages g (active p w) (active p w)
def secure (g : Graph) (p : Premises) (s : Info) := stages g (ready p s) (live p s)

theorem sufficient (g : Graph) (p : Premises) (s : Info) (w : World)
    (ext : extendsInfo s w) (n i : Nat) :
    secure g p s n i = true → truth g p w n i = true :=
  refine g _ _ _ _ (fun j => (sandwich p s w ext j).1)
    (fun j => (sandwich p s w ext j).2) n i

-- Set inactive nodes to false. This is deletion with stable IDs,
-- leaving other adjacency lists and every independent obligation intact.
def pruned (p : Premises) (s : Info) (w : World) : World :=
  fun i => live p s i && active p w i

theorem pruning (g : Graph) (p : Premises) (s : Info) (w : World)
    (ext : extendsInfo s w) :
    stages g (pruned p s w) (pruned p s w) = truth g p w := by
  have eq : pruned p s w = active p w := by
    funext i
    cases h : active p w i
    · simp [pruned,h]
    · simp [pruned,h,(sandwich p s w ext i).2 h]
  rw [eq]
  rfl

-- A complete finite world certificate stores its witnesses by world.
-- None means hold. No common factual proof or legal authority is inferred.
def evidence (g : Graph) (p : Premises) (n : Nat) (ids : List Nat)
    (ws : List World) : Option (List Nat) :=
  match ws with
  | [] => none
  | _::_ => ws.mapM fun w => ids.find? (truth g p w n)

private theorem extract (g : Graph) (p : Premises) (n : Nat) (ids : List Nat)
    (ws : List World) :
    (∃ ys, ws.mapM (fun w => ids.find? (truth g p w n)) = some ys) ↔
      ∀ w ∈ ws, ∃ i ∈ ids, truth g p w n i = true := by
  induction ws with
  | nil => simp
  | cons w ws ih =>
    simp only [List.forall_mem_cons,← ih,List.mapM_cons]
    cases e : ids.find? (truth g p w n) with
    | none =>
      have a := List.find?_eq_none.mp e
      simp
      exact fun x m b => False.elim (a x m b)
    | some i =>
      have a := List.mem_of_find?_eq_some e
      have b := List.find?_some e
      have z : ∃ j ∈ ids, truth g p w n j = true := ⟨i,a,b⟩
      simp [z]
      cases ws.mapM (fun w => ids.find? (truth g p w n)) <;> simp

theorem complete (g : Graph) (p : Premises) (n : Nat) (ids : List Nat)
    (ws : List World) :
    (∃ ys, evidence g p n ids ws = some ys) ↔
      ws ≠ [] ∧ ∀ w ∈ ws, ∃ i ∈ ids, truth g p w n i = true := by
  cases ws with
  | nil => simp [evidence]
  | cons w ws =>
    exact (extract g p n ids (w::ws)).trans
      ⟨fun e => ⟨by simp,e⟩,fun e => e.2⟩

-- Independent checker of the returned witness vector. Dropping or padding
-- an identifier fails. Alternative valid witnesses are allowed.
def verify (g : Graph) (p : Premises) (n : Nat) (ids : List Nat) :
    List World → List Nat → Bool
  | [],[] => true
  | w::ws,i::is => decide (i ∈ ids) && truth g p w n i && verify g p n ids ws is
  | _,_ => false

theorem replay (g : Graph) (p : Premises) (n : Nat) (ids : List Nat)
    (ws : List World) (ys : List Nat)
    (got : evidence g p n ids ws = some ys) :
    ws ≠ [] ∧ verify g p n ids ws ys = true := by
  have nonempty := ((complete _ _ _ _ _).mp ⟨ys,got⟩).1
  refine ⟨nonempty,?_⟩
  have h : ws.mapM (fun w => ids.find? (truth g p w n)) = some ys := by
    cases ws
    · contradiction
    · exact got
  clear got nonempty
  induction ws generalizing ys with
  | nil =>
    simp at h
    subst ys
    rfl
  | cons w ws ih =>
    cases e : ids.find? (truth g p w n) with
    | none => simp [e] at h
    | some i =>
      cases a : ws.mapM (fun w => ids.find? (truth g p w n)) with
      | none => simp [e,a] at h
      | some more =>
        simp [e,a] at h
        subst ys
        simp [verify,List.mem_of_find?_eq_some e,List.find?_some e,ih _ a]

private def blank : Info := fun _ => none
private def bit (b : Bool) : World := fun _ => b
private def splitSupport : Premises := fun i => [(0,i == 0)]
private def noEdge : Graph := fun _ => []
private def chain : Graph := fun i => if i < 2 then [i+1] else []
private def shared : Premises := fun i => if i = 0 then [] else [(0,true)]

theorem alternatives :
    (∀ w, truth noEdge splitSupport w 1 0 || truth noEdge splitSupport w 1 1) ∧
    (∀ i, ready splitSupport blank i = false) ∧
    evidence noEdge splitSupport 1 [0,1] [bit false,bit true] = some [1,0] := by
  refine ⟨?_,fun _ => rfl,rfl⟩
  intro w
  cases h : w 0 <;> simp [truth,stages,active,noEdge,splitSupport,h]

theorem correlated :
    (∀ w, truth chain shared w 2 0 = true) ∧
    (∀ n, secure chain shared blank n 0 = false) ∧
    live shared blank 1 = true ∧ ready shared blank 2 = false := by
  refine ⟨?_,?_,rfl,rfl⟩
  · intro w
    cases h : w 0 <;> simp [truth,stages,active,shared,chain,h]
  · intro n
    cases n with
    | zero => rfl
    | succ m => cases m <;> rfl

theorem unopposedMistake :
    let g : Graph := fun i => if i = 0 then [1] else []
    ready shared blank 0 = true ∧ truth g shared (bit false) 2 0 = true ∧
    truth g shared (bit true) 2 0 = false ∧
    evidence g shared 2 [0] [bit false] = some [0] ∧
    evidence g shared 2 [0] [bit false,bit true] = none ∧
    evidence g shared 2 [0] [] = none ∧
    live shared (fun _ => some false) 1 = false ∧
    active shared (bit true) 1 = true := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem unresolvedCycle :
    let g : Graph := fun i => [i]
    ∀ n, truth g shared (bit true) n 0 = false := by
  intro g n
  induction n with
  | zero => rfl
  | succ n ih => simp [truth,stages,g,active,shared,bit] at ih ⊢; exact ih

end Frontier17
