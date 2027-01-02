import HornTickets
namespace RuleDelta
open HornTickets
variable {n : Nat}

-- A missing rule head uses the empty list. A fact uses an empty body.
structure Book (n : Nat) where
  rules : Rules n
  stamp : Fin n → List Nat

variable (a b : Book n)
def changed (i : Fin n) :=
  a.rules i ≠ b.rules i ∨ a.stamp i ≠ b.stamp i

instance (i : Fin n) : Decidable (changed a b i) := by unfold changed; infer_instance

def parents (i : Fin n) := (a.rules i).flatten

def signals (i : Fin n) : List (List (Fin n)) :=
  if changed a b i then [[]] else (parents b i).map fun j => [j]

def dirty := run (signals a b)

inductive Reach : Fin n → Prop
  | start (i : Fin n) (h : changed a b i) : Reach i
  | next (i j : Fin n) (edge : j ∈ parents a i ∨ j ∈ parents b i) (src : Reach j) : Reach i

theorem complete (i : Fin n) : dirty a b i = true ↔ Reach a b i := by
  unfold dirty
  rw [proofTree]
  constructor
  · intro h
    induction h with
    | use i xs m _ ih =>
      by_cases c : changed a b i
      · exact .start _ c
      simp only [signals,if_neg c,List.mem_map] at m
      obtain ⟨j,u,rfl⟩ := m
      exact .next _ j (.inr u) (ih j List.mem_cons_self)
  · intro h
    have seed (i : Fin n) (c : changed a b i) : Derivable (signals a b) i :=
      .use i [] (by simp [signals,c]) (by simp)
    induction h with
    | start i h => exact seed _ h
    | next i j edge _ ih =>
      by_cases c : changed a b i
      · exact seed _ c
      have e : a.rules i = b.rules i := Classical.byContradiction fun h => c (.inl h)
      have m : j ∈ parents b i := by simpa [parents,e] using edge
      exact .use i [j] (by simp [signals,c,m]) (by simpa)

theorem bothWays (i : Fin n) : dirty a b i = dirty b a i := by
  have one (v w : Book n) (h : Reach v w i) : Reach w v i := by
    induction h with
    | start j k => exact .start j (by unfold changed at *; grind)
    | next x y e _ ih => exact .next _ _ e.symm ih
  apply Bool.eq_iff_iff.mpr
  rw [complete,complete]
  exact ⟨one _ _,one _ _⟩

theorem kept (i : Fin n) (clean : dirty a b i = false) :
    a.rules i = b.rules i ∧ a.stamp i = b.stamp i ∧
    ∀ xs ∈ a.rules i, ∀ j ∈ xs, dirty a b j = false := by
  have outside : ¬ Reach a b i := fun h => by have := (complete a b i).mpr h; grind
  have eq : ¬ changed a b i := fun c => outside (.start i c)
  unfold changed at eq
  refine ⟨by grind,by grind,?_⟩
  intro xs m j h
  apply Bool.eq_false_iff.mpr
  exact fun k => outside (.next i j (.inl (List.mem_flatten.mpr ⟨_,m,h⟩)) ((complete _ _ _).mp k))

theorem migrate (i : Fin n) (h : Derivable a.rules i) (clean : dirty a b i = false) :
    Derivable b.rules i := by
  induction h with
  | use j xs m _ ih =>
    obtain ⟨e,_,deps⟩ := kept a b j clean
    exact .use j xs (e ▸ m) (fun k p => ih k p (deps xs m k p))

theorem reusable (i : Fin n) (clean : dirty a b i = false) :
    Derivable a.rules i ↔ Derivable b.rules i :=
  ⟨fun h => migrate a b i h clean,fun h => migrate b a i h (by rw [bothWays]; exact clean)⟩

-- Outside the changed cone read the cached answer as a constant.
-- Within the cone all old results are dropped, including recursive support.
def residual (cache : Fin n → Bool) : Rules n := fun i =>
  if dirty a b i then b.rules i else if cache i then [[]] else []

variable (cache : Fin n → Bool)
def valid := ∀ i, dirty a b i = false → (cache i = true ↔ Derivable a.rules i)

theorem localProof (ok : valid a b cache) (i : Fin n) :
    Derivable (residual a b cache) i ↔ Derivable b.rules i := by
  constructor
  · intro h
    induction h with
    | use j xs m _ ih =>
      cases c : dirty a b j with
      | true => exact .use j xs (by simpa [residual,c] using m) ih
      | false =>
        apply (reusable a b _ c).mp
        apply (ok _ c).mp
        cases e : cache j with
        | true => rfl
        | false => simp [residual,c,e] at m
  · intro h
    induction h with
    | use j xs m sub ih =>
      cases c : dirty a b j with
      | true => exact .use j xs (by simpa [residual,c] using m) ih
      | false =>
        have k := (ok _ c).mpr ((reusable a b _ c).mpr (.use _ _ m sub))
        exact .use j [] (by simp [residual,c,k]) (by simp)

theorem recompute (ok : valid a b cache) :
    run (residual a b cache) = run b.rules := by
  funext i
  apply Bool.eq_iff_iff.mpr
  rw [proofTree,proofTree,localProof a b cache ok]

theorem fromOld :
    run (residual a b (run a.rules)) = run b.rules :=
  recompute a b _ (fun i _ => proofTree _ i)

def queue := (List.finRange n).filter (dirty a b)

theorem scheduled (i : Fin n) : i ∈ queue a b ↔ Reach a b i := by
  simp [queue,complete]

theorem lostOrGained (i : Fin n) (h : run a.rules i ≠ run b.rules i) : i ∈ queue a b := by
  rw [scheduled,←complete]
  cases c : dirty a b i with
  | true => rfl
  | false =>
    apply False.elim
    apply h
    apply Bool.eq_iff_iff.mpr
    rw [proofTree,proofTree,reusable a b i c]

-- No change to any direct fact. Removing one dependency cuts all finite
-- proofs of vertex 1; adding another derives 2 and hence 3.
def before : Book 4 :=
  ⟨fun i => if i=0 then [[]] else if i=1 then [[0],[1]] else if i=3 then [[2]] else [],
   fun _ => []⟩

def after : Book 4 :=
  ⟨fun i => if i=0 then [[]] else if i=1 then [[1]] else if i=3 then [[2]] else [[0]],
   fun _ => []⟩

theorem simultaneous :
    queue before after = [1,2,3] ∧
    run before.rules 1 = true ∧ run after.rules 1 = false ∧
    run before.rules 3 = false ∧ run after.rules 3 = true := by
  decide +kernel

theorem sticky :
    (∀ i, [] ∈ before.rules i ↔ [] ∈ after.rules i) ∧
    fire after.rules (fun _ => true) = (fun _ => true) ∧
    (∀ xs : Fin 4 → Bool, xs 1 = true → fire after.rules xs 1 = true) ∧
    run after.rules 1 = false := by
  refine ⟨?_,?_,?_,simultaneous.2.2.1⟩
  · intro i
    by_cases a : i = 0 <;> by_cases b : i = 1 <;> by_cases c : i = 3 <;>
      simp [before,after,a,b,c]
  · funext i
    by_cases a : i = 0 <;> by_cases b : i = 1 <;> by_cases c : i = 3 <;>
      simp [after,fire,a,b,c]
  · intro xs h
    change (xs 1 && true || false) = true
    simp [h]

end RuleDelta
