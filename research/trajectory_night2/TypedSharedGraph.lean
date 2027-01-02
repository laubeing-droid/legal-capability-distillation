import Std

namespace TypedSharedGraph


-- Natural tags identify types; D is an arbitrary interpretation of those tags.
-- Unknown is the inner Option.none, distinct from a rejected raw graph (outer none).
abbrev Datum (D : Nat → Type) (t : Nat) := Option (D t)

inductive H (F : Nat → Type) : List Nat → Type where
  | nil : H F []
  | cons {t ts} : F t → H F ts → H F (t::ts)

inductive Ref (t : Nat) : List Nat → Type where
  | here {ts} : Ref t (t::ts)
  | there {u ts} : Ref t ts → Ref t (u::ts)

def Ref.index : Ref t Γ → Nat
  | .here => 0
  | .there r => r.index+1

def get : Ref t Γ → H F Γ → F t
  | .here, .cons x _ => x
  | .there r, .cons _ xs => get r xs

def hmap (f : ∀ {t}, F t → G t) : H F Γ → H G Γ
  | .nil => .nil
  | .cons x xs => .cons (f x) (hmap f xs)

def gather (rs : H (fun t => Ref t Γ) I) (xs : H F Γ) : H F I :=
  hmap (fun r => get r xs) rs

theorem get_hmap {F G : Nat → Type} (f : ∀ {t}, F t → G t) (r : Ref t Γ) (xs : H F Γ) :
    get r (hmap f xs) = f (get r xs) := by
  induction r with
  | here => cases xs; rfl
  | there r ih =>
    cases xs with
    | cons x xs => exact ih xs

theorem gather_hmap {F G : Nat → Type} (f : ∀ {t}, F t → G t)
    (rs : H (fun t => Ref t Γ) I) (xs : H F Γ) :
    gather rs (hmap f xs) = hmap f (gather rs xs) := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    simp only [gather,hmap,get_hmap] at ih ⊢
    rw [ih]

-- Source identifiers are stable positions in S. Raw topological row addresses
-- are positions from oldest to newest; the typed context stores newest first.
def refAt : (Γ : List Nat) → Nat → (t : Nat) → Option (Ref t Γ)
  | [], _, _ => none
  | u::us, 0, t => if h : t=u then some (by subst t; exact Ref.here) else none
  | _::us, i+1, t => (refAt us i t).map Ref.there

theorem refAt_ok (Γ : List Nat) (i t : Nat) :
    (refAt Γ i t).isSome = true ↔ Γ[i]? = some t := by
  induction Γ generalizing i with
  | nil => simp [refAt]
  | cons u us ih =>
    cases i with
    | zero => by_cases h : t=u <;> simp [refAt,h,eq_comm]
    | succ i => simpa [refAt] using ih i

theorem refAt_roundtrip (r : Ref t Γ) :
    refAt Γ r.index t = some r := by
  induction r with
  | here => simp [refAt,Ref.index]
  | there r ih => simp [refAt,Ref.index,ih]

theorem ref_index_unique (r s : Ref t Γ) (h : r.index=s.index) : r=s := by
  have hr := refAt_roundtrip r
  rw [h,refAt_roundtrip s] at hr
  exact (Option.some.inj hr).symm

theorem source_type_unique (ctx : List Nat) (i t u : Nat)
    (ht : (refAt ctx i t).isSome = true) (hu : (refAt ctx i u).isSome = true) : t=u := by
  exact Option.some.inj (((refAt_ok ctx i t).mp ht).symm.trans ((refAt_ok ctx i u).mp hu))

theorem shared_source_same (a : H D S) (r s : Ref t S) (h : r.index=s.index) :
    get r a = get s a := by rw [ref_index_unique r s h]

theorem reverse_position (n i : Nat) (h : i<n) :
    n-1-i < n ∧ n-1-(n-1-i)=i := by omega

def rowRefAt (Γ : List Nat) (i t : Nat) : Option (Ref t Γ) :=
  if i < Γ.length then refAt Γ (Γ.length-1-i) t else none

def RowOk (Γ : List Nat) (i t : Nat) : Prop :=
  i < Γ.length ∧ Γ[Γ.length-1-i]? = some t

theorem rowRefAt_ok (Γ : List Nat) (i t : Nat) :
    (rowRefAt Γ i t).isSome = true ↔ RowOk Γ i t := by
  by_cases h : i<Γ.length <;> simp [rowRefAt,RowOk,h,refAt_ok]

def resolveInputs (Γ : List Nat) : (I : List Nat) → List Nat →
    Option (H (fun t => Ref t Γ) I)
  | [], [] => some .nil
  | t::ts, i::is => do
    let r ← rowRefAt Γ i t
    let rs ← resolveInputs Γ ts is
    pure (.cons r rs)
  | _, _ => none

def InputsOk (Γ : List Nat) : List Nat → List Nat → Prop
  | [], [] => True
  | t::ts, i::is => RowOk Γ i t ∧ InputsOk Γ ts is
  | _, _ => False

theorem resolveInputs_ok (Γ I : List Nat) (ids : List Nat) :
    (resolveInputs Γ I ids).isSome = true ↔ InputsOk Γ I ids := by
  induction I generalizing ids with
  | nil => cases ids <;> simp [resolveInputs,InputsOk]
  | cons t ts ih =>
    cases ids with
    | nil => simp [resolveInputs,InputsOk]
    | cons i is =>
      have hr := rowRefAt_ok Γ i t
      have hs := ih is
      cases er : rowRefAt Γ i t <;> cases es : resolveInputs Γ ts is <;>
        simp_all [resolveInputs,InputsOk]

def wrapKnown (xs : H D I) : H (Datum D) I := hmap (fun v => some v) xs

def known : H (Datum D) I → Option (H D I)
  | .nil => some .nil
  | .cons x xs => do
    let v ← x
    let vs ← known xs
    pure (.cons v vs)

theorem known_wrapKnown (xs : H D I) : known (wrapKnown xs) = some xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [wrapKnown,hmap,known,wrapKnown] at ih ⊢; simp [ih]

-- For the original signature D(input types) -> D(output) + Unknown.
-- The caller explicitly chooses this lift for atoms defined only on known inputs.
def strictOp (f : H D I → Datum D t) (xs : H (Datum D) I) : Datum D t :=
  (known xs).bind f

theorem strict_known (f : H D I → Datum D t) (xs : H D I) :
    strictOp f (wrapKnown xs) = f xs := by simp [strictOp,known_wrapKnown]

theorem strict_unknown (f : H D I → Datum D t) (xs : H (Datum D) I)
    (h : known xs = none) : strictOp f xs = none := by simp [strictOp,h]

abbrev Assignment (D : Nat → Type) (S : List Nat) := H D S
abbrev Values (D : Nat → Type) (Γ : List Nat) := H (Datum D) Γ
abbrev Fns (D : Nat → Type) (S Γ : List Nat) :=
  H (fun t => Assignment D S → Datum D t) Γ

inductive Node (D : Nat → Type) (S Γ : List Nat) : Nat → Type where
  | source {t} (r : Ref t S) : Node D S Γ t
  | literal {t} (v : Datum D t) : Node D S Γ t
  | operation {t I} (rs : H (fun u => Ref u Γ) I)
      (f : Values D I → Datum D t) : Node D S Γ t

inductive RawNode (D : Nat → Type) (S : List Nat) : Nat → Type where
  | source {t} (id : Nat) : RawNode D S t
  | literal {t} (v : Datum D t) : RawNode D S t
  | operation {t I} (ids : List Nat)
      (f : Values D I → Datum D t) : RawNode D S t

def evalNode (n : Node D S Γ t) (a : Assignment D S) (xs : Values D Γ) : Datum D t :=
  match n with
  | .source r => some (get r a)
  | .literal v => v
  | .operation rs f => f (gather rs xs)

def resolveNode (Γ : List Nat) (n : RawNode D S t) : Option (Node D S Γ t) :=
  match n with
  | .source i => (refAt S i t).map Node.source
  | .literal v => some (.literal v)
  | .operation ids f => (resolveInputs Γ _ ids).map (fun rs => .operation rs f)

def NodeOk (Γ : List Nat) (n : RawNode D S t) : Prop :=
  match n with
  | .source i => S[i]? = some t
  | .literal _ => True
  | @RawNode.operation _ _ _ I ids _ => InputsOk Γ I ids

theorem resolveNode_ok (Γ : List Nat) (n : RawNode D S t) :
    (resolveNode Γ n).isSome = true ↔ NodeOk Γ n := by
  cases n with
  | source i => simpa [resolveNode,NodeOk] using refAt_ok S i t
  | literal v => simp [resolveNode,NodeOk]
  | operation ids f => simpa [resolveNode,NodeOk] using resolveInputs_ok Γ _ ids

-- Raw execution resolves addresses at the time of use. The inner none is
-- a valid Unknown result; only an outer none denotes malformed raw input.
def evalRawNode (n : RawNode D S t) (a : Assignment D S) (xs : Values D Γ) :
    Option (Datum D t) :=
  match n with
  | .source i => (refAt S i t).map (fun r => some (get r a))
  | .literal v => some v
  | .operation ids f => (resolveInputs Γ _ ids).map (fun rs => f (gather rs xs))

theorem evalRawNode_refines (raw : RawNode D S t) (n : Node D S Γ t)
    (h : resolveNode Γ raw = some n) (a : Assignment D S) (xs : Values D Γ) :
    evalRawNode raw a xs = some (evalNode n a xs) := by
  cases raw with
  | source i =>
    cases e : refAt S i t <;> simp [resolveNode,e] at h
    rename_i r
    subst n
    simp [evalRawNode,evalNode,e]
  | literal v =>
    simp [resolveNode] at h
    subst n; rfl
  | operation ids f =>
    simp only [resolveNode,Option.map_eq_some_iff] at h
    obtain ⟨rs,hr,rfl⟩ := h
    simp [evalRawNode,evalNode,hr]

inductive Plan (D : Nat → Type) (S : List Nat) : List Nat → List Nat → Type where
  | done {Γ} : Plan D S Γ Γ
  | step {Γ Δ t} (n : Node D S Γ t) (tail : Plan D S (t::Γ) Δ) : Plan D S Γ Δ

inductive RawPlan (D : Nat → Type) (S : List Nat) : List Nat → List Nat → Type where
  | done {Γ} : RawPlan D S Γ Γ
  | step {Γ Δ t} (n : RawNode D S t) (tail : RawPlan D S (t::Γ) Δ) : RawPlan D S Γ Δ

def execute (p : Plan D S Γ Δ) (a : Assignment D S) (xs : Values D Γ) : Values D Δ :=
  match p with
  | .done => xs
  | .step n tail => execute tail a (.cons (evalNode n a xs) xs)

def rawExecute (p : RawPlan D S Γ Δ) (a : Assignment D S) (xs : Values D Γ) :
    Option (Values D Δ) :=
  match p with
  | .done => some xs
  | .step n tail => do
    let v ← evalRawNode n a xs
    rawExecute tail a (.cons v xs)

def resolvePlan (p : RawPlan D S Γ Δ) : Option (Plan D S Γ Δ) :=
  match p with
  | .done => some .done
  | .step n tail => do
    let op ← resolveNode _ n
    let rest ← resolvePlan tail
    pure (.step op rest)

def PlanOk : RawPlan D S Γ Δ → Prop
  | .done => True
  | @RawPlan.step _ _ Γ _ _ n tail => NodeOk Γ n ∧ PlanOk tail

theorem resolvePlan_ok (p : RawPlan D S Γ Δ) :
    (resolvePlan p).isSome = true ↔ PlanOk p := by
  induction p with
  | done => simp [resolvePlan,PlanOk]
  | @step Γ Δ t n tail ih =>
    have hn := resolveNode_ok Γ n
    cases en : resolveNode Γ n <;> cases et : resolvePlan tail <;>
      simp_all [resolvePlan,PlanOk]

theorem rawExecute_refines (raw : RawPlan D S Γ Δ) (p : Plan D S Γ Δ)
    (h : resolvePlan raw = some p) (a : Assignment D S) (xs : Values D Γ) :
    rawExecute raw a xs = some (execute p a xs) := by
  induction raw with
  | done =>
    simp [resolvePlan] at h
    subst p; rfl
  | @step Γ Δ t n tail ih =>
    cases en : resolveNode Γ n <;> simp [resolvePlan,en] at h
    rename_i op
    cases et : resolvePlan tail <;> simp [et] at h
    rename_i rest
    subst p
    have hv := evalRawNode_refines n op en a xs
    simp [rawExecute,execute,hv,ih rest et]

-- The compiler assigns each earlier row a typed function of the SAME assignment.
-- There is no per-branch fresh variable and no disjoint-subtree assumption.
def evalFns (a : Assignment D S) (fs : Fns D S Γ) : Values D Γ :=
  hmap (fun f => f a) fs

def constFns (xs : Values D Γ) : Fns D S Γ :=
  hmap (fun v _ => v) xs

theorem constFns_correct (a : Assignment D S) (xs : Values D Γ) :
    evalFns a (constFns xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [evalFns,constFns,hmap] at ih ⊢; rw [ih]

def compileNode (n : Node D S Γ t) (fs : Fns D S Γ) : Assignment D S → Datum D t :=
  match n with
  | .source r => fun a => some (get r a)
  | .literal v => fun _ => v
  | .operation rs f => fun a => f (evalFns a (gather rs fs))

theorem compileNode_correct (n : Node D S Γ t) (fs : Fns D S Γ)
    (a : Assignment D S) :
    compileNode n fs a = evalNode n a (evalFns a fs) := by
  cases n with
  | source r => rfl
  | literal v => rfl
  | operation rs f =>
    simp only [compileNode,evalNode,evalFns]
    rw [gather_hmap]

def compile (p : Plan D S Γ Δ) (fs : Fns D S Γ) : Fns D S Δ :=
  match p with
  | .done => fs
  | .step n tail => compile tail (.cons (compileNode n fs) fs)

theorem compile_correct (p : Plan D S Γ Δ) (fs : Fns D S Γ)
    (a : Assignment D S) :
    evalFns a (compile p fs) = execute p a (evalFns a fs) := by
  induction p with
  | done => rfl
  | step n tail ih =>
    simp only [compile,execute]
    rw [ih]
    change execute tail a (.cons (compileNode n fs a) (evalFns a fs)) =
      execute tail a (.cons (evalNode n a (evalFns a fs)) (evalFns a fs))
    rw [compileNode_correct]

structure Graph (D : Nat → Type) (S Z O : List Nat) where
  internal : List Nat
  body : Plan D S Z internal
  exits : H (fun t => Ref t internal) O

def actualOutputs (g : Graph D S Z O) (z : Values D Z) (a : Assignment D S) : Values D O :=
  gather g.exits (execute g.body a z)

def compiledOutputs (g : Graph D S Z O) (z : Values D Z) (a : Assignment D S) : Values D O :=
  evalFns a (gather g.exits (compile g.body (constFns z)))

theorem compiled_outputs_correct (g : Graph D S Z O) (z : Values D Z)
    (a : Assignment D S) : compiledOutputs g z a = actualOutputs g z a := by
  simp only [compiledOutputs,actualOutputs,evalFns]
  rw [← gather_hmap]
  change gather g.exits (evalFns a (compile g.body (constFns z))) = _
  rw [compile_correct,constFns_correct]

theorem compiled_outputs_from_raw (raw : RawPlan D S Z Δ) (p : Plan D S Z Δ)
    (h : resolvePlan raw = some p) (exits : H (fun t => Ref t Δ) O)
    (z : Values D Z) (a : Assignment D S) :
    (rawExecute raw a z).map (gather exits) =
      some (compiledOutputs ⟨Δ,p,exits⟩ z a) := by
  rw [rawExecute_refines raw p h,compiled_outputs_correct]
  rfl

-- Explicit finite route domains, one value per numbered source position.
-- Intermediate types can be arbitrary; source enumeration is finite.
abbrev Domains (D : Nat → Type) (S : List Nat) := H (fun t => List (D t)) S

def Allowed : Domains D S → Assignment D S → Prop
  | .nil, .nil => True
  | .cons ds rest, .cons v vs => v ∈ ds ∧ Allowed rest vs

def enumerate : Domains D S → List (Assignment D S)
  | .nil => [.nil]
  | .cons ds rest => ds.flatMap (fun v => (enumerate rest).map (H.cons v))

def domainSize : Domains D S → Nat
  | .nil => 1
  | .cons ds rest => ds.length * domainSize rest

theorem enumerate_length (ds : Domains D S) : (enumerate ds).length = domainSize ds := by
  induction ds with
  | nil => rfl
  | cons vals rest ih =>
    simp only [enumerate,domainSize,List.length_flatMap,List.length_map,ih,List.map_const',List.sum_replicate_nat]

theorem enumerate_exact (ds : Domains D S) (a : Assignment D S) :
    a ∈ enumerate ds ↔ Allowed ds a := by
  induction ds with
  | nil => cases a; simp [enumerate,Allowed]
  | cons vals rest ih =>
    cases a with
    | cons v vs =>
      constructor
      · intro h
        obtain ⟨x,hx,hx'⟩ := List.mem_flatMap.mp h
        obtain ⟨ys,hy,he⟩ := List.mem_map.mp hx'
        cases he
        exact ⟨hx,(ih _).mp hy⟩
      · rintro ⟨hv,hs⟩
        exact List.mem_flatMap.mpr
          ⟨v,hv,List.mem_map.mpr ⟨vs,(ih _).mpr hs,rfl⟩⟩

def equalValues (eqD : ∀ t, DecidableEq (D t)) :
    (xs ys : Values D O) → Bool
  | .nil, .nil => true
  | @H.cons _ t _ x xs, .cons y ys =>
    letI := eqD t
    decide (x=y) && equalValues eqD xs ys

theorem equalValues_iff {D : Nat → Type} (eqD : ∀ t, DecidableEq (D t))
    (xs ys : Values D O) : equalValues eqD xs ys = true ↔ xs=ys := by
  induction xs with
  | nil => cases ys; simp [equalValues]
  | cons x xs ih =>
    cases ys with
    | cons y ys =>
      simp only [equalValues,Bool.and_eq_true,decide_eq_true_eq]
      constructor
      · rintro ⟨hxy,htail⟩
        have hs := (ih ys).mp htail
        cases hxy; cases hs; rfl
      · intro h; cases h; exact ⟨rfl,(ih _).mpr rfl⟩

structure Sample (D : Nat → Type) (S Z O : List Nat) where
  input : Values D Z
  allowed : Domains D S
  anchor : Assignment D S → Bool
  expected : Values D O

def solve {D : Nat → Type} {S Z O : List Nat} (eqD : ∀ t, DecidableEq (D t)) (g : Graph D S Z O)
    (s : Sample D S Z O) : List (Assignment D S) :=
  (enumerate s.allowed).filter
    (fun a => s.anchor a && equalValues eqD (compiledOutputs g s.input a) s.expected)

theorem solve_exact {D : Nat → Type} {S Z O : List Nat} (eqD : ∀ t, DecidableEq (D t)) (g : Graph D S Z O)
    (s : Sample D S Z O) (a : Assignment D S) :
    a ∈ solve eqD g s ↔
      Allowed s.allowed a ∧ s.anchor a = true ∧ actualOutputs g s.input a = s.expected := by
  simp [solve,List.mem_filter,enumerate_exact,Bool.and_eq_true,equalValues_iff,
    compiled_outputs_correct]

def survives {D : Nat → Type} {S Z O : List Nat} (eqD : ∀ t, DecidableEq (D t)) (g : Graph D S Z O)
    (samples : List (Sample D S Z O)) : Bool :=
  samples.all (fun s => !(solve eqD g s).isEmpty)

theorem survives_exact {D : Nat → Type} {S Z O : List Nat} (eqD : ∀ t, DecidableEq (D t)) (g : Graph D S Z O)
    (samples : List (Sample D S Z O)) :
    survives eqD g samples = true ↔ ∀ s ∈ samples, ∃ a : Assignment D S,
      Allowed s.allowed a ∧ s.anchor a = true ∧ actualOutputs g s.input a = s.expected := by
  rw [survives,List.all_eq_true]
  constructor
  · intro h s hs
    have hnon := h s hs
    cases he : solve eqD g s with
    | nil => simp [he] at hnon
    | cons a rest =>
      have ha : a ∈ solve eqD g s := by simp [he]
      exact ⟨a,(solve_exact eqD g s a).mp ha⟩
  · intro h s hs
    obtain ⟨a,ha⟩ := h s hs
    have hm := (solve_exact eqD g s a).mpr ha
    cases he : solve eqD g s with
    | nil => simp [he] at hm
    | cons a rest => simp [he]

def survivors {D : Nat → Type} {S Z O : List Nat} (eqD : ∀ t, DecidableEq (D t)) (gs : List (Graph D S Z O))
    (samples : List (Sample D S Z O)) : List (Graph D S Z O) :=
  gs.filter (fun g => survives eqD g samples)

theorem survivors_exact {D : Nat → Type} {S Z O : List Nat} (eqD : ∀ t, DecidableEq (D t)) (gs : List (Graph D S Z O))
    (samples : List (Sample D S Z O)) (g : Graph D S Z O) :
    g ∈ survivors eqD gs samples ↔ g ∈ gs ∧
      ∀ s ∈ samples, ∃ a : Assignment D S,
        Allowed s.allowed a ∧ s.anchor a = true ∧ actualOutputs g s.input a = s.expected := by
  simp [survivors,List.mem_filter,survives_exact]

end TypedSharedGraph
