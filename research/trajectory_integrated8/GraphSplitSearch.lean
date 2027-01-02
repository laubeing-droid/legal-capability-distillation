import CostedGraphJoin
namespace GraphSplitSearch
open TypedSharedGraph GraphGeneration CostedGraphJoin
variable {D : Nat→Type} {K : Type} [DecidableEq K]

/-- Actual source/atom/literal alphabet size, not a free branching factor. -/
def atomWords (lib : Library D) (B a : Nat) : Nat :=
  match lib.atoms[a]? with
  | none=>0
  | some op=>B^op.input.length

theorem alphabet_count (lib : Library D) (S : List Nat) (B : Nat) :
    (alphabet lib S B).length=S.length+lib.literals.length+
      ((List.range lib.atoms.length).map (atomWords lib B)).sum := by
  simp only [alphabet,List.length_append,List.length_map,List.length_range,List.length_flatMap]
  congr 1
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  cases h : lib.atoms[i]? <;> simp [h,atomWords,GraphPaths.word_count]

theorem levels_prefix (ls : List Nat) (cs : List Code) : ∃ tail : List Nat,
    levels ls cs=ls++tail ∧ tail.length=cs.length := by
  induction cs generalizing ls with
  | nil=> exact ⟨[],by simp [levels],rfl⟩
  | cons c cs ih=>
    obtain ⟨tail,h1,h2⟩ := ih (ls++[nextLevel ls c])
    exact ⟨nextLevel ls c::tail,by simpa [levels,List.append_assoc] using h1,by simp [h2]⟩

theorem compile_sound (lib : Library D) (S Z O : List Nat) (limit : Nat) (d : Description)
    (g : Graph D S Z O) (h : compileDescription lib S Z O limit d=some g) :
    boundedDepth Z limit d.body=true ∧
    ∃ p : RawPlan D S Z g.internal,decodePlan lib S Z d.body=some ⟨g.internal,p⟩ ∧
      PlanOk p ∧ resolvePlan p=some g.body ∧ resolveInputs g.internal O d.exits=some g.exits := by
  unfold compileDescription at h
  by_cases hd : boundedDepth Z limit d.body=true
  · rw [if_pos hd] at h
    cases hp : decodePlan lib S Z d.body with
    | none => simp [hp] at h
    | some a =>
      obtain ⟨Δ,p⟩ := a
      cases hr : resolvePlan p with
      | none => simp [hp,hr] at h
      | some op =>
        cases he : resolveInputs Δ O d.exits with
        | none => simp [hp,hr,he] at h
        | some ex =>
          simp [hp,hr,he] at h
          subst g
          exact ⟨hd,p,rfl,(resolvePlan_ok p).mp (by simp [hr]),by first | rfl | exact hr,by first | rfl | exact he⟩
  · rw [if_neg hd] at h
    cases h

/-- A split candidate is tested by concatenating raw descriptor lists,
resolving all shared backward addresses once, then the existing H_surv
test on the entire graph's outputs/anchors/audit rows. -/
def passes (eqD : ∀ t,DecidableEq (D t)) (lib : Library D) (S Z O : List Nat) (limit : Nat)
    (ex : List Nat) (ss : List (Sample D S Z O)) (f t : List Code) : Bool :=
  match compileDescription lib S Z O limit ⟨f++t,ex⟩ with
  | none=>false
  | some g=>survives eqD g ss

theorem passes_exact (eqD : ∀ t,DecidableEq (D t)) (lib : Library D) (S Z O : List Nat) (limit : Nat)
    (ex : List Nat) (ss : List (Sample D S Z O)) (f t : List Code) :
    passes eqD lib S Z O limit ex ss f t=true ↔
      ∃ g : Graph D S Z O,compileDescription lib S Z O limit ⟨f++t,ex⟩=some g ∧
      ∀ s∈ss,∃ a : Assignment D S,Allowed s.allowed a∧s.anchor a=true∧actualOutputs g s.input a=s.expected := by
  unfold passes
  cases h : compileDescription lib S Z O limit ⟨f++t,ex⟩ with
  | none=>simp
  | some g=>simp [survives_exact]

def splitWords (lib : Library D) (S Z : List Nat) (maxRows d : Nat) : List (List Code) :=
  GraphPaths.words (alphabet lib S (Z.length+maxRows)) d

def splitSearch (eqD : ∀ t,DecidableEq (D t)) (lib : Library D) (S Z O : List Nat)
    (maxRows limit d1 d2 : Nat) (ex : List Nat) (ss : List (Sample D S Z O))
    (useIndex : Bool) (keys : List K) (keyL keyR : List Code→K) :
    List (List Code×List Code) :=
  if d1+d2≤maxRows then
    safeJoin useIndex keys (splitWords lib S Z maxRows d1) (splitWords lib S Z maxRows d2)
      keyL keyR (passes eqD lib S Z O limit ex ss)
  else []

/-- Boundary key can speed up search only if the full replay implies
key equality and all left keys were indexed. Otherwise use complete fallback. -/
def KeyCertificate (eqD : ∀ t,DecidableEq (D t)) (lib : Library D) (S Z O : List Nat)
    (maxRows limit d1 d2 : Nat) (ex : List Nat) (ss : List (Sample D S Z O))
    (keys : List K) (keyL keyR : List Code→K) : Prop :=
  (∀ f∈splitWords lib S Z maxRows d1,keyL f∈keys) ∧
  (∀ f∈splitWords lib S Z maxRows d1,∀ t∈splitWords lib S Z maxRows d2,
    passes eqD lib S Z O limit ex ss f t=true→keyR t=keyL f)

theorem split_search_exact (eqD : ∀ t,DecidableEq (D t)) (lib : Library D) (S Z O : List Nat)
    (maxRows limit d1 d2 : Nat) (ex : List Nat) (ss : List (Sample D S Z O))
    (useIndex : Bool) (keys : List K) (keyL keyR : List Code→K)
    (h : useIndex=true→KeyCertificate eqD lib S Z O maxRows limit d1 d2 ex ss keys keyL keyR)
    (f t : List Code) :
    (f,t)∈splitSearch eqD lib S Z O maxRows limit d1 d2 ex ss useIndex keys keyL keyR ↔
    d1+d2≤maxRows ∧ f∈splitWords lib S Z maxRows d1 ∧ t∈splitWords lib S Z maxRows d2 ∧
      ∃ g : Graph D S Z O,compileDescription lib S Z O limit ⟨f++t,ex⟩=some g ∧
      ∀ s∈ss,∃ a : Assignment D S,Allowed s.allowed a∧s.anchor a=true∧actualOutputs g s.input a=s.expected := by
  by_cases hb : d1+d2≤maxRows
  · simp only [splitSearch,hb,if_true,true_and]
    rw [safe_exact _ _ _ _ _ _ _ h,passes_exact]
  · simp [splitSearch,hb]

theorem split_complete (eqD : ∀ t,DecidableEq (D t)) (lib : Library D) (S Z O : List Nat)
    (maxRows limit d1 d2 : Nat) (ex : List Nat) (ss : List (Sample D S Z O))
    (useIndex : Bool) (keys : List K) (keyL keyR : List Code→K)
    (h : useIndex=true→KeyCertificate eqD lib S Z O maxRows limit d1 d2 ex ss keys keyL keyR)
    (body : List Code) (g : Graph D S Z O) (hsize : d1+d2≤maxRows)
    (hm : body∈GraphPaths.words (alphabet lib S (Z.length+maxRows)) (d1+d2))
    (hg : compileDescription lib S Z O limit ⟨body,ex⟩=some g)
    (hs : ∀ s∈ss,∃ a : Assignment D S,Allowed s.allowed a∧s.anchor a=true∧actualOutputs g s.input a=s.expected) :
    ∃ f t : List Code,body=f++t ∧
      (f,t)∈splitSearch eqD lib S Z O maxRows limit d1 d2 ex ss useIndex keys keyL keyR := by
  obtain ⟨f,hf,t,ht,hb⟩ := (arbitrary_split_complete _ _ _ _).mp hm
  subst body
  exact ⟨f,t,rfl,(split_search_exact eqD lib S Z O maxRows limit d1 d2 ex ss useIndex keys keyL keyR h f t).mpr
    ⟨hsize,hf,ht,g,hg,hs⟩⟩

theorem split_sizes (lib : Library D) (S Z : List Nat) (maxRows d1 d2 : Nat) :
    (splitWords lib S Z maxRows d1).length=(alphabet lib S (Z.length+maxRows)).length^d1 ∧
    (splitWords lib S Z maxRows d2).length=(alphabet lib S (Z.length+maxRows)).length^d2 :=
  raw_side_counts _ _ _

/-- Joint candidate materialization charge plus actual selected join
path. The per-candidate creation charge includes descriptor words and
is explicitly provided, not an assumed constant hardware time. -/
def splitBudget (lib : Library D) (S Z : List Nat) (maxRows d1 d2 : Nat)
    (creationL creationR : Nat) (useIndex : Bool) (keys : List K) (keyL keyR : List Code→K)
    (keyCmp : Nat) (rowL rowR : List Code→Nat) (inv replay : List Code→List Code→Nat) : Nat :=
  if d1+d2≤maxRows then
    let ls:=splitWords lib S Z maxRows d1
    let rs:=splitWords lib S Z maxRows d2
    ls.length*creationL+rs.length*creationR+
      selectedBudget useIndex keys ls rs keyL keyR keyCmp rowL rowR inv replay
  else 0

theorem split_budget_bound (lib : Library D) (S Z : List Nat) (maxRows d1 d2 : Nat)
    (creationL creationR : Nat) (useIndex : Bool) (keys : List K) (keyL keyR : List Code→K)
    (keyCmp : Nat) (rowL rowR : List Code→Nat) (inv replay : List Code→List Code→Nat)
    (C : Nat)
    (hsize : d1+d2≤maxRows)
    (h : ∀ f∈splitWords lib S Z maxRows d1,∀ t∈splitWords lib S Z maxRows d2,
      rowL f+rowR t+inv f t+replay f t≤C) :
    splitBudget lib S Z maxRows d1 d2 creationL creationR useIndex keys keyL keyR keyCmp rowL rowR inv replay ≤
      let a:=(alphabet lib S (Z.length+maxRows)).length
      let F:=a^d1
      let T:=a^d2
      F*creationL+T*creationR+
      (if useIndex then keys.length*T*keyCmp+F*keys.length*keyCmp else 0)+F*(T*C) := by
  rw [splitBudget,if_pos hsize]
  have hb := selected_budget_bound useIndex keys (splitWords lib S Z maxRows d1)
    (splitWords lib S Z maxRows d2) keyL keyR keyCmp rowL rowR inv replay C h
  obtain ⟨hf,ht⟩ := split_sizes lib S Z maxRows d1 d2
  dsimp
  rw [hf,ht] at hb ⊢
  omega

theorem oversize_rejected (eqD : ∀ t,DecidableEq (D t)) (lib : Library D) (S Z O : List Nat)
    (maxRows limit d1 d2 : Nat) (ex : List Nat) (ss : List (Sample D S Z O))
    (useIndex : Bool) (keys : List K) (keyL keyR : List Code→K) (h : maxRows<d1+d2) :
    splitSearch eqD lib S Z O maxRows limit d1 d2 ex ss useIndex keys keyL keyR=[] := by
  simp [splitSearch,show ¬d1+d2≤maxRows by omega]

end GraphSplitSearch
