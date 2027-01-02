import GraphGeneration
namespace CostedGraphJoin
open GraphGeneration
variable {D : Nat→Type}

theorem body_count (lib : Library D) (S Z : List Nat) (maxRows : Nat) :
    (bodies lib S Z maxRows).length=
      ((List.range (maxRows+1)).map (fun k=>(alphabet lib S (Z.length+maxRows)).length^k)).sum := by
  simp [bodies,GraphPaths.word_count]

theorem description_count (lib : Library D) (S Z O : List Nat) (maxRows : Nat) :
    (descriptions lib S Z O maxRows).length=
      (bodies lib S Z maxRows).length*(Z.length+maxRows)^O.length := by
  simp only [descriptions,List.length_flatMap,List.length_map,GraphPaths.word_count,List.length_range]
  have h : ∀ (xs : List (List Code)) (c : Nat), (xs.map (fun _=>c)).sum=xs.length*c := by
    intro xs c
    induction xs with
    | nil=>simp
    | cons x xs ih=>simp [Nat.add_mul,Nat.add_comm]
  exact h _ _

/-- Full two-sided generation has F(d1) and T(d2) raw words; any word
of length d1+d2 can be split at that cut without discarding cross edges. -/
theorem arbitrary_split_complete {C : Type} [DecidableEq C] (U : List C)
    (d1 d2 : Nat) (p : List C) :
    p∈GraphPaths.words U (d1+d2) ↔
      ∃ f∈GraphPaths.words U d1,∃ t∈GraphPaths.words U d2,p=f++t := by
  simp only [GraphPaths.words_exact]
  constructor
  · rintro ⟨hl,hs⟩
    refine ⟨p.take d1,⟨by simp [hl],?_⟩,p.drop d1,⟨by simp [hl],?_⟩,?_⟩
    · exact fun _ h=>hs (List.mem_of_mem_take h)
    · exact fun _ h=>hs (List.mem_of_mem_drop h)
    · exact (List.take_append_drop d1 p).symm
  · rintro ⟨f,⟨hf,hfs⟩,t,⟨ht,hts⟩,rfl⟩
    refine ⟨by simp [hf,ht],?_⟩
    intro x hx
    exact (List.mem_append.mp hx).elim (fun h=>hfs h) (fun h=>hts h)

theorem raw_side_counts {C : Type} [DecidableEq C] (U : List C) (d1 d2 : Nat) :
    (GraphPaths.words U d1).length=U.length^d1 ∧
    (GraphPaths.words U d2).length=U.length^d2 :=
  ⟨GraphPaths.word_count _ _,GraphPaths.word_count _ _⟩

variable {L R K : Type} [DecidableEq K]

/-- Keys may be coarse signatures/hash values; compatibility includes
full boundary identity, all shared route assignments, and complete replay
of the actual concatenated graph and audit outputs. A collision is not proof. -/
def bucket (Rset : List R) (keyR : R→K) (k : K) : List R :=
  Rset.filter (fun r=>decide (keyR r=k))

def build (keys : List K) (Rset : List R) (keyR : R→K) : List (K×List R) :=
  keys.map (fun k=>(k,bucket Rset keyR k))

def lookup (k : K) : List (K×List R)→List R
  | []=>[]
  | (u,rs)::rest=>if u=k then rs else lookup k rest

theorem bucket_exact (Rset : List R) (keyR : R→K) (k : K) (r : R) :
    r∈bucket Rset keyR k ↔ r∈Rset∧keyR r=k := by
  simp [bucket,List.mem_filter]

theorem lookup_exact (keys : List K) (Rset : List R) (keyR : R→K) (k : K)
    (hk : k∈keys) : lookup k (build keys Rset keyR)=bucket Rset keyR k := by
  induction keys with
  | nil=>simp at hk
  | cons u keys ih =>
    by_cases hu : u=k
    · subst u; simp [build,lookup]
    · have ht : k∈keys := (List.mem_cons.mp hk).resolve_left (Ne.symm hu)
      simpa [build,lookup,hu] using ih ht

theorem lookup_subset (keys : List K) (Rset : List R) (keyR : R→K) (k : K) :
    lookup k (build keys Rset keyR)⊆Rset := by
  induction keys with
  | nil => simp [lookup,build]
  | cons u keys ih =>
    by_cases hu : u=k
    · subst u
      intro r hr
      exact (bucket_exact _ _ _ _).mp (by simpa [build,lookup] using hr) |>.1
    · simpa [build,lookup,hu] using ih

def acceptRows (check : L→R→Bool) (l : L) (rs : List R) : List (L×R) :=
  (rs.filter (check l)).map (fun r=>(l,r))

theorem accept_exact (check : L→R→Bool) (l : L) (rs : List R) (r : R) :
    (l,r)∈acceptRows check l rs ↔ r∈rs∧check l r=true := by
  simp [acceptRows,List.mem_filter]

def fullJoin (ls : List L) (rs : List R) (check : L→R→Bool) : List (L×R) :=
  ls.flatMap (fun l=>acceptRows check l rs)

theorem full_exact (ls : List L) (rs : List R) (check : L→R→Bool) (l : L) (r : R) :
    (l,r)∈fullJoin ls rs check ↔ l∈ls∧r∈rs∧check l r=true := by
  unfold fullJoin acceptRows
  simp [List.mem_filter]

def keyedJoin (keys : List K) (ls : List L) (rs : List R)
    (keyL : L→K) (keyR : R→K) (check : L→R→Bool) : List (L×R) :=
  let bs := build keys rs keyR
  ls.flatMap (fun l=>acceptRows check l (lookup (keyL l) bs))

theorem keyed_exact (keys : List K) (ls : List L) (rs : List R)
    (keyL : L→K) (keyR : R→K) (check : L→R→Bool)
    (hcoverage : ∀ l∈ls,keyL l∈keys)
    (hnecessary : ∀ l∈ls,∀ r∈rs,check l r=true→keyR r=keyL l)
    (l : L) (r : R) :
    (l,r)∈keyedJoin keys ls rs keyL keyR check ↔
      l∈ls∧r∈rs∧check l r=true := by
  unfold keyedJoin acceptRows
  simp only [List.mem_flatMap,List.mem_map,List.mem_filter,Prod.mk.injEq]
  constructor
  · rintro ⟨x,hx,y,hy,rfl,rfl⟩
    exact ⟨hx,lookup_subset keys rs keyR (keyL _) hy.1,hy.2⟩
  · rintro ⟨hl,hr,hc⟩
    refine ⟨l,hl,r,⟨?_,hc⟩,rfl,rfl⟩
    rw [lookup_exact keys rs keyR (keyL l) (hcoverage l hl),bucket_exact]
    exact ⟨hr,hnecessary l hl r hr hc⟩

/-- A certified necessary boundary key allows the indexed path; without
that condition the actual search uses the complete fallback. -/
def safeJoin (useIndex : Bool) (keys : List K) (ls : List L) (rs : List R)
    (keyL : L→K) (keyR : R→K) (check : L→R→Bool) : List (L×R) :=
  if useIndex then keyedJoin keys ls rs keyL keyR check else fullJoin ls rs check

theorem safe_exact (useIndex : Bool) (keys : List K) (ls : List L) (rs : List R)
    (keyL : L→K) (keyR : R→K) (check : L→R→Bool)
    (h : useIndex=true →
      (∀ l∈ls,keyL l∈keys) ∧
      (∀ l∈ls,∀ r∈rs,check l r=true→keyR r=keyL l))
    (l : L) (r : R) :
    (l,r)∈safeJoin useIndex keys ls rs keyL keyR check ↔
      l∈ls∧r∈rs∧check l r=true := by
  cases useIndex
  · simpa [safeJoin] using full_exact ls rs check l r
  · exact keyed_exact keys ls rs keyL keyR check (h rfl).1 (h rfl).2 l r

theorem unsafe_key_can_lose_solution :
    fullJoin [0] [1] (fun _ _=>true)=[(0,1)] ∧
    keyedJoin [0] [0] [1] id id (fun _ _=>true)=[] := by decide

/-- Actual candidate collisions inspected after bucket lookup. Cost includes
rebuilding each key's bucket, worst-case linear key lookup, and full checks. -/
def collisions (keys : List K) (ls : List L) (rs : List R) (keyL : L→K) (keyR : R→K) : Nat :=
  let bs:=build keys rs keyR
  (ls.map (fun l=>(lookup (keyL l) bs).length)).sum

theorem sumBound {A : Type} (xs : List A) (f : A→Nat) (c : Nat) (h : ∀ x∈xs,f x≤c) :
    (xs.map f).sum≤xs.length*c := by
  induction xs with
  | nil=>simp
  | cons x xs ih=>
    have h1 := h x (by simp)
    have h2 := ih (fun y hy=>h y (by simp [hy]))
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem lookup_length_bound (keys : List K) (rs : List R) (keyR : R→K) (k : K) :
    (lookup k (build keys rs keyR)).length≤rs.length := by
  induction keys with
  | nil=>simp [lookup,build]
  | cons u keys ih =>
    by_cases hu : u=k
    · subst u
      simp only [build,List.map_cons,lookup,if_pos rfl,bucket]
      exact List.length_filter_le _ _
    · simpa [build,lookup,hu] using ih

theorem collision_bound (keys : List K) (ls : List L) (rs : List R) (keyL : L→K) (keyR : R→K) :
    collisions keys ls rs keyL keyR≤ls.length*rs.length :=
  sumBound _ _ _ (fun l _=>lookup_length_bound keys rs keyR (keyL l))

/-- Per-pair cost is explicitly supplied (weighted row comparisons,
local reverse image work, and complete replay/audit verification). -/
def weightedChecks (keys : List K) (ls : List L) (rs : List R) (keyL : L→K) (keyR : R→K)
    (rowL : L→Nat) (rowR : R→Nat) (inverseCost replayCost : L→R→Nat) : Nat :=
  let bs := build keys rs keyR
  (ls.map (fun l=>((lookup (keyL l) bs).map (fun r=>
    rowL l+rowR r+inverseCost l r+replayCost l r)).sum)).sum

theorem weighted_bound (keys : List K) (ls : List L) (rs : List R) (keyL : L→K) (keyR : R→K)
    (rowL : L→Nat) (rowR : R→Nat) (inverseCost replayCost : L→R→Nat) (C : Nat)
    (h : ∀ l∈ls,∀ r∈rs,rowL l+rowR r+inverseCost l r+replayCost l r≤C) :
    weightedChecks keys ls rs keyL keyR rowL rowR inverseCost replayCost ≤
      ls.length*(rs.length*C) := by
  unfold weightedChecks
  apply sumBound
  intro l hl
  have hi := sumBound (lookup (keyL l) (build keys rs keyR)) _ C
    (fun r hr=>h l hl r (lookup_subset keys rs keyR _ hr))
  exact hi.trans (Nat.mul_le_mul_right C (lookup_length_bound keys rs keyR _))

def indexBudget (keys : List K) (ls : List L) (rs : List R) (keyL : L→K) (keyR : R→K)
    (keyCmp : Nat) (rowL : L→Nat) (rowR : R→Nat) (inverseCost replayCost : L→R→Nat) : Nat :=
  keys.length*rs.length*keyCmp+ls.length*keys.length*keyCmp+
    weightedChecks keys ls rs keyL keyR rowL rowR inverseCost replayCost

theorem index_budget_bound (keys : List K) (ls : List L) (rs : List R) (keyL : L→K) (keyR : R→K)
    (keyCmp : Nat) (rowL : L→Nat) (rowR : R→Nat) (inverseCost replayCost : L→R→Nat)
    (C : Nat) (h : ∀ l∈ls,∀ r∈rs,rowL l+rowR r+inverseCost l r+replayCost l r≤C) :
    indexBudget keys ls rs keyL keyR keyCmp rowL rowR inverseCost replayCost≤
      keys.length*rs.length*keyCmp+ls.length*keys.length*keyCmp+ls.length*(rs.length*C) := by
  unfold indexBudget
  exact Nat.add_le_add_left (weighted_bound keys ls rs keyL keyR rowL rowR inverseCost replayCost C h) _

/-- Worst-case collision example: one coarse bucket contains every pair. -/
theorem all_collide (ls rs : List Nat) :
    collisions [0] ls rs (fun _=>0) (fun _=>0) = ls.length*rs.length := by
  simp [collisions,build,lookup,bucket]

/-- Actual fallback must test every forward/back pair unless it has a
different independently certified rejection. Weighted replay is charged
for every pair, including nonmatching ones. -/
def fullWeighted (ls : List L) (rs : List R) (rowL : L→Nat) (rowR : R→Nat)
    (inverseCost replayCost : L→R→Nat) : Nat :=
  (ls.map (fun l=>(rs.map (fun r=>rowL l+rowR r+inverseCost l r+replayCost l r)).sum)).sum

theorem full_weighted_bound (ls : List L) (rs : List R) (rowL : L→Nat) (rowR : R→Nat)
    (inverseCost replayCost : L→R→Nat) (C : Nat)
    (h : ∀ l∈ls,∀ r∈rs,rowL l+rowR r+inverseCost l r+replayCost l r≤C) :
    fullWeighted ls rs rowL rowR inverseCost replayCost≤ls.length*(rs.length*C) := by
  unfold fullWeighted
  exact sumBound _ _ _ (fun l hl=>sumBound _ _ _ (fun r hr=>h l hl r hr))

def selectedBudget (useIndex : Bool) (keys : List K) (ls : List L) (rs : List R) (keyL : L→K) (keyR : R→K)
    (keyCmp : Nat) (rowL : L→Nat) (rowR : R→Nat) (inverseCost replayCost : L→R→Nat) : Nat :=
  if useIndex then indexBudget keys ls rs keyL keyR keyCmp rowL rowR inverseCost replayCost
  else fullWeighted ls rs rowL rowR inverseCost replayCost

theorem selected_budget_bound (useIndex : Bool) (keys : List K) (ls : List L) (rs : List R)
    (keyL : L→K) (keyR : R→K) (keyCmp : Nat) (rowL : L→Nat) (rowR : R→Nat)
    (inverseCost replayCost : L→R→Nat) (C : Nat)
    (h : ∀ l∈ls,∀ r∈rs,rowL l+rowR r+inverseCost l r+replayCost l r≤C) :
    selectedBudget useIndex keys ls rs keyL keyR keyCmp rowL rowR inverseCost replayCost ≤
      (if useIndex then keys.length*rs.length*keyCmp+ls.length*keys.length*keyCmp else 0)+
      ls.length*(rs.length*C) := by
  cases useIndex
  · simpa [selectedBudget] using full_weighted_bound ls rs rowL rowR inverseCost replayCost C h
  · simpa [selectedBudget] using index_budget_bound keys ls rs keyL keyR keyCmp rowL rowR inverseCost replayCost C h

end CostedGraphJoin
