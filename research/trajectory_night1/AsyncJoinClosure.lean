import Std

namespace AsyncJoinClosure

/-- A ranked join-semilattice. rank is a finite-height certificate:
every strict ascent increases rank, and the rank is bounded. No distributivity,
total order, or global monotonicity of arbitrary nonmonotone rules is assumed. -/
structure RankedJoin (α : Type) where
  le : α → α → Prop
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  antisymm : ∀ {x y}, le x y → le y x → x = y
  join : α → α → α
  left_le : ∀ x y, le x (join x y)
  right_le : ∀ x y, le y (join x y)
  least : ∀ {x y z}, le x z → le y z → le (join x y) z
  rank : α → Nat
  height : Nat
  rank_bound : ∀ x, rank x ≤ height
  strict_rank : ∀ {x y}, le x y → x ≠ y → rank x < rank y

abbrev State (n : Nat) (α : Type) := Fin n → α

def LeState {n : Nat} {α : Type} (L : RankedJoin α) (x y : State n α) : Prop :=
  ∀ i, L.le (x i) (y i)

theorem state_refl {n α} (L : RankedJoin α) (x : State n α) : LeState L x x :=
  fun i => L.refl (x i)

theorem state_trans {n α} (L : RankedJoin α) {x y z : State n α}
    (hxy : LeState L x y) (hyz : LeState L y z) : LeState L x z :=
  fun i => L.trans (hxy i) (hyz i)

theorem state_antisymm {n α} (L : RankedJoin α) {x y : State n α}
    (hxy : LeState L x y) (hyx : LeState L y x) : x = y :=
  funext (fun i => L.antisymm (hxy i) (hyx i))

theorem join_mono {α} (L : RankedJoin α) {a b c d : α}
    (hac : L.le a c) (hbd : L.le b d) : L.le (L.join a b) (L.join c d) :=
  L.least (L.trans hac (L.left_le c d)) (L.trans hbd (L.right_le c d))

theorem rank_mono {α} (L : RankedJoin α) {x y : α} (h : L.le x y) :
    L.rank x ≤ L.rank y := by
  classical
  by_cases he : x = y
  · subst y
    exact Nat.le_refl _
  · exact Nat.le_of_lt (L.strict_rank h he)

abbrev Update (n : Nat) (α : Type) := Fin n → State n α → α

def MonoUpdate {n α} (L : RankedJoin α) (U : Update n α) : Prop :=
  ∀ i x y, LeState L x y → L.le (U i x) (U i y)

/-- One actual coordinate update. The other n-1 coordinates are kept verbatim. -/
def step {n α} (L : RankedJoin α) (U : Update n α) (i : Fin n)
    (s : State n α) : State n α :=
  fun j => if j = i then L.join (s j) (U j s) else s j

theorem step_inflation {n α} (L : RankedJoin α) (U : Update n α)
    (i : Fin n) (s : State n α) : LeState L s (step L U i s) := by
  intro j
  by_cases h : j = i
  · simp only [step,h,if_true]
    exact L.left_le (s i) (U i s)
  · simp only [step,h,if_false]
    exact L.refl (s j)

theorem step_reads_other_unchanged {n α} (L : RankedJoin α) (U : Update n α)
    (i j : Fin n) (s : State n α) (h : j ≠ i) :
    step L U i s j = s j := by simp [step,h]

theorem step_mono {n α} (L : RankedJoin α) (U : Update n α)
    (hU : MonoUpdate L U) (i : Fin n) {x y : State n α}
    (h : LeState L x y) : LeState L (step L U i x) (step L U i y) := by
  intro j
  by_cases hj : j = i
  · simp only [step,hj,if_true]
    exact join_mono L (h i) (hU i x y h)
  · simp only [step,hj,if_false]
    exact h j

def Fixed {n α} (L : RankedJoin α) (U : Update n α) (s : State n α) : Prop :=
  ∀ i, step L U i s = s

/-- A fixed point is precisely a state that upper-bounds its local generated
contributions, not an additional guessed fixed-point premise. -/
theorem fixed_iff_local_closed {n α} (L : RankedJoin α) (U : Update n α)
    (s : State n α) : Fixed L U s ↔ ∀ i, L.le (U i s) (s i) := by
  constructor
  · intro h i
    have he : L.join (s i) (U i s) = s i := by
      have he' := congrFun (h i) i
      simpa [step] using he'
    rw [← he]
    exact L.right_le (s i) (U i s)
  · intro hc i
    funext j
    by_cases hj : j = i
    · simp only [step,hj,if_true]
      exact L.antisymm (L.least (L.refl (s i)) (hc i)) (L.left_le _ _)
    · simp [step,hj]

/-- A round can use any order, with repeats. Coverage is stated separately:
every coordinate must occur at least once in each complete round. -/
def runRound {n α} (L : RankedJoin α) (U : Update n α) :
    List (Fin n) → State n α → State n α
  | [],s => s
  | i :: is,s => runRound L U is (step L U i s)

def Covered {n : Nat} (order : List (Fin n)) : Prop := ∀ i, i ∈ order

theorem enum_is_covered (n : Nat) : Covered (List.finRange n) :=
  fun i => List.mem_finRange i

theorem round_inflation {n α} (L : RankedJoin α) (U : Update n α)
    (order : List (Fin n)) (s : State n α) : LeState L s (runRound L U order s) := by
  induction order generalizing s with
  | nil => exact state_refl L s
  | cons i is ih =>
    exact state_trans L (step_inflation L U i s) (ih (step L U i s))

theorem round_mono {n α} (L : RankedJoin α) (U : Update n α)
    (hU : MonoUpdate L U) (order : List (Fin n)) {x y : State n α}
    (h : LeState L x y) : LeState L (runRound L U order x) (runRound L U order y) := by
  induction order generalizing x y with
  | nil => exact h
  | cons i is ih => exact ih (step_mono L U hU i h)

theorem fixed_round_idle {n α} (L : RankedJoin α) (U : Update n α)
    (order : List (Fin n)) (s : State n α) (hf : Fixed L U s) :
    runRound L U order s = s := by
  induction order with
  | nil => rfl
  | cons i is ih =>
    rw [runRound,hf i,ih]

/-- If a round returns to its start, each fired coordinate was already fixed
at that start, since an inflationary update cannot later be undone. -/
theorem idle_round_member_fixed {n α} (L : RankedJoin α) (U : Update n α)
    (order : List (Fin n)) (s : State n α)
    (he : runRound L U order s = s) (j : Fin n) (hj : j ∈ order) :
    step L U j s = s := by
  induction order generalizing s with
  | nil => simp at hj
  | cons i is ih =>
    have hs : step L U i s = s := by
      apply state_antisymm L
      · have hh := round_inflation L U is (step L U i s)
        change runRound L U is (step L U i s) = s at he
        rw [he] at hh
        exact hh
      · exact step_inflation L U i s
    rcases List.mem_cons.mp hj with hej | hm
    · subst j
      exact hs
    · apply ih s _ hm
      simpa [runRound,hs] using he

theorem complete_idle_iff_fixed {n α} (L : RankedJoin α) (U : Update n α)
    (order : List (Fin n)) (hc : Covered order) (s : State n α) :
    runRound L U order s = s ↔ Fixed L U s := by
  constructor
  · intro he j
    exact idle_round_member_fixed L U order s he j (hc j)
  · exact fixed_round_idle L U order s

-- Finite potential: sum of component heights on the actual finite coordinate enumeration.
def rankList {n α} (L : RankedJoin α) (s : State n α) : List (Fin n) → Nat
  | [] => 0
  | i :: is => L.rank (s i) + rankList L s is

def stateRank {n α} (L : RankedJoin α) (s : State n α) : Nat :=
  rankList L s (List.finRange n)

theorem rankList_bound {n α} (L : RankedJoin α) (s : State n α)
    (order : List (Fin n)) : rankList L s order ≤ order.length * L.height := by
  induction order with
  | nil => simp [rankList]
  | cons i is ih =>
    have hb := L.rank_bound (s i)
    simp only [rankList,List.length_cons,Nat.succ_mul]
    omega

theorem stateRank_bound {n α} (L : RankedJoin α) (s : State n α) :
    stateRank L s ≤ n * L.height := by
  simpa [stateRank] using rankList_bound L s (List.finRange n)

theorem rankList_mono {n α} (L : RankedJoin α) {x y : State n α}
    (h : LeState L x y) (order : List (Fin n)) : rankList L x order ≤ rankList L y order := by
  induction order with
  | nil => simp [rankList]
  | cons i is ih =>
    have hb := rank_mono L (h i)
    simp only [rankList]
    omega

theorem rankList_strict_member {n α} (L : RankedJoin α) {x y : State n α}
    (h : LeState L x y) (j : Fin n) (hne : x j ≠ y j)
    (order : List (Fin n)) (hm : j ∈ order) :
    rankList L x order < rankList L y order := by
  induction order with
  | nil => simp at hm
  | cons i is ih =>
    have hi := rank_mono L (h i)
    rcases List.mem_cons.mp hm with he | ht
    · subst j
      have hj := L.strict_rank (h i) hne
      have hr := rankList_mono L h is
      simp only [rankList]
      omega
    · have hr := ih ht
      simp only [rankList]
      omega

theorem stateRank_strict {n α} (L : RankedJoin α) {x y : State n α}
    (h : LeState L x y) (hne : x ≠ y) :
    stateRank L x < stateRank L y := by
  classical
  have hex : ∃ j : Fin n, x j ≠ y j := by
    apply Classical.byContradiction
    intro hn
    apply hne
    funext i
    apply Classical.byContradiction
    intro hi
    exact hn ⟨i,hi⟩
  rcases hex with ⟨j,hj⟩
  exact rankList_strict_member L h j hj (List.finRange n) (List.mem_finRange j)

abbrev Schedule (n : Nat) := Nat → List (Fin n)

def FullSchedule {n : Nat} (sched : Schedule n) : Prop := ∀ k, Covered (sched k)

def iterate {n α} (L : RankedJoin α) (U : Update n α) (sched : Schedule n)
    (seed : State n α) : Nat → State n α
  | 0 => seed
  | k+1 => runRound L U (sched k) (iterate L U sched seed k)

theorem seed_below_iterate {n α} (L : RankedJoin α) (U : Update n α)
    (sched : Schedule n) (seed : State n α) (k : Nat) :
    LeState L seed (iterate L U sched seed k) := by
  induction k with
  | zero => exact state_refl L seed
  | succ k ih => exact state_trans L ih (round_inflation L U _ _)

theorem iterate_le_any_fixed {n α} (L : RankedJoin α) (U : Update n α)
    (hU : MonoUpdate L U) (sched : Schedule n) {seed z : State n α}
    (hle : LeState L seed z) (hf : Fixed L U z) (k : Nat) :
    LeState L (iterate L U sched seed k) z := by
  induction k with
  | zero => exact hle
  | succ k ih =>
    have hr := round_mono L U hU (sched k) ih
    rw [fixed_round_idle L U (sched k) z hf] at hr
    exact hr

/-- A nonfixed iterate means no earlier round had attained a fixed point.
Thus each of the k preceding full-coverage rounds strictly raised the potential. -/
theorem nonfixed_rank_ge_rounds {n α} (L : RankedJoin α) (U : Update n α)
    (sched : Schedule n) (hc : FullSchedule sched) (seed : State n α)
    (k : Nat) (hn : ¬ Fixed L U (iterate L U sched seed k)) :
    k ≤ stateRank L (iterate L U sched seed k) := by
  induction k with
  | zero => exact Nat.zero_le _
  | succ k ih =>
    let s := iterate L U sched seed k
    have hp : ¬ Fixed L U s := by
      intro hf
      have he := fixed_round_idle L U (sched k) s hf
      apply hn
      change Fixed L U (runRound L U (sched k) s)
      rw [he]
      exact hf
    have hne : s ≠ runRound L U (sched k) s := by
      intro he
      exact hp ((complete_idle_iff_fixed L U (sched k) (hc k) s).mp he.symm)
    have hlt := stateRank_strict L (round_inflation L U (sched k) s) hne
    have hge := ih hp
    change k ≤ stateRank L s at hge
    change k + 1 ≤ stateRank L (runRound L U (sched k) s)
    omega

/-- At most n*height full rounds suffice. No dependency-topological order is
needed, and different rounds may have entirely different covered orders. -/
theorem bounded_rounds_fixed {n α} (L : RankedJoin α) (U : Update n α)
    (sched : Schedule n) (hc : FullSchedule sched) (seed : State n α)
    (k : Nat) (hk : n * L.height ≤ k) :
    Fixed L U (iterate L U sched seed k) := by
  classical
  apply Classical.byContradiction
  intro hn
  let s := iterate L U sched seed k
  have hge := nonfixed_rank_ge_rounds L U sched hc seed k hn
  change k ≤ stateRank L s at hge
  have hne : s ≠ runRound L U (sched k) s := by
    intro he
    exact hn ((complete_idle_iff_fixed L U (sched k) (hc k) s).mp he.symm)
  have hlt := stateRank_strict L (round_inflation L U (sched k) s) hne
  have hb := stateRank_bound L (runRound L U (sched k) s)
  omega

/-- Deterministic evaluation for an arbitrary supplied schedule of full rounds. -/
def solve {n α} (L : RankedJoin α) (U : Update n α) (sched : Schedule n)
    (seed : State n α) : State n α :=
  iterate L U sched seed (n * L.height)

theorem solve_fixed {n α} (L : RankedJoin α) (U : Update n α)
    (sched : Schedule n) (hc : FullSchedule sched) (seed : State n α) :
    Fixed L U (solve L U sched seed) :=
  bounded_rounds_fixed L U sched hc seed _ (Nat.le_refl _)

theorem solve_least {n α} (L : RankedJoin α) (U : Update n α)
    (hU : MonoUpdate L U) (sched : Schedule n) (hc : FullSchedule sched)
    (seed : State n α) :
    LeState L seed (solve L U sched seed) ∧ Fixed L U (solve L U sched seed) ∧
    ∀ z, LeState L seed z → Fixed L U z → LeState L (solve L U sched seed) z := by
  exact ⟨seed_below_iterate L U sched seed _,solve_fixed L U sched hc seed,
    fun z hle hf => iterate_le_any_fixed L U hU sched hle hf _⟩

theorem solve_order_independent {n α} (L : RankedJoin α) (U : Update n α)
    (hU : MonoUpdate L U) (a b : Schedule n) (ha : FullSchedule a) (hb : FullSchedule b)
    (seed : State n α) : solve L U a seed = solve L U b seed := by
  rcases solve_least L U hU a ha seed with ⟨hsa,hfa,hla⟩
  rcases solve_least L U hU b hb seed with ⟨hsb,hfb,hlb⟩
  exact state_antisymm L (hla _ hsb hfb) (hlb _ hsa hfa)

-- Locality: in an observed region whose dependencies never leave it, modifying
-- only the complement cannot alter that region of the least fixed point.
def SameOn {n α} (region : Fin n → Prop) (x y : State n α) : Prop :=
  ∀ i, region i → x i = y i

def ReadLocal {n α} (U : Update n α) (reads : Fin n → Fin n → Prop) : Prop :=
  ∀ i x y, (∀ j, reads i j → x j = y j) → U i x = U i y

def RegionClosed {n : Nat} (region : Fin n → Prop)
    (reads : Fin n → Fin n → Prop) : Prop :=
  ∀ i j, region i → reads i j → region j

theorem step_region_locality {n α} (L : RankedJoin α) (U : Update n α)
    (reads : Fin n → Fin n → Prop) (hr : ReadLocal U reads)
    (region : Fin n → Prop) (hc : RegionClosed region reads)
    (i : Fin n) {x y : State n α} (hxy : SameOn region x y) :
    SameOn region (step L U i x) (step L U i y) := by
  intro j hj
  by_cases he : j = i
  · have hu : U j x = U j y := hr j x y (fun k hk => hxy k (hc j k hj hk))
    simp only [step,he,if_true]
    rw [← he,hxy j hj,hu]
  · simp [step,he,hxy j hj]

theorem round_region_locality {n α} (L : RankedJoin α) (U : Update n α)
    (reads : Fin n → Fin n → Prop) (hr : ReadLocal U reads)
    (region : Fin n → Prop) (hc : RegionClosed region reads)
    (order : List (Fin n)) {x y : State n α} (hxy : SameOn region x y) :
    SameOn region (runRound L U order x) (runRound L U order y) := by
  induction order generalizing x y with
  | nil => exact hxy
  | cons i is ih => exact ih (step_region_locality L U reads hr region hc i hxy)

theorem iterate_region_locality {n α} (L : RankedJoin α) (U : Update n α)
    (reads : Fin n → Fin n → Prop) (hr : ReadLocal U reads)
    (region : Fin n → Prop) (hc : RegionClosed region reads)
    (sched : Schedule n) {x y : State n α} (hxy : SameOn region x y) (k : Nat) :
    SameOn region (iterate L U sched x k) (iterate L U sched y k) := by
  induction k with
  | zero => exact hxy
  | succ k ih => exact round_region_locality L U reads hr region hc _ ih

theorem solve_locality_even_different_orders {n α} (L : RankedJoin α) (U : Update n α)
    (hU : MonoUpdate L U) (reads : Fin n → Fin n → Prop) (hr : ReadLocal U reads)
    (region : Fin n → Prop) (hc : RegionClosed region reads)
    (a b : Schedule n) (ha : FullSchedule a) (hb : FullSchedule b)
    {x y : State n α} (hxy : SameOn region x y) :
    SameOn region (solve L U a x) (solve L U b y) := by
  rw [solve_order_independent L U hU b a hb ha y]
  exact iterate_region_locality L U reads hr region hc a hxy _

end AsyncJoinClosure
