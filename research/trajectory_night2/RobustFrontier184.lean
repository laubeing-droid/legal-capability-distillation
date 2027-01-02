import Std
namespace RobustFrontier184

structure WorldOutcome where
  world : Nat
  assetCap : Nat
  gross : Nat
  friction : Nat
  upfront : Nat
  duration : Nat
  risk : Nat
  legal : Bool
deriving DecidableEq

def net (o : WorldOutcome) : Int := (o.gross : Int) - (o.friction : Int)
def lawful (o : WorldOutcome) : Bool := o.legal && decide (o.gross ≤ o.assetCap)
structure Route where
  id : Nat
  outcomes : List WorldOutcome
deriving DecidableEq

-- One fixed independent compatible-world roster, not marginal lists drawn
-- from different scenarios. Missing reports prohibit the robust conclusion.
def routeOK (worlds : List Nat) (r : Route) : Bool :=
  decide (worlds ≠ [] ∧ worlds.Nodup ∧ (r.outcomes.map WorldOutcome.world).Perm worlds) &&
  r.outcomes.all lawful

theorem actual_world_cap (worlds : List Nat) (r : Route) (o : WorldOutcome)
    (ok : routeOK worlds r = true) (ho : o ∈ r.outcomes) :
    net o ≤ (o.assetCap : Int) := by
  simp only [routeOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have law := ok.2 o ho
  simp only [lawful,Bool.and_eq_true,decide_eq_true_eq] at law
  unfold net; omega

def bounds : List Int → Option (Int × Int)
  | [] => none
  | x::xs => match bounds xs with
    | none => some (x,x)
    | some (lo,hi) => some (min x lo,max x hi)

theorem bounds_none (xs : List Int) : bounds xs = none ↔ xs = [] := by
  cases xs with
  | nil => simp [bounds]
  | cons x xs => simp [bounds]; split <;> simp

theorem bounds_exact (xs : List Int) (lo hi : Int) (h : bounds xs = some (lo,hi)) :
    (∀ x ∈ xs, lo ≤ x ∧ x ≤ hi) ∧ lo ∈ xs ∧ hi ∈ xs := by
  induction xs generalizing lo hi with
  | nil => simp [bounds] at h
  | cons x xs ih =>
    cases e : bounds xs with
    | none =>
      have eq := (bounds_none xs).mp e
      subst xs
      simp [bounds] at h
      obtain ⟨rfl,rfl⟩ := h
      simp
    | some p =>
      rcases p with ⟨l,u⟩
      have r := ih l u e
      simp only [bounds,e,Option.some.injEq,Prod.mk.injEq] at h
      obtain ⟨rfl,rfl⟩ := h
      refine ⟨?_,?_,?_⟩
      · intro z hz
        rcases List.mem_cons.mp hz with z | hz
        · subst z; omega
        · have v := r.1 z hz
          omega
      · by_cases a : x ≤ l
        · simp [Int.min_def,a]
        · simp [Int.min_def,a,r.2.1]
      · by_cases a : x ≤ u
        · simp [Int.max_def,a,r.2.2]
        · simp [Int.max_def,a]

def envelope (r : Route) := bounds (r.outcomes.map net)

theorem envelope_is_real (r : Route) (lo hi : Int) (h : envelope r = some (lo,hi)) :
    (∀ o ∈ r.outcomes, lo ≤ net o ∧ net o ≤ hi) ∧
    (∃ o ∈ r.outcomes, net o = lo) ∧ (∃ o ∈ r.outcomes, net o = hi) := by
  have a := bounds_exact (r.outcomes.map net) lo hi h
  exact ⟨fun o ho => a.1 _ (List.mem_map_of_mem ho),List.mem_map.mp a.2.1,List.mem_map.mp a.2.2⟩

def deadlineOK (worlds : List Nat) (r : Route) (limit : Nat) : Bool :=
  routeOK worlds r && r.outcomes.all (fun o => decide (o.duration ≤ limit))

theorem deadline_iff (worlds : List Nat) (r : Route) (limit : Nat) :
    deadlineOK worlds r limit = true ↔ routeOK worlds r = true ∧
      ∀ o ∈ r.outcomes, o.duration ≤ limit := by simp [deadlineOK,List.all_eq_true]

def maxOf (f : WorldOutcome → Nat) : List WorldOutcome → Nat
  | [] => 0
  | o::os => max (f o) (maxOf f os)

structure Score where
  lowerNet : Int
  maxUpfront : Nat
  maxDuration : Nat
  maxRisk : Nat
deriving DecidableEq

def score (r : Route) : Option Score :=
  match envelope r with
  | none => none
  | some (lo,_) => some ⟨lo,maxOf WorldOutcome.upfront r.outcomes,
      maxOf WorldOutcome.duration r.outcomes,maxOf WorldOutcome.risk r.outcomes⟩

def dominates (a b : Score) : Bool :=
  decide (b.lowerNet ≤ a.lowerNet ∧ a.maxUpfront ≤ b.maxUpfront ∧
    a.maxDuration ≤ b.maxDuration ∧ a.maxRisk ≤ b.maxRisk ∧
      (b.lowerNet < a.lowerNet ∨ a.maxUpfront < b.maxUpfront ∨
       a.maxDuration < b.maxDuration ∨ a.maxRisk < b.maxRisk))

def routeDominates (a b : Route) : Bool :=
  match score a,score b with
  | some x,some y => dominates x y
  | _,_ => false

def feasible (worlds : List Nat) (rs : List Route) (limit : Nat) :=
  rs.filter (fun r => deadlineOK worlds r limit)

def frontier (worlds : List Nat) (rs : List Route) (limit : Nat) : List Route :=
  let allowed := feasible worlds rs limit
  allowed.filter (fun r => !allowed.any (fun other => routeDominates other r))

theorem frontier_iff (worlds : List Nat) (rs : List Route) (limit : Nat) (r : Route) :
    r ∈ frontier worlds rs limit ↔
    r ∈ feasible worlds rs limit ∧
    ∀ q ∈ feasible worlds rs limit, routeDominates q r = false := by simp [frontier]

def commonWorlds := [1,2]
def a : Route := ⟨1,[⟨1,160,160,10,20,60,2,true⟩,⟨2,160,100,0,10,135,1,true⟩]⟩

theorem cannot_mix_marginal_optimals :
    routeOK commonWorlds a = true ∧ envelope a = some (100,150) ∧
    deadlineOK commonWorlds a 120 = false ∧
    net (⟨1,160,160,10,20,60,2,true⟩ : WorldOutcome) = 150 := by decide

def b : Route := ⟨2,[⟨1,160,120,0,5,60,0,true⟩,⟨2,160,100,0,3,90,0,true⟩]⟩
def c : Route := ⟨3,[⟨1,160,150,10,19,100,2,true⟩,⟨2,160,120,10,19,100,2,true⟩]⟩
def d : Route := ⟨4,[⟨1,160,90,10,25,120,3,true⟩,⟨2,160,90,10,20,120,3,true⟩]⟩

theorem all_nondominated_returned_demo :
    frontier commonWorlds [a,b,c,d] 120 = [b,c] := by decide

end RobustFrontier184
