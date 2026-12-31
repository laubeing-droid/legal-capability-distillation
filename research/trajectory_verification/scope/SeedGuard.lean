import LiveChoice

namespace SeedGuard
open LiveChoice ValueCeiling Frontier17 LawfulTree RiskValue
open Inquiry15 (total)

-- The list retains the original order and multiplicities on every split.
def slice (w : World) : List Nat → List World → List World
  | [], xs => xs
  | k::ks, xs => slice w ks (side k (w k) xs)

theorem members (w v : World) (ks : List Nat) (xs : List World) :
    v ∈ slice w ks xs ↔ v ∈ xs ∧ same ks v w := by
  induction ks generalizing xs with
  | nil => simp [slice,same]
  | cons k ks ih =>
    rw [slice,ih]
    simp [side,same,and_assoc]

private def choose (f : Nat → Rat) (i : Nat) : List Nat → Nat
  | [] => i
  | j::js =>
    let a := choose f i js
    if f j ≤ f a then a else j

private theorem argmax (f : Nat → Rat) (i : Nat) (xs : List Nat) :
    let a := choose f i xs
    (a = i ∨ a ∈ xs) ∧ f a = high f i xs ∧ ∀ j ∈ xs, f j ≤ f a := by
  induction xs with
  | nil => exact ⟨Or.inl rfl,rfl,fun _ h => by contradiction⟩
  | cons j js ih =>
    obtain ⟨owner,eq,top⟩ := ih
    simp only [choose,high,← eq,Rat.max_def,List.mem_cons]
    split
    · rename_i le
      refine ⟨owner.imp_right (fun h => Or.inr h),rfl,?_⟩
      rintro k (rfl|m)
      · exact le
      · exact top _ m
    · rename_i gt
      refine ⟨Or.inr (Or.inl rfl),rfl,?_⟩
      rintro k (rfl|m)
      · exact Rat.le_refl
      · exact Rat.le_trans (top _ m) (Rat.le_of_lt (Rat.not_le.mp gt))

def Maximum (c : Case) (i : Nat) (ws xs : List World) (a : Nat) :=
  let f := fun j => total ws (income c j)
  a ∈ eligible c xs ∧ f a = high f i (eligible c xs) ∧
  ∀ j ∈ eligible c xs, f j ≤ f a

private theorem best (c : Case) (i : Nat) (ws xs : List World)
    (id : i ∈ c.terms.ids) (ok : ∀ v ∈ xs, gate c (.finish i) v = true) :
    Maximum c i ws xs (choose (fun j => total ws (income c j)) i (eligible c xs)) := by
  obtain ⟨m,rest⟩ := argmax (fun j => total ws (income c j)) i (eligible c xs)
  exact ⟨m.elim (fun e => e.symm ▸ List.mem_filter.mpr ⟨id,List.all_eq_true.mpr ok⟩) (fun t => t),rest⟩

-- One tree per scored group, only as a witness to the optimistic bound.
-- An empty branch falls back to the qualified seed without further queries.
private def tree (c : Case) (i : Nat) : List Nat → List World → List World → Plan
  | _, [], _ => .finish i
  | [], w::ws, xs =>
    .finish (choose (fun j => total (w::ws) (income c j)) i (eligible c xs))
  | k::ks, w::ws, xs =>
    .ask k (tree c i ks (side k true (w::ws)) (side k true xs))
      (tree c i ks (side k false (w::ws)) (side k false xs))

private theorem valid (c : Case) (i : Nat) (ks : List Nat) (ws xs : List World)
    (id : i ∈ c.terms.ids) (ok : ∀ v ∈ xs, gate c (.finish i) v = true)
    (ports : ks ⊆ keys c.terms) :
    let p := tree c i ks ws xs
    Safe c.terms ks.length p ∧
    ∀ v ∈ xs, gate c (.finish (run v p).1) v = true := by
  induction ks generalizing ws xs with
  | nil =>
    cases ws with
    | nil => exact ⟨id,ok⟩
    | cons w ws =>
      obtain ⟨m,g⟩ := List.mem_filter.mp (best c i (w::ws) xs id ok).1
      exact ⟨m,List.all_eq_true.mp g⟩
  | cons k ks ih =>
    cases ws with
    | nil => exact ⟨id,ok⟩
    | cons w ws =>
      have step := fun b => ih (side k b (w::ws)) (side k b xs)
        (fun v h => ok v (List.mem_filter.mp h).1)
        (fun _ h => ports (List.mem_cons_of_mem _ h))
      obtain ⟨g,u⟩ := List.mem_filter.mp (ports List.mem_cons_self)
      refine ⟨⟨g,of_decide_eq_true u,(step true).1,(step false).1⟩,?_⟩
      intro v m
      have t := (step (v k)).2 v (List.mem_filter.mpr ⟨m,by simp⟩)
      cases e : v k <;> simp [e,tree,run] at t ⊢ <;> exact t

private theorem optimumLeaf (c : Case) (i : Nat) (ks : List Nat) (ws xs : List World)
    (id : i ∈ c.terms.ids) (ok : ∀ v ∈ xs, gate c (.finish i) v = true)
    (v : World) (m : v ∈ ws) :
    Maximum c i (slice v ks ws) (slice v ks xs) (run v (tree c i ks ws xs)).1 := by
  induction ks generalizing ws xs with
  | nil =>
    cases ws with
    | nil => contradiction
    | cons w ws => exact best c i (w::ws) xs id ok
  | cons k ks ih =>
    cases ws with
    | nil => contradiction
    | cons w ws =>
      have t := ih (side k (v k) (w::ws)) (side k (v k) xs)
        (fun u h => ok u (List.mem_filter.mp h).1) (List.mem_filter.mpr ⟨m,by simp⟩)
      cases e : v k <;> simp [tree,run,slice,e] at t ⊢ <;> exact t

def amount (c : Case) (p : Plan) (ws : List World) :=
  total ws fun w => income c (run w p).1 w

private theorem splitAmount (c : Case) (k : Nat) (y z : Plan) (ws : List World) :
    amount c (.ask k y z) ws =
      amount c y (side k true ws) + amount c z (side k false ws) := by
  unfold amount side
  induction ws with
  | nil => simp [total]; decide +kernel
  | cons w ws ih =>
    cases b : w k <;> simp [total,run,b] at ih ⊢ <;> grind

private theorem realized (c : Case) (i : Nat) (ks : List Nat) (ws xs : List World)
    (id : i ∈ c.terms.ids) (ok : ∀ v ∈ xs, gate c (.finish i) v = true) :
    amount c (tree c i ks ws xs) ws = splitMax c i ks ws xs := by
  induction ks generalizing ws xs with
  | nil =>
    cases ws with
    | nil => rfl
    | cons w ws => exact (best c i (w::ws) xs id ok).2.1
  | cons k ks ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      have step := fun b => ih (side k b (w::ws)) (side k b xs)
        (fun v h => ok v (List.mem_filter.mp h).1)
      rw [tree,splitAmount,step true,step false,splitMax]

structure Report where
  stop : Bool
  trees : List Plan
  deriving DecidableEq

private def evidence (c : Case) (i : Nat) (ws : List World) :=
  tree c i (keys c.terms) ws (rows c)

-- No caller-selected initial value. An unlisted ID exits before selection.
-- A non-winner exits before the upper bound or its evidence is computed.
def inspect (j : Job) (ts : List Nat) (i : Nat) : Option Report :=
  if i ∈ j.c.terms.ids then
    if Plan.finish i ∈ selectAll j ts 0 then
      some ⟨StopPrice.stop j.c i (.finish i),(groups j.c).map (evidence j.c i)⟩
    else none
  else none

variable {j : Job} {ts : List Nat} {i : Nat} {r : Report}

theorem outside (h : i ∉ j.c.terms.ids) (ts : List Nat) : inspect j ts i = none := by
  simp [inspect,h]

theorem exactEntry (j : Job) (ts : List Nat) (i : Nat) :
    (inspect j ts i).isSome = true ↔ Plan.finish i ∈ selectAll j ts 0 := by
  by_cases m : Plan.finish i ∈ selectAll j ts 0
  · have legal : i ∈ j.c.terms.ids := ((exactChoice _ _ _ _).mp m).1.1.1
    simp [inspect,legal,m]
  · simp [inspect,m]

private theorem fields (h : inspect j ts i = some r) :
    Plan.finish i ∈ selectAll j ts 0 ∧ r.stop = StopPrice.stop j.c i (.finish i) ∧
    r.trees = (groups j.c).map (evidence j.c i) := by
  have win := (exactEntry j ts i).mp (by rw [h]; rfl)
  have legal : i ∈ j.c.terms.ids := ((exactChoice _ _ _ _).mp win).1.1.1
  simp only [inspect,if_pos legal,if_pos win,Option.some.injEq] at h
  subst r
  exact ⟨win,rfl,rfl⟩

theorem qualified (h : inspect j ts i = some r) :
    i ∈ j.c.terms.ids ∧ ∀ v ∈ rows j.c, gate j.c (.finish i) v = true := by
  have ok := ((exactChoice _ _ _ _).mp (fields h).1).1.1
  refine ⟨ok.1,?_⟩
  intro v m
  obtain ⟨ws,y,z⟩ := List.mem_flatten.mp m
  exact (ok.2 ws y).2.1 v z

def Witness (c : Case) (i : Nat) (ws : List World) (p : Plan) :=
  let ks := keys c.terms
  Safe c.terms ks.length p ∧
  (∀ v ∈ rows c, (run v p).1 ∈ c.terms.ids ∧ gate c (.finish (run v p).1) v = true) ∧
  amount c p ws = ceiling c i ws ∧
  ∀ w ∈ ws,
    Maximum c i (slice w ks ws) (slice w ks (rows c)) (run w p).1 ∧
    ∀ v, same ks v w → run v p = run w p

theorem inventory (h : inspect j ts i = some r) :
    r.trees.length = (groups j.c).length ∧
    ∀ x ∈ (groups j.c).zip r.trees, Witness j.c i x.1 x.2 := by
  obtain ⟨legal,ok⟩ := qualified h
  rw [(fields h).2.2]
  refine ⟨List.length_map _,?_⟩
  have zip (xs : List (List World)) :
      xs.zip (xs.map (evidence j.c i)) = xs.map (fun ws => (ws,evidence j.c i ws)) := by
    simpa using (List.zip_map' (l := xs) (f := id) (g := evidence j.c i))
  rw [zip]
  intro x m
  obtain ⟨ws,_,rfl⟩ := List.mem_map.mp m
  obtain ⟨safe,all⟩ := valid j.c i (keys j.c.terms) ws (rows j.c) legal ok
    (fun _ p => p)
  exact ⟨safe,fun v z => ⟨(LawfulTree.replay _ _ _ safe v).2.1,all v z⟩,
    realized _ _ _ _ _ legal ok, fun w a =>
      ⟨optimumLeaf _ _ _ _ _ legal ok w a,fun v => unseen _ _ _ safe v w⟩⟩

theorem criterion (h : inspect j ts i = some r) :
    r.stop = true ↔ ∀ k ∈ keys j.c.terms, ∃ ws ∈ groups j.c,
      StopPrice.upper j.c i k ws ≤ worst j.c (.finish i) := by
  simp only [(fields h).2.1,StopPrice.stop,StopPrice.block,List.all_eq_true,
    List.any_eq_true,decide_eq_true_eq]

theorem retained (h : inspect j ts i = some r) (yes : r.stop = true) (n : Nat) :
    Plan.finish i ∈ selectAll j ts n := by
  obtain ⟨win,eq,_⟩ := fields h
  exact retain j ts i _ win (eq.symm.trans yes) n

-- Two qualified incumbents may break local ties differently. They
-- cannot change any aggregate ceiling, or each other's stopping test.
private theorem equalCeiling (c : Case) (i j : Nat) (ks : List Nat) (ws xs : List World)
    (a : i ∈ c.terms.ids) (b : j ∈ c.terms.ids)
    (u : ∀ v ∈ xs, gate c (.finish i) v = true)
    (v : ∀ w ∈ xs, gate c (.finish j) w = true) :
    splitMax c i ks ws xs = splitMax c j ks ws xs := by
  induction ks generalizing ws xs with
  | nil =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      obtain ⟨left,ea,ta⟩ := best c i (w::ws) xs a u
      obtain ⟨right,eb,tb⟩ := best c j (w::ws) xs b v
      rw [splitMax,splitMax,← ea,← eb]
      exact Rat.le_antisymm (tb _ left) (ta _ right)
  | cons k ks ih =>
    cases ws with
    | nil => rfl
    | cons w ws =>
      have step := fun z => ih (side k z (w::ws)) (side k z xs)
        (fun x m => u x (List.mem_filter.mp m).1)
        (fun x m => v x (List.mem_filter.mp m).1)
      rw [splitMax,splitMax,step true,step false]

theorem ties {u : Report} {b : Nat} (h : inspect j ts i = some r)
    (k : inspect j ts b = some u) :
    (∀ ws, ceiling j.c i ws = ceiling j.c b ws) ∧ r.stop = u.stop := by
  obtain ⟨ai,gi⟩ := qualified h
  obtain ⟨ab,gb⟩ := qualified k
  have eq (ws) : ceiling j.c i ws = ceiling j.c b ws :=
    equalCeiling _ _ _ _ _ _ ai ab gi gb
  obtain ⟨fitI,bestI⟩ := (exactChoice _ _ _ _).mp (fields h).1
  obtain ⟨fitB,bestB⟩ := (exactChoice _ _ _ _).mp (fields k).1
  have value := Rat.le_antisymm (bestB _ fitI) (bestI _ fitB)
  refine ⟨eq,?_⟩
  rw [Bool.eq_iff_iff,criterion h,criterion k]
  simp only [StopPrice.upper,eq,value]

private def sample (c : Case) : Job :=
  let a : FieldGate.Permit := ⟨9,[0,9],3⟩
  let d : SeriesWatch.Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
  let s : SeriesWatch.Source := ⟨fun _ => some ⟨1,7,.leaf ⟨9,[]⟩⟩,fun _ => none,0⟩
  let v : FrozenOrders.Stamp := ⟨1,2,3,4⟩
  ⟨c,d,s,a,FrozenOrders.freeze v c a,v⟩

theorem polluted :
    let c := {StopPrice.hidden with
      first := [fun _ => false]
      others := [[fun k => k == 1]]
      route := fun i w => if i = 42 then {StopPrice.hidden.route i w with lo := 100,hi := 100}
        else StopPrice.hidden.route i w}
    let j := sample c
    let q := Plan.ask 0 (.finish 2) (.finish 2)
    42 ∉ c.terms.ids ∧ eligible c (rows c) = [2] ∧
    ceiling c 42 c.first = 100 ∧ ceiling c 0 c.first = 10 ∧ ceiling c 2 c.first = 4 ∧
    StopPrice.stop c 42 (.finish 2) = false ∧ StopPrice.stop c 0 (.finish 0) = true ∧
    inspect j [1,2] 42 = none ∧ inspect j [1,2] 0 = none ∧
    inspect j [1,2] 2 = some ⟨true,[q,q]⟩ := by
  decide +kernel

theorem undecided :
    let j := sample ObserveValue.exampleCase
    (inspect j [1,2] 2).map Report.stop = some false ∧
    selectAll j [1,2] 1 = [.finish 2] ∧ inspect j [] 2 = none := by
  decide +kernel

end SeedGuard
