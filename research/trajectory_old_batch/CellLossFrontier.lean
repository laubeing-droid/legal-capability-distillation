import Std

namespace CellLossFrontier

abbrev Pair := Nat × Nat

structure Row where
  code : Nat
  weight : Nat
  positive : 0 < weight
  loss : Nat → Nat

abbrev Action (actions : List Nat) := {a : Nat // a ∈ actions}

def pairZero : Pair := (0, 0)

def pairAdd (p q : Pair) : Pair := (p.1 + q.1, p.2 + q.2)

theorem pairAdd_assoc (p q r : Pair) :
    pairAdd (pairAdd p q) r = pairAdd p (pairAdd q r) := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  rcases r with ⟨r1, r2⟩
  simp [pairAdd, Nat.add_assoc]

theorem pairAdd_comm (p q : Pair) :
    pairAdd p q = pairAdd q p := by
  rcases p with ⟨p1, p2⟩
  rcases q with ⟨q1, q2⟩
  simp [pairAdd, Nat.add_comm]

theorem pairAdd_swap (p q r : Pair) :
    pairAdd p (pairAdd q r) = pairAdd q (pairAdd p r) := by
  rw [← pairAdd_assoc p q r, ← pairAdd_assoc q p r, pairAdd_comm p q]

def rowPair (d : Nat) (r : Row) (a : Nat) : Pair :=
  (r.weight * r.loss a, if d < r.loss a then r.weight else 0)

def groupPair (d : Nat) : List Row → Nat → Pair
  | [], _ => pairZero
  | r :: rs, a => pairAdd (rowPair d r a) (groupPair d rs a)

@[simp] theorem groupPair_nil (d : Nat) (a : Nat) :
    groupPair d [] a = pairZero := rfl

@[simp] theorem groupPair_cons (d : Nat) (r : Row) (rs : List Row) (a : Nat) :
    groupPair d (r :: rs) a =
      pairAdd (rowPair d r a) (groupPair d rs a) := rfl

def evalRows (actions : List Nat) (d : Nat) :
    List Row → (Nat → Action actions) → Pair
  | [], _ => pairZero
  | r :: rs, plan =>
      pairAdd (rowPair d r (plan r.code).1) (evalRows actions d rs plan)

@[simp] theorem evalRows_nil (actions : List Nat) (d : Nat)
    (plan : Nat → Action actions) :
    evalRows actions d [] plan = pairZero := rfl

@[simp] theorem evalRows_cons (actions : List Nat) (d : Nat)
    (r : Row) (rs : List Row) (plan : Nat → Action actions) :
    evalRows actions d (r :: rs) plan =
      pairAdd (rowPair d r (plan r.code).1) (evalRows actions d rs plan) := rfl

def evalGroups (actions : List Nat) (d : Nat) :
    List (Nat × List Row) → (Nat → Action actions) → Pair
  | [], _ => pairZero
  | g :: rest, plan =>
      pairAdd (groupPair d g.2 (plan g.1).1) (evalGroups actions d rest plan)

@[simp] theorem evalGroups_nil (actions : List Nat) (d : Nat)
    (plan : Nat → Action actions) :
    evalGroups actions d [] plan = pairZero := rfl

@[simp] theorem evalGroups_cons (actions : List Nat) (d : Nat)
    (g : Nat × List Row) (rest : List (Nat × List Row))
    (plan : Nat → Action actions) :
    evalGroups actions d (g :: rest) plan =
      pairAdd (groupPair d g.2 (plan g.1).1) (evalGroups actions d rest plan) := rfl

def insertRow (r : Row) : List (Nat × List Row) → List (Nat × List Row)
  | [] => [(r.code, [r])]
  | (c, rs) :: rest =>
      if c = r.code then
        (c, r :: rs) :: rest
      else
        (c, rs) :: insertRow r rest

@[simp] theorem insertRow_nil (r : Row) :
    insertRow r [] = [(r.code, [r])] := rfl

@[simp] theorem insertRow_cons (r : Row) (c : Nat) (rs : List Row)
    (rest : List (Nat × List Row)) :
    insertRow r ((c, rs) :: rest) =
      if c = r.code then
        (c, r :: rs) :: rest
      else
        (c, rs) :: insertRow r rest := rfl

def groupRows : List Row → List (Nat × List Row)
  | [] => []
  | r :: rs => insertRow r (groupRows rs)

@[simp] theorem groupRows_nil : groupRows [] = [] := rfl

@[simp] theorem groupRows_cons (r : Row) (rs : List Row) :
    groupRows (r :: rs) = insertRow r (groupRows rs) := rfl

theorem evalGroups_insertRow (actions : List Nat) (d : Nat)
    (plan : Nat → Action actions) (r : Row) :
    ∀ gs : List (Nat × List Row),
      evalGroups actions d (insertRow r gs) plan =
        pairAdd (rowPair d r (plan r.code).1) (evalGroups actions d gs plan)
  | [] => by
      rw [insertRow_nil, evalGroups_cons, groupPair_cons, groupPair_nil,
        evalGroups_nil]
      simp [pairAdd, pairZero]
  | (c, rs) :: rest => by
      by_cases h : c = r.code
      · have hInsert : insertRow r ((c, rs) :: rest) = (c, r :: rs) :: rest := by
          rw [insertRow_cons, if_pos h]
        rw [hInsert]
        simp only [evalGroups_cons, groupPair_cons]
        rw [h, pairAdd_assoc]
      · have hInsert : insertRow r ((c, rs) :: rest) =
            (c, rs) :: insertRow r rest := by
          rw [insertRow_cons, if_neg h]
        rw [hInsert]
        simp only [evalGroups_cons]
        rw [evalGroups_insertRow actions d plan r rest]
        exact pairAdd_swap (groupPair d rs (plan c).1)
          (rowPair d r (plan r.code).1) (evalGroups actions d rest plan)

theorem evalGroups_groupRows (actions : List Nat) (d : Nat)
    (rows : List Row) (plan : Nat → Action actions) :
    evalGroups actions d (groupRows rows) plan = evalRows actions d rows plan := by
  induction rows with
  | nil => rfl
  | cons r rs ih =>
      rw [groupRows_cons]
      rw [evalGroups_insertRow actions d plan r (groupRows rs)]
      rw [ih]
      rw [evalRows_cons]

def SameCodeInGroups (gs : List (Nat × List Row)) : Prop :=
  ∀ g : Nat × List Row, g ∈ gs → ∀ r : Row, r ∈ g.2 → r.code = g.1

def NoDupGroupKeys : List (Nat × List Row) → Prop
  | [] => True
  | (c, _) :: rest =>
      (∀ g : Nat × List Row, g ∈ rest → c ≠ g.1) ∧ NoDupGroupKeys rest

theorem insertRow_key_cases (r : Row) :
    ∀ (gs : List (Nat × List Row)) (g : Nat × List Row),
      g ∈ insertRow r gs →
        g.1 = r.code ∨ ∃ h : Nat × List Row, h ∈ gs ∧ g.1 = h.1
  | [], g, hg => by
      left
      rw [insertRow_nil] at hg
      simp at hg
      exact congrArg Prod.fst hg
  | (c, rs) :: rest, g, hg => by
      by_cases h : c = r.code
      · rw [insertRow_cons, if_pos h] at hg
        rw [List.mem_cons] at hg
        rcases hg with hg | hg
        · left
          have hg1 : g.1 = c := by simp [hg]
          exact Eq.trans hg1 h
        · right
          exact ⟨g, List.mem_cons.mpr (Or.inr hg), rfl⟩
      · rw [insertRow_cons, if_neg h] at hg
        rw [List.mem_cons] at hg
        rcases hg with hg | hg
        · right
          have hgmem : g ∈ (c, rs) :: rest := by
            rw [List.mem_cons]
            exact Or.inl hg
          exact ⟨g, hgmem, rfl⟩
        · have hrec := insertRow_key_cases r rest g hg
          rcases hrec with hleft | ⟨h0, hh0, hkey⟩
          · exact Or.inl hleft
          · exact Or.inr ⟨h0, List.mem_cons.mpr (Or.inr hh0), hkey⟩

theorem insertRow_sameCode (r : Row) :
    ∀ gs : List (Nat × List Row),
      SameCodeInGroups gs → SameCodeInGroups (insertRow r gs)
  | [], _ => by
      intro g hg x hx
      rw [insertRow_nil] at hg
      simp at hg
      have hg1 : g.1 = r.code := by simp [hg]
      have hg2 : g.2 = [r] := by simp [hg]
      rw [hg2] at hx
      have hxr : x = r := by simpa using hx
      calc
        x.code = r.code := congrArg Row.code hxr
        _ = g.1 := hg1.symm
  | (c, rs) :: rest, hgs => by
      have hrest : SameCodeInGroups rest := by
        intro g hg x hx
        exact hgs g (List.mem_cons.mpr (Or.inr hg)) x hx
      have hih := insertRow_sameCode r rest hrest
      by_cases h : c = r.code
      · have hInsert : insertRow r ((c, rs) :: rest) = (c, r :: rs) :: rest := by
          rw [insertRow_cons, if_pos h]
        rw [hInsert]
        intro g hg x hx
        rw [List.mem_cons] at hg
        rcases hg with hg | hg
        · have hg1 : g.1 = c := by simp [hg]
          have hg2 : g.2 = r :: rs := by simp [hg]
          rw [hg2] at hx
          rw [List.mem_cons] at hx
          rcases hx with hx | hx
          · calc
              x.code = r.code := congrArg Row.code hx
              _ = c := h.symm
              _ = g.1 := hg1.symm
          · calc
              x.code = c := hgs (c, rs) (List.mem_cons.mpr (Or.inl rfl)) x hx
              _ = g.1 := hg1.symm
        · exact hgs g (List.mem_cons.mpr (Or.inr hg)) x hx
      · have hInsert : insertRow r ((c, rs) :: rest) =
            (c, rs) :: insertRow r rest := by
          rw [insertRow_cons, if_neg h]
        rw [hInsert]
        intro g hg x hx
        rw [List.mem_cons] at hg
        rcases hg with hg | hg
        · have hg1 : g.1 = c := by simp [hg]
          have hg2 : g.2 = rs := by simp [hg]
          rw [hg2] at hx
          calc
            x.code = c := hgs (c, rs) (List.mem_cons.mpr (Or.inl rfl)) x hx
            _ = g.1 := hg1.symm
        · exact hih g hg x hx

theorem insertRow_nodup (r : Row) :
    ∀ gs : List (Nat × List Row),
      NoDupGroupKeys gs → NoDupGroupKeys (insertRow r gs)
  | [], _ => by
      rw [insertRow_nil]
      simp [NoDupGroupKeys]
  | (c, rs) :: rest, hnd => by
      have hnd' : (∀ g : Nat × List Row, g ∈ rest → c ≠ g.1) ∧
          NoDupGroupKeys rest := hnd
      have hih := insertRow_nodup r rest hnd'.2
      by_cases h : c = r.code
      · have hInsert : insertRow r ((c, rs) :: rest) = (c, r :: rs) :: rest := by
          rw [insertRow_cons, if_pos h]
        rw [hInsert]
        exact hnd
      · have hInsert : insertRow r ((c, rs) :: rest) =
            (c, rs) :: insertRow r rest := by
          rw [insertRow_cons, if_neg h]
        rw [hInsert]
        refine ⟨?_, hih⟩
        intro g hg
        have hcases := insertRow_key_cases r rest g hg
        rcases hcases with hkey | ⟨h0, hh0, hkey⟩
        · rw [hkey]
          exact h
        · rw [hkey]
          exact hnd'.1 h0 hh0

theorem groupRows_sameCode : ∀ rows : List Row, SameCodeInGroups (groupRows rows)
  | [] => by
      intro g hg
      rw [groupRows_nil] at hg
      simp at hg
  | r :: rs => by
      rw [groupRows_cons]
      exact insertRow_sameCode r (groupRows rs) (groupRows_sameCode rs)

theorem groupRows_nodup : ∀ rows : List Row, NoDupGroupKeys (groupRows rows)
  | [] => by
      rw [groupRows_nil]
      simp [NoDupGroupKeys]
  | r :: rs => by
      rw [groupRows_cons]
      exact insertRow_nodup r (groupRows rs) (groupRows_nodup rs)

def combinePairs : List Pair → List Pair → List Pair
  | [], _ => []
  | x :: xs, ys => (ys.map (fun y => pairAdd x y)) ++ combinePairs xs ys

@[simp] theorem combinePairs_nil_left (ys : List Pair) :
    combinePairs [] ys = [] := rfl

@[simp] theorem combinePairs_cons (x : Pair) (xs ys : List Pair) :
    combinePairs (x :: xs) ys =
      (ys.map (fun y => pairAdd x y)) ++ combinePairs xs ys := rfl

def combineAll : List (List Pair) → List Pair
  | [] => [pairZero]
  | xs :: xss => combinePairs xs (combineAll xss)

@[simp] theorem combineAll_nil : combineAll [] = [pairZero] := rfl

@[simp] theorem combineAll_cons (xs : List Pair) (xss : List (List Pair)) :
    combineAll (xs :: xss) = combinePairs xs (combineAll xss) := rfl

theorem mem_combinePairs_iff (p : Pair) (xs ys : List Pair) :
    p ∈ combinePairs xs ys ↔
      ∃ x : Pair, x ∈ xs ∧ ∃ y : Pair, y ∈ ys ∧ p = pairAdd x y := by
  induction xs with
  | nil =>
      simp [combinePairs]
  | cons x xs ih =>
      rw [combinePairs_cons, List.mem_append]
      constructor
      · intro hp
        rcases hp with hp | hp
        · rw [List.mem_map] at hp
          rcases hp with ⟨y, hy, hxy⟩
          exact ⟨x, List.mem_cons.mpr (Or.inl rfl), y, hy, hxy.symm⟩
        · rcases ih.mp hp with ⟨x', hx', y, hy, hpxy⟩
          exact ⟨x', List.mem_cons.mpr (Or.inr hx'), y, hy, hpxy⟩
      · rintro ⟨x0, hx0, hrest⟩
        rcases hrest with ⟨y, hy, hpxy⟩
        rw [List.mem_cons] at hx0
        rcases hx0 with hx0 | hx0
        · subst x0
          left
          rw [List.mem_map]
          exact ⟨y, hy, hpxy.symm⟩
        · right
          exact ih.mpr ⟨x0, hx0, y, hy, hpxy⟩

def groupOutcomes (actions : List Nat) (d : Nat) (rs : List Row) : List Pair :=
  actions.map (fun a => groupPair d rs a)

theorem mem_groupOutcomes_iff (actions : List Nat) (d : Nat)
    (rs : List Row) (p : Pair) :
    p ∈ groupOutcomes actions d rs ↔
      ∃ a : Nat, a ∈ actions ∧ p = groupPair d rs a := by
  unfold groupOutcomes
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, hpa⟩
    exact ⟨a, ha, hpa.symm⟩
  · rintro ⟨a, ha, hpa⟩
    exact ⟨a, ha, hpa.symm⟩

def setAction (actions : List Nat) (plan : Nat → Action actions)
    (c : Nat) (a : Action actions) : Nat → Action actions :=
  fun x => if x = c then a else plan x

@[simp] theorem setAction_same (actions : List Nat) (plan : Nat → Action actions)
    (c : Nat) (a : Action actions) :
    setAction actions plan c a c = a := by
  change (if c = c then a else plan c) = a
  rw [if_pos rfl]

theorem setAction_ne (actions : List Nat) (plan : Nat → Action actions)
    (c : Nat) (a : Action actions) (x : Nat) (h : x ≠ c) :
    setAction actions plan c a x = plan x := by
  change (if x = c then a else plan x) = plan x
  rw [if_neg h]

theorem evalGroups_congr (actions : List Nat) (d : Nat)
    (p1 p2 : Nat → Action actions) :
    ∀ gs : List (Nat × List Row),
      (∀ g : Nat × List Row, g ∈ gs → p1 g.1 = p2 g.1) →
      evalGroups actions d gs p1 = evalGroups actions d gs p2
  | [], _ => rfl
  | g :: rest, h => by
      have hhead : p1 g.1 = p2 g.1 :=
        h g (List.mem_cons.mpr (Or.inl rfl))
      have htail : ∀ x : Nat × List Row, x ∈ rest → p1 x.1 = p2 x.1 := by
        intro x hx
        exact h x (List.mem_cons.mpr (Or.inr hx))
      simp only [evalGroups_cons]
      rw [hhead]
      rw [evalGroups_congr actions d p1 p2 rest htail]

def defaultAction : (actions : List Nat) → actions ≠ [] → Action actions
  | [], h => False.elim (h rfl)
  | a :: _, _ => ⟨a, by simp⟩

theorem combineAll_groups_sound (actions : List Nat) (hne : actions ≠ []) (d : Nat) :
    ∀ (gs : List (Nat × List Row)),
      NoDupGroupKeys gs →
      SameCodeInGroups gs →
      ∀ p : Pair,
        p ∈ combineAll (gs.map (fun g => groupOutcomes actions d g.2)) →
        ∃ plan : Nat → Action actions, evalGroups actions d gs plan = p
  | [], _, _, p, hp => by
      have hp0 : p = pairZero := by
        simpa [combineAll] using hp
      refine ⟨fun _ => defaultAction actions hne, ?_⟩
      rw [evalGroups_nil, hp0]
  | (c, rs) :: rest, hkeys, hsame, p, hp => by
      have hkeys' : (∀ x : Nat × List Row, x ∈ rest → c ≠ x.1) ∧
          NoDupGroupKeys rest := hkeys
      have hsameRest : SameCodeInGroups rest := by
        intro x hx r hr
        exact hsame x (List.mem_cons.mpr (Or.inr hx)) r hr
      have hpcomb : p ∈ combinePairs (groupOutcomes actions d rs)
          (combineAll (rest.map (fun g => groupOutcomes actions d g.2))) := by
        simpa [combineAll] using hp
      rw [mem_combinePairs_iff] at hpcomb
      rcases hpcomb with ⟨x, hx, hrest⟩
      rcases hrest with ⟨y, hy, hpxy⟩
      rw [mem_groupOutcomes_iff] at hx
      rcases hx with ⟨a, ha, hxa⟩
      have hySound : ∃ plan : Nat → Action actions,
          evalGroups actions d rest plan = y :=
        combineAll_groups_sound actions hne d rest hkeys'.2 hsameRest y hy
      rcases hySound with ⟨planTail, htailEval⟩
      let aAct : Action actions := ⟨a, ha⟩
      let plan : Nat → Action actions := setAction actions planTail c aAct
      refine ⟨plan, ?_⟩
      have hcval : (plan c).1 = a := by
        change (setAction actions planTail c aAct c).1 = a
        rw [setAction_same]
      have htailEq : evalGroups actions d rest plan =
          evalGroups actions d rest planTail := by
        apply evalGroups_congr actions d plan planTail rest
        intro x hx
        have hxne : x.1 ≠ c := by
          intro hxc
          exact hkeys'.1 x hx hxc.symm
        change setAction actions planTail c aAct x.1 = planTail x.1
        exact setAction_ne actions planTail c aAct x.1 hxne
      rw [evalGroups_cons, hcval, htailEq, htailEval]
      rw [← hxa, ← hpxy]

theorem combineAll_groups_complete (actions : List Nat) (d : Nat) :
    ∀ (gs : List (Nat × List Row)) (plan : Nat → Action actions),
      evalGroups actions d gs plan ∈
        combineAll (gs.map (fun g => groupOutcomes actions d g.2))
  | [], plan => by
      simp
  | g :: rest, plan => by
      rw [evalGroups_cons]
      change pairAdd (groupPair d g.2 (plan g.1).1) (evalGroups actions d rest plan) ∈
        combinePairs (groupOutcomes actions d g.2)
          (combineAll (rest.map (fun h => groupOutcomes actions d h.2)))
      rw [mem_combinePairs_iff]
      apply Exists.intro (groupPair d g.2 (plan g.1).1)
      apply And.intro
      · rw [mem_groupOutcomes_iff]
        apply Exists.intro (plan g.1).1
        apply And.intro
        · exact (plan g.1).2
        · rfl
      · apply Exists.intro (evalGroups actions d rest plan)
        apply And.intro
        · exact combineAll_groups_complete actions d rest plan
        · rfl

def Reachable (actions : List Nat) (d : Nat) (rows : List Row) (p : Pair) : Prop :=
  ∃ plan : Nat → Action actions, evalRows actions d rows plan = p

theorem combineAll_groupRows_iff_reachable (actions : List Nat) (hne : actions ≠ [])
    (d : Nat) (rows : List Row) (p : Pair) :
    p ∈ combineAll ((groupRows rows).map (fun g => groupOutcomes actions d g.2)) ↔
      Reachable actions d rows p := by
  constructor
  · intro hp
    have hsound := combineAll_groups_sound actions hne d (groupRows rows)
      (groupRows_nodup rows) (groupRows_sameCode rows) p hp
    rcases hsound with ⟨plan, hgroup⟩
    refine ⟨plan, ?_⟩
    rw [← evalGroups_groupRows actions d rows plan]
    exact hgroup
  · intro hreach
    rcases hreach with ⟨plan, hplan⟩
    have hcomplete := combineAll_groups_complete actions d (groupRows rows) plan
    rw [evalGroups_groupRows actions d rows plan] at hcomplete
    rw [hplan] at hcomplete
    exact hcomplete

def MinimizesFirst (actions : List Nat) (d : Nat) (rows : List Row) (p : Pair) : Prop :=
  Reachable actions d rows p ∧
    ∀ q : Pair, Reachable actions d rows q → p.1 ≤ q.1

def MinimizesSecond (actions : List Nat) (d : Nat) (rows : List Row) (p : Pair) : Prop :=
  Reachable actions d rows p ∧
    ∀ q : Pair, Reachable actions d rows q → p.2 ≤ q.2

def MinimizesBoth (actions : List Nat) (d : Nat) (rows : List Row) (p : Pair) : Prop :=
  MinimizesFirst actions d rows p ∧ MinimizesSecond actions d rows p

def tradeoffActions : List Nat := [0, 1]

def tradeoffRow1 : Row :=
  { code := 1, weight := 1, positive := by decide,
    loss := fun a => if a = 0 then 11 else 10 }

def tradeoffRow2 : Row :=
  { code := 1, weight := 100, positive := by decide,
    loss := fun a => if a = 0 then 0 else 10 }

def tradeoffRows : List Row := [tradeoffRow1, tradeoffRow2]

def tradeoffThreshold : Nat := 10

def tradeoffZeroAction : Action tradeoffActions :=
  ⟨0, by simp [tradeoffActions]⟩

def tradeoffOneAction : Action tradeoffActions :=
  ⟨1, by simp [tradeoffActions]⟩

theorem tradeoff_eval_zero (plan : Nat → Action tradeoffActions)
    (h0 : (plan 1).1 = 0) :
    evalRows tradeoffActions tradeoffThreshold tradeoffRows plan = (11, 1) := by
  change evalRows tradeoffActions tradeoffThreshold
    [tradeoffRow1, tradeoffRow2] plan = (11, 1)
  rw [evalRows_cons, evalRows_cons, evalRows_nil]
  change pairAdd (rowPair tradeoffThreshold tradeoffRow1 (plan 1).val)
    (pairAdd (rowPair tradeoffThreshold tradeoffRow2 (plan 1).val) pairZero) = (11, 1)
  rw [h0]
  decide

theorem tradeoff_eval_one (plan : Nat → Action tradeoffActions)
    (h1 : (plan 1).1 = 1) :
    evalRows tradeoffActions tradeoffThreshold tradeoffRows plan = (1010, 0) := by
  change evalRows tradeoffActions tradeoffThreshold
    [tradeoffRow1, tradeoffRow2] plan = (1010, 0)
  rw [evalRows_cons, evalRows_cons, evalRows_nil]
  change pairAdd (rowPair tradeoffThreshold tradeoffRow1 (plan 1).val)
    (pairAdd (rowPair tradeoffThreshold tradeoffRow2 (plan 1).val) pairZero) = (1010, 0)
  rw [h1]
  decide

theorem tradeoff_zero_reachable :
    Reachable tradeoffActions tradeoffThreshold tradeoffRows (11, 1) := by
  refine ⟨fun _ => tradeoffZeroAction, ?_⟩
  exact tradeoff_eval_zero (fun _ => tradeoffZeroAction)
    (by simp [tradeoffZeroAction])

theorem tradeoff_one_reachable :
    Reachable tradeoffActions tradeoffThreshold tradeoffRows (1010, 0) := by
  refine ⟨fun _ => tradeoffOneAction, ?_⟩
  exact tradeoff_eval_one (fun _ => tradeoffOneAction)
    (by simp [tradeoffOneAction])

theorem tradeoff_reachable_cases (p : Pair)
    (hp : Reachable tradeoffActions tradeoffThreshold tradeoffRows p) :
    p = (11, 1) ∨ p = (1010, 0) := by
  rcases hp with ⟨plan, heval⟩
  have ha : (plan 1).1 = 0 ∨ (plan 1).1 = 1 := by
    have hmem : (plan 1).1 ∈ tradeoffActions := (plan 1).2
    simpa [tradeoffActions] using hmem
  rcases ha with h0 | h1
  · left
    rw [← heval]
    exact tradeoff_eval_zero plan h0
  · right
    rw [← heval]
    exact tradeoff_eval_one plan h1

theorem tradeoff_first_minimizer :
    MinimizesFirst tradeoffActions tradeoffThreshold tradeoffRows (11, 1) := by
  refine ⟨tradeoff_zero_reachable, ?_⟩
  intro q hq
  rcases tradeoff_reachable_cases q hq with hq | hq
  · rw [hq]
    decide
  · rw [hq]
    decide

theorem tradeoff_second_minimizer :
    MinimizesSecond tradeoffActions tradeoffThreshold tradeoffRows (1010, 0) := by
  refine ⟨tradeoff_one_reachable, ?_⟩
  intro q hq
  rcases tradeoff_reachable_cases q hq with hq | hq
  · rw [hq]
    decide
  · rw [hq]
    decide

theorem tradeoff_no_simultaneous_minimizer :
    ¬ ∃ p : Pair, MinimizesBoth tradeoffActions tradeoffThreshold tradeoffRows p := by
  rintro ⟨p, hfirst, hsecond⟩
  have hcases := tradeoff_reachable_cases p hfirst.1
  rcases hcases with hp | hp
  · have hle := hsecond.2 (1010, 0) tradeoff_one_reachable
    rw [hp] at hle
    simp at hle
  · have hle := hfirst.2 (11, 1) tradeoff_zero_reachable
    rw [hp] at hle
    simp at hle

end CellLossFrontier
