import ConditionalStageScope

namespace ScopedSteps36
open ConditionalStageScope

structure Plan where
  stages : List Stage
  conditional : List (StageId × StageId)

def rule (p : Plan) (i : StageId) : Option Stage :=
  if (p.stages.map Stage.id).Nodup then findStage p.stages i else none

def active (s : Stage) (e : Entry) := s.applies e.matter e.branch e.time e.version

-- A listed edge may be dropped only if its source is known and inactive here.
def waived (p : Plan) (e : Entry) (i : StageId) : Bool :=
  match rule p i with
  | none => false
  | some t => decide ((e.stage,i) ∈ p.conditional ∧ active t e = false)

theorem waiver_iff (p : Plan) (e : Entry) (i : StageId) :
    waived p e i = true ↔
      ∃ t, rule p i = some t ∧ (e.stage,i) ∈ p.conditional ∧ active t e = false := by
  cases h : rule p i <;> simp [waived,h]

def required (p : Plan) (e : Entry) (s : Stage) : Stage :=
  {s with prereqs := s.prereqs.filter fun i => !(waived p e i)}

def localRows (a : List Entry) (e : Entry) :=
  a.filter fun r => decide (r.matter = e.matter ∧ r.branch = e.branch)

def guardOK (p : Plan) (a : List Entry) (e : Entry) (s : Stage) : Bool :=
  (s.prereqs ++ s.conflicts).all (fun i => (rule p i).isSome) &&
  (localRows a e).all (fun r => decide (r.time ≤ e.time ∧ r.version = e.version))

-- The original list is retained. Store only the then-available view in the accumulator.
def snapshot (e : Entry) : Entry :=
  {e with creds := e.creds.filter fun c => decide (c.obtainedAt ≤ e.time)}

def inspect (p : Plan) (a : List Entry) (e : Entry) : Option StepResult :=
  match rule p e.stage with
  | none => none
  | some s =>
    if active s e = true then
      if guardOK p a e s = true then
        some (classifyWithStage p.stages (localRows a e) e (required p e s))
      else none
    else some .notApplicable

def tick (p : Plan) (a : List Entry) (e : Entry) : Option (List Entry) :=
  (inspect p a (snapshot e)).bind fun r =>
    if stepOK r = true then some (advance a (snapshot e) r) else none

def walk (p : Plan) : List Entry → List Entry → Option (List Entry)
  | a, [] => some a
  | a, e :: xs => (tick p a e).bind fun b => walk p b xs

def accepts (p : Plan) (xs : List Entry) := (walk p [] xs).isSome

theorem tick_ok (p : Plan) (a : List Entry) (e : Entry) (b : List Entry)
    (h : tick p a e = some b) :
    ∃ r, inspect p a (snapshot e) = some r ∧ stepOK r = true ∧
      b = advance a (snapshot e) r := by
  unfold tick at h
  obtain ⟨r,hr,he⟩ := Option.bind_eq_some_iff.mp h
  by_cases ok : stepOK r = true
  · rw [if_pos ok] at he
    exact ⟨r,hr,ok,(Option.some.inj he).symm⟩
  · rw [if_neg ok] at he
    cases he

theorem unknown (p : Plan) (a : List Entry) (e : Entry)
    (h : rule p e.stage = none) : tick p a e = none := by
  have h' : rule p (snapshot e).stage = none := h
  simp [tick,inspect,h']

theorem skipped (p : Plan) (a : List Entry) (e : Entry) (s : Stage)
    (h : rule p e.stage = some s) (f : active s e = false) :
    tick p a e = some a := by
  have h' : rule p (snapshot e).stage = some s := h
  have f' : active s (snapshot e) = false := f
  simp [tick,inspect,h',f',advance,stepOK]

theorem active_ok (p : Plan) (a : List Entry) (e : Entry) (s : Stage) (b : List Entry)
    (hs : rule p e.stage = some s) (f : active s e = true) (h : tick p a e = some b) :
    inspect p a (snapshot e) = some .qualified ∧
    guardOK p a (snapshot e) s = true ∧
    hasConflict p.stages (required p (snapshot e) s) (snapshot e)
      (localRows a (snapshot e)) = false ∧
    requirementsMet (localRows a (snapshot e)) (snapshot e)
      (required p (snapshot e) s) = true := by
  obtain ⟨r,hr,ok,_⟩ := tick_ok p a e b h
  have h' : rule p (snapshot e).stage = some s := hs
  have f' : active s (snapshot e) = true := f
  have t := hr
  unfold inspect at t
  simp only [h',if_pos f'] at t
  by_cases g : guardOK p a (snapshot e) s = true
  · rw [if_pos g] at t
    have u := Option.some.inj t
    rcases (stepOK_true_iff r).mp ok with q | na
    · exact ⟨hr.trans (congrArg some q),g,
        ((classifyWithStage_eq_qualified_iff _ _ _ _).mp (u.trans q)).2⟩
    · have bad := (classifyWithStage_notApplicable_iff _ _ _ _).mp (u.trans na)
      have eq : active s (snapshot e) = false := bad
      rw [f'] at eq
      cases eq
  · rw [if_neg g] at t
    cases t

theorem split_walk (p : Plan) (a l r : List Entry) :
    walk p a (l ++ r) = (walk p a l).bind (fun b => walk p b r) := by
  induction l generalizing a with
  | nil => rfl
  | cons e l ih =>
    simp only [List.cons_append,walk]
    cases tick p a e with
    | none => rfl
    | some b => exact ih b

-- Every saved prerequisite points to a genuine occurrence, checked in its own prefix.
theorem origin (p : Plan) (a l b : List Entry) (x : Entry)
    (h : walk p a l = some b) (m : x ∈ b) :
    x ∈ a ∨ ∃ u y v k, l = u ++ y :: v ∧ walk p a u = some k ∧
      inspect p k (snapshot y) = some .qualified ∧ x = snapshot y := by
  induction l generalizing a with
  | nil =>
    have e : some a = some b := h
    exact Or.inl ((Option.some.inj e).symm ▸ m)
  | cons z l ih =>
    rw [walk] at h
    obtain ⟨d,hd,hl⟩ := Option.bind_eq_some_iff.mp h
    rcases ih d hl with past | fresh
    · obtain ⟨r,hr,_,eq⟩ := tick_ok p a z d hd
      rw [eq] at past
      by_cases q : r = .qualified
      · rw [advance,if_pos q] at past
        rcases List.mem_cons.mp past with hx | old
        · exact Or.inr ⟨[],z,l,a,rfl,rfl,hr.trans (congrArg some q),hx⟩
        · exact Or.inl old
      · rw [advance,if_neg q] at past
        exact Or.inl past
    · obtain ⟨u,y,v,k,eq,hu,hy,ex⟩ := fresh
      refine Or.inr ⟨z :: u,y,v,k,?_,?_,hy,ex⟩
      · rw [eq,List.cons_append]
      · rw [walk,hd]
        exact hu

theorem at_step (p : Plan) (l : List Entry) (e : Entry) (r z : List Entry)
    (h : walk p [] (l ++ e :: r) = some z) :
    ∃ a b, walk p [] l = some a ∧ tick p a e = some b ∧ walk p b r = some z := by
  rw [split_walk] at h
  obtain ⟨a,ha,t⟩ := Option.bind_eq_some_iff.mp h
  rw [walk] at t
  obtain ⟨b,hb,endEq⟩ := Option.bind_eq_some_iff.mp t
  exact ⟨a,b,ha,hb,endEq⟩

theorem covered (p : Plan) (l : List Entry) (e : Entry) (r : List Entry)
    (h : accepts p (l ++ e :: r) = true) :
    ∃ s, rule p e.stage = some s ∧
      (active s e = true → ∀ i ∈ s.prereqs ++ s.conflicts, ∃ t, rule p i = some t) := by
  obtain ⟨z,hz⟩ := Option.isSome_iff_exists.mp h
  obtain ⟨a,b,_,hb,_⟩ := at_step p l e r z hz
  cases hs : rule p e.stage with
  | none =>
    rw [unknown p a e hs] at hb
    cases hb
  | some s =>
    refine ⟨s,rfl,?_⟩
    intro f i hi
    have g := (active_ok p a e s b hs f hb).2.1
    unfold guardOK at g
    exact Option.isSome_iff_exists.mp (List.all_eq_true.mp (condAnd_true_iff.mp g).1 i hi)

theorem support (p : Plan) (l : List Entry) (e : Entry) (r z : List Entry)
    (h : walk p [] (l ++ e :: r) = some z) (s : Stage)
    (hs : rule p e.stage = some s) (he : active s e = true)
    (i : StageId) (hi : i ∈ s.prereqs) (hw : waived p e i = false) :
    ∃ u x v k, l = u ++ x :: v ∧ walk p [] u = some k ∧
      inspect p k (snapshot x) = some .qualified ∧ x.matter = e.matter ∧
      x.branch = e.branch ∧ x.time ≤ e.time ∧ x.version = e.version ∧ x.stage = i := by
  obtain ⟨a,b,ha,hb,_⟩ := at_step p l e r z h
  obtain ⟨_,g,_,ok⟩ := active_ok p a e s b hs he hb
  have hp := (requirementsMet_components _ _ _ ok).2.1
  have hw' : waived p (snapshot e) i = false := hw
  have mi : i ∈ (required p (snapshot e) s).prereqs :=
    List.mem_filter.mpr ⟨hi,by simp [hw']⟩
  unfold prereqsOK at hp
  have hit := (allSatisfy_true_iff _ _).mp hp i mi
  obtain ⟨y,my,_,yi⟩ := hasStageInBranch_spec _ _ _ hit
  unfold localRows at my
  have both := List.mem_filter.mp my
  have same : y.matter = e.matter ∧ y.branch = e.branch := of_decide_eq_true both.2
  unfold guardOK at g
  have times := List.all_eq_true.mp (condAnd_true_iff.mp g).2 y my
  have bounds : y.time ≤ e.time ∧ y.version = e.version := of_decide_eq_true times
  rcases origin p [] l a y ha both.1 with empty | found
  · cases empty
  · obtain ⟨u,x,v,k,eq,hk,q,ey⟩ := found
    subst y
    exact ⟨u,x,v,k,eq,hk,q,same.1,same.2,bounds.1,bounds.2,yi⟩

theorem late (p : Plan) (l : List Entry) (e : Entry) (r : List Entry) (c : HeldCred)
    (h : e.time < c.obtainedAt) :
    walk p [] (l ++ {e with creds := e.creds ++ [c]} :: r) =
      walk p [] (l ++ e :: r) := by
  have eq : snapshot {e with creds := e.creds ++ [c]} = snapshot e := by
    simp [snapshot,List.filter_append,Nat.not_le.mpr h]
  rw [split_walk,split_walk p [] l (e :: r)]
  simp only [walk,tick,eq]

def stages (enabled : Bool) : List Stage :=
  [⟨6,fun _ _ _ _ => enabled,[],[],[],[40]⟩,
   ⟨8,fun _ _ _ _ => true,[],[6],[],[]⟩]

def logRow (matter time stage : Nat) : Entry :=
  ⟨matter,1,time,1,stage,[],[⟨40,1⟩]⟩

def done6 := logRow 10 1 6
def file8 := logRow 10 2 8
def rules : Plan := ⟨stages true,[]⟩

theorem borrowed :
    checkTrace rules.stages [done6,logRow 20 2 8] = true ∧
    accepts rules [done6,logRow 20 2 8] = false ∧
    accepts rules [done6,file8] = true := by decide

theorem wrong_time :
    checkTrace rules.stages [logRow 10 3 6,file8] = true ∧
    accepts rules [logRow 10 3 6,file8] = false ∧
    accepts rules [done6,{file8 with version := 2}] = false ∧
    accepts rules [done6,{file8 with branch := 2}] = false := by decide

theorem omitted :
    checkTrace rules.stages [logRow 10 1 99] = true ∧
    accepts rules [logRow 10 1 99] = false ∧
    accepts ⟨stages false,[]⟩ [file8] = false ∧
    accepts ⟨stages false,[(8,6)]⟩ [file8] = true ∧
    accepts ⟨stages true,[(8,6)]⟩ [file8] = false := by decide

theorem bad_reference :
    accepts ⟨(stages true).drop 1,[(8,6)]⟩ [file8] = false ∧
    accepts ⟨stages true ++ stages true,[]⟩ [done6] = false := by decide

theorem distinct_conflicts :
    checkTrace exampleCatalog [logRow 10 1 1,logRow 20 2 2] = false ∧
    accepts ⟨exampleCatalog,[]⟩ [logRow 10 1 1,logRow 20 2 2] = true ∧
    accepts ⟨exampleCatalog,[]⟩ [logRow 10 1 1,logRow 10 2 2] = false := by decide

theorem prior_invalid :
    accepts rules [{done6 with creds := [⟨40,2⟩]},file8] = false ∧
    accepts rules [{done6 with creds := []},file8] = false ∧
    accepts rules [done6,{file8 with time := 1}] = true := by decide

end ScopedSteps36
