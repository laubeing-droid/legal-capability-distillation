import ScopedSteps36

namespace WitnessedScopedSteps200
open ConditionalStageScope ScopedSteps36

-- Event IDs identify actual occurrences, not stage kinds and not chronological ranks.
structure Occurrence where
  eventId : Nat
  entry : Entry

-- This list is supplied by an upstream verifier. Its authority/evidential
-- truth is an input contract, not something a numerical timestamp proves.
structure OrderWitness where
  earlierId : Nat
  laterId : Nat
  matter : MatterId
  branch : BranchId
  time : Time
  earlierVersion : Version
  laterVersion : Version
  evidenceId : Nat

def matchProp (w : OrderWitness) (a b : Occurrence) : Prop :=
  w.earlierId = a.eventId ∧ w.laterId = b.eventId ∧
  w.matter = a.entry.matter ∧ w.matter = b.entry.matter ∧
  w.branch = a.entry.branch ∧ w.branch = b.entry.branch ∧
  w.time = a.entry.time ∧ w.time = b.entry.time ∧
  w.earlierVersion = a.entry.version ∧ w.laterVersion = b.entry.version

def matchesWitness (w : OrderWitness) (a b : Occurrence) : Bool :=
  decide (w.earlierId = a.eventId ∧ w.laterId = b.eventId ∧
  w.matter = a.entry.matter ∧ w.matter = b.entry.matter ∧
  w.branch = a.entry.branch ∧ w.branch = b.entry.branch ∧
  w.time = a.entry.time ∧ w.time = b.entry.time ∧
  w.earlierVersion = a.entry.version ∧ w.laterVersion = b.entry.version)

def witnessed (ws : List OrderWitness) (a b : Occurrence) : Bool :=
  ws.any (fun w => matchesWitness w a b)

theorem witness_exact (ws : List OrderWitness) (a b : Occurrence) :
  witnessed ws a b = true ↔ ∃ w ∈ ws, matchProp w a b := by
  simp [witnessed,List.any_eq_true,matchesWitness,matchProp]

-- Strict chronology of recorded events. Same-time evidence must identify the
-- direction and its reverse must not also be attested. It is NOT a causation
-- theorem, nor a rule determining actual legal effect from time alone.
def before (ws : List OrderWitness) (a b : Occurrence) : Bool :=
  decide (a.eventId ≠ b.eventId) &&
  (decide (a.entry.time < b.entry.time) ||
   (decide (a.entry.time = b.entry.time) && witnessed ws a b && !(witnessed ws b a)))

theorem before_exact (ws : List OrderWitness) (a b : Occurrence) :
  before ws a b = true ↔ a.eventId ≠ b.eventId ∧
    (a.entry.time < b.entry.time ∨
      (a.entry.time = b.entry.time ∧ witnessed ws a b = true ∧ witnessed ws b a = false)) := by
  simp [before,Bool.and_eq_true,Bool.or_eq_true,and_assoc]

theorem before_le (ws : List OrderWitness) (a b : Occurrence)
    (h : before ws a b = true) : a.entry.time ≤ b.entry.time := by
  rcases (before_exact ws a b).mp h |>.2 with lt | eq
  · exact Nat.le_of_lt lt
  · exact Nat.le_of_eq eq.1

theorem before_asymmetric (ws : List OrderWitness) (a b : Occurrence)
    (h : before ws a b = true) : before ws b a = false := by
  cases e : before ws b a with
  | false => rfl
  | true =>
    have u := (before_exact ws a b).mp h
    have v := (before_exact ws b a).mp e
    rcases u.2 with lt | ⟨eq,fw,rv⟩
    · rcases v.2 with lt' | ⟨eq',_,_⟩
      · exact False.elim (Nat.lt_asymm lt lt')
      · exact False.elim (Nat.ne_of_lt lt eq'.symm)
    · rcases v.2 with lt' | ⟨eq',fw',rv'⟩
      · exact False.elim (Nat.ne_of_lt lt' eq.symm)
      · rw [rv] at fw'
        cases fw' 

theorem tied_without_witness (ws : List OrderWitness) (a b : Occurrence)
    (eq : a.entry.time = b.entry.time) (no : witnessed ws a b = false) :
    before ws a b = false := by
  simp [before,eq,no]

theorem tied_conflicting_witnesses (ws : List OrderWitness) (a b : Occurrence)
    (eq : a.entry.time = b.entry.time) (bad : witnessed ws b a = true) :
    before ws a b = false := by
  simp [before,eq,bad]

theorem reversed_timestamp (ws : List OrderWitness) (a b : Occurrence)
    (late : b.entry.time < a.entry.time) : before ws a b = false := by
  have l := Nat.not_lt.mpr (Nat.le_of_lt late)
  have e := Nat.ne_of_gt late
  simp [before,l,e]

def sameTrack (a b : Occurrence) : Prop :=
  a.entry.matter = b.entry.matter ∧ a.entry.branch = b.entry.branch

structure State where
  seen : List Occurrence
  qualified : List Occurrence

def start : State := ⟨[],[]⟩

def project (s : State) : List Entry :=
  s.qualified.map (fun a => snapshot a.entry)

def aligned (s : State) : Prop := ∀ a ∈ s.qualified, a ∈ s.seen

-- Conservative linear replay: all previously accepted occurrences for the
-- same matter/branch must actually be earlier. Incomparable same-clock events
-- require evidence before use in THIS replay; no order chosen by ID or arrival.
-- Unrelated matter/branch events need not be ordered, but IDs cannot repeat.
def gate (ws : List OrderWitness) (s : State) (e : Occurrence) : Bool :=
  (s.seen.all (fun a => decide (a.eventId ≠ e.eventId))) &&
  (s.seen.all (fun a => if a.entry.matter = e.entry.matter ∧
                         a.entry.branch = e.entry.branch then before ws a e else true))

theorem gate_exact (ws : List OrderWitness) (s : State) (e : Occurrence) :
  gate ws s e = true ↔
    (∀ a ∈ s.seen, a.eventId ≠ e.eventId) ∧
    (∀ a ∈ s.seen, sameTrack a e → before ws a e = true) := by
  unfold gate
  rw [condAnd_true_iff]
  constructor
  · rintro ⟨ids,orders⟩
    constructor
    · intro a m;exact of_decide_eq_true (List.all_eq_true.mp ids a m)
    · intro a m eq
      have h:=List.all_eq_true.mp orders a m
      change (if a.entry.matter=e.entry.matter ∧ a.entry.branch=e.entry.branch then before ws a e else true)=true at h
      unfold sameTrack at eq
      rw [if_pos eq] at h
      exact h
  · rintro ⟨ids,orders⟩
    constructor
    · exact List.all_eq_true.mpr (fun a m => decide_eq_true (ids a m))
    · apply List.all_eq_true.mpr
      intro a m
      split
      · exact orders a m ‹_›
      · rfl

-- Use the ACTUAL old tick, including old guard, requirements, stage catalog,
-- waivers, conflicts and credential snapshot. Record IDs in parallel without
-- replacing any old mathematical stage/credential semantics.
def update (s : State) (e : Occurrence) (b : List Entry) : State :=
  ⟨e :: s.seen, if b.length = s.qualified.length+1 then e :: s.qualified else s.qualified⟩

def checkedTick (p : Plan) (ws : List OrderWitness) (s : State) (e : Occurrence) : Option State :=
  if gate ws s e then (ScopedSteps36.tick p (project s) e.entry).map (update s e) else none

theorem update_project (p : Plan) (s : State) (e : Occurrence) (b : List Entry)
    (h : ScopedSteps36.tick p (project s) e.entry = some b) :
    project (update s e b) = b := by
  obtain ⟨r,hi,ok,eq⟩ := tick_ok p (project s) e.entry b h
  by_cases q : r = .qualified
  · have eb : b = snapshot e.entry :: project s := by simpa [advance,q] using eq
    rw [eb]
    simp [update,project]
  · have eb : b = project s := by simpa [advance,q] using eq
    rw [eb]
    simp [update,project]

theorem checked_tick_exact (p : Plan) (ws : List OrderWitness) (s : State) (e : Occurrence) (z : State) :
    checkedTick p ws s e = some z ↔
      gate ws s e = true ∧
      ∃ b, ScopedSteps36.tick p (project s) e.entry = some b ∧ z = update s e b := by
  unfold checkedTick
  by_cases g : gate ws s e = true
  · rw [if_pos g]
    cases h:ScopedSteps36.tick p (project s) e.entry <;> simp [g,h,eq_comm]
  · rw [if_neg g];simp [g]

theorem checked_tick_old (p : Plan) (ws : List OrderWitness) (s : State) (e : Occurrence) (z : State)
    (h : checkedTick p ws s e = some z) :
    ScopedSteps36.tick p (project s) e.entry = some (project z) := by
  obtain ⟨_,b,hb,rfl⟩ := (checked_tick_exact p ws s e z).mp h
  rw [update_project p s e b hb]
  exact hb

theorem gate_failure_rejects (p : Plan) (ws : List OrderWitness) (s : State) (e : Occurrence)
    (h : gate ws s e = false) : checkedTick p ws s e = none := by
  simp [checkedTick,h]

theorem repeated_id_rejects (p : Plan) (ws : List OrderWitness) (s : State) (e a : Occurrence)
    (ha : a ∈ s.seen) (eq : a.eventId = e.eventId) :
    checkedTick p ws s e = none := by
  apply gate_failure_rejects
  cases h:gate ws s e with
  | false => rfl
  | true => exact False.elim (((gate_exact ws s e).mp h).1 a ha eq)

theorem no_legal_earlier_rejects (p : Plan) (ws : List OrderWitness) (s : State) (e a : Occurrence)
    (ha : a ∈ s.seen) (same : sameTrack a e) (h : before ws a e = false) :
    checkedTick p ws s e = none := by
  apply gate_failure_rejects
  cases g:gate ws s e with
  | false => rfl
  | true =>
    have v:=((gate_exact ws s e).mp g).2 a ha same
    rw [h] at v;cases v

theorem wrong_order_rejects (p : Plan) (ws : List OrderWitness) (s : State) (e a : Occurrence)
    (ha : a ∈ s.seen) (same : sameTrack a e) (late : e.entry.time < a.entry.time) :
    checkedTick p ws s e = none :=
  no_legal_earlier_rejects p ws s e a ha same (reversed_timestamp ws a e late)

theorem missing_tie_rejects (p : Plan) (ws : List OrderWitness) (s : State) (e a : Occurrence)
    (ha : a ∈ s.seen) (same : sameTrack a e) (eq : a.entry.time = e.entry.time)
    (no : witnessed ws a e = false) :
    checkedTick p ws s e = none :=
  no_legal_earlier_rejects p ws s e a ha same (tied_without_witness ws a e eq no)

theorem reverse_tie_rejects (p : Plan) (ws : List OrderWitness) (s : State) (e a : Occurrence)
    (ha : a ∈ s.seen) (same : sameTrack a e) (eq : a.entry.time = e.entry.time)
    (bad : witnessed ws e a = true) :
    checkedTick p ws s e = none :=
  no_legal_earlier_rejects p ws s e a ha same (tied_conflicting_witnesses ws a e eq bad)

theorem update_aligned (s : State) (e : Occurrence) (b : List Entry) (h : aligned s) :
    aligned (update s e b) := by
  intro a ha
  unfold update at ha ⊢
  simp only at ha ⊢
  split at ha
  · rcases List.mem_cons.mp ha with eq | m
    · exact List.mem_cons.mpr (Or.inl eq)
    · exact List.mem_cons_of_mem _ (h a m)
  · exact List.mem_cons_of_mem _ (h a ha)

theorem checked_seen (p : Plan) (ws : List OrderWitness) (s : State) (e : Occurrence) (z : State)
    (h : checkedTick p ws s e = some z) :
    z.seen = e :: s.seen := by
  obtain ⟨_,b,_,rfl⟩ := (checked_tick_exact p ws s e z).mp h
  rfl

def walkChecked (p : Plan) (ws : List OrderWitness) : State → List Occurrence → Option State
  | s, [] => some s
  | s, e::es => (checkedTick p ws s e).bind (fun z=>walkChecked p ws z es)

theorem walk_aligned (p : Plan) (ws : List OrderWitness) (s z : State) (xs : List Occurrence)
    (h : walkChecked p ws s xs = some z) (al : aligned s) : aligned z := by
  induction xs generalizing s with
  | nil =>
    have eq:s=z:=Option.some.inj h
    exact eq ▸ al
  | cons e es ih=>
    rw [walkChecked] at h
    obtain ⟨m,hm,ht⟩:=Option.bind_eq_some_iff.mp h
    obtain ⟨_,b,hb,eq⟩:=(checked_tick_exact p ws s e m).mp hm
    exact ih m ht (eq ▸ update_aligned s e b al)

theorem walk_seen (p : Plan) (ws : List OrderWitness) (s z : State) (xs : List Occurrence)
    (h : walkChecked p ws s xs = some z) : z.seen = xs.reverse ++ s.seen := by
  induction xs generalizing s with
  | nil =>
    have eq:s=z:=Option.some.inj h
    simpa [←eq]
  | cons e es ih=>
    rw [walkChecked] at h
    obtain ⟨m,hm,ht⟩:=Option.bind_eq_some_iff.mp h
    rw [ih m ht,checked_seen p ws s e m hm]
    simp [List.reverse_cons,List.append_assoc]

theorem walk_projects (p : Plan) (ws : List OrderWitness) (s z : State) (xs : List Occurrence)
    (h : walkChecked p ws s xs = some z) :
    ScopedSteps36.walk p (project s) (xs.map Occurrence.entry) = some (project z) := by
  induction xs generalizing s with
  | nil =>
    have eq:s=z:=Option.some.inj h
    simpa [ScopedSteps36.walk,eq]
  | cons e es ih=>
    rw [walkChecked] at h
    obtain ⟨m,hm,ht⟩:=Option.bind_eq_some_iff.mp h
    rw [List.map_cons,ScopedSteps36.walk,checked_tick_old p ws s e m hm]
    exact ih m ht

-- Exact logical content of an old hasStageInBranch query, in both directions.
theorem stage_hit_iff (a : List Entry) (b : BranchId) (i : StageId) :
    hasStageInBranch a b i = true ↔ ∃ x ∈ a, x.branch=b ∧ x.stage=i := by
  constructor
  · exact hasStageInBranch_spec a b i
  · intro h
    induction a with
    | nil => simp at h
    | cons x xs ih =>
      obtain ⟨y,ym,hy,hi⟩:=h
      by_cases q : x.branch=b ∧ x.stage=i
      · simp [hasStageInBranch,q]
      · have tail:y∈xs:=by
          rcases List.mem_cons.mp ym with eq|m
          · subst y;exact False.elim (q ⟨hy,hi⟩)
          · exact m
        simp [hasStageInBranch,q,ih ⟨y,tail,hy,hi⟩]

-- When the actual old guard holds, the frozen old prerequisite test is
-- EXACTLY an existence test for an actual saved, same-track, same-version,
-- witnessed-earlier occurrence, not merely a row with time ≤ current time.
theorem old_prereqs_exact (p : Plan) (ws : List OrderWitness) (s : State) (e : Occurrence) (r : Stage)
    (al : aligned s) (g : gate ws s e = true)
    (guard : guardOK p (project s) (snapshot e.entry) r = true) :
    prereqsOK (localRows (project s) (snapshot e.entry)) (snapshot e.entry)
      (required p (snapshot e.entry) r) = true ↔
    ∀ i ∈ (required p (snapshot e.entry) r).prereqs,
      ∃ a ∈ s.qualified, sameTrack a e ∧ a.entry.version = e.entry.version ∧
        a.entry.stage = i ∧ before ws a e = true := by
  unfold prereqsOK
  rw [allSatisfy_true_iff]
  constructor
  · intro h i hi
    obtain ⟨x,xm,xb,xi⟩ := (stage_hit_iff _ _ _).mp (h i hi)
    have q:=List.mem_filter.mp xm
    obtain ⟨a,am,ae⟩:=List.mem_map.mp q.1
    have ab : a.entry.matter=e.entry.matter ∧ a.entry.branch=e.entry.branch := by
      have z:=of_decide_eq_true q.2
      rw [←ae] at z
      exact z
    have v:=List.all_eq_true.mp (condAnd_true_iff.mp guard).2 x xm
    have ver : a.entry.version=e.entry.version := by
      have h:=of_decide_eq_true v
      rw [←ae] at h
      exact h.2
    have st : a.entry.stage=i := by rw [←ae] at xi;exact xi
    exact ⟨a,am,ab,ver,st,((gate_exact ws s e).mp g).2 a (al a am) ab⟩
  · intro h i hi
    obtain ⟨a,am,track,ver,st,early⟩:=h i hi
    apply (stage_hit_iff _ _ _).mpr
    refine ⟨snapshot a.entry,?_,track.2,st⟩
    apply List.mem_filter.mpr
    exact ⟨List.mem_map.mpr ⟨a,am,rfl⟩,decide_eq_true track⟩

theorem checked_active_support (p : Plan) (ws : List OrderWitness) (s z : State) (e : Occurrence) (r : Stage)
    (al : aligned s) (hs : rule p e.entry.stage = some r) (f : active r e.entry = true)
    (h : checkedTick p ws s e = some z) (i : StageId) (hi : i ∈ r.prereqs)
    (hw : waived p e.entry i = false) :
    ∃ a ∈ s.qualified, sameTrack a e ∧ a.entry.version=e.entry.version ∧
      a.entry.stage=i ∧ before ws a e = true := by
  have g := (checked_tick_exact p ws s e z).mp h |>.1
  have old := checked_tick_old p ws s e z h
  obtain ⟨_,guard,_,ok⟩ := active_ok p (project s) e.entry r (project z) hs f old
  have pr := (requirementsMet_components _ _ _ ok).2.1
  have hw' : waived p (snapshot e.entry) i = false := hw
  have mi : i ∈ (required p (snapshot e.entry) r).prereqs := List.mem_filter.mpr ⟨hi,by simp [hw']⟩
  exact (old_prereqs_exact p ws s e r al g guard).mp pr i mi

def one : Occurrence := ⟨90,done6⟩
def two : Occurrence := ⟨12,{file8 with time:=1}⟩
def later : Occurrence := ⟨12,file8⟩
def tie : OrderWitness := ⟨90,12,10,1,1,1,1,42⟩
def antiTie : OrderWitness := ⟨12,90,10,1,1,1,1,43⟩

-- Concrete old false-positive and explicit witnessed repair. IDs are in
-- descending order to show that numerical IDs are never temporal sorting keys.
theorem observed_old_tie_gap :
    ScopedSteps36.accepts rules [one.entry,two.entry] = true ∧
    (walkChecked rules [] start [one,two]).isSome = false ∧
    (walkChecked rules [tie] start [one,two]).isSome = true := by decide

theorem observed_reverse_and_duplicate :
    (walkChecked rules [antiTie] start [one,two]).isSome = false ∧
    (walkChecked rules [tie,antiTie] start [one,two]).isSome = false ∧
    (walkChecked rules [] start [one,{later with eventId:=one.eventId}]).isSome = false ∧
    (walkChecked rules [] start [one,later]).isSome = true := by decide

theorem observed_mismatched_witness :
    (walkChecked rules [{tie with matter:=20}] start [one,two]).isSome = false ∧
    (walkChecked rules [{tie with laterVersion:=2}] start [one,two]).isSome = false := by decide

end WitnessedScopedSteps200
