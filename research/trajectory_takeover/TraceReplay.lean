import Std

namespace TraceReplay

universe u v w r

abbrev State (F : Type u) (V : F → Type v) := (f : F) → V f

def Agree {F : Type u} {V : F → Type v}
    (keys : List F) (s t : State F V) : Prop :=
  ∀ f ∈ keys, s f = t f

-- Reads and writes have explicit field identities; dependent V preserves types.
-- The recorded reply is fixed on each original step, not re-queried at replay.
structure Step (F : Type u) (V : F → Type v) (A : Type w) (R : Type r) where
  id : Nat
  reads : List F
  writes : List F
  mayReject : Bool
  keepExternal : Bool
  reply : R
  guard : State F V → R → Bool
  proposed : State F V → R → State F V
  emit : State F V → R → List A
  guardLocal : ∀ s t, Agree reads s t → guard s reply = guard t reply
  writeLocal : ∀ s t, Agree reads s t → ∀ f ∈ writes,
    proposed s reply f = proposed t reply f
  emitLocal : ∀ s t, Agree reads s t → emit s reply = emit t reply
  noReject : mayReject = false → ∀ s, guard s reply = true
  noExternal : keepExternal = false → ∀ s, emit s reply = []

variable {F : Type u} {V : F → Type v} {A : Type w} {R : Type r}

-- Each actual write replaces the old value; unlisted fields are unchanged.
def overwrite [DecidableEq F] (x : Step F V A R) (s : State F V) : State F V :=
  fun f => if f ∈ x.writes then x.proposed s x.reply f else s f

def tagged (x : Step F V A R) (s : State F V) : List (Nat × A) :=
  (x.emit s x.reply).map (fun a => (x.id, a))

structure Output (F : Type u) (V : F → Type v) (A : Type w) where
  stop : Option Nat
  result : State F V
  events : List (Nat × A)

def prepend (head : List (Nat × A)) (o : Output F V A) : Output F V A :=
  {o with events := head ++ o.events}

theorem prepend_nil (o : Output F V A) : prepend [] o = o := by
  cases o
  rfl

-- Rejecting steps stop at their own original ID; effects already emitted by
-- that step are retained. Later steps never run after rejection.
def run [DecidableEq F] : List (Step F V A R) → State F V → Output F V A
  | [], s => ⟨none, s, []⟩
  | x :: xs, s =>
      if x.guard s x.reply then prepend (tagged x s) (run xs (overwrite x s))
      else ⟨some x.id, s, tagged x s⟩

def SameOutput (keys : List F) (a b : Output F V A) : Prop :=
  a.stop = b.stop ∧ a.events = b.events ∧
  (a.stop = none → Agree keys a.result b.result)

theorem prepend_congr (need : List F) (e e' : List (Nat × A))
    (a b : Output F V A) (he : e = e') (h : SameOutput need a b) :
    SameOutput need (prepend e a) (prepend e' b) := by
  refine ⟨h.1, ?_, h.2.2⟩
  simp only [prepend]
  rw [he, h.2.1]

def keep [DecidableEq F] (x : Step F V A R) (need : List F) : Bool :=
  (x.mayReject || x.keepExternal) || need.any (fun f => decide (f ∈ x.writes))

-- A retained write kills the old need for its output before adding its reads.
def before [DecidableEq F] (x : Step F V A R) (need : List F) : List F :=
  (need.filter (fun f => decide (f ∉ x.writes))) ++ x.reads

-- Tail first: (retained original steps, required fields at entry).
def slice [DecidableEq F] : List (Step F V A R) → List F → List (Step F V A R) × List F
  | [], need => ([], need)
  | x :: xs, need =>
      let p := slice xs need
      if keep x p.2 then (x :: p.1, before x p.2) else p

theorem keep_mandatory [DecidableEq F] (x : Step F V A R) (need : List F)
    (h : x.mayReject = true ∨ x.keepExternal = true) :
    keep x need = true := by
  rcases h with h | h <;> simp [keep, h]

theorem skip_spec [DecidableEq F] (x : Step F V A R) (need : List F)
    (h : keep x need = false) :
    x.mayReject = false ∧ x.keepExternal = false ∧
      (∀ f ∈ need, f ∉ x.writes) := by
  unfold keep at h
  obtain ⟨hm, hn⟩ := Bool.or_eq_false_iff.mp h
  obtain ⟨hr, he⟩ := Bool.or_eq_false_iff.mp hm
  refine ⟨hr, he, ?_⟩
  intro f hf hw
  exact (List.any_eq_false.mp hn f hf) (decide_eq_true hw)

theorem before_reads [DecidableEq F] (x : Step F V A R) (need : List F)
    (s t : State F V) (h : Agree (before x need) s t) :
    Agree x.reads s t := by
  intro f hf
  exact h f (List.mem_append.mpr (Or.inr hf))

theorem untouched_survives [DecidableEq F] (x : Step F V A R)
    (need : List F) (f : F) (hn : f ∈ need) (hw : f ∉ x.writes) :
    f ∈ before x need := by
  unfold before
  exact List.mem_append.mpr (Or.inl (List.mem_filter.mpr ⟨hn, decide_eq_true hw⟩))

theorem write_agreement [DecidableEq F] (x : Step F V A R) (need : List F)
    (s t : State F V) (h : Agree (before x need) s t) :
    Agree need (overwrite x s) (overwrite x t) := by
  have rd := before_reads x need s t h
  intro f hf
  by_cases hw : f ∈ x.writes
  · simp only [overwrite, if_pos hw]
    exact x.writeLocal s t rd f hw
  · simp only [overwrite, if_neg hw]
    exact h f (untouched_survives x need f hf hw)

theorem skip_agreement [DecidableEq F] (x : Step F V A R) (need : List F)
    (s t : State F V) (h : keep x need = false) (a : Agree need s t) :
    Agree need (overwrite x s) t := by
  intro f hf
  have hw := (skip_spec x need h).2.2 f hf
  simp only [overwrite, if_neg hw]
  exact a f hf

theorem skip_guard_and_log [DecidableEq F] (x : Step F V A R) (need : List F)
    (s : State F V) (h : keep x need = false) :
    x.guard s x.reply = true ∧ tagged x s = [] := by
  have z := skip_spec x need h
  exact ⟨x.noReject z.1 s, by simp [tagged, x.noExternal z.2.1 s]⟩

theorem slice_sublist [DecidableEq F] (xs : List (Step F V A R)) (need : List F) :
    (slice xs need).1.Sublist xs := by
  induction xs with
  | nil => exact List.Sublist.slnil
  | cons x xs ih =>
    by_cases h : keep x (slice xs need).2 = true
    · simpa only [slice, h, if_true] using List.Sublist.cons_cons x ih
    · simpa only [slice, if_neg h] using List.Sublist.cons x ih

theorem ids_sublist [DecidableEq F] (xs : List (Step F V A R)) (need : List F) :
    ((slice xs need).1.map Step.id).Sublist (xs.map Step.id) :=
  (slice_sublist xs need).map Step.id

theorem ids_nodup [DecidableEq F] (xs : List (Step F V A R)) (need : List F)
    (h : (xs.map Step.id).Nodup) : ((slice xs need).1.map Step.id).Nodup :=
  (ids_sublist xs need).nodup h

theorem mandatory_retained [DecidableEq F] (xs : List (Step F V A R)) (need : List F)
    (x : Step F V A R) (hx : x ∈ xs)
    (hm : x.mayReject = true ∨ x.keepExternal = true) : x ∈ (slice xs need).1 := by
  induction xs with
  | nil => simp at hx
  | cons y ys ih =>
    rcases List.mem_cons.mp hx with h | ht
    · subst y
      have hk := keep_mandatory x (slice ys need).2 hm
      simp [slice, hk]
    · have hi := ih ht
      by_cases h : keep y (slice ys need).2 = true
      · simp [slice, h, hi]
      · simp [slice, h, hi]

-- Induction invariant: agreeing on the computed entry need ensures equal
-- first-rejection ID and ordered external log; on success the requested
-- typed fields agree. No assumption of equality on overwritten/dead fields.
theorem replay_correct [DecidableEq F] (xs : List (Step F V A R)) (need : List F)
    (s t : State F V) (h : Agree (slice xs need).2 s t) :
    SameOutput need (run xs s) (run (slice xs need).1 t) := by
  induction xs generalizing s t with
  | nil =>
    exact ⟨rfl, rfl, fun _ => h⟩
  | cons x xs ih =>
    by_cases k : keep x (slice xs need).2 = true
    · have hEntry : Agree (before x (slice xs need).2) s t := by
        simpa only [slice, k, if_true] using h
      have hRead := before_reads x (slice xs need).2 s t hEntry
      have hg := x.guardLocal s t hRead
      have he : tagged x s = tagged x t := by
        unfold tagged
        rw [x.emitLocal s t hRead]
      cases gs : x.guard s x.reply with
      | false =>
        have gt : x.guard t x.reply = false := hg.symm.trans gs
        simp only [slice, k, if_true, run, gs, gt, Bool.false_eq_true, if_false]
        exact ⟨rfl, he, fun hf => by cases hf⟩
      | true =>
        have gt : x.guard t x.reply = true := hg.symm.trans gs
        have ht := ih (overwrite x s) (overwrite x t)
          (write_agreement x (slice xs need).2 s t hEntry)
        simp only [slice, k, if_true, run, gs, gt]
        exact prepend_congr need (tagged x s) (tagged x t) _ _ he ht
    · have kf : keep x (slice xs need).2 = false := by
        cases q : keep x (slice xs need).2 with
        | false => rfl
        | true => exact False.elim (k q)
      have hEntry : Agree (slice xs need).2 s t := by
        simpa only [slice, if_neg k] using h
      have hSkip := skip_guard_and_log x (slice xs need).2 s kf
      have ht := ih (overwrite x s) t
        (skip_agreement x (slice xs need).2 s t kf hEntry)
      simpa only [slice, if_neg k, run, hSkip.1, if_true, hSkip.2, prepend_nil] using ht

theorem replay_same_start [DecidableEq F] (xs : List (Step F V A R)) (need : List F)
    (s : State F V) : SameOutput need (run xs s) (run (slice xs need).1 s) :=
  replay_correct xs need s s (fun _ _ => rfl)

theorem first_rejection_same [DecidableEq F] (xs : List (Step F V A R)) (need : List F)
    (s : State F V) (j : Nat) :
    (run xs s).stop = some j ↔ (run (slice xs need).1 s).stop = some j := by
  rw [(replay_same_start xs need s).1]

theorem external_order_same [DecidableEq F] (xs : List (Step F V A R)) (need : List F)
    (s : State F V) : (run xs s).events = (run (slice xs need).1 s).events :=
  (replay_same_start xs need s).2.1

theorem successful_projection_same [DecidableEq F] (xs : List (Step F V A R)) (need : List F)
    (s : State F V) (h : (run xs s).stop = none) :
    (run (slice xs need).1 s).stop = none ∧
      Agree need (run xs s).result (run (slice xs need).1 s).result := by
  have a := replay_same_start xs need s
  exact ⟨a.1.symm.trans h, a.2.2 h⟩

-- Concrete heterogeneous record: numeric source/answer and Bool permission.
inductive Key
  | source | answer | permit
  deriving DecidableEq

abbrev Val : Key → Type
  | .source => Nat
  | .answer => Nat
  | .permit => Bool

def start (p : Bool) : State Key Val
  | .source => 7
  | .answer => 0
  | .permit => p

def oldValue : State Key Val
  | .source => 0
  | .answer => 99
  | .permit => false

def oldWrite : Step Key Val Nat Nat where
  id := 10
  reads := []
  writes := [.answer]
  mayReject := false
  keepExternal := false
  reply := 0
  guard := fun _ _ => true
  proposed := fun _ _ => oldValue
  emit := fun _ _ => []
  guardLocal := by intros; rfl
  writeLocal := by intros; rfl
  emitLocal := by intros; rfl
  noReject := by intros; rfl
  noExternal := by intros; rfl

def gate : Step Key Val Nat Nat where
  id := 20
  reads := [.permit]
  writes := []
  mayReject := true
  keepExternal := false
  reply := 0
  guard := fun s _ => s .permit
  proposed := fun s _ => s
  emit := fun _ _ => []
  guardLocal := by
    intro s t h
    exact h .permit (by simp)
  writeLocal := by
    intro s t _ f hf
    simp at hf
  emitLocal := by intros; rfl
  noReject := by intro h; cases h
  noExternal := by intros; rfl

def nextValue (s : State Key Val) : State Key Val
  | .source => 0
  | .answer => s .source + 1
  | .permit => false

def replacement : Step Key Val Nat Nat where
  id := 30
  reads := [.source]
  writes := [.answer]
  mayReject := false
  keepExternal := false
  reply := 0
  guard := fun _ _ => true
  proposed := fun s _ => nextValue s
  emit := fun _ _ => []
  guardLocal := by intros; rfl
  writeLocal := by
    intro s t h f hf
    have hfa : f = .answer := by simpa using hf
    subst f
    change s .source + 1 = t .source + 1
    rw [h .source (by simp)]
  emitLocal := by intros; rfl
  noReject := by intros; rfl
  noExternal := by intros; rfl

def sendAnswer : Step Key Val Nat Nat where
  id := 40
  reads := [.answer]
  writes := []
  mayReject := false
  keepExternal := true
  reply := 0
  guard := fun _ _ => true
  proposed := fun s _ => s
  emit := fun s _ => [s .answer]
  guardLocal := by intros; rfl
  writeLocal := by
    intro s t _ f hf
    simp at hf
  emitLocal := by
    intro s t h
    change [s .answer] = [t .answer]
    rw [h .answer (by simp)]
  noReject := by intros; rfl
  noExternal := by intro h; cases h

def sendReceipt : Step Key Val Nat Nat where
  id := 50
  reads := []
  writes := []
  mayReject := false
  keepExternal := true
  reply := 11
  guard := fun _ _ => true
  proposed := fun s _ => s
  emit := fun _ seen => [seen]
  guardLocal := by intros; rfl
  writeLocal := by
    intro s t _ f hf
    simp at hf
  emitLocal := by intros; rfl
  noReject := by intros; rfl
  noExternal := by intro h; cases h

def original : List (Step Key Val Nat Nat) :=
  [oldWrite, gate, replacement, sendAnswer, sendReceipt]

def wanted : List Key := [.answer]

-- Old write is overwritten; gate and both external actions remain.
theorem demo_slice : (slice original wanted).1.map Step.id = [20,30,40,50] := by decide

theorem demo_entry_need : (slice original wanted).2 = [.source, .permit] := by decide

theorem demo_success :
    (run original (start true)).stop = none ∧
    (run (slice original wanted).1 (start true)).stop = none ∧
    (run original (start true)).result .answer = 8 ∧
    (run (slice original wanted).1 (start true)).result .answer = 8 ∧
    (run original (start true)).events = [(40,8),(50,11)] ∧
    (run (slice original wanted).1 (start true)).events = [(40,8),(50,11)] := by decide

theorem demo_reject :
    (run original (start false)).stop = some 20 ∧
    (run (slice original wanted).1 (start false)).stop = some 20 ∧
    (run original (start false)).events = [] ∧
    (run (slice original wanted).1 (start false)).events = [] := by decide

-- Invalid shortcut: remove a guard because its successful execution writes
-- no field. It appears correct once, but erases a real rejection next time.
def successOnlySlice : List (Step Key Val Nat Nat) :=
  [replacement, sendAnswer, sendReceipt]

theorem success_only_appears_correct :
    (run original (start true)).stop = (run successOnlySlice (start true)).stop ∧
    (run original (start true)).result .answer =
      (run successOnlySlice (start true)).result .answer ∧
    (run original (start true)).events = (run successOnlySlice (start true)).events := by decide

theorem success_only_loses_rejection :
    (run original (start false)).stop = some 20 ∧
    (run successOnlySlice (start false)).stop = none ∧
    (run original (start false)).events ≠ (run successOnlySlice (start false)).events := by decide

end TraceReplay
