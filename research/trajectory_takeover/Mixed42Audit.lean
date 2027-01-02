import Mixed42

namespace Mixed42Audit
open JointOutcomeAudit ManifestAudit37 Cohort40 Mixed42

/-! Incremental supplement to the accepted Mixed42 module. The independent
reference archive supplies the class labels, original keys and observed
attempts. This module checks their accounting and identity, not their truth. -/

theorem uniqueBy {α β : Type} (f : α → β) (xs : List α)
    (h : (xs.map f).Nodup) (x y : α) (hx : x ∈ xs) (hy : y ∈ xs)
    (he : f x = f y) : x = y := by
  induction xs with
  | nil => simp at hx
  | cons a as ih =>
    rw [List.map_cons, List.nodup_cons] at h
    rcases List.mem_cons.mp hx with hxa | hxa <;>
      rcases List.mem_cons.mp hy with hya | hya
    · exact hxa.trans hya.symm
    · subst x
      have hm : f y ∈ as.map f := List.mem_map_of_mem hya
      rw [← he] at hm
      exact False.elim (h.1 hm)
    · subst y
      have hm : f x ∈ as.map f := List.mem_map_of_mem hxa
      rw [he] at hm
      exact False.elim (h.1 hm)
    · exact ih h.2 hxa hya

/-! Part 1. Frozen three-way classification; pending is not unsatisfiable,
and neither belongs to the certified-solvable denominator. -/
inductive Class where
  | solvable | pending | infeasible
  deriving DecidableEq

structure ClassifiedKey where
  task : Nat
  version : Nat
  kind : Class
  deriving DecidableEq

structure ClassifiedBatch where
  solved : List Spec
  pending : List Truth
  infeasible : List Truth

def toBatch (b : ClassifiedBatch) : Batch := ⟨b.solved, b.pending ++ b.infeasible⟩

def tagged {α : Type} (k : Class) (f : α → Nat × Nat) (xs : List α) : List ClassifiedKey :=
  xs.map fun x => ⟨(f x).1, (f x).2, k⟩

def truthKey (x : Truth) : Nat × Nat := (x.task,x.version)
def solvableKey (x : Spec) : Nat × Nat := (x.ref.taskId,x.version)

def frozenRows (b : ClassifiedBatch) : List ClassifiedKey :=
  tagged .solvable solvableKey b.solved ++
  tagged .pending truthKey b.pending ++ tagged .infeasible truthKey b.infeasible

def solvableSpec (s : Spec) : Bool :=
  decide (s.ref.referenceComplete = true ∧ s.ref.referenceMissing = [] ∧
    s.required ≠ [] ∧ (s.required.map Need.goal).Nodup)

/-- The external labels cannot be dropped, duplicated, or reclassified by
the three submitted systems. The precise truth of a classification is supplied
externally; this check does not infer it from a missing result. -/
def classOK (roster : List ClassifiedKey) (b : ClassifiedBatch) : Bool :=
  decide (roster.Perm (frozenRows b) ∧ (roster.map ClassifiedKey.task).Nodup) &&
    b.solved.all solvableSpec && b.pending.all validOther && b.infeasible.all validOther

theorem frozen_perm (roster : List ClassifiedKey) (b : ClassifiedBatch)
    (h : classOK roster b = true) : roster.Perm (frozenRows b) := by
  simp only [classOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.1.1.1

theorem class_unique (roster : List ClassifiedKey) (b : ClassifiedBatch)
    (h : classOK roster b = true) (x y : ClassifiedKey)
    (hx : x ∈ roster) (hy : y ∈ roster) (he : x.task = y.task) : x = y := by
  simp only [classOK, Bool.and_eq_true, decide_eq_true_eq] at h
  exact uniqueBy ClassifiedKey.task roster h.1.1.1.2 x y hx hy he

def countClass (r : List ClassifiedKey) (k : Class) :=
  (r.filter (fun x => decide (x.kind = k))).length

theorem filter_tagged {α : Type} (k q : Class) (f : α → Nat × Nat) (xs : List α) :
    (tagged q f xs).filter (fun x => decide (x.kind = k)) =
      if q = k then tagged q f xs else [] := by
  induction xs with
  | nil => simp [tagged]
  | cons x xs ih =>
    by_cases h : q = k
    · simp [tagged, h] at ih
      simp [tagged, h]
    · simp [tagged, h] at ih
      simp [tagged, h]

theorem class_count_exact (roster : List ClassifiedKey) (b : ClassifiedBatch)
    (h : classOK roster b = true) :
    countClass roster .solvable = b.solved.length ∧
    countClass roster .pending = b.pending.length ∧
    countClass roster .infeasible = b.infeasible.length := by
  have hp := frozen_perm roster b h
  have one (k : Class) : countClass roster k = countClass (frozenRows b) k := by
    unfold countClass
    exact (hp.filter (fun (x : ClassifiedKey) => decide (x.kind = k))).length_eq
  rw [one .solvable, one .pending, one .infeasible]
  simp only [countClass, frozenRows, List.filter_append, filter_tagged]
  simp [tagged]

theorem solvable_reference (roster : List ClassifiedKey) (b : ClassifiedBatch)
    (h : classOK roster b = true) (s : Spec) (hs : s ∈ b.solved) :
    s.ref.referenceComplete = true ∧ s.ref.referenceMissing = [] ∧
      s.required ≠ [] ∧ (s.required.map Need.goal).Nodup := by
  simp only [classOK, Bool.and_eq_true, List.all_eq_true] at h
  exact of_decide_eq_true (h.1.1.2 s hs)

def countedRate (side : Nat) (roster : List ClassifiedKey) (b : ClassifiedBatch)
    (us : List Submission) (a : Archive) : Option Ratio :=
  if classOK roster b then rate side b.solved us a else none

theorem classified_denominator (side : Nat) (roster : List ClassifiedKey)
    (b : ClassifiedBatch) (us : List Submission) (a : Archive)
    (h : classOK roster b = true) (hne : b.solved ≠ []) :
    countedRate side roster b us a =
      some ⟨score side b.solved us a, countClass roster .solvable⟩ := by
  rw [countedRate, if_pos h, (class_count_exact roster b h).1]
  exact denominator hne

theorem no_solvable_no_rate (side : Nat) (roster : List ClassifiedKey)
    (b : ClassifiedBatch) (us : List Submission) (a : Archive)
    (h : b.solved = []) : countedRate side roster b us a = none := by
  by_cases ok : classOK roster b = true
  · simp [countedRate,ok,h,rate]
  · simp [countedRate,ok]

theorem invalid_roster_no_rate (side : Nat) (roster : List ClassifiedKey)
    (b : ClassifiedBatch) (us : List Submission) (a : Archive)
    (h : classOK roster b = false) : countedRate side roster b us a = none := by
  simp [countedRate,h]

/-! Part 2. A typed finding has a semantic key and a payload. Distinct payloads
with one key cannot masquerade as two legitimate required findings. Cross-kind
semantic implications require additional independent specifications. -/
inductive FindingKey where
  | gap (issue : Nat) (axis : Fin 4) (item : Nat)
  | clash (issue sourceA sourceB : Nat)
  | band (issue branch : Nat)
  | exactValue (issue : Nat)
  deriving DecidableEq

def findingKey : Finding → FindingKey
  | .gap issue axis item => .gap issue axis item
  | .clash issue a b => .clash issue a b
  | .band issue branch _ _ => .band issue branch
  | .exactValue issue _ => .exactValue issue

def strictOther (x : Truth) : Bool :=
  validOther x && decide ((x.needed.map findingKey).Nodup)

theorem truth_key_consistent (x : Truth) (h : strictOther x = true)
    (f g : Finding) (hf : f ∈ x.needed) (hg : g ∈ x.needed)
    (he : findingKey f = findingKey g) : f = g := by
  simp only [strictOther,Bool.and_eq_true,decide_eq_true_eq] at h
  have n := h.2
  exact uniqueBy findingKey x.needed n f g hf hg he

theorem ticket_exact_keys (x : Truth) (t : Ticket)
    (h : strictOther x = true) (hex : exactRow x t = true) :
    (t.findings.map findingKey).Nodup := by
  simp only [strictOther,Bool.and_eq_true,decide_eq_true_eq] at h
  have nd := h.2
  simp only [exactRow,decide_eq_true_eq] at hex
  exact (hex.2.1.map findingKey).symm.nodup nd

theorem ticket_key_consistent (x : Truth) (t : Ticket)
    (h : strictOther x = true) (hex : exactRow x t = true)
    (f g : Finding) (hf : f ∈ t.findings) (hg : g ∈ t.findings)
    (he : findingKey f = findingKey g) : f = g :=
  uniqueBy findingKey t.findings (ticket_exact_keys x t h hex) f g hf hg he

theorem conflicting_truth_rejected (x : Truth) (f g : Finding)
    (hf : f ∈ x.needed) (hg : g ∈ x.needed)
    (he : findingKey f = findingKey g) (hd : f ≠ g) : strictOther x = false := by
  cases e : strictOther x
  · rfl
  · exact False.elim (hd (truth_key_consistent x e f g hf hg he))

def ticketKey (t : Ticket) : Nat × Nat := pairId t.bill.key

theorem attachment_keys_unique (i : Nat) (xs : List Truth) (ts : List Ticket)
    (h : attach i xs ts = true) (nd : (keys xs).Nodup) :
    (ts.map ticketKey).Nodup := by
  simp only [attach, Bool.and_eq_true, decide_eq_true_eq] at h
  exact h.1.symm.nodup nd

theorem attachment_no_dupe (i : Nat) (xs : List Truth) (ts : List Ticket)
    (h : attach i xs ts = true) (nd : (keys xs).Nodup)
    (a b : Ticket) (ha : a ∈ ts) (hb : b ∈ ts)
    (he : ticketKey a = ticketKey b) : a = b :=
  uniqueBy ticketKey ts (attachment_keys_unique i xs ts h nd) a b ha hb he

/-! Part 3. Actual measured complete bill chain, with one exact bill per
actually attempted stamp, and the final result must bind the latest attempted
stamp within its side/task/version family. -/

structure Four where
  a0 : Nat
  a1 : Nat
  a2 : Nat
  a3 : Nat
  deriving DecidableEq

def packFour (v : Vector4) : Four := ⟨v 0,v 1,v 2,v 3⟩

def Four.get (v : Four) (i : Axis) : Nat :=
  if i = 0 then v.a0 else if i = 1 then v.a1 else if i = 2 then v.a2 else v.a3

theorem packFour_at (v : Vector4) (i : Axis) : (packFour v).get i = v i := by
  obtain ⟨n,hn⟩ := i
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- Finite snapshot of every charge component, not just their sum. -/
structure BillView where
  key : Stamp
  extraction : Four
  tools : Four
  repair : Four
  kernel : Four
  evidenceIO : Four
  fallback : Four
  watchTokens : Nat
  deriving DecidableEq

def snapshot (b : Ledger) : BillView :=
  ⟨b.key,packFour b.extraction,packFour b.tools,packFour b.repair,
    packFour b.kernel,packFour b.evidenceIO,packFour b.fallback,b.watchTokens⟩

def snapshotSpend (b : BillView) (i : Axis) : Nat :=
  b.extraction.get i + b.tools.get i + b.repair.get i + b.kernel.get i +
    b.evidenceIO.get i + b.fallback.get i

theorem snapshot_spend (b : Ledger) (i : Axis) :
    snapshotSpend (snapshot b) i = spend b i := by
  simp [snapshotSpend,snapshot,packFour_at,spend]

theorem same_snapshot_cost (a b : Ledger) (h : snapshot a = snapshot b) (i : Axis) :
    spend a i = spend b i := by
  rw [← snapshot_spend a i, ← snapshot_spend b i, h]

structure Observation where
  measured : Ledger
  actuallyAttempted : Bool

/-- Independent observed attempt set. A never-run placeholder is excluded. -/
def actual (xs : List Observation) : List Ledger :=
  (xs.filter Observation.actuallyAttempted).map Observation.measured

def family (k : Stamp) : Nat × Nat × Nat := (k.side,k.task,k.version)

def latest (ks : List Stamp) (k : Stamp) : Bool :=
  decide (k ∈ ks) &&
    ks.all (fun p => decide (family p ≠ family k ∨ p.attempt ≤ k.attempt))

theorem latest_iff (ks : List Stamp) (k : Stamp) :
    latest ks k = true ↔ k ∈ ks ∧
      ∀ p ∈ ks, family p = family k → p.attempt ≤ k.attempt := by
  simp only [latest,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true]
  constructor
  · rintro ⟨hm,h⟩
    refine ⟨hm,?_⟩
    intro p hp eq
    exact (h p hp).resolve_left (fun z => z eq)
  · rintro ⟨hm,h⟩
    refine ⟨hm,?_⟩
    intro p hp
    by_cases eq : family p = family k
    · exact Or.inr (h p hp eq)
    · exact Or.inl eq

/-- Exactly one final fee per final stamp, one final per family; all actual
attempts (including failed/retried ones) have an exact snapshot in the charged
multiset. No observed actual stamp may be counted twice or orphaned. -/
def historyOK (xs : List Observation) (fs : List Stamp)
    (finalBills history : List Ledger) : Bool :=
  decide ((fs.map family).Nodup ∧ (finalBills.map Ledger.key).Perm fs ∧
    ((actual xs).map Ledger.key).Nodup ∧
    ((finalBills ++ history).map snapshot).Perm ((actual xs).map snapshot)) &&
  fs.all (latest ((actual xs).map Ledger.key)) &&
  (actual xs).all (fun a => fs.any (fun k => decide (family a.key = family k)))

theorem history_fields (xs : List Observation) (fs : List Stamp)
    (finalBills history : List Ledger)
    (h : historyOK xs fs finalBills history = true) :
    (fs.map family).Nodup ∧ (finalBills.map Ledger.key).Perm fs ∧
    ((actual xs).map Ledger.key).Nodup ∧
    ((finalBills ++ history).map snapshot).Perm ((actual xs).map snapshot) ∧
    (∀ k ∈ fs, latest ((actual xs).map Ledger.key) k = true) ∧
    ∀ a ∈ actual xs, ∃ k ∈ fs, family a.key = family k := by
  simp only [historyOK,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,List.any_eq_true] at h
  exact ⟨h.1.1.1,h.1.1.2.1,h.1.1.2.2.1,h.1.1.2.2.2,h.1.2,h.2⟩

theorem actual_mem_iff (xs : List Observation) (b : Ledger) :
    b ∈ actual xs ↔ ∃ x ∈ xs, x.actuallyAttempted = true ∧ x.measured = b := by
  simp only [actual,List.mem_map,List.mem_filter]
  constructor
  · rintro ⟨x,⟨hx,hr⟩,he⟩
    exact ⟨x,hx,hr,he⟩
  · rintro ⟨x,hx,hr,he⟩
    exact ⟨x,⟨hx,hr⟩,he⟩

theorem charged_bill_real (xs : List Observation) (fs : List Stamp)
    (finalBills history : List Ledger) (h : historyOK xs fs finalBills history = true)
    (b : Ledger) (hb : b ∈ finalBills ++ history) :
    ∃ x ∈ xs, x.actuallyAttempted = true ∧ snapshot x.measured = snapshot b := by
  have hs := (history_fields xs fs finalBills history h).2.2.2.1
  have hp : snapshot b ∈ (actual xs).map snapshot :=
    hs.mem_iff.mp (List.mem_map_of_mem hb)
  obtain ⟨a,ha,he⟩ := List.mem_map.mp hp
  obtain ⟨x,hx,run,eq⟩ := (actual_mem_iff xs a).mp ha
  exact ⟨x,hx,run,by rw [eq]; exact he⟩

theorem measured_bill_charged (xs : List Observation) (fs : List Stamp)
    (finalBills history : List Ledger) (h : historyOK xs fs finalBills history = true)
    (x : Observation) (hx : x ∈ xs) (hr : x.actuallyAttempted = true) :
    ∃ b ∈ finalBills ++ history, snapshot b = snapshot x.measured := by
  have hs := (history_fields xs fs finalBills history h).2.2.2.1
  have ha := (actual_mem_iff xs x.measured).mpr ⟨x,hx,hr,rfl⟩
  exact List.mem_map.mp (hs.mem_iff.mpr (List.mem_map_of_mem ha))

theorem charged_stamps_unique (xs : List Observation) (fs : List Stamp)
    (finalBills history : List Ledger) (h : historyOK xs fs finalBills history = true) :
    ((finalBills ++ history).map Ledger.key).Nodup := by
  have hf := history_fields xs fs finalBills history h
  have hp := hf.2.2.2.1.map BillView.key
  have hp' : ((finalBills ++ history).map Ledger.key).Perm ((actual xs).map Ledger.key) := by
    simpa only [List.map_map,Function.comp_def,snapshot] using hp
  exact hp'.symm.nodup hf.2.2.1

/-- Every final stamp is the latest actual stamp in its family, and carries
the exact measured fee for that attempt. Matching a previous stamp cannot pass. -/
theorem final_actual_bill (xs : List Observation) (fs : List Stamp)
    (finalBills history : List Ledger) (h : historyOK xs fs finalBills history = true)
    (k : Stamp) (hk : k ∈ fs) :
    ∃ b ∈ finalBills, ∃ x ∈ xs,
      b.key = k ∧ x.actuallyAttempted = true ∧ snapshot x.measured = snapshot b ∧
      x.measured.key = k ∧ (∀ i, spend b i = spend x.measured i) ∧
      ∀ y ∈ xs, y.actuallyAttempted = true → family y.measured.key = family k →
        y.measured.key.attempt ≤ k.attempt := by
  have hf := history_fields xs fs finalBills history h
  obtain ⟨b,hb,hbk⟩ := List.mem_map.mp (hf.2.1.mem_iff.mpr hk)
  obtain ⟨x,hx,hr,he⟩ := charged_bill_real xs fs finalBills history h b
    (List.mem_append.mpr (Or.inl hb))
  have keyeq : x.measured.key = b.key := congrArg BillView.key he
  refine ⟨b,hb,x,hx,hbk,hr,he,keyeq.trans hbk,fun i => same_snapshot_cost b x.measured he.symm i,?_⟩
  intro y hy hyr eq
  have ha := (actual_mem_iff xs y.measured).mpr ⟨y,hy,hyr,rfl⟩
  exact ((latest_iff _ k).mp (hf.2.2.2.2.1 k hk)).2 _
    (List.mem_map_of_mem ha) eq

theorem stale_final_rejected (xs : List Observation) (fs : List Stamp)
    (finalBills history : List Ledger) (k : Stamp) (hk : k ∈ fs)
    (x : Observation) (hx : x ∈ xs) (hr : x.actuallyAttempted = true)
    (hfam : family x.measured.key = family k) (hl : k.attempt < x.measured.key.attempt) :
    historyOK xs fs finalBills history = false := by
  cases h : historyOK xs fs finalBills history
  · rfl
  · obtain ⟨_,_,_,_,_,_,_,_,_,all⟩ := final_actual_bill xs fs finalBills history h k hk
    exact False.elim (Nat.not_lt_of_ge (all x hx hr hfam) hl)

def sumSpend (xs : List Ledger) (i : Axis) : Nat :=
  (xs.map (fun b => spend b i)).sum

theorem perm_sum_nat {xs ys : List Nat} (h : xs.Perm ys) : xs.sum = ys.sum := by
  induction h with
  | nil => rfl
  | cons x p ih => simp [ih]
  | swap x y zs => simp [Nat.add_left_comm]
  | trans p q hp hq => exact hp.trans hq

/-- Cost of all charged attempts is exactly all observed actual costs;
old failures cannot disappear and fake zero-cost receipts cannot lower the sum. -/
theorem complete_cost (xs : List Observation) (fs : List Stamp) (finalBills history : List Ledger)
    (h : historyOK xs fs finalBills history = true) (i : Axis) :
    sumSpend (finalBills ++ history) i = sumSpend (actual xs) i := by
  have hp := (history_fields xs fs finalBills history h).2.2.2.1
  have e := perm_sum_nat (hp.map (fun v => snapshotSpend v i))
  simpa only [sumSpend,List.map_map,Function.comp_def,snapshot_spend] using e

/-! Thin connection to the existing Mixed42 cost interface: the final bills
remain untouched. Only charges of previous actual attempts are added to the
maintenance cost of that batch; the old cost and quality theorems are reused. -/
def finalStamps (s : System) : List Stamp :=
  s.core.submissions.map Submission.key ++ s.other.map (fun t => t.bill.key)

def finalLedgers (s : System) : List Ledger :=
  s.core.charges ++ s.other.map Ticket.bill

def accounted (s : System) (xs : List Observation) (history : List Ledger) : Bool :=
  historyOK xs (finalStamps s) (finalLedgers s) history

def withHistory (s : System) (history : List Ledger) : System :=
  {s with core := {s.core with maintain := fun i => s.core.maintain i + sumSpend history i}}

theorem accounted_run_cost (s : System) (xs : List Observation) (history : List Ledger)
    (h : accounted s xs history = true) (i : Axis) :
    runCost (priced (withHistory s history)) i = s.core.maintain i + sumSpend (actual xs) i := by
  have he := complete_cost xs (finalStamps s) (finalLedgers s) history h i
  simp only [sumSpend,finalLedgers,List.map_append,List.map_map,Function.comp_def,List.sum_append] at he
  simp only [runCost,priced,withHistory,surcharge,sumSpend]
  omega

def strictTicket (t : Ticket) : Bool := decide ((t.findings.map findingKey).Nodup)

theorem any_ticket_consistent (t : Ticket) (h : strictTicket t = true)
    (f g : Finding) (hf : f ∈ t.findings) (hg : g ∈ t.findings)
    (he : findingKey f = findingKey g) : f = g :=
  uniqueBy findingKey t.findings (of_decide_eq_true h) f g hf hg he

def allFindingsOK (b : ClassifiedBatch) (s t d : System) : Bool :=
  (b.pending ++ b.infeasible).all strictOther &&
    s.other.all strictTicket && t.other.all strictTicket && d.other.all strictTicket

theorem all_side_ticket_keys (b : ClassifiedBatch) (s t d : System)
    (h : allFindingsOK b s t d = true) (x : Ticket)
    (hx : x ∈ s.other ∨ x ∈ t.other ∨ x ∈ d.other) : (x.findings.map findingKey).Nodup := by
  simp only [allFindingsOK,Bool.and_eq_true,List.all_eq_true] at h
  rcases hx with hs | ht | hd
  · exact of_decide_eq_true (h.1.1.2 x hs)
  · exact of_decide_eq_true (h.1.2 x ht)
  · exact of_decide_eq_true (h.2 x hd)

def candidateAccounted (s : System) (xs : List Observation) (history : List Ledger) : Bool :=
  accounted s xs history && (actual xs).all (fun a => decide (a.watchTokens = 0))

def auditedFixed (roster : List ClassifiedKey) (b : ClassifiedBatch)
    (s t d : System) (so teacherObs dobs : List Observation) (sh th dh : List Ledger)
    (δ : Vector4) (n : Nat) : Bool :=
  classOK roster b && allFindingsOK b s t d &&
  candidateAccounted s so sh && accounted t teacherObs th && accounted d dobs dh &&
  Mixed42.fixed (toBatch b) (withHistory s sh) (withHistory t th) (withHistory d dh) δ n

theorem auditedFixed_uses_actual (roster : List ClassifiedKey) (b : ClassifiedBatch)
    (s t d : System) (so teacherObs dobs : List Observation) (sh th dh : List Ledger)
    (δ : Vector4) (n : Nat) (h : auditedFixed roster b s t d so teacherObs dobs sh th dh δ n = true)
    (i : Axis) :
    runCost (priced (withHistory s sh)) i = s.core.maintain i + sumSpend (actual so) i ∧
    runCost (priced (withHistory t th)) i = t.core.maintain i + sumSpend (actual teacherObs) i ∧
    runCost (priced (withHistory d dh)) i = d.core.maintain i + sumSpend (actual dobs) i := by
  simp only [auditedFixed,candidateAccounted,Bool.and_eq_true] at h
  exact ⟨accounted_run_cost s so sh h.1.1.1.2.1 i,
    accounted_run_cost t teacherObs th h.1.1.2 i,accounted_run_cost d dobs dh h.1.2 i⟩

/-! Synthetic witnesses: no external facts or observed costs are claimed. -/
def waitExample : Truth := ⟨8,1,[.gap 4 0 5]⟩
def noExample : Truth := ⟨9,1,[.clash 4 0 1]⟩
def classExample : ClassifiedBatch := ⟨[spec],[waitExample],[noExample]⟩
def otherOnly : ClassifiedBatch := ⟨[],[waitExample],[noExample]⟩

theorem three_class_example :
    classOK (frozenRows classExample) classExample = true ∧
    countClass (frozenRows classExample) .solvable = 1 ∧
    countClass (frozenRows classExample) .pending = 1 ∧
    countClass (frozenRows classExample) .infeasible = 1 ∧
    countedRate 0 (frozenRows classExample) classExample [sample 0] (book 0) = some ⟨1,1⟩ ∧
    countedRate 0 (frozenRows otherOnly) otherOnly [] ⟨[],[]⟩ = none := by decide

theorem cannot_relabel_pending_as_solvable :
    classOK [⟨8,1,.solvable⟩,⟨9,1,.infeasible⟩] otherOnly = false := by decide

def contradictoryExact : Truth := ⟨8,1,[.exactValue 4 2,.exactValue 4 3]⟩
def contradictoryBand : Truth := ⟨8,1,[.band 4 7 1 2,.band 4 7 3 4]⟩

theorem contradiction_examples :
    validOther contradictoryExact = true ∧ strictOther contradictoryExact = false ∧
    validOther contradictoryBand = true ∧ strictOther contradictoryBand = false := by decide

def sampleKey (n : Nat) : Stamp := ⟨0,8,1,n⟩
def bill (k : Stamp) (amount : Nat) : Ledger :=
  ⟨k,two amount 0,nilCost,nilCost,nilCost,nilCost,nilCost,0⟩
def sampleTicket (n : Nat) : Ticket :=
  ⟨bill (sampleKey n) 1,waitExample.needed,[],[],false⟩

theorem duplicate_ticket_examples :
    attach 0 [waitExample] [sampleTicket 2] = true ∧
    attach 0 [waitExample] [sampleTicket 2,sampleTicket 2] = false ∧
    attach 0 [waitExample] [sampleTicket 1,sampleTicket 2] = false := by decide

def seenExample : List Observation :=
  [⟨bill (sampleKey 1) 3,true⟩,⟨bill (sampleKey 2) 7,true⟩,⟨bill (sampleKey 3) 0,false⟩]

theorem attempt_examples :
    historyOK seenExample [sampleKey 2] [bill (sampleKey 2) 7] [bill (sampleKey 1) 3] = true ∧
    historyOK seenExample [sampleKey 1] [bill (sampleKey 1) 3] [bill (sampleKey 2) 7] = false ∧
    historyOK seenExample [sampleKey 2] [bill (sampleKey 2) 0] [bill (sampleKey 1) 3] = false ∧
    historyOK seenExample [sampleKey 2] [bill (sampleKey 2) 7] [] = false ∧
    historyOK seenExample [sampleKey 3] [bill (sampleKey 3) 0]
      [bill (sampleKey 1) 3,bill (sampleKey 2) 7] = false ∧
    sumSpend (actual seenExample) 0 = 10 := by decide

def demoTicket (side : Nat) (x : Truth) : Ticket :=
  ⟨bill ⟨side,x.task,x.version,1⟩ 0,x.needed,[],[],false⟩

def demoSide (side amount : Nat) (success : Bool) : System :=
  ⟨exampleSide side nilCost (two amount 0) success,[demoTicket side waitExample,demoTicket side noExample]⟩

def observedFinals (s : System) : List Observation :=
  (finalLedgers s).map fun b => ⟨b,true⟩

theorem whole_gate_positive :
    let s := demoSide 0 1 true
    let t := demoSide 1 10 false
    let d := demoSide 2 2 true
    auditedFixed (frozenRows classExample) classExample s t d
      (observedFinals s) (observedFinals t) (observedFinals d) [] [] [] nilCost 1 = true := by decide

end Mixed42Audit
