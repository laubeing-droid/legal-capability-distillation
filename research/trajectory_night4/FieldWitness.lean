import RightsSlices
import SeparateDates

namespace FieldWitness
open RightsSlices SeparateDates Bridges3

structure Row where
  facts : List Nat
  issue : Bool
  block : Bool
  others : List Bool
  papers : List Nat
  priority : Status
  deriving DecidableEq

def target (r : Row) := r.issue && r.block && r.priority == .competing

def patch (ks : List Nat) (r : Row) :=
  if r.priority = .competing ∧ ks ⊆ r.facts then {r with block := false} else r

def localGate (r s : Row) : Bool :=
  (!target r || !target s) && (!target s || target r) &&
  (target r || s == r) && (s.issue == r.issue) && (s.others == r.others) &&
  (s.priority == r.priority) && (s.facts == r.facts) && (s.papers == r.papers)

def screen (rows : List Row) (ks : List Nat) :=
  rows.all fun r => localGate r (patch ks r)

theorem guard (rows : List Row) (ks : List Nat) :
    screen rows ks = true ↔ ∀ r ∈ rows, r.block = true → r.priority = .competing →
       (r.issue = true ↔ ks ⊆ r.facts) := by
  simp only [screen,List.all_eq_true]
  apply forall_congr'
  intro r
  apply forall_congr'
  intro _
  rcases r with ⟨f,i,b,o,p,v⟩
  by_cases h : ks ⊆ f <;> cases i <;> cases b <;> cases v <;>
    simp [patch,localGate,target,h]

theorem respect (ks : List Nat) (r : Row) (h : r.priority ≠ .competing) :
    patch ks r = r := by simp [patch,h]

def needsEvery (rs : List Row) (fields : List Nat) :=
  ∀ j ∈ fields, ∃ r ∈ rs, r.block = true ∧ r.priority = .competing ∧ r.issue = false ∧
    j ∉ r.facts ∧ ∀ k ∈ fields, k ≠ j → k ∈ r.facts

theorem unique (rs : List Row) (fields : List Nat)
    (ok : screen rs fields = true) :
    (∀ ks, ks ⊆ fields → screen rs ks = true → fields ⊆ ks) ↔ needsEvery rs fields := by
  have base := (guard _ _).mp ok
  constructor
  · intro all j hj
    let ks := fields.filter fun i => i != j
    have sub : ks ⊆ fields := fun _ h => (List.mem_filter.mp h).1
    have bad : ¬ screen rs ks = true := by
      intro h
      have m := all ks sub h hj
      simp [ks] at m
    rw [guard] at bad
    apply Classical.byContradiction
    intro missing
    apply bad
    intro r hr hb hp
    have exactRow := base r hr hb hp
    constructor
    · intro yes k hk
      exact exactRow.mp yes (sub hk)
    · intro keep
      apply Classical.byContradiction
      intro no
      have other : ∀ k ∈ fields, k ≠ j → k ∈ r.facts := by
        intro k hk hn
        exact keep (by simp [ks,hk,hn])
      have miss : j ∉ r.facts := by
        intro m
        apply no
        apply exactRow.mpr
        intro k hk
        by_cases q : k = j
        · exact q.symm ▸ m
        · exact other k hk q
      exact missing ⟨r,hr,hb,hp,Bool.eq_false_iff.mpr no,miss,other⟩
  · intro h ks sub good j hj
    obtain ⟨r,m,b,v,n,_,other⟩ := h j hj
    apply Classical.byContradiction
    intro absent
    have yes := ((guard _ _).mp good r m b v).mpr (by
      intro k hk
      exact other k (sub hk) (fun eq => absent (eq ▸ hk)))
    simp [n] at yes

def credit (r : Row) (i : Nat) : Account :=
  if r.block then ⟨1,[i]⟩ else ⟨0,[]⟩

def worker : Row := ⟨[1],true,true,[],[23],.competing⟩
def outsider : Row := ⟨[],false,true,[],[24],.competing⟩
def term : Dates := ⟨0,8,10,6,2,2,3,true⟩

theorem repricing :
    let old := credit worker
    let new := credit (patch [1] worker)
    screen [worker,outsider] [1] = true ∧ screen [worker,outsider] [] = false ∧
    (vested term old).amount = 8 ∧ (vested term new).amount = 0 ∧
    (vested term old).rights.length = 8 ∧ (vested term new).rights = [] ∧
    (eval term old new 10 .keep).map Account.amount = some 10 ∧
    (eval term old new 10 .seal).map Account.amount = some 8 := by decide


theorem noTarget (rs : List Row) (ks : List Nat) (ok : screen rs ks = true) :
    ∀ r ∈ rs, target (patch ks r) = false ∧ (target r = false → patch ks r = r) := by
  intro r h
  have e := List.all_eq_true.mp ok r h
  simp only [localGate,Bool.and_eq_true,Bool.or_eq_true,Bool.not_eq_true',beq_iff_eq] at e
  obtain ⟨⟨⟨⟨⟨⟨⟨a,b⟩,c⟩,_⟩,_⟩,_⟩,_⟩,_⟩ := e
  cases t : target r
  · exact ⟨b.resolve_right (by simp [t]),fun _ => c.resolve_left (by simp [t])⟩
  · exact ⟨a.resolve_left (by simp [t]),by simp⟩

def settleAt (rows : List Row) (ks : List Nat) (r : Row) (d : Dates)
    (t : Nat) (k : CohortGate.Choice) : Option Account :=
  if screen rows ks && decide (r ∈ rows ∧ d.published+d.lead ≤ d.cut) then
    match classOf d with
    | .prior => eval d (credit r) (credit (patch ks r)) t k
    | .later =>
      if d.entry ≤ t ∧ t ≤ d.expires then
        some (CohortGate.span (credit (patch ks r)) d.entry (t-d.entry))
      else none
    | .unresolved => none
  else none

theorem combined (rows : List Row) (ks : List Nat) (r : Row) (d : Dates)
    (t : Nat) (k : CohortGate.Choice) (z : Account)
    (h : settleAt rows ks r d t k = some z) :
    target (patch ks r) = false ∧ d.published+d.lead ≤ d.cut ∧
    ((d.entry < d.cut ∧ above (vested d (credit r)) z) ∨
     (d.cut+d.lag < d.entry ∧ d.entry ≤ t ∧ t ≤ d.expires ∧
      z = CohortGate.span (credit (patch ks r)) d.entry (t-d.entry))) := by
  unfold settleAt at h
  split at h
  next gate =>
    obtain ⟨s,a⟩ := (Bool.and_eq_true _ _).mp gate
    obtain ⟨m,clock⟩ := of_decide_eq_true a
    refine ⟨(noTarget _ _ s r m).1,clock,?_⟩
    cases c : classOf d with
    | prior =>
      rw [c] at h
      exact .inl ⟨(CohortGate.branches _ _ _).1.mp c,(datedProtection _ _ _ _ _ _ h).1⟩
    | unresolved => rw [c] at h; contradiction
    | later =>
      rw [c] at h
      dsimp only at h
      split at h
      next ok => exact .inr ⟨(CohortGate.branches _ _ _).2.mp c,ok.1,ok.2,(Option.some.inj h).symm⟩
      next => contradiction
  next => contradiction

end FieldWitness
