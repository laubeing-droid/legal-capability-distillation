import FiniteObservedBisim
import LabelledDepthMatch

namespace BranchingCounterexample
open FiniteObservedBisim

def encState : LabelledDepthMatch.ExState → Nat
  | .start => 0 | .loop => 1 | .viaB => 2 | .viaC => 3

def encLabel : LabelledDepthMatch.Label → Nat
  | .a => 0 | .b => 1 | .c => 2

def allStates : List LabelledDepthMatch.ExState := [.start,.loop,.viaB,.viaC]

theorem state_complete (s : LabelledDepthMatch.ExState) : s ∈ allStates := by
  cases s <;> decide

theorem encState_inj (s t : LabelledDepthMatch.ExState) (h : encState s = encState t) : s = t := by
  cases s <;> cases t <;> simp [encState] at h ⊢

theorem encLabel_inj (s t : LabelledDepthMatch.Label) (h : encLabel s = encLabel t) : s = t := by
  cases s <;> cases t <;> simp [encLabel] at h ⊢

def encode (s : LabelledDepthMatch.ExState) (e : LabelledDepthMatch.Label × LabelledDepthMatch.ExState) : Edge :=
  ⟨encState s,encLabel e.1,encState e.2⟩

abbrev Table := LabelledDepthMatch.StateTable LabelledDepthMatch.Label LabelledDepthMatch.ExState

def graph (T : Table) : System :=
  ⟨allStates.map encState,fun _ => ⟨0,[],0,none⟩,fun _ => [0,1,2],fun _ => (0,0),
    allStates.flatMap (fun s => (T s).map (encode s))⟩

theorem label_permitted (a : LabelledDepthMatch.Label) : encLabel a ∈ [0,1,2] := by
  cases a <;> decide

theorem legacy_edge_matches (T : Table) (s : LabelledDepthMatch.ExState) (e : Edge) :
    e ∈ legal (graph T) (encState s) ↔ ∃ a ∈ T s, encode s a = e := by
  constructor
  · intro hm
    obtain ⟨hmem,hs,_⟩ := (legal_iff _ _ _).mp hm
    obtain ⟨t,_,a,ha,he⟩ : ∃ t ∈ allStates, ∃ a ∈ T t, encode t a = e := by
      simpa [graph,List.mem_flatMap,List.mem_map] using hmem
    have ht : t = s := encState_inj _ _ (by rw [← hs,← he];rfl)
    subst t
    exact ⟨a,ha,he⟩
  · rintro ⟨a,ha,rfl⟩
    apply (legal_iff _ _ _).mpr
    refine ⟨?_, rfl, label_permitted _⟩
    exact List.mem_flatMap.mpr ⟨s,state_complete _,List.mem_map.mpr ⟨a,ha,rfl⟩⟩

theorem walk_cons_view (g : System) (s x : Nat) (xs : List Nat) :
    Walk g s (x::xs) ↔ ∃ e ∈ legal g s, e.action = x ∧ Walk g e.dst xs := by
  constructor
  · intro h
    cases h with
    | cons s e xs hmem hnext => exact ⟨e,hmem,rfl,hnext⟩
  · rintro ⟨e,he,hl,hw⟩
    rw [← hl]
    exact Walk.cons _ _ _ he hw

theorem legacy_walk_equivalence (T : Table) (s : LabelledDepthMatch.ExState)
    (w : List LabelledDepthMatch.Label) :
    Walk (graph T) (encState s) (w.map encLabel) ↔ LabelledDepthMatch.Walk T s w := by
  induction w generalizing s with
  | nil => exact ⟨fun _ => LabelledDepthMatch.Walk.nil _,fun _ => Walk.nil _⟩
  | cons label w ih =>
      constructor
      · intro h
        obtain ⟨e,he,hact,hw⟩ := (walk_cons_view _ _ _ _).mp h
        obtain ⟨⟨l,t⟩,hm,rfl⟩ := (legacy_edge_matches _ _ _).mp he
        have heq : l = label := encLabel_inj _ _ hact
        subst l
        exact LabelledDepthMatch.Walk.cons hm ((ih t).mp hw)
      · intro h
        obtain ⟨t,hm,hw⟩ := LabelledDepthMatch.walk_cons_iff.mp h
        have he := (legacy_edge_matches T s (encode s (label,t))).mpr ⟨(label,t),hm,rfl⟩
        exact Walk.cons _ _ _ he ((ih t).mpr hw)

theorem identical_old_trace_language_not_bisimilar :
    (∀ w : List LabelledDepthMatch.Label,
      Walk (graph LabelledDepthMatch.leftTable) 0 (w.map encLabel) ↔
      Walk (graph LabelledDepthMatch.rightTable) 0 (w.map encLabel)) ∧
    (0,0) ∉ maximum (graph LabelledDepthMatch.leftTable) (graph LabelledDepthMatch.rightTable) := by
  constructor
  · intro w
    exact (legacy_walk_equivalence _ .start w).trans
      ((LabelledDepthMatch.example_all_walks_equal w).trans (legacy_walk_equivalence _ .start w).symm)
  · decide

end BranchingCounterexample
