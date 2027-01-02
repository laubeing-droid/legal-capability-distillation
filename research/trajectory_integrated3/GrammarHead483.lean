import GroupE19
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Data.Fintype.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Real.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open scoped BigOperators
namespace GrammarHead483
open Spine19 GroupE19

structure Grammar (S V : Type) where
  start : S
  next : S → V → Option S
  protectedTokens : Finset V
  alphabet : List V
  alphabetComplete : ∀ a : V, a∈alphabet
  alphabetNodup : alphabet.Nodup

variable {S V : Type} [Fintype S] [Fintype V] [DecidableEq S] [DecidableEq V]

def allowed (g : Grammar S V) (s : S) (a : V) : Prop := g.next s a ≠ none
instance (g : Grammar S V) (s : S) (a : V) : Decidable (allowed g s a) := by
  unfold allowed
  infer_instance

def closed (g : Grammar S V) (ss : Finset S) : Prop :=
  ∀ s∈ss, ∀ a t, g.next s a=some t → t∈ss

def grow (g : Grammar S V) (ss : Finset S) : Finset S :=
  ss ∪ Finset.univ.filter (fun t => ∃ s∈ss, ∃ a∈g.alphabet, g.next s a=some t)

omit [DecidableEq V] in
theorem grow_contains (g : Grammar S V) (ss : Finset S) : ss⊆grow g ss := by
  classical
  unfold grow
  exact Finset.subset_union_left

omit [DecidableEq V] in
theorem grow_fixed_iff (g : Grammar S V) (ss : Finset S) :
    grow g ss=ss ↔ closed g ss := by
  classical
  constructor
  · intro he s hs a t ht
    rw [←he]
    unfold grow
    exact Finset.mem_union.2 (Or.inr (Finset.mem_filter.2 ⟨Finset.mem_univ _,s,hs,a,g.alphabetComplete a,ht⟩))
  · intro hc
    apply Finset.Subset.antisymm _ (grow_contains g ss)
    intro t ht
    unfold grow at ht
    rcases Finset.mem_union.1 ht with hu|hu
    · exact hu
    · obtain ⟨_,s,hs,a,_,hy⟩ := Finset.mem_filter.1 hu
      exact hc s hs a t hy

def closeIter (g : Grammar S V) : Nat → Finset S → Finset S
  | 0,ss => ss
  | n+1,ss => grow g (closeIter g n ss)

omit [DecidableEq V] in
theorem close_iter_contains (g : Grammar S V) (n : Nat) (ss : Finset S) :
    ss⊆closeIter g n ss := by
  induction n with
  | zero => exact Finset.Subset.refl _
  | succ n ih => exact ih.trans (grow_contains g _)

private theorem not_closed_card_growth (g : Grammar S V) (ss : Finset S)
    (n : Nat) (h : ¬closed g (closeIter g n ss)) :
    ss.card+n ≤ (closeIter g n ss).card := by
  induction n with
  | zero => simp [closeIter]
  | succ n ih =>
    have hPrev : ¬closed g (closeIter g n ss) := by
      intro hc
      apply h
      change closed g (grow g (closeIter g n ss))
      rw [(grow_fixed_iff g _).2 hc]
      exact hc
    have hn := ih hPrev
    have hstep : closeIter g n ss ⊂ grow g (closeIter g n ss) := by
      apply Finset.ssubset_iff_subset_ne.2
      exact ⟨grow_contains g _,fun he => hPrev ((grow_fixed_iff g _).1 he.symm)⟩
    have hc := Finset.card_lt_card hstep
    change ss.card+(n+1) ≤ (grow g (closeIter g n ss)).card
    omega

def reached (g : Grammar S V) : Finset S :=
  closeIter g (Fintype.card S) {g.start}

theorem reached_closed (g : Grammar S V) : closed g (reached g) := by
  by_contra h
  have hg := not_closed_card_growth g {g.start} (Fintype.card S) h
  have hc := Finset.card_le_univ (reached g)
  simp only [Finset.card_singleton] at hg
  change 1+Fintype.card S ≤ (reached g).card at hg
  omega

inductive Reachable (g : Grammar S V) : S → Prop
  | start : Reachable g g.start
  | step {s t : S} {a : V} : Reachable g s → g.next s a=some t → Reachable g t

theorem reachable_mem (g : Grammar S V) {s : S} (h : Reachable g s) : s ∈ reached g := by
  induction h with
  | start =>
    exact close_iter_contains g (Fintype.card S) {g.start} (Finset.mem_singleton_self _)
  | @step s t a hprev hnext ih => exact reached_closed g _ ih a t hnext

omit [DecidableEq V] in
private theorem grow_reachable (g : Grammar S V) (ss : Finset S)
    (h : ∀ s∈ss, Reachable g s) (t : S) (ht : t∈grow g ss) : Reachable g t := by
  classical
  unfold grow at ht
  rcases Finset.mem_union.1 ht with ha|ha
  · exact h t ha
  · obtain ⟨_,s,hs,a,_,hst⟩ := Finset.mem_filter.1 ha
    exact .step (h s hs) hst

theorem reached_exact (g : Grammar S V) (s : S) :
    s∈reached g ↔ Reachable g s := by
  constructor
  · unfold reached
    have hi : ∀ n t, t∈closeIter g n {g.start} → Reachable g t := by
      intro n
      induction n with
      | zero =>
        intro t ht
        change t∈({g.start} : Finset S) at ht
        rcases Finset.mem_singleton.1 ht with rfl
        exact .start
      | succ n ih =>
        intro t ht
        exact grow_reachable g _ ih t ht
    exact hi _ s
  · exact reachable_mem g

def active (g : Grammar S V) : Finset V :=
  Finset.univ.filter (fun a => a∈g.protectedTokens ∨ ∃ s∈reached g, allowed g s a)

theorem active_exact (g : Grammar S V) (a : V) :
    a∈active g ↔ a∈g.protectedTokens ∨ ∃ s, Reachable g s ∧ allowed g s a := by
  classical
  simp only [active,Finset.mem_filter,Finset.mem_univ,true_and,reached_exact]

theorem every_legal_token_retained (g : Grammar S V) (s : S) (a : V)
    (hs : Reachable g s) (ha : allowed g s a) :
    a∈active g := (active_exact g a).2 (Or.inr ⟨s,hs,ha⟩)

theorem protected_token_retained (g : Grammar S V) (a : V) (ha : a∈g.protectedTokens) :
    a∈active g := (active_exact g a).2 (Or.inl ha)

-- Exact row IDs from one frozen full head, with identity and values.
def headRows (g : Grammar S V) (rows : V → Int × List Int) :
    List (V × (Int × List Int)) :=
  (g.alphabet.filter fun a => decide (a∈active g)).map fun a => (a,rows a)

theorem active_row_exact (g : Grammar S V) (rows : V → Int × List Int) (a : V)
    (r : Int × List Int) : (a,r)∈headRows g rows ↔ a∈active g ∧ r=rows a := by
  classical
  unfold headRows
  simp [g.alphabetComplete]
  intro _
  exact eq_comm

def activeHeadGraph (g : Grammar S V) (rows : V → Int × List Int)
    (parents : List Nat) (scale : Nat) (box : Cell18.Box) : MultiDAG19 :=
  mkGrammarHeadNodes19 parents scale box ((headRows g rows).map Prod.snd)

private theorem old_builder_row_present (parents : List Nat) (scale : Nat) (box : Cell18.Box)
    (rs : List (Int×List Int)) (row : Int×List Int) (hr : row∈rs) :
    ∃ node ∈ mkGrammarHeadNodes19 parents scale box rs,
      node.op=.affineDot scale row.1 row.2 := by
  induction rs with
  | nil => simp at hr
  | cons x rs ih =>
    rcases List.mem_cons.1 hr with rfl|ht
    · refine ⟨_,List.mem_cons_self,?_⟩
      rfl
    · obtain ⟨n,hn,hop⟩ := ih ht
      exact ⟨n,List.mem_cons_of_mem _ hn,hop⟩

theorem actual_graph_contains_every_legal_head (g : Grammar S V)
    (rows : V → Int × List Int) (parents : List Nat) (scale : Nat) (box : Cell18.Box)
    (s : S) (a : V) (hs : Reachable g s) (ha : allowed g s a) :
    ∃ node ∈ activeHeadGraph g rows parents scale box,
      node.op=.affineDot scale (rows a).1 (rows a).2 := by
  have hmem : (a,rows a)∈headRows g rows := (active_row_exact g rows a _).2 ⟨every_legal_token_retained g s a hs ha,rfl⟩
  exact old_builder_row_present parents scale box _ _ (List.mem_map.2 ⟨_,hmem,rfl⟩)

-- State-specific grammar mask: only active legal rows contribute, unlike an
-- unrestricted full-vocabulary normalizer.
noncomputable def maskedTotal (g : Grammar S V) (s : S) (logit : V→ℝ) : ℝ := by
  classical
  exact ∑ a, if allowed g s a then Real.exp (logit a) else 0

noncomputable def activeMaskedTotal (g : Grammar S V) (s : S) (logit : V→ℝ) : ℝ := by
  classical
  exact ∑ a ∈ active g, if allowed g s a then Real.exp (logit a) else 0

theorem masked_denominator_exact (g : Grammar S V) (s : S) (logit : V→ℝ)
    (hs : Reachable g s) :
    activeMaskedTotal g s logit = maskedTotal g s logit := by
  classical
  unfold activeMaskedTotal maskedTotal
  apply Finset.sum_subset (Finset.subset_univ _) 
  intro a _ hnot
  have hno : ¬ allowed g s a := fun ha => hnot (every_legal_token_retained g s a hs ha)
  simp [hno]

noncomputable def conditionalProb (g : Grammar S V) (s : S) (f : V→ℝ) (a : V) : ℝ := by
  classical
  exact if allowed g s a then Real.exp (f a)/maskedTotal g s f else 0

noncomputable def reducedProb (g : Grammar S V) (s : S) (f : V→ℝ) (a : V) : ℝ := by
  classical
  exact if a∈active g ∧ allowed g s a then Real.exp (f a)/activeMaskedTotal g s f else 0

theorem legal_prob_exact (g : Grammar S V) (s : S) (f : V→ℝ) (a : V)
    (hs : Reachable g s) :
    reducedProb g s f a=conditionalProb g s f a := by
  classical
  unfold reducedProb conditionalProb
  rw [masked_denominator_exact g s f hs]
  by_cases ha : allowed g s a
  · simp [ha,every_legal_token_retained g s a hs ha]
  · simp [ha]

theorem full_vocab_normalization_counterexample :
    (Real.exp 0)/(Real.exp 0+Real.exp 0) ≠ (Real.exp 0)/(Real.exp 0) := by norm_num

end GrammarHead483
