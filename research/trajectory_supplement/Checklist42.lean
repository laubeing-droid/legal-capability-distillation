import SignedPremiseQuestions

namespace Checklist42
open SignedPremiseQuestions

-- One legal observation per question. No access to facts at a leaf.
inductive Plan where
  | answer (v : Option Concl)
  | ask (f : Fact) (yes no : Plan)

def trace : Plan → Completion → List Fact
  | .answer _, _ => []
  | .ask f y n, w => f :: (if w f then trace y w else trace n w)

def response : Plan → Completion → Option Concl
  | .answer v, _ => v
  | .ask f y n, w => if w f then response y w else response n w

theorem replay (p : Plan) (w z : Completion)
    (same : ∀ f ∈ trace p w, w f = z f) :
    response p w = response p z := by
  induction p with
  | answer v => rfl
  | ask f y n iy ina =>
    have a := same f (by simp [trace])
    cases h : w f with
    | false =>
      have hz := a.symm.trans h
      simp only [response, h, hz, Bool.false_eq_true, if_false]
      exact ina (fun i hi => same i (by simp [trace, h, hi]))
    | true =>
      have hz := a.symm.trans h
      simp only [response, h, hz, if_true]
      exact iy (fun i hi => same i (by simp [trace, h, hi]))

-- A fact is necessary on this particular path if an allowed single change
-- would alter the rule decision. This also applies to adaptive ordering.
theorem required (p : Plan) (rules : List Rule) (w z : Completion) (k : Fact)
    (hw : response p w = decisionOf rules w)
    (hz : response p z = decisionOf rules z)
    (differs : decisionOf rules w ≠ decisionOf rules z)
    (agree : ∀ j, j ≠ k → w j = z j) : k ∈ trace p w := by
  apply Decidable.byContradiction
  intro missed
  have e := replay p w z (fun j hj =>
    agree j (fun eq => missed (eq ▸ hj)))
  exact differs (hw.symm.trans (e.trans hz))

def ruleFor (ks : List Fact) : Rule := ⟨ks, [], 1⟩
def complete : Completion := fun _ => true
def absent (k : Fact) : Completion := fun j => decide (j ≠ k)

theorem contrast (ks : List Fact) (k : Fact) (hk : k ∈ ks) :
    decisionOf [ruleFor ks] complete = some 1 ∧
    decisionOf [ruleFor ks] (absent k) = none := by
  have hp : fires (ruleFor ks) complete = true := by
    apply (fires_eq_true_iff _ _).mpr
    exact ⟨fun _ _ => rfl, by simp [ruleFor]⟩
  have hn : fires (ruleFor ks) (absent k) ≠ true := by
    intro h
    have f := ((fires_eq_true_iff _ _).mp h).1 k hk
    simp [absent] at f
  constructor
  · unfold decisionOf
    rw [evalRules_cons, hp, if_pos rfl, evalRules_nil]
    rfl
  · unfold decisionOf
    rw [evalRules_cons, if_neg hn, evalRules_nil]

theorem count_keys (ks xs : List Fact) (nd : ks.Nodup)
    (allIn : ∀ k ∈ ks, k ∈ xs) : ks.length ≤ xs.length := by
  induction ks generalizing xs with
  | nil => simp
  | cons k ks ih =>
    obtain ⟨fresh, tail⟩ := List.nodup_cons.mp nd
    have h := allIn k (by simp)
    have rest : ∀ j ∈ ks, j ∈ xs.erase k := by
      intro j hj
      have ne : j ≠ k := fun e => fresh (e ▸ hj)
      exact (List.mem_erase_of_ne ne).mpr (allIn j (by simp [hj]))
    have b := ih (xs.erase k) tail rest
    rw [List.length_erase_of_mem h] at b
    have pos : 0 < xs.length := by
      cases xs with
      | nil => cases h
      | cons _ _ => simp
    rw [List.length_cons]
    omega

-- Correctness is needed on only m+1 completions, not on an entire cube.
theorem lower (p : Plan) (ks : List Fact) (nd : ks.Nodup)
    (base : response p complete = decisionOf [ruleFor ks] complete)
    (each : ∀ k ∈ ks, response p (absent k) = decisionOf [ruleFor ks] (absent k)) :
    ks.length ≤ (trace p complete).length := by
  apply count_keys ks _ nd
  intro k hk
  obtain ⟨on, off⟩ := contrast ks k hk
  apply required p [ruleFor ks] complete (absent k) k base (each k hk)
  · rw [on, off]
    simp
  · intro j ne
    simp [complete, absent, ne]

def inspect : List Fact → Plan
  | [] => .answer (some 1)
  | k :: ks => .ask k (inspect ks) (.answer none)

theorem attained (ks : List Fact) :
    trace (inspect ks) complete = ks ∧
    ∀ w, response (inspect ks) w = decisionOf [ruleFor ks] w := by
  have yes : trace (inspect ks) complete = ks := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      change k :: trace (inspect ks) complete = k :: ks
      rw [ih]
  refine ⟨yes, ?_⟩
  clear yes
  intro w
  have exactRun : response (inspect ks) w = if bAll w ks then some 1 else none := by
    induction ks with
    | nil => rfl
    | cons k ks ih =>
      cases h : w k <;> simp [inspect, response, h, bAll, ih]
  rw [exactRun]
  have f : fires (ruleFor ks) w = bAll w ks := by simp [fires, ruleFor, bAll]
  unfold decisionOf
  rw [evalRules_cons, evalRules_nil, f]
  cases bAll w ks <;> rfl

end Checklist42
