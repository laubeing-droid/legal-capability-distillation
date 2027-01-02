import LegalWorld421
import ToolChoice

namespace ControlledClarify421
open SignedPremiseQuestions LegalWorld421

-- Frozen, externally supplied finite grammar. Symbols stand for actual approved
-- token IDs; no unrestricted natural language semantics or lexicon is asserted.
structure QuestionSpec where
  fact : Fact
  source : Nat
  aim : ToolChoice.Aim
  deriving DecidableEq

structure Clause where
  tokens : List Nat
  spec : QuestionSpec
  deriving DecidableEq

structure Catalog where
  grammar : List Clause
  sourceRules : List (Fact×Nat)
  cases : QuestionSpec → ToolChoice.Case

def matchesQuestion (g : Catalog) (tokens : List Nat) : List Clause :=
  g.grammar.filter (fun c=>decide (c.tokens=tokens))

-- Unknown token strings and genuinely ambiguous parses have no authorized spec.
def parse (g : Catalog) (tokens : List Nat) : Option QuestionSpec :=
  DecisionImage.point Clause.spec (matchesQuestion g tokens)

theorem parse_exact (g : Catalog) (tokens : List Nat) (s : QuestionSpec) :
  parse g tokens=some s ↔ (∃ e∈g.grammar,e.tokens=tokens) ∧
    ∀ e∈g.grammar,e.tokens=tokens→e.spec=s := by
  rw [parse,DecisionImage.singleton]
  constructor
  · rintro ⟨n,h⟩
    obtain ⟨e,em⟩:=List.exists_mem_of_ne_nil _ n
    have ef:=List.mem_filter.mp em
    refine ⟨⟨e,ef.1,of_decide_eq_true ef.2⟩,?_⟩
    intro e em et;exact h e (List.mem_filter.mpr ⟨em,decide_eq_true et⟩)
  · rintro ⟨⟨e,em,eq⟩,h⟩
    have m:e∈matchesQuestion g tokens:=List.mem_filter.mpr ⟨em,decide_eq_true eq⟩
    refine ⟨?_,?_⟩
    · intro e;rw [e] at m;cases m
    · intro e em
      have f:=List.mem_filter.mp em
      exact h e f.1 (of_decide_eq_true f.2)

theorem no_parse_unlisted (g : Catalog) (tokens : List Nat)
    (h:∀e∈g.grammar,e.tokens≠tokens) : parse g tokens=none := by
  cases e:parse g tokens with
  | none=>rfl
  | some s=>
    obtain ⟨c,cm,eq⟩:=(parse_exact g tokens s).mp e |>.1
    exact False.elim (h c cm eq)

theorem no_parse_ambiguous (g : Catalog) (tokens : List Nat) (a b : Clause)
    (ha:a∈g.grammar) (hb:b∈g.grammar) (ta:a.tokens=tokens) (tb:b.tokens=tokens)
    (h:a.spec≠b.spec) : parse g tokens=none := by
  cases e:parse g tokens with
  | none=>rfl
  | some s=>
    have both:=(parse_exact g tokens s).mp e |>.2
    exact False.elim (h ((both a ha ta).trans (both b hb tb).symm))

-- The old actual ToolChoice.select is used, not a parallel "permission" bit.
-- The exact question/fact/source relation is an independently supplied table.
def authorize (g : Catalog) (tokens : List Nat) : Option (QuestionSpec × ToolChoice.Proposal) := do
  let s ← parse g tokens
  if (s.fact,s.source) ∈ g.sourceRules then
    let (a,p) ← ToolChoice.select (g.cases s)
    if a=s.aim then some (s,p) else none
  else none

theorem authorize_exact (g : Catalog) (tokens : List Nat) (s : QuestionSpec) (p : ToolChoice.Proposal) :
  authorize g tokens=some (s,p) ↔
    parse g tokens=some s ∧ (s.fact,s.source)∈g.sourceRules ∧
    ToolChoice.select (g.cases s)=some (s.aim,p) := by
  unfold authorize
  cases ep:parse g tokens with
  | none=>simp
  | some t=>
    by_cases src:(t.fact,t.source)∈g.sourceRules
    · cases ec:ToolChoice.select (g.cases t) with
      | none=>simp [src,ec];grind
      | some ap=>
        obtain ⟨a,q⟩:=ap
        by_cases h:a=t.aim
        · simp [src,ec,h]
          grind
        · simp [src,ec,h]
          grind
    · simp [src]
      grind

theorem authorized_old_permissions (g : Catalog) (tokens : List Nat) (s : QuestionSpec) (p : ToolChoice.Proposal)
    (h:authorize g tokens=some (s,p)) :
    ToolChoice.Ready (g.cases s) ∧ s.aim∈(g.cases s).permits ∧
    p.tool=s.aim.tool ∧ (g.cases s).text[p.pos]?=some (ToolChoice.source s.aim p) := by
  obtain ⟨_,_,old⟩:=(authorize_exact g tokens s p).mp h
  have h1:=(ToolChoice.selected (g.cases s) s.aim p).mp old
  exact ⟨h1.1,h1.2.2.2.1,h1.2.2.2.2.1,h1.2.2.2.2.2.1⟩

theorem authorize_no_permission (g : Catalog) (tokens : List Nat)
    (h:∀s,parse g tokens=some s→(g.cases s).permits=[]) :
    authorize g tokens=none := by
  cases e:authorize g tokens with
  | none=>rfl
  | some x=>
    obtain ⟨s,p⟩:=x
    have a:=(authorize_exact g tokens s p).mp e
    have no:=ToolChoice.forbidden (g.cases s) (h s a.1)
    rw [a.2.2] at no;cases no

-- Feed only actually permitted grammar facts to the old minimum-checklist
-- solver. This reuses, and does not repeat, its minimum proof.
def enabledClauses (g : Catalog) : List Clause :=
  g.grammar.filter (fun e=>(authorize g e.tokens).isSome)
def queryable (g : Catalog) : List Fact :=
  (enabledClauses g).map (fun e=>e.spec.fact)

theorem queryable_exact (g : Catalog) (f : Fact) :
  f∈queryable g ↔ ∃ e∈g.grammar,e.spec.fact=f ∧ ∃p,authorize g e.tokens=some (e.spec,p) := by
  unfold queryable enabledClauses
  rw [List.mem_map]
  constructor
  · rintro ⟨e,em,eq⟩
    obtain ⟨m,ok⟩:=List.mem_filter.mp em
    obtain ⟨a,ha⟩:=Option.isSome_iff_exists.mp ok
    obtain ⟨s,p⟩:=a
    have a:=(authorize_exact g e.tokens s p).mp ha
    have same: e.spec=s:=(parse_exact g e.tokens s).mp a.1 |>.2 e m rfl
    exact ⟨e,m,eq,p,by rw [same];exact ha⟩
  · rintro ⟨e,m,eq,p,h⟩
    exact ⟨e,List.mem_filter.mpr ⟨m,Option.isSome_iff_exists.mpr ⟨_,h⟩⟩,eq⟩

def checklist (g : Catalog) (c : Domain) (ev : Evidence) : EvidenceMinimumChecklist.Result :=
  EvidenceMinimumChecklist.solve (queryable g) (c.legalIds.map c.completion) c.rules ev

theorem checklist_permitted_minimum (g : Catalog) (c : Domain) (ev : Evidence) (qs : List Fact)
    (h : checklist g c ev = .questions qs) :
    Valid (queryable g) (compatibleWithEvidence (c.legalIds.map c.completion) ev) c.rules qs ∧
    (∀ s,Valid (queryable g) (compatibleWithEvidence (c.legalIds.map c.completion) ev) c.rules s→qs.length≤s.length) ∧
    ∀f∈qs,∃e∈g.grammar,e.spec.fact=f ∧ ∃p,authorize g e.tokens=some (e.spec,p) := by
  have z:=EvidenceMinimumChecklist.solve_minimum _ _ _ _ _ h
  exact ⟨z.1,z.2,fun f fm=>(queryable_exact g f).mp (z.1.1.2 f fm)⟩

theorem no_permitted_clause (g : Catalog) (h:∀s,(g.cases s).permits=[]) :
    queryable g=[] := by
  unfold queryable enabledClauses
  have e : ∀ e∈g.grammar,(authorize g e.tokens).isSome=false:=by
    intro e em
    rw [authorize_no_permission g e.tokens (fun s _=>h s)]
    rfl
  have f : g.grammar.filter (fun e=>(authorize g e.tokens).isSome)=[]:=by
    apply List.eq_nil_iff_forall_not_mem.mpr
    intro x mx
    obtain ⟨m,v⟩:=List.mem_filter.mp mx
    rw [e x m] at v;cases v
  simp [f]

theorem no_permission_cannot_guess (g : Catalog) (c : Domain) (ev : Evidence)
    (h:∀s,(g.cases s).permits=[]) (a b : Nat)
    (ha:a∈compatibleIds c ev) (hb:b∈compatibleIds c ev) (diff:outcome c a≠outcome c b) :
    checklist g c ev=.impossible := by
  have eA:c.completion a∈compatibleWithEvidence (c.legalIds.map c.completion) ev:=by
    rw [←compatible_old_worlds]
    exact List.mem_map.mpr ⟨a,ha,rfl⟩
  have eB:c.completion b∈compatibleWithEvidence (c.legalIds.map c.completion) ev:=by
    rw [←compatible_old_worlds]
    exact List.mem_map.mpr ⟨b,hb,rfl⟩
  have nonempty:compatibleWithEvidence (c.legalIds.map c.completion) ev≠[]:=by
    intro em;rw [em] at eA;cases eA
  apply (EvidenceMinimumChecklist.solve_impossible_iff _ _ _ _).mpr
  refine ⟨nonempty,?_⟩
  intro qs v
  obtain ⟨f,fm,sep⟩:=v.2 (c.completion a) eA (c.completion b) eB diff
  have m:=v.1.2 f fm
  rw [no_permitted_clause g h] at m;cases m

end ControlledClarify421
