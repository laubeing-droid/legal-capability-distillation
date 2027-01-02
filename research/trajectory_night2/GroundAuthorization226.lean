import Std
namespace GroundAuthorization226

inductive ConsentKind where
  | procedural
  | service
  | onlineHearing
deriving DecidableEq

structure Proceeding where
  jurisdiction : Nat
  forum : Nat
  matter : Nat
  remedy : Nat
  version : Nat
deriving DecidableEq

structure Consent where
  actor : Nat
  proceeding : Proceeding
  kind : ConsentKind
  validFrom : Nat
  validUntil : Nat
  authorized : Bool
deriving DecidableEq

def permits (actor time : Nat) (p : Proceeding) (kind : ConsentKind) (c : Consent) : Bool :=
  c.authorized && decide (c.actor = actor ∧ c.proceeding = p ∧ c.kind = kind ∧
    c.validFrom ≤ time ∧ time < c.validUntil)

def allowed (cs : List Consent) (actor time : Nat) (p : Proceeding) (kind : ConsentKind) : Bool :=
  cs.any (permits actor time p kind)

theorem gate_iff (cs : List Consent) (actor time : Nat) (p : Proceeding) (kind : ConsentKind) :
    allowed cs actor time p kind = true ↔
      ∃ c ∈ cs, c.authorized = true ∧ c.actor = actor ∧ c.proceeding = p ∧ c.kind = kind ∧
        c.validFrom ≤ time ∧ time < c.validUntil := by simp [allowed,permits,List.any_eq_true]

theorem service_does_not_authorize_hearing (actor time : Nat) (p : Proceeding) (c : Consent)
    (h : c.kind = .service) : permits actor time p .onlineHearing c = false := by simp [permits,h]

theorem another_version_not_authorized (actor time : Nat) (p : Proceeding) (kind : ConsentKind) (c : Consent)
    (h : c.proceeding.version ≠ p.version) : permits actor time p kind c = false := by
  cases hp : permits actor time p kind c
  · rfl
  · have e := (gate_iff [c] actor time p kind).mp (by simp [allowed,hp])
    obtain ⟨x,hx,_,_,he,_,_,_⟩ := e
    simp at hx; subst x
    exact False.elim (h (congrArg Proceeding.version he))

structure Ground where
  p : Proceeding
  issue : Nat
  reason : Nat
deriving DecidableEq

structure PriorRuling where
  ground : Ground
  final : Bool
  authorized : Bool
deriving DecidableEq

-- Version remains in the recorded ground, but does not by itself erase a
-- final ruling's effect: the applicable identity key is independently fixed.
def groundKey (g : Ground) :=
  (g.p.jurisdiction,g.p.forum,g.p.matter,g.p.remedy,g.issue,g.reason)

def repeatBar (prior : List PriorRuling) (g : Ground) : Bool :=
  prior.any (fun r => r.final && r.authorized && decide (groundKey r.ground = groundKey g))

theorem bar_iff (prior : List PriorRuling) (g : Ground) :
    repeatBar prior g = true ↔
      ∃ r ∈ prior, r.final = true ∧ r.authorized = true ∧ groundKey r.ground = groundKey g := by
  simp [repeatBar,List.any_eq_true,Bool.and_eq_true,and_assoc]

theorem different_reason_not_same_bar (r : PriorRuling) (g : Ground)
    (h : r.ground.reason ≠ g.reason) : repeatBar [r] g = false := by
  cases hp : repeatBar [r] g
  · rfl
  · obtain ⟨q,hq,_,_,e⟩ := (bar_iff [r] g).mp hp
    simp at hq; subst q
    have er : r.ground.reason = g.reason := by
      simpa [groundKey] using congrArg (fun k => k.2.2.2.2.2) e
    exact False.elim (h er)

inductive Outcome where | reduced | unchanged | increased
deriving DecidableEq

-- Rule-supplied legally eligible set, no outcome chosen by the appeal label.
def disposition (protest appeal : Bool) (unappealed appealed protested : List Outcome) : List Outcome :=
  if protest then protested else if appeal then appealed else unappealed

theorem protested_does_not_force_increase :
    Outcome.unchanged ∈ disposition true false [] [] [.unchanged,.increased] ∧
    Outcome.increased ∈ disposition true false [] [] [.unchanged,.increased] := by decide

theorem appellate_label_not_force_unchanged :
    Outcome.reduced ∈ disposition false true [] [.reduced,.unchanged] [] ∧
    Outcome.unchanged ∈ disposition false true [] [.reduced,.unchanged] [] := by decide

def exampleGround : Ground := ⟨⟨1,2,3,4,1⟩,5,6⟩

theorem version_only_does_not_erase_prior_ruling :
    repeatBar [⟨exampleGround,true,true⟩]
      {exampleGround with p := {exampleGround.p with version := 2}} = true := by decide

end GroundAuthorization226
