import Spine19

namespace GroupA19
open Spine19

/-! ## 1. Closed/Open Enumerations, Epistemic-Normative Tri-Separation & Total Pre/Post Contracts -/

/-- Fail-closed open-enumeration lift into three-valued legal judgment:
    only closed known tags evaluate to `established` or `notEstablished`; any `unknownExt`
    code maps strictly to `legallyUndetermined`, never silently collapsing to `false` or `0`. -/
def evalOpen19 {Closed : Type} (p : Closed → Bool) : OpenEnum Closed → TriJudgment19
  | .known tag => if p tag then .established else .notEstablished
  | .unknownExt _ => .legallyUndetermined

@[simp]
theorem evalOpen19_known_eq {Closed : Type} (p : Closed → Bool) (tag : Closed) :
    evalOpen19 p (.known tag) = (if p tag then .established else .notEstablished) := rfl

theorem evalOpen19_unknownExt_failClosed {Closed : Type} (p : Closed → Bool) (rawCode : Nat) :
    evalOpen19 p (.unknownExt rawCode) = .legallyUndetermined ∧
    evalOpen19 p (.unknownExt rawCode) ≠ .established ∧
    evalOpen19 p (.unknownExt rawCode) ≠ .notEstablished := by
  refine ⟨rfl, ?_, ?_⟩
  · intro h
    cases h
  · intro h
    cases h

/-- Explicit burden-of-proof and stage-closure rule separating three-valued epistemic
    `TriJudgment19` from procedural `Disposition` ("unproved paid != proved unpaid";
    procedural disposition requires stage closure plus an explicit burden rule). -/
structure BurdenRule19 where
  stageClosed            : Bool
  adverseOnUnprovedClaim : Bool
  deriving DecidableEq

def deriveDisposition19 (j : TriJudgment19) (b : BurdenRule19) : Option Bool :=
  match j with
  | .established => some true
  | .notEstablished => some false
  | .legallyUndetermined =>
    if b.stageClosed then some (!b.adverseOnUnprovedClaim) else none

theorem undetermined_not_false_before_closure (b : BurdenRule19)
    (hOpen : b.stageClosed = false) :
    deriveDisposition19 .legallyUndetermined b = none ∧
    deriveDisposition19 .notEstablished b = some false ∧
    deriveDisposition19 .legallyUndetermined b ≠ deriveDisposition19 .notEstablished b := by
  refine ⟨by simp [deriveDisposition19, hOpen], rfl, ?_⟩
  simp [deriveDisposition19, hOpen]

theorem disposition_from_undetermined_iff_stageClosed (b : BurdenRule19) :
    (∃ d : Bool, deriveDisposition19 .legallyUndetermined b = some d) ↔
      b.stageClosed = true := by
  unfold deriveDisposition19
  cases h : b.stageClosed with
  | false =>
    simp
  | true =>
    simp

/-- Total fail-closed pre/post contract upgrading partial `Contracts.Spec`:
    inputs satisfying `pre` must return `.inr y` satisfying `postOk x y`, while inputs
    violating `pre` must explicitly fail closed via `.inl e` satisfying `postRefuse x e`. -/
structure Contract19 (A B E : Type) where
  pre        : A → Prop
  postOk     : A → B → Prop
  postRefuse : A → E → Prop

def SatisfiesContract19 {A B E : Type} (c : Contract19 A B E) (fn : A → Sum E B) : Prop :=
  (∀ x : A, c.pre x → ∃ y : B, fn x = .inr y ∧ c.postOk x y) ∧
  (∀ x : A, ¬ c.pre x → ∃ e : E, fn x = .inl e ∧ c.postRefuse x e)

/-- Domain-preserving contract refinement: preserves the exact admissibility boundary
    `implSpec.pre x ↔ baseSpec.pre x` while strengthening both success and refusal postconditions. -/
def RefinesContract19 {A B E : Type} (implSpec baseSpec : Contract19 A B E) : Prop :=
  (∀ x : A, implSpec.pre x ↔ baseSpec.pre x) ∧
  (∀ x : A, ∀ y : B, baseSpec.pre x → implSpec.postOk x y → baseSpec.postOk x y) ∧
  (∀ x : A, ∀ e : E, ¬ baseSpec.pre x → implSpec.postRefuse x e → baseSpec.postRefuse x e)

def kleisliCompose19 {A B C E1 E2 : Type}
    (fn : A → Sum E1 B) (gn : B → Sum E2 C) (x : A) : Sum (Sum E1 E2) C :=
  match fn x with
  | .inl e1 => .inl (.inl e1)
  | .inr y =>
    match gn y with
    | .inl e2 => .inl (.inr e2)
    | .inr z => .inr z

def composedContract19 {A B C E1 E2 : Type}
    (c1 : Contract19 A B E1) (c2 : Contract19 B C E2) : Contract19 A C (Sum E1 E2) where
  pre := c1.pre
  postOk := fun x z => ∃ y : B, c1.postOk x y ∧ c2.pre y ∧ c2.postOk y z
  postRefuse := fun x err =>
    match err with
    | .inl e1 => c1.postRefuse x e1
    | .inr e2 => ∃ y : B, c1.postOk x y ∧ ¬ c2.pre y ∧ c2.postRefuse y e2

theorem contract19_failClosed_no_masquerade {A B E : Type}
    (c : Contract19 A B E) (fn : A → Sum E B)
    (hSat : SatisfiesContract19 c fn) (x : A) (hNotPre : ¬ c.pre x) :
    ∀ y : B, fn x ≠ .inr y := by
  obtain ⟨e, hfn, _⟩ := hSat.2 x hNotPre
  intro y hBad
  rw [hfn] at hBad
  cases hBad

/-- Contrast with partial `Contracts.Spec`: when `pre` fails (`x < 0`), partial
    `Contracts.Implements` allows returning an arbitrary fabricated positive number `999`,
    whereas `SatisfiesContract19` forbids any `.inr` business output on invalid input. -/
theorem partialSpec_allows_invalid_output_but_contract19_blocks :
    let partialSpec : Contracts.Spec Int Int := ⟨fun x => 0 ≤ x, fun _ y => y = 1⟩
    let totalSpec : Contract19 Int Int Nat :=
      ⟨fun x => 0 ≤ x, fun _ y => y = 1, fun _ err => err = 403⟩
    Contracts.Implements partialSpec (fun x => if 0 ≤ x then 1 else 999) ∧
    ¬ SatisfiesContract19 totalSpec (fun x => .inr (if 0 ≤ x then 1 else 999)) := by
  refine ⟨?_, ?_⟩
  · intro x hx
    change 0 ≤ x at hx; change (if 0 ≤ x then (1 : Int) else 999) = 1; rw [if_pos hx]
  · intro hSat
    have hNot : ¬ (0 ≤ (-1 : Int)) := by omega
    have hNo := contract19_failClosed_no_masquerade _ _ hSat (-1) hNot
    exact hNo 999 rfl

theorem kleisliCompose19_sound {A B C E1 E2 : Type}
    (c1 c1Impl : Contract19 A B E1) (c2 c2Impl : Contract19 B C E2)
    (fn : A → Sum E1 B) (gn : B → Sum E2 C)
    (hfn : SatisfiesContract19 c1Impl fn)
    (hgn : SatisfiesContract19 c2Impl gn)
    (r1 : RefinesContract19 c1Impl c1)
    (r2 : RefinesContract19 c2Impl c2)
    (bridge : ∀ x : A, ∀ y : B, c1.pre x → c1.postOk x y → c2.pre y) :
    SatisfiesContract19 (composedContract19 c1 c2) (kleisliCompose19 fn gn) ∧
    (∀ x : A, ¬ c1.pre x → ∃ e1 : E1, kleisliCompose19 fn gn x = .inl (.inl e1) ∧ c1.postRefuse x e1) := by
  have hShort : ∀ x : A, ¬ c1.pre x →
      ∃ e1 : E1, kleisliCompose19 fn gn x = .inl (.inl e1) ∧ c1.postRefuse x e1 := by
    intro x hNotPre1
    have hNotImpl1 : ¬ c1Impl.pre x := fun h => hNotPre1 ((r1.1 x).mp h)
    obtain ⟨e1, hfe1, hRefImpl1⟩ := hfn.2 x hNotImpl1
    refine ⟨e1, ?_, r1.2.2 x e1 hNotPre1 hRefImpl1⟩
    unfold kleisliCompose19
    rw [hfe1]
  refine ⟨⟨?_, ?_⟩, hShort⟩
  · intro x hPre1
    have hPreImpl1 : c1Impl.pre x := (r1.1 x).mpr hPre1
    obtain ⟨y, hfy, hOkImpl1⟩ := hfn.1 x hPreImpl1
    have hOk1 : c1.postOk x y := r1.2.1 x y hPre1 hOkImpl1
    have hPre2 : c2.pre y := bridge x y hPre1 hOk1
    have hPreImpl2 : c2Impl.pre y := (r2.1 y).mpr hPre2
    obtain ⟨z, hgz, hOkImpl2⟩ := hgn.1 y hPreImpl2
    have hOk2 : c2.postOk y z := r2.2.1 y z hPre2 hOkImpl2
    refine ⟨z, ?_, ⟨y, hOk1, hPre2, hOk2⟩⟩
    unfold kleisliCompose19
    rw [hfy]; dsimp only; rw [hgz]
  · intro x hNotPre1
    obtain ⟨e1, hComp, hRef1⟩ := hShort x hNotPre1
    exact ⟨.inl e1, hComp, hRef1⟩

/-! ## 2. Basic Legal Objects & Three Epistemic-Normative Breakpoints (`Reality -> Info -> Identification -> Determination`) -/

/-- Total evidence lookup by `evId` without relying on external library lemma names. -/
def findEvById19 (eid : Nat) : List EvidenceItem19 → Option EvidenceItem19
  | [] => none
  | e :: rest => if e.evId = eid then some e else findEvById19 eid rest

private theorem findEvById19_some_mem {eid : Nat} {ledger : List EvidenceItem19}
    {e : EvidenceItem19} (h : findEvById19 eid ledger = some e) :
    e ∈ ledger ∧ e.evId = eid := by
  induction ledger with
  | nil =>
    cases h
  | cons hd tl ih =>
    unfold findEvById19 at h
    by_cases heq : hd.evId = eid
    · rw [if_pos heq] at h
      have h1 : hd = e := Option.some.inj h
      subst h1
      exact ⟨List.mem_cons.mpr (Or.inl rfl), heq⟩
    · rw [if_neg heq] at h
      obtain ⟨hmem, hid⟩ := ih h
      exact ⟨List.mem_cons.mpr (Or.inr hmem), hid⟩

private theorem decide_false_of_not19 {p : Prop} [Decidable p] (h : ¬ p) :
    decide p = false :=
  Bool.eq_false_iff.mpr (fun ht => h (of_decide_eq_true ht))

/-- Local citability gate: enforces frozen matter-version stamp, knowledge-cutoff visibility,
    non-revocation, and separation of custody/transfer manifests (`transferOnlyIds`) from
    citable evidence ("mere transfer receipt does not confer citation admissibility"). -/
def locallyCitable19 (expectedStamp : Panel.Stamp)
    (revokedIds transferOnlyIds : List Nat) (cutoffTime : Int)
    (e : EvidenceItem19) : Bool :=
  decide (e.validStamp = expectedStamp) &&
  decide (e.eventTime ≤ cutoffTime) &&
  !decide (e.evId ∈ revokedIds) &&
  !decide (e.evId ∈ transferOnlyIds)

/-- Recursive ancestor-provenance validity over single-derivation parent links. -/
def ancestorValidAux19 (ledger : List EvidenceItem19) (expectedStamp : Panel.Stamp)
    (revokedIds transferOnlyIds : List Nat) (cutoffTime : Int) :
    Nat → EvidenceItem19 → Bool
  | 0, _ => false
  | fuel + 1, e =>
    locallyCitable19 expectedStamp revokedIds transferOnlyIds cutoffTime e &&
    match e.parentId with
    | none => true
    | some pid =>
      match findEvById19 pid ledger with
      | none => false
      | some parentEv =>
        ancestorValidAux19 ledger expectedStamp revokedIds transferOnlyIds cutoffTime fuel parentEv

/-- Support ancestor ID chain of an evidence item up to `fuel` steps. -/
def chainIdsAux19 (ledger : List EvidenceItem19) : Nat → EvidenceItem19 → List Nat
  | 0, e => [e.evId]
  | fuel + 1, e =>
    e.evId ::
    match e.parentId with
    | none => []
    | some pid =>
      match findEvById19 pid ledger with
      | none => [pid]
      | some parentEv => chainIdsAux19 ledger fuel parentEv

/-- Custody/transfer vs citation separation theorem: any evidence item whose status is
    transfer-only (`e.evId ∈ transferOnlyIds`) has `ancestorValidAux19 = false` at every
    derivation depth and is excluded by `filterValidEvs19` (transfer receipt never confers
    citation admissibility). -/
theorem transferred_custody_not_citable19 (ledger : List EvidenceItem19)
    (expectedStamp : Panel.Stamp) (revokedIds transferOnlyIds : List Nat)
    (cutoffTime : Int) (fuel : Nat) (e : EvidenceItem19)
    (hTransferOnly : e.evId ∈ transferOnlyIds) :
    ancestorValidAux19 ledger expectedStamp revokedIds transferOnlyIds cutoffTime fuel e = false := by
  cases fuel with
  | zero => rfl
  | succ f =>
    unfold ancestorValidAux19 locallyCitable19
    have hDec : decide (e.evId ∈ transferOnlyIds) = true := decide_eq_true_eq.mpr hTransferOnly
    rw [hDec]
    simp

/-- Cascading ancestor revocation: revoking parent `pid` invalidates any derived child `e`
    whose derivation depends on `e.parentId = some pid`. -/
theorem revoked_parent_invalidates_child19 (ledger : List EvidenceItem19)
    (expectedStamp : Panel.Stamp) (revokedIds transferOnlyIds : List Nat)
    (cutoffTime : Int) (fuel : Nat) (e : EvidenceItem19) (pid : Nat)
    (hParent : e.parentId = some pid) (hRevoked : pid ∈ revokedIds) :
    ancestorValidAux19 ledger expectedStamp revokedIds transferOnlyIds cutoffTime fuel e = false := by
  cases fuel with
  | zero => rfl
  | succ f =>
    unfold ancestorValidAux19
    rw [hParent]; dsimp only
    cases hFind : findEvById19 pid ledger with
    | none =>
      dsimp only; cases locallyCitable19 expectedStamp revokedIds transferOnlyIds cutoffTime e <;> rfl
    | some parentEv =>
      dsimp only; obtain ⟨_, hPidEq⟩ := findEvById19_some_mem hFind
      cases f with
      | zero =>
        dsimp only [ancestorValidAux19]; cases locallyCitable19 expectedStamp revokedIds transferOnlyIds cutoffTime e <;> rfl
      | succ _ =>
        have hParFalse : locallyCitable19 expectedStamp revokedIds transferOnlyIds cutoffTime parentEv = false := by
          unfold locallyCitable19
          rw [hPidEq]
          have hDec : decide (pid ∈ revokedIds) = true := decide_eq_true_eq.mpr hRevoked
          rw [hDec]
          simp
        unfold ancestorValidAux19; rw [hParFalse]; cases locallyCitable19 expectedStamp revokedIds transferOnlyIds cutoffTime e <;> rfl

/-- Independent-path survival theorem:
    if an independent evidence path `e` does not include excluded node `badId` in its
    ancestor support chain, revoking `badId` leaves `e`'s citation validity unchanged. -/
theorem independent_path_survives_exclusion19 (ledger : List EvidenceItem19)
    (expectedStamp : Panel.Stamp) (revokedIds transferOnlyIds : List Nat)
    (cutoffTime : Int) (badId : Nat) :
    ∀ (fuel : Nat) (e : EvidenceItem19),
      badId ∉ chainIdsAux19 ledger fuel e →
      ancestorValidAux19 ledger expectedStamp (badId :: revokedIds) transferOnlyIds cutoffTime fuel e =
        ancestorValidAux19 ledger expectedStamp revokedIds transferOnlyIds cutoffTime fuel e := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _
    rfl
  | succ f ih =>
    intro e hDisj
    have hNeHead : badId ≠ e.evId := by
      intro hEq
      apply hDisj
      unfold chainIdsAux19
      rw [hEq]
      exact List.mem_cons.mpr (Or.inl rfl)
    have hMemEq : decide (e.evId ∈ badId :: revokedIds) = decide (e.evId ∈ revokedIds) := by
      by_cases hm : e.evId ∈ revokedIds
      · have hm' : e.evId ∈ badId :: revokedIds := List.mem_cons.mpr (Or.inr hm)
        rw [decide_eq_true_eq.mpr hm', decide_eq_true_eq.mpr hm]
      · have hm' : e.evId ∉ badId :: revokedIds := by
          intro hc
          rcases List.mem_cons.mp hc with h1 | h2
          · exact hNeHead h1.symm
          · exact hm h2
        rw [decide_false_of_not19 hm', decide_false_of_not19 hm]
    have hLocEq :
        locallyCitable19 expectedStamp (badId :: revokedIds) transferOnlyIds cutoffTime e =
          locallyCitable19 expectedStamp revokedIds transferOnlyIds cutoffTime e := by
      unfold locallyCitable19
      rw [hMemEq]
    unfold ancestorValidAux19
    rw [hLocEq]
    cases hp : e.parentId with
    | none =>
      rfl
    | some pid =>
      dsimp only; cases hFind : findEvById19 pid ledger with
      | none =>
        rfl
      | some parentEv =>
        have hSub : badId ∉ chainIdsAux19 ledger f parentEv := by
          intro hIn
          apply hDisj
          unfold chainIdsAux19
          rw [hp]; dsimp only; rw [hFind]; dsimp only
          exact List.mem_cons.mpr (Or.inr hIn)
        dsimp only; rw [ih parentEv hSub]

/-- Observational bundle entering Breakpoint 2 (`Information -> Identification`). -/
structure RawObservation19 (f : Origin.Image) where
  pkt             : Clocked.Input f
  schema          : Meaning.Schema
  windowK         : Nat
  stageTag        : OpenEnum Nat
  caseTime        : Int
  knowledgeCutoff : Int
  expectedStamp   : Panel.Stamp
  rawEvidence     : List EvidenceItem19
  rawClaims       : List ClaimDebt19

/-- Output of Breakpoint 2 (`identify19`): candidate feature record + full multi-evidence
    list + unacknowledged receipts + open-enum extension codes, with zero silent dropping,
    zero content-based deduplication, and zero normative determination authority. -/
structure IdentifiedView19 where
  record           : Meaning.Record
  stageTag         : OpenEnum Nat
  retainedEvidence : List EvidenceItem19
  unackReceipts    : List (Nat × Int)
  openUnknownCodes : List Nat
  deriving DecidableEq

def identify19 {f : Origin.Image} (obs : RawObservation19 f) : IdentifiedView19 :=
  { record           := Meaning.project obs.windowK obs.schema obs.pkt.val
    stageTag         := obs.stageTag
    retainedEvidence := obs.rawEvidence
    unackReceipts    :=
      (obs.rawEvidence.filter (fun e => !e.acknowledged)).map (fun e => (e.evId, e.claimVal))
    openUnknownCodes :=
      match obs.stageTag with
      | .known _ => []
      | .unknownExt code => [code] }

theorem identify19_preserves_all_evidence_and_openTags {f : Origin.Image}
    (obs : RawObservation19 f) :
    (identify19 obs).retainedEvidence = obs.rawEvidence ∧
    (identify19 obs).retainedEvidence.length = obs.rawEvidence.length ∧
    (∀ e ∈ obs.rawEvidence, e.acknowledged = false →
      (e.evId, e.claimVal) ∈ (identify19 obs).unackReceipts) ∧
    (∀ code : Nat, obs.stageTag = .unknownExt code →
      (identify19 obs).openUnknownCodes = [code]) := by
  refine ⟨rfl, rfl, ?_, ?_⟩
  · intro e hMem hUnack
    unfold identify19
    dsimp only
    apply List.mem_map.mpr
    refine ⟨e, List.mem_filter.mpr ⟨hMem, ?_⟩, rfl⟩
    rw [hUnack]
    rfl
  · intro code hStage
    unfold identify19
    simp [hStage]

/-- Admissible, acknowledged, ancestor-valid evidence filter applied strictly BEFORE
    authority-rank comparison (`[Filter_ValidTime, Rank] != 0`). -/
def filterValidEvs19 (ledger : List EvidenceItem19) (expectedStamp : Panel.Stamp)
    (revokedIds transferOnlyIds : List Nat) (cutoffTime : Int) : List EvidenceItem19 :=
  ledger.filter (fun e =>
    e.acknowledged &&
    ancestorValidAux19 ledger expectedStamp revokedIds transferOnlyIds cutoffTime ledger.length e)

def hasKeyEv19 (k : Nat) : List EvidenceItem19 → Bool
  | [] => false
  | e :: rest => if e.claimKey = k then true else hasKeyEv19 k rest

def missingReqKeys19 (admEvs : List EvidenceItem19) : List Nat → List Nat
  | [] => []
  | k :: ks =>
    if hasKeyEv19 k admEvs then missingReqKeys19 admEvs ks
    else k :: missingReqKeys19 admEvs ks

/-- Polarity/value-symmetric strict statutory authority dominance on `claimKey = k`:
    `eStar` must address `k` and have strictly higher `authRank` than EVERY admissible
    valid opposing evidence item `eOpp` asserting `eOpp.claimVal != eStar.claimVal`. -/
def strictlyDominatesKey19 (admEvs : List EvidenceItem19) (k : Nat) (eStar : EvidenceItem19) : Bool :=
  decide (eStar.claimKey = k) &&
  admEvs.all (fun eOpp =>
    decide (eOpp.claimKey ≠ k ∨ eOpp.claimVal = eStar.claimVal ∨ eOpp.authRank < eStar.authRank))

def findDominatingEv19 (admEvs : List EvidenceItem19) (k : Nat) :
    List EvidenceItem19 → Option EvidenceItem19
  | [] => none
  | e :: rest =>
    if strictlyDominatesKey19 admEvs k e then some e
    else findDominatingEv19 admEvs k rest

def findSecondDiffEv19 (k : Nat) (v1 : Int) : List EvidenceItem19 → Option EvidenceItem19
  | [] => none
  | e2 :: tl =>
    if e2.claimKey = k ∧ e2.claimVal ≠ v1 then some e2
    else findSecondDiffEv19 k v1 tl

def findFirstConflictPair19 (k : Nat) : List EvidenceItem19 → Nat × Nat
  | [] => (0, 0)
  | e1 :: rest =>
    if e1.claimKey = k then
      match findSecondDiffEv19 k e1.claimVal rest with
      | some e2 => (e1.evId, e2.evId)
      | none => (e1.evId, e1.evId)
    else findFirstConflictPair19 k rest

def resolveKeys19 (admEvs : List EvidenceItem19) :
    List Nat → Sum (Nat × Nat × Nat) (List (Nat × Int))
  | [] => .inr []
  | k :: ks =>
    match findDominatingEv19 admEvs k admEvs with
    | none =>
      let pair := findFirstConflictPair19 k admEvs
      .inl (k, pair.1, pair.2)
    | some eStar =>
      match resolveKeys19 admEvs ks with
      | .inl err => .inl err
      | .inr tailFacts => .inr ((k, eStar.claimVal) :: tailFacts)

/-- Enforces non-offsetting multi-claim separation (`distinctNoOffset = true`) while
    preserving acknowledged and unacknowledged receipts untouched on each debt line. -/
def normalizeClaims19 (claims : List ClaimDebt19) : List ClaimDebt19 :=
  claims.map (fun c => { c with distinctNoOffset := true })

/-- Normative determination map `determine19` (Breakpoint 3 `Identification -> Determination`):
    1. Fails closed on open-enum `unknownExt` stage codes (`.openExtensionHold`);
    2. Enforces statutory effective interval `[effFrom, effTo]` (`.temporalInapplicable`);
    3. Filters by acknowledgement + ancestor provenance + stamp + cutoff before ranking;
    4. Enforces mandatory `reqKeys` completeness (`.missingRequired`);
    5. Requires strict authority dominance over all opposing valid values (`.conflictUnresolved`);
    6. Evaluates multi-claim debt lines without cross-debt offsetting (`.determined`). -/
def determine19 (idView : IdentifiedView19) (rule : StatuteRule19)
    (caseTime knowledgeCutoff : Int) (expectedStamp : Panel.Stamp)
    (revokedIds transferOnlyIds : List Nat) (rawClaims : List ClaimDebt19) :
    DetStatus19 :=
  match idView.stageTag with
  | .unknownExt rawCode => .openExtensionHold rawCode
  | .known _ =>
    if !rule.temporallyApplicable caseTime then
      .temporalInapplicable caseTime rule.effFrom
    else
      let admEvs := filterValidEvs19 idView.retainedEvidence expectedStamp
        revokedIds transferOnlyIds knowledgeCutoff
      match missingReqKeys19 admEvs rule.reqKeys with
      | m :: ms => .missingRequired (m :: ms)
      | [] =>
        match resolveKeys19 admEvs rule.reqKeys with
        | .inl err => .conflictUnresolved err.1 err.2.1 err.2.2
        | .inr facts => .determined facts (normalizeClaims19 rawClaims)

theorem determine19_openExt_holds (idView : IdentifiedView19) (rule : StatuteRule19)
    (caseTime knowledgeCutoff : Int) (expectedStamp : Panel.Stamp)
    (revokedIds transferOnlyIds : List Nat) (rawClaims : List ClaimDebt19)
    (rawCode : Nat) (hStage : idView.stageTag = .unknownExt rawCode) :
    determine19 idView rule caseTime knowledgeCutoff expectedStamp
      revokedIds transferOnlyIds rawClaims = .openExtensionHold rawCode := by
  unfold determine19
  rw [hStage]

/-- Intertemporal non-retroactivity theorem:
    a historical fact (`caseTime < rule.effFrom`) or post-expiry fact (`rule.effTo < caseTime`)
    never retroactively or extra-temporally triggers `.determined`. -/
theorem determine19_temporal_non_retroactivity (idView : IdentifiedView19)
    (rule : StatuteRule19) (caseTime knowledgeCutoff : Int) (expectedStamp : Panel.Stamp)
    (revokedIds transferOnlyIds : List Nat) (rawClaims : List ClaimDebt19)
    (hOut : caseTime < rule.effFrom ∨ rule.effTo < caseTime) :
    (∀ stg : Nat, idView.stageTag = .known stg →
      determine19 idView rule caseTime knowledgeCutoff expectedStamp
        revokedIds transferOnlyIds rawClaims = .temporalInapplicable caseTime rule.effFrom) ∧
    (∀ facts claims,
      determine19 idView rule caseTime knowledgeCutoff expectedStamp
        revokedIds transferOnlyIds rawClaims ≠ .determined facts claims) := by
  have hAppFalse : rule.temporallyApplicable caseTime = false := by
    unfold StatuteRule19.temporallyApplicable
    apply decide_false_of_not19
    intro hIn
    rcases hOut with h1 | h2 <;> omega
  refine ⟨?_, ?_⟩
  · intro stg hStage
    unfold determine19
    rw [hStage, hAppFalse]
    rfl
  · intro facts claims
    unfold determine19
    cases idView.stageTag with
    | unknownExt _ =>
      intro h
      cases h
    | known _ =>
      rw [hAppFalse]
      intro h
      cases h

private theorem hasKeyEv19_false_of_forall_ne (k : Nat) (evs : List EvidenceItem19)
    (hNo : ∀ e ∈ evs, e.claimKey ≠ k) :
    hasKeyEv19 k evs = false := by
  induction evs with
  | nil => rfl
  | cons hd tl ih =>
    unfold hasKeyEv19
    have h1 : hd.claimKey ≠ k := hNo hd (List.mem_cons.mpr (Or.inl rfl))
    rw [if_neg h1]
    exact ih (fun e hm => hNo e (List.mem_cons.mpr (Or.inr hm)))

private theorem mem_missingReqKeys19_of_hasKey_false {admEvs : List EvidenceItem19}
    {k : Nat} {reqKeys : List Nat}
    (hReq : k ∈ reqKeys) (hFalse : hasKeyEv19 k admEvs = false) :
    k ∈ missingReqKeys19 admEvs reqKeys := by
  induction reqKeys with
  | nil =>
    cases hReq
  | cons hd tl ih =>
    unfold missingReqKeys19
    rcases List.mem_cons.mp hReq with rfl | hTail
    · rw [hFalse]
      simp
    · split
      · exact ih hTail
      · exact List.mem_cons.mpr (Or.inr (ih hTail))

/-- Unobserved mandatory key theorem: if any required key `k ∈ rule.reqKeys` lacks
    admissible ancestor-valid acknowledged evidence, `determine19` never outputs `.determined`
    and (under known stage & applicable statute) outputs non-empty `.missingRequired`. -/
theorem unobserved_requires_missingHold (idView : IdentifiedView19)
    (rule : StatuteRule19) (caseTime knowledgeCutoff : Int) (expectedStamp : Panel.Stamp)
    (revokedIds transferOnlyIds : List Nat) (rawClaims : List ClaimDebt19)
    (k : Nat) (hReq : k ∈ rule.reqKeys)
    (hUnobs : ∀ e ∈ filterValidEvs19 idView.retainedEvidence expectedStamp
      revokedIds transferOnlyIds knowledgeCutoff, e.claimKey ≠ k) :
    (∀ facts claims,
      determine19 idView rule caseTime knowledgeCutoff expectedStamp
        revokedIds transferOnlyIds rawClaims ≠ .determined facts claims) ∧
    (∀ stg : Nat, idView.stageTag = .known stg →
      rule.temporallyApplicable caseTime = true →
      ∃ ms : List Nat, ms ≠ [] ∧ k ∈ ms ∧
        determine19 idView rule caseTime knowledgeCutoff expectedStamp
          revokedIds transferOnlyIds rawClaims = .missingRequired ms) := by
  let admEvs := filterValidEvs19 idView.retainedEvidence expectedStamp
    revokedIds transferOnlyIds knowledgeCutoff
  have hFalse : hasKeyEv19 k admEvs = false := hasKeyEv19_false_of_forall_ne k admEvs hUnobs
  have hMemMiss : k ∈ missingReqKeys19 admEvs rule.reqKeys :=
    mem_missingReqKeys19_of_hasKey_false hReq hFalse
  refine ⟨?_, ?_⟩
  · intro facts claims
    unfold determine19
    cases idView.stageTag with
    | unknownExt _ =>
      intro h; cases h
    | known _ =>
      cases rule.temporallyApplicable caseTime with
      | false =>
        intro h; cases h
      | true =>
        dsimp only
        cases hMiss : missingReqKeys19 admEvs rule.reqKeys with
        | nil =>
          change k ∈ missingReqKeys19 admEvs rule.reqKeys at hMemMiss
          rw [hMiss] at hMemMiss
          cases hMemMiss
        | cons m ms =>
          intro h; cases h
  · intro stg hStage hTime
    unfold determine19
    rw [hStage, hTime]
    dsimp only
    cases hMiss : missingReqKeys19 admEvs rule.reqKeys with
    | nil =>
      change k ∈ missingReqKeys19 admEvs rule.reqKeys at hMemMiss
      rw [hMiss] at hMemMiss
      cases hMemMiss
    | cons m ms =>
      refine ⟨m :: ms, ?_, ?_, rfl⟩
      · intro hNil
        cases hNil
      · change k ∈ missingReqKeys19 admEvs rule.reqKeys at hMemMiss
        rw [hMiss] at hMemMiss
        exact hMemMiss

/-- Information-theoretic minimax bound & zero-wrong-determination `↔` theorem on
    unobserved legal facts: when worlds `w1, w2` share identical observations
    `obs w1 = obs w2` yet have opposite unobserved truth `truth w1 = true, truth w2 = false`,
    every binary decision rule suffers weighted wrong-determination loss `≥ min wt1 wt2 * lWrong`,
    and a 3-way rule (`some true | some false | none` for `missingHold`) achieves zero wrong
    determination across `{w1, w2}` **if and only if** it outputs `none` (`missingHold`). -/
theorem unobserved_minimax_and_abstention_iff {World Obs Z : Type}
    (obs : World → Obs) (truth : World → Bool) (w1 w2 : World)
    (hSameObs : obs w1 = obs w2) (hT1 : truth w1 = true) (hT2 : truth w2 = false)
    (wt1 wt2 lWrong : Nat) (phi : Obs → Z) :
    (∀ dec2 : Z → Bool,
      min wt1 wt2 * lWrong ≤
        wt1 * (if dec2 (phi (obs w1)) = truth w1 then 0 else lWrong) +
        wt2 * (if dec2 (phi (obs w2)) = truth w2 then 0 else lWrong)) ∧
    (∀ dec3 : Z → Option Bool,
      (dec3 (phi (obs w1)) ≠ some false ∧ dec3 (phi (obs w2)) ≠ some true) ↔
        dec3 (phi (obs w1)) = none) := by
  refine ⟨?_, ?_⟩
  · intro dec2
    rw [hSameObs, hT1, hT2]
    cases dec2 (phi (obs w2)) with
    | false =>
      have hRhs :
          wt1 * (if false = true then 0 else lWrong) +
            wt2 * (if false = false then 0 else lWrong) = wt1 * lWrong := by simp
      rw [hRhs]
      by_cases hle : wt1 ≤ wt2
      · have hm : min wt1 wt2 = wt1 := by omega
        rw [hm]
        exact Nat.le_refl _
      · have hm : min wt1 wt2 = wt2 := by omega
        rw [hm]
        exact Nat.mul_le_mul_right lWrong (by omega)
    | true =>
      have hRhs :
          wt1 * (if true = true then 0 else lWrong) +
            wt2 * (if true = false then 0 else lWrong) = wt2 * lWrong := by simp
      rw [hRhs]
      by_cases hle : wt1 ≤ wt2
      · have hm : min wt1 wt2 = wt1 := by omega
        rw [hm]
        exact Nat.mul_le_mul_right lWrong hle
      · have hm : min wt1 wt2 = wt2 := by omega
        rw [hm]
        exact Nat.le_refl _
  · intro dec3
    rw [hSameObs]
    cases dec3 (phi (obs w2)) with
    | none =>
      simp
    | some b =>
      cases b <;> simp

private theorem findDominatingEv19_some_spec (admEvs : List EvidenceItem19) (k : Nat) :
    ∀ (pool : List EvidenceItem19) {eStar : EvidenceItem19},
      findDominatingEv19 admEvs k pool = some eStar →
      eStar ∈ pool ∧ strictlyDominatesKey19 admEvs k eStar = true := by
  intro pool
  induction pool with
  | nil =>
    intro _ h
    cases h
  | cons hd tl ih =>
    intro eStar h
    unfold findDominatingEv19 at h
    by_cases hDom : strictlyDominatesKey19 admEvs k hd = true
    · rw [if_pos hDom] at h
      have heq : hd = eStar := Option.some.inj h
      subst heq
      exact ⟨List.mem_cons.mpr (Or.inl rfl), hDom⟩
    · rw [if_neg hDom] at h
      obtain ⟨hm, hd'⟩ := ih h
      exact ⟨List.mem_cons.mpr (Or.inr hm), hd'⟩

private theorem findDominatingEv19_none_of_forall_false (admEvs : List EvidenceItem19) (k : Nat) :
    ∀ (pool : List EvidenceItem19),
      (∀ e ∈ pool, strictlyDominatesKey19 admEvs k e = false) →
      findDominatingEv19 admEvs k pool = none := by
  intro pool
  induction pool with
  | nil =>
    intro _
    rfl
  | cons hd tl ih =>
    intro hAll
    unfold findDominatingEv19
    have hHd : strictlyDominatesKey19 admEvs k hd = false :=
      hAll hd (List.mem_cons.mpr (Or.inl rfl))
    rw [hHd]
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact ih (fun e hm => hAll e (List.mem_cons.mpr (Or.inr hm)))

/-- Uniqueness of determined value under strict authority partial-order dominance:
    two admissible evidence items cannot strictly dominate each other on distinct values. -/
theorem strictlyDominatesKey19_unique_val (admEvs : List EvidenceItem19) (k : Nat)
    (e1 e2 : EvidenceItem19) (hMem1 : e1 ∈ admEvs) (hMem2 : e2 ∈ admEvs)
    (hDom1 : strictlyDominatesKey19 admEvs k e1 = true)
    (hDom2 : strictlyDominatesKey19 admEvs k e2 = true) :
    e1.claimVal = e2.claimVal := by
  simp only [strictlyDominatesKey19, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hDom1 hDom2
  have h1 := hDom1.2 e2 hMem2
  have h2 := hDom2.2 e1 hMem1
  rcases h1 with hk2 | hEq1 | hLt1
  · exact False.elim (hk2 hDom2.1)
  · exact hEq1.symm
  · rcases h2 with hk1 | hEq2 | hLt2
    · exact False.elim (hk1 hDom1.1)
    · exact hEq2
    · omega

private theorem resolveKeys19_inr_spec (admEvs : List EvidenceItem19) :
    ∀ (reqKeys : List Nat) {facts : List (Nat × Int)},
      resolveKeys19 admEvs reqKeys = .inr facts →
      ∀ k ∈ reqKeys, ∃ eStar ∈ admEvs,
        (k, eStar.claimVal) ∈ facts ∧
        strictlyDominatesKey19 admEvs k eStar = true := by
  intro reqKeys
  induction reqKeys with
  | nil =>
    intro _ _ k hk
    cases hk
  | cons hd tl ih =>
    intro facts hRes k hk
    unfold resolveKeys19 at hRes
    cases hFind : findDominatingEv19 admEvs hd admEvs with
    | none =>
      rw [hFind] at hRes
      cases hRes
    | some eStar =>
      rw [hFind] at hRes
      cases hTail : resolveKeys19 admEvs tl with
      | inl err =>
        rw [hTail] at hRes
        cases hRes
      | inr tailFacts =>
        rw [hTail] at hRes
        have hFactsEq : (hd, eStar.claimVal) :: tailFacts = facts := by
          cases hRes
          rfl
        subst hFactsEq
        rcases List.mem_cons.mp hk with rfl | hInTl
        · obtain ⟨hMemStar, hDomStar⟩ := findDominatingEv19_some_spec admEvs k admEvs hFind
          exact ⟨eStar, hMemStar, List.mem_cons.mpr (Or.inl rfl), hDomStar⟩
        · obtain ⟨e2, hMem2, hFact2, hDom2⟩ := ih hTail k hInTl
          exact ⟨e2, hMem2, List.mem_cons.mpr (Or.inr hFact2), hDom2⟩

/-- Full normative soundness theorem for `determine19`:
    `.determined facts claims` entails known closed stage, temporal statute applicability,
    ancestor-valid acknowledged dominating evidence for every required key, and
    non-offsetting multi-claim preservation. -/
theorem determine19_soundness (idView : IdentifiedView19) (rule : StatuteRule19)
    (caseTime knowledgeCutoff : Int) (expectedStamp : Panel.Stamp)
    (revokedIds transferOnlyIds : List Nat) (rawClaims : List ClaimDebt19)
    (facts : List (Nat × Int)) (claims : List ClaimDebt19)
    (hDet : determine19 idView rule caseTime knowledgeCutoff expectedStamp
      revokedIds transferOnlyIds rawClaims = .determined facts claims) :
    (∃ stg : Nat, idView.stageTag = .known stg) ∧
    (rule.effFrom ≤ caseTime ∧ caseTime ≤ rule.effTo) ∧
    (∀ c ∈ claims, c.distinctNoOffset = true) ∧
    (∀ k ∈ rule.reqKeys, ∃ eStar ∈ filterValidEvs19 idView.retainedEvidence expectedStamp
        revokedIds transferOnlyIds knowledgeCutoff,
      (k, eStar.claimVal) ∈ facts ∧
      eStar.claimKey = k ∧
      eStar.acknowledged = true ∧
      ancestorValidAux19 idView.retainedEvidence expectedStamp revokedIds transferOnlyIds
        knowledgeCutoff idView.retainedEvidence.length eStar = true ∧
      ∀ eOpp ∈ filterValidEvs19 idView.retainedEvidence expectedStamp
          revokedIds transferOnlyIds knowledgeCutoff,
        eOpp.claimKey = k → eOpp.claimVal ≠ eStar.claimVal → eOpp.authRank < eStar.authRank) := by
  unfold determine19 at hDet
  cases hStage : idView.stageTag with
  | unknownExt _ =>
    rw [hStage] at hDet
    cases hDet
  | known stg =>
    rw [hStage] at hDet
    cases hTime : rule.temporallyApplicable caseTime with
    | false =>
      rw [hTime] at hDet
      cases hDet
    | true =>
      rw [hTime] at hDet
      dsimp only at hDet
      let admEvs := filterValidEvs19 idView.retainedEvidence expectedStamp
        revokedIds transferOnlyIds knowledgeCutoff
      cases hMiss : missingReqKeys19 admEvs rule.reqKeys with
      | cons _ _ =>
        change (match missingReqKeys19 admEvs rule.reqKeys with
          | m :: ms => DetStatus19.missingRequired (m :: ms)
          | [] => _) = _ at hDet
        rw [hMiss] at hDet
        cases hDet
      | nil =>
        change (match missingReqKeys19 admEvs rule.reqKeys with
          | m :: ms => DetStatus19.missingRequired (m :: ms)
          | [] => _) = _ at hDet
        rw [hMiss] at hDet
        cases hRes : resolveKeys19 admEvs rule.reqKeys with
        | inl _ =>
          rw [hRes] at hDet
          cases hDet
        | inr resFacts =>
          rw [hRes] at hDet
          cases hDet
          have hTimeBounds : rule.effFrom ≤ caseTime ∧ caseTime ≤ rule.effTo := by
            unfold StatuteRule19.temporallyApplicable at hTime
            exact of_decide_eq_true hTime
          refine ⟨⟨stg, rfl⟩, hTimeBounds, ?_, ?_⟩
          · intro c hc
            unfold normalizeClaims19 at hc
            obtain ⟨c0, _, rfl⟩ := List.mem_map.mp hc
            rfl
          · intro k hk
            obtain ⟨eStar, hMemStar, hFactStar, hDomStar⟩ :=
              resolveKeys19_inr_spec admEvs rule.reqKeys hRes k hk
            have hFilt := List.mem_filter.mp hMemStar
            simp only [Bool.and_eq_true] at hFilt
            simp only [strictlyDominatesKey19, Bool.and_eq_true, List.all_eq_true,
              decide_eq_true_eq] at hDomStar
            refine ⟨eStar, hMemStar, hFactStar, hDomStar.1, hFilt.2.1, hFilt.2.2, ?_⟩
            intro eOpp hMemOpp hKeyOpp hValNe
            rcases hDomStar.2 eOpp hMemOpp with hBadKey | hBadVal | hRankLt
            · exact False.elim (hBadKey hKeyOpp)
            · exact False.elim (hValNe hBadVal)
            · exact hRankLt

private theorem resolveKeys19_inl_of_key_none (admEvs : List EvidenceItem19) :
    ∀ (reqKeys : List Nat) {k : Nat},
      k ∈ reqKeys →
      findDominatingEv19 admEvs k admEvs = none →
      ∃ err : Nat × Nat × Nat, resolveKeys19 admEvs reqKeys = .inl err := by
  intro reqKeys
  induction reqKeys with
  | nil =>
    intro _ hk
    cases hk
  | cons hd tl ih =>
    intro k hk hNone
    unfold resolveKeys19
    rcases List.mem_cons.mp hk with rfl | hInTl
    · rw [hNone]
      exact ⟨_, rfl⟩
    · cases hHd : findDominatingEv19 admEvs hd admEvs with
      | none =>
        exact ⟨_, rfl⟩
      | some _ =>
        obtain ⟨err, hErr⟩ := ih hInTl hNone
        rw [hErr]
        exact ⟨err, rfl⟩

/-- Unresolved conflict theorem: if two admissible ancestor-valid evidence items
    `e1, e2` for a required key `k ∈ rule.reqKeys` assert conflicting values (`e1.claimVal != e2.claimVal`)
    at equal/undominated top authority rank (`e1.authRank = e2.authRank` and no valid evidence
    for `k` has strictly higher rank), `determine19` forbids any unique `.determined` output. -/
theorem incomparable_conflict_forbids_unique_determination (idView : IdentifiedView19)
    (rule : StatuteRule19) (caseTime knowledgeCutoff : Int) (expectedStamp : Panel.Stamp)
    (revokedIds transferOnlyIds : List Nat) (rawClaims : List ClaimDebt19)
    (k : Nat) (hReq : k ∈ rule.reqKeys)
    (e1 e2 : EvidenceItem19)
    (hMem1 : e1 ∈ filterValidEvs19 idView.retainedEvidence expectedStamp
      revokedIds transferOnlyIds knowledgeCutoff)
    (hMem2 : e2 ∈ filterValidEvs19 idView.retainedEvidence expectedStamp
      revokedIds transferOnlyIds knowledgeCutoff)
    (hKey1 : e1.claimKey = k) (hKey2 : e2.claimKey = k)
    (hConflict : e1.claimVal ≠ e2.claimVal)
    (hEqRank : e1.authRank = e2.authRank)
    (hTop : ∀ e ∈ filterValidEvs19 idView.retainedEvidence expectedStamp
      revokedIds transferOnlyIds knowledgeCutoff, e.claimKey = k → e.authRank ≤ e1.authRank) :
    ∀ facts claims,
      determine19 idView rule caseTime knowledgeCutoff expectedStamp
        revokedIds transferOnlyIds rawClaims ≠ .determined facts claims := by
  let admEvs := filterValidEvs19 idView.retainedEvidence expectedStamp
    revokedIds transferOnlyIds knowledgeCutoff
  have hNoDom : ∀ e ∈ admEvs, strictlyDominatesKey19 admEvs k e = false := by
    intro e hMemE
    apply Bool.eq_false_iff.mpr
    intro hDom
    simp only [strictlyDominatesKey19, Bool.and_eq_true, List.all_eq_true,
      decide_eq_true_eq] at hDom
    have hRankLe : e.authRank ≤ e1.authRank := hTop e hMemE hDom.1
    by_cases hVal1 : e.claimVal = e1.claimVal
    · have hVs2 := hDom.2 e2 hMem2
      rcases hVs2 with hBadK | hBadV | hLt2
      · exact hBadK hKey2
      · exact hConflict (hVal1.symm.trans hBadV.symm)
      · omega
    · have hVs1 := hDom.2 e1 hMem1
      rcases hVs1 with hBadK | hBadV | hLt1
      · exact hBadK hKey1
      · exact hVal1 hBadV.symm
      · omega
  have hFindNone : findDominatingEv19 admEvs k admEvs = none :=
    findDominatingEv19_none_of_forall_false admEvs k admEvs hNoDom
  obtain ⟨err, hResInl⟩ := resolveKeys19_inl_of_key_none admEvs rule.reqKeys hReq hFindNone
  intro facts claims
  unfold determine19
  cases idView.stageTag with
  | unknownExt _ =>
    intro h; cases h
  | known _ =>
    cases rule.temporallyApplicable caseTime with
    | false =>
      intro h; cases h
    | true =>
      dsimp only
      cases missingReqKeys19 admEvs rule.reqKeys with
      | cons _ _ =>
        intro h; cases h
      | nil =>
        change (match resolveKeys19 admEvs rule.reqKeys with
          | .inl err => DetStatus19.conflictUnresolved err.1 err.2.1 err.2.2
          | .inr facts => DetStatus19.determined facts (normalizeClaims19 rawClaims)) ≠ _
        rw [hResInl]
        intro h; cases h

/-- Concrete 1-node checked arithmetic image used across Group A witnesses:
    reads `.material 0` + `.weight 0` (`= 0`) with width `4` (`(-16, 16)`), zero forbidden tags. -/
def sampleImg19 : Origin.Image where
  width   := 4
  version := 1
  weights := [0]
  code    := [⟨⟨1, 0, 0, 0, 0⟩, .add, .material 0, .weight 0⟩]

private theorem sampleImg19_load_eq (v0 : Int) (rest : List Int)
    (hv : -(2 ^ 4 : Int) < v0 ∧ v0 < (2 ^ 4 : Int)) :
    Origin.load sampleImg19 ⟨v0 :: rest, []⟩ sampleImg19.code =
      some [(⟨1, 0, 0, 0, 0⟩, v0)] := by
  have hScreen : Origin.screen sampleImg19 sampleImg19.code = true := rfl
  have hNarrowV : Binary.narrow 4 v0 = some v0 :=
    (Binary.noWrap 4 v0 v0).mpr ⟨rfl, hv.1, hv.2⟩
  have hNarrow0 : Binary.narrow 4 0 = some 0 :=
    (Binary.noWrap 4 0 0).mpr ⟨rfl, by omega, by omega⟩
  unfold Origin.load
  rw [if_pos hScreen]
  simp [sampleImg19, Origin.scan, Origin.step, Origin.read,
    Gate.applyOp, Gate.body, hNarrowV, hNarrow0]

def mkSampleInput19 (v0 : Int) (rest : List Int)
    (hv : -(2 ^ 4 : Int) < v0 ∧ v0 < (2 ^ 4 : Int)) : Clocked.Input sampleImg19 :=
  ⟨⟨v0 :: rest, []⟩, by
    unfold Clocked.usable
    rw [sampleImg19_load_eq v0 rest hv]
    rfl⟩

private theorem mkSampleInput19_front0 (v0 : Int) (rest : List Int)
    (hv : -(2 ^ 4 : Int) < v0 ∧ v0 < (2 ^ 4 : Int)) :
    Clocked.front (mkSampleInput19 v0 rest hv) ⟨0, by decide⟩ = v0 := by
  let inp := mkSampleInput19 v0 rest hv
  have hMem : Clocked.memory inp = [(⟨1, 0, 0, 0, 0⟩, v0)] := by
    have hGet : Origin.load sampleImg19 inp.val sampleImg19.code = some (Clocked.memory inp) :=
      (Option.some_get inp.property).symm
    have hLoad := sampleImg19_load_eq v0 rest hv
    change Origin.load sampleImg19 inp.val sampleImg19.code = _ at hLoad
    rw [hLoad] at hGet
    exact (Option.some.inj hGet).symm
  unfold Clocked.front
  change (((Clocked.memory inp)[0]?).map Prod.snd).getD 0 = v0
  rw [hMem]
  rfl

/-- Strict separation of Identification (`identify19`) and Normative Determination (`determine19`):
    two observations with the exact same checked packet, identical `Meaning.Record`, identical
    candidate `(claimKey, claimVal)` pairs, and identical continuous representation `phiRep pkt`
    (for arbitrary dimension `d : Nat`) yield `.determined [(1, 100)] []` when the ancestor
    evidence stamp is valid vs `.missingRequired [1]` when the ancestor stamp is stale/revoked,
    proving no function `g(record, candidatePairs, z)` can compute `determine19`. -/
theorem identification_ne_determination (d : Nat)
    (phiRep : Clocked.Input sampleImg19 → Fin d → Int) :
    ∃ (obs1 obs2 : RawObservation19 sampleImg19) (rule : StatuteRule19),
      obs1.pkt = obs2.pkt ∧
      (identify19 obs1).record = (identify19 obs2).record ∧
      (identify19 obs1).retainedEvidence.map (fun e => (e.claimKey, e.claimVal)) =
        (identify19 obs2).retainedEvidence.map (fun e => (e.claimKey, e.claimVal)) ∧
      phiRep obs1.pkt = phiRep obs2.pkt ∧
      determine19 (identify19 obs1) rule obs1.caseTime obs1.knowledgeCutoff
        obs1.expectedStamp [] [] [] = .determined [(1, 100)] [] ∧
      determine19 (identify19 obs2) rule obs2.caseTime obs2.knowledgeCutoff
        obs2.expectedStamp [] [] [] = .missingRequired [1] ∧
      ∀ (g : Meaning.Record → List (Nat × Int) → (Fin d → Int) → DetStatus19),
        g (identify19 obs1).record
            ((identify19 obs1).retainedEvidence.map (fun e => (e.claimKey, e.claimVal)))
            (phiRep obs1.pkt) ≠
          determine19 (identify19 obs1) rule obs1.caseTime obs1.knowledgeCutoff
            obs1.expectedStamp [] [] [] ∨
        g (identify19 obs2).record
            ((identify19 obs2).retainedEvidence.map (fun e => (e.claimKey, e.claimVal)))
            (phiRep obs2.pkt) ≠
          determine19 (identify19 obs2) rule obs2.caseTime obs2.knowledgeCutoff
            obs2.expectedStamp [] [] [] := by
  let pkt0 := mkSampleInput19 1 [100] ⟨by omega, by omega⟩
  let stampOk : Panel.Stamp := ⟨1, 1, 1, 1, 1, 0⟩
  let stampStale : Panel.Stamp := ⟨1, 0, 1, 1, 1, 0⟩
  let evParentOk : EvidenceItem19 :=
    { evId := 1, sourceHash := 11, parentId := none, validStamp := stampOk,
      eventTime := 10, authRank := 2, claimKey := 0, claimVal := 1, acknowledged := true }
  let evParentStale : EvidenceItem19 :=
    { evId := 1, sourceHash := 11, parentId := none, validStamp := stampStale,
      eventTime := 10, authRank := 2, claimKey := 0, claimVal := 1, acknowledged := true }
  let evChild : EvidenceItem19 :=
    { evId := 2, sourceHash := 22, parentId := some 1, validStamp := stampOk,
      eventTime := 10, authRank := 2, claimKey := 1, claimVal := 100, acknowledged := true }
  let schema0 : Meaning.Schema := [(.evidence, .raw 1)]
  let obs1 : RawObservation19 sampleImg19 :=
    { pkt := pkt0, schema := schema0, windowK := 2, stageTag := .known 1,
      caseTime := 10, knowledgeCutoff := 20, expectedStamp := stampOk,
      rawEvidence := [evParentOk, evChild], rawClaims := [] }
  let obs2 : RawObservation19 sampleImg19 :=
    { pkt := pkt0, schema := schema0, windowK := 2, stageTag := .known 1,
      caseTime := 10, knowledgeCutoff := 20, expectedStamp := stampOk,
      rawEvidence := [evParentStale, evChild], rawClaims := [] }
  let rule : StatuteRule19 :=
    { ruleId := 586, effFrom := 1, effTo := 100, authRank := 1, reqKeys := [1] }
  have hDet1 : determine19 (identify19 obs1) rule obs1.caseTime obs1.knowledgeCutoff
      obs1.expectedStamp [] [] [] = .determined [(1, 100)] [] := by decide
  have hDet2 : determine19 (identify19 obs2) rule obs2.caseTime obs2.knowledgeCutoff
      obs2.expectedStamp [] [] [] = .missingRequired [1] := by decide
  refine ⟨obs1, obs2, rule, rfl, rfl, rfl, rfl, hDet1, hDet2, ?_⟩
  intro g
  rw [hDet1, hDet2]
  have hSameArg :
      g (identify19 obs1).record
        ((identify19 obs1).retainedEvidence.map (fun e => (e.claimKey, e.claimVal)))
        (phiRep obs1.pkt) =
      g (identify19 obs2).record
        ((identify19 obs2).retainedEvidence.map (fun e => (e.claimKey, e.claimVal)))
        (phiRep obs2.pkt) := rfl
  by_cases hEq : g (identify19 obs1).record
      ((identify19 obs1).retainedEvidence.map (fun e => (e.claimKey, e.claimVal)))
      (phiRep obs1.pkt) = .determined [(1, 100)] []
  · right
    rw [← hSameArg, hEq]
    intro hBad
    cases hBad
  · left
    exact hEq

/-- Naive content deduplication by `(claimKey, claimVal)` swallows independent provenance:
    it drops a surviving independent evidence path behind a parent-revoked duplicate, causing
    false `.missingRequired`, whereas `identify19` + `determine19` retains full `evId` provenance
    and correctly outputs `.determined`. -/
def naiveContentDedup19 : List EvidenceItem19 → List EvidenceItem19
  | [] => []
  | e :: rest =>
    let tail := naiveContentDedup19 rest
    if rest.any (fun e' => decide (e'.claimKey = e.claimKey ∧ e'.claimVal = e.claimVal)) then
      e :: (tail.filter (fun e' => decide (e'.claimKey ≠ e.claimKey ∨ e'.claimVal ≠ e.claimVal)))
    else e :: tail

theorem contentDedup_swallows_surviving_path_counterexample :
    let stampOk : Panel.Stamp := ⟨1, 1, 1, 1, 1, 0⟩
    let evRevokedParent : EvidenceItem19 :=
      { evId := 1, sourceHash := 10, parentId := none, validStamp := stampOk,
        eventTime := 5, authRank := 2, claimKey := 0, claimVal := 1, acknowledged := true }
    let evPath1 : EvidenceItem19 :=
      { evId := 2, sourceHash := 20, parentId := some 1, validStamp := stampOk,
        eventTime := 6, authRank := 2, claimKey := 1, claimVal := 100, acknowledged := true }
    let evPath2Indep : EvidenceItem19 :=
      { evId := 3, sourceHash := 30, parentId := none, validStamp := stampOk,
        eventTime := 7, authRank := 2, claimKey := 1, claimVal := 100, acknowledged := true }
    let ledger := [evRevokedParent, evPath1, evPath2Indep]
    let rule : StatuteRule19 := ⟨1, 1, 100, 1, [1]⟩
    let viewFull : IdentifiedView19 := ⟨[], .known 1, ledger, [], []⟩
    let viewDedup : IdentifiedView19 := ⟨[], .known 1, naiveContentDedup19 ledger, [], []⟩
    determine19 viewFull rule 10 20 stampOk [1] [] [] = .determined [(1, 100)] [] ∧
    determine19 viewDedup rule 10 20 stampOk [1] [] [] = .missingRequired [1] := by
  decide

/-- Operator non-commutativity `[Filter_ValidTime, Rank] != 0`:
    selecting the highest `authRank` item BEFORE filtering ancestor provenance validity picks
    a revoked rank-10 claim (`500`) and fails post-check, masking a valid rank-5 claim (`100`)
    that `determine19` (filter-then-rank) correctly determines. -/
def rankBeforeFilterWrong19 (ledger : List EvidenceItem19) (expectedStamp : Panel.Stamp)
    (revokedIds : List Nat) (cutoffTime : Int) (k : Nat) : Option Int :=
  let kAll := ledger.filter (fun e => decide (e.claimKey = k))
  match kAll with
  | [] => none
  | hd :: tl =>
    let top := Rate.pick (fun (_ : Unit) (e : EvidenceItem19) => -(e.authRank : Int)) () hd tl
    if top.acknowledged &&
       ancestorValidAux19 ledger expectedStamp revokedIds [] cutoffTime ledger.length top then
      some top.claimVal
    else none

theorem filter_rank_noncommutativity_counterexample :
    let stampOk : Panel.Stamp := ⟨1, 1, 1, 1, 1, 0⟩
    let evHighRevoked : EvidenceItem19 :=
      { evId := 10, sourceHash := 99, parentId := none, validStamp := stampOk,
        eventTime := 5, authRank := 10, claimKey := 1, claimVal := 500, acknowledged := true }
    let evLowValid : EvidenceItem19 :=
      { evId := 11, sourceHash := 88, parentId := none, validStamp := stampOk,
        eventTime := 5, authRank := 5, claimKey := 1, claimVal := 100, acknowledged := true }
    let ledger := [evHighRevoked, evLowValid]
    let rule : StatuteRule19 := ⟨1, 1, 100, 1, [1]⟩
    let view : IdentifiedView19 := ⟨[], .known 1, ledger, [], []⟩
    rankBeforeFilterWrong19 ledger stampOk [10] 20 1 = none ∧
    determine19 view rule 10 20 stampOk [10] [] [] = .determined [(1, 100)] [] := by
  decide

/-- Linear pooling fabrication counterexample:
    averaging conflicting equal-rank monetary claims (`100` and `300`) fabricates `200`,
    an un-evidenced number absent from every evidence item in the ledger, whereas
    `determine19` refuses fabrication and preserves `.conflictUnresolved`. -/
theorem linear_pooling_fabricates_illegal_value :
    let stampOk : Panel.Stamp := ⟨1, 1, 1, 1, 1, 0⟩
    let ev100 : EvidenceItem19 :=
      { evId := 1, sourceHash := 101, parentId := none, validStamp := stampOk,
        eventTime := 5, authRank := 3, claimKey := 1, claimVal := 100, acknowledged := true }
    let ev300 : EvidenceItem19 :=
      { evId := 2, sourceHash := 202, parentId := none, validStamp := stampOk,
        eventTime := 5, authRank := 3, claimKey := 1, claimVal := 300, acknowledged := true }
    let ledger := [ev100, ev300]
    let pooledAvg : Int := (ev100.claimVal + ev300.claimVal) / 2
    let rule : StatuteRule19 := ⟨1, 1, 100, 1, [1]⟩
    let view : IdentifiedView19 := ⟨[], .known 1, ledger, [], []⟩
    pooledAvg = 200 ∧
    (∀ e ∈ ledger, pooledAvg ≠ e.claimVal) ∧
    determine19 view rule 10 20 stampOk [] [] [] = .conflictUnresolved 1 1 2 := by
  decide

/-- Civil Code Art. 586–588 deposit dual-claim constructor:
    - `validCap = min contractCap paidDeposit` (20% statutory cap);
    - Double-deposit return is `2 * validCap` (`includesBaseDeposit = true`, NEVER `3 * validCap`!);
    - Excess `paidDeposit - validCap` forms a separate non-offsetting `ClaimDebt19` line gated
      by `hasExcessReturnBasis`. -/
def evalDepositDualClaims19 (contractCap paidDeposit : Int)
    (hasExcessBasis : Bool) (unackReceipt1 unackReceipt2 : Int) : List ClaimDebt19 :=
  let validCap := if contractCap ≤ paidDeposit then contractCap else paidDeposit
  let excess := paidDeposit - validCap
  let debt1 : ClaimDebt19 :=
    { debtId                := 1
      principal             := 2 * validCap
      penaltyCap            := validCap
      acknowledgedReceipt   := 0
      unacknowledgedReceipt := unackReceipt1
      distinctNoOffset      := true
      includesBaseDeposit   := true
      hasExcessReturnBasis  := false }
  let debt2 : ClaimDebt19 :=
    { debtId                := 2
      principal             := if hasExcessBasis then excess else 0
      penaltyCap            := 0
      acknowledgedReceipt   := 0
      unacknowledgedReceipt := unackReceipt2
      distinctNoOffset      := true
      includesBaseDeposit   := false
      hasExcessReturnBasis  := hasExcessBasis }
  [debt1, debt2]

/-- Exact machine verification of the Civil Code Art. 586–588 dual-claim deposit benchmark:
    143,000 contract (20% cap = 28,600), 30,000 paid deposit -> Debt 1 double return = 57,200
    (already includes 28,600 base deposit, never 85,800!), Debt 2 excess = 1,400 under independent
    return basis; with unacknowledged receipts 4,200 and 1,500, Debt 1 conditional range is
    `[53000, 57200]`, Debt 2 conditional range is `[0, 1400]` (with `100` overpay on Debt 2
    NEVER netted against Debt 1's `53000`!). -/
theorem deposit_dual_claim_no_offset19 :
    let claims := evalDepositDualClaims19 28600 30000 true 4200 1500
    ∃ d1 d2 : ClaimDebt19,
      claims = [d1, d2] ∧
      d1.principal = 57200 ∧ d1.principal ≠ 3 * 28600 ∧ d1.includesBaseDeposit = true ∧
      d1.confirmedBalance = 57200 ∧ d1.conditionalLowerBalance = 53000 ∧
      d2.principal = 1400 ∧ d2.hasExcessReturnBasis = true ∧
      d2.confirmedBalance = 1400 ∧ d2.conditionalLowerBalance = 0 ∧
      d1.distinctNoOffset = true ∧ d2.distinctNoOffset = true ∧
      d1.conditionalLowerBalance + d2.conditionalLowerBalance = 53000 ∧
      (d1.principal - d1.unacknowledgedReceipt) + (d2.principal - d2.unacknowledgedReceipt) = 52900 ∧
      d1.conditionalLowerBalance + d2.conditionalLowerBalance ≠ 52900 := by
  refine ⟨_, _, rfl, ?_⟩
  decide

/-- Targeted-reversal state refinement theorem:
    two two-claim balance vectors `(2, 1)` and `(1, 2)` have identical pooled total `3`,
    yet applying a targeted 2-unit reversal to Claim 1 succeeds on `(2, 1)` and fails (underflows)
    on `(1, 2)`, proving multi-claim vectors cannot be collapsed into a scalar sum pool. -/
def applyTargetedReversal19 (balances : Int × Int) (targetFirst : Bool) (rev : Int) :
    Option (Int × Int) :=
  if targetFirst then
    if rev ≤ balances.1 then some (balances.1 - rev, balances.2) else none
  else
    if rev ≤ balances.2 then some (balances.1, balances.2 - rev) else none

theorem multi_claim_offset_destroys_reversal_distinction19 :
    let bA : Int × Int := (2, 1)
    let bB : Int × Int := (1, 2)
    bA.1 + bA.2 = bB.1 + bB.2 ∧
    applyTargetedReversal19 bA true 2 = some (0, 1) ∧
    applyTargetedReversal19 bB true 2 = none := by
  decide

/-- Joint same-branch consistency theorem:
    when two payments `(2, 3)` depend on a single shared evidentiary admissibility condition
    `sharedCond : Bool`, consistent-world joint totals are `[0, 5]`, whereas independent
    marginal combination fabricates `[0, 2, 3, 5]` (`2` and `3` violate same-branch consistency). -/
def jointSameBranchTotal19 (sharedCond : Bool) : Int :=
  (if sharedCond then 2 else 0) + (if sharedCond then 3 else 0)

theorem joint_sameBranch_vs_marginal_counterexample19 :
    let jointSet : List Int := [jointSameBranchTotal19 false, jointSameBranchTotal19 true]
    let marginalSet : List Int :=
      [0 + 0, 2 + 0, 0 + 3, 2 + 3]
    jointSet = [0, 5] ∧
    2 ∈ marginalSet ∧ 2 ∉ jointSet ∧
    3 ∈ marginalSet ∧ 3 ∉ jointSet := by
  decide

/-- Installment-sale vs LLC-equity rescission guard (Guiding Case No. 67 boundary):
    gross arrears exceeding 1/5 (`5 * arrears >= totalPrice`) is purely descriptive; for LLC
    equity transfers (`isInstallmentGoodsSale = false`), unproven payment allocation order, or
    unproven cure notice, rescission remains `.legallyUndetermined`, never `.established`. -/
def evalInstallmentRescission19 (totalPrice grossArrears : Int)
    (isInstallmentGoodsSale allocationOrderProved cureNoticeProved : Bool) :
    Bool × TriJudgment19 :=
  let descriptiveFifthHit := decide (totalPrice ≤ 5 * grossArrears)
  let legalRescission :=
    if !isInstallmentGoodsSale || !allocationOrderProved || !cureNoticeProved then
      .legallyUndetermined
    else if descriptiveFifthHit then
      .established
    else
      .notEstablished
  (descriptiveFifthHit, legalRescission)

theorem descriptive_arrears_not_rescission19 :
    evalInstallmentRescission19 7100000 1500000 false false false =
      (true, .legallyUndetermined) := by
  decide

/-! ## 3. Task Equivalence & Sufficient Statistics Necessary AND Sufficient (`↔`) Theorems -/

/-- Worst-case task loss of action `a` over plausible outcome list `outcomes` induced by
    `loss : Action → Outcome → Int`. -/
def worstCaseLoss19 {Action Outcome : Type} (loss : Action → Outcome → Int)
    (outcomes : List Outcome) (a : Action) : Int :=
  match outcomes with
  | [] => 0
  | y0 :: ys => ys.foldl (fun acc y => max acc (loss a y)) (loss a y0)

/-- Task equivalence relation `TaskEquiv19` induced by legal action menu `legal` and
    worst-case task loss profile `wcLoss` (such as `fun x a => worstCaseLoss19 loss (outcomes x) a`):
    two inputs are task-equivalent iff they allow the exact same legal actions and identical
    pairwise decision-loss differences across all legal actions. -/
def TaskEquiv19 {X Action : Type} (legal : X → List Action) (wcLoss : X → Action → Int)
    (x1 x2 : X) : Prop :=
  (∀ a : Action, a ∈ legal x1 ↔ a ∈ legal x2) ∧
  (∀ a ∈ legal x1, ∀ b ∈ legal x1, wcLoss x1 a - wcLoss x1 b = wcLoss x2 a - wcLoss x2 b)

theorem taskEquiv19_refl {X Action : Type} (legal : X → List Action)
    (wcLoss : X → Action → Int) (x : X) :
    TaskEquiv19 legal wcLoss x x :=
  ⟨fun _ => Iff.rfl, fun _ _ _ _ => rfl⟩

theorem taskEquiv19_symm {X Action : Type} {legal : X → List Action}
    {wcLoss : X → Action → Int} {x1 x2 : X}
    (h : TaskEquiv19 legal wcLoss x1 x2) :
    TaskEquiv19 legal wcLoss x2 x1 := by
  refine ⟨fun a => (h.1 a).symm, ?_⟩
  intro a ha2 b hb2
  exact (h.2 a ((h.1 a).mpr ha2) b ((h.1 b).mpr hb2)).symm

theorem taskEquiv19_trans {X Action : Type} {legal : X → List Action}
    {wcLoss : X → Action → Int} {x1 x2 x3 : X}
    (h12 : TaskEquiv19 legal wcLoss x1 x2)
    (h23 : TaskEquiv19 legal wcLoss x2 x3) :
    TaskEquiv19 legal wcLoss x1 x3 := by
  refine ⟨fun a => (h12.1 a).trans (h23.1 a), ?_⟩
  intro a ha1 b hb1
  have ha2 : a ∈ legal x2 := (h12.1 a).mp ha1
  have hb2 : b ∈ legal x2 := (h12.1 b).mp hb1
  exact (h12.2 a ha1 b hb1).trans (h23.2 a ha2 b hb2)

/-- Fixed-task worst-case bounded/zero-excess decision loss necessary and sufficient (`↔`)
    theorem (safe fiber intersection `B(o) = ⋂_{O(w)=o} A(w)`):
    a representation `T : X → Z` has a legal decoder achieving excess worst-case loss `≤ eps`
    iff every inhabited fiber `T⁻¹(z)` shares a common `eps`-optimal legal action. -/
theorem worstCase_fixedTask_zeroExcess_iff {X Z Action : Type}
    (legal : X → List Action) (wcLoss : X → Action → Int) (optLoss : X → Int)
    (eps : Int) (T : X → Z) (defaultAct : Action) :
    (∃ dec : Z → Action, ∀ x : X,
      dec (T x) ∈ legal x ∧ wcLoss x (dec (T x)) ≤ optLoss x + eps) ↔
    (∀ z : Z, (∃ x : X, T x = z) →
      ∃ a : Action, ∀ x : X, T x = z → a ∈ legal x ∧ wcLoss x a ≤ optLoss x + eps) := by
  constructor
  · rintro ⟨dec, hdec⟩ z ⟨x0, rfl⟩
    refine ⟨dec (T x0), ?_⟩
    intro x hx
    rw [← hx]
    exact hdec x
  · intro hfib
    classical
    refine ⟨fun z => if hz : ∃ x : X, T x = z then Classical.choose (hfib z hz) else defaultAct, ?_⟩
    intro x
    have hz : ∃ x' : X, T x' = T x := ⟨x, rfl⟩
    simp only [dif_pos hz]
    exact Classical.choose_spec (hfib (T x) hz) x rfl

private theorem same_fiber_menu_mem {X Z Action : Type} [DecidableEq Action]
    {legal : X → List Action} {wcLoss : X → Action → Int} {T : X → Z}
    (hAll : ∀ (scale : Nat), 0 < scale → ∀ (tariff : Action → Int),
      ∃ dec : Z → Action, ∀ x : X,
        dec (T x) ∈ legal x ∧
        ∀ b ∈ legal x,
          (scale : Int) * wcLoss x (dec (T x)) + tariff (dec (T x)) ≤
            (scale : Int) * wcLoss x b + tariff b)
    {x1 x2 : X} (hT : T x1 = T x2) {a0 : Action} (ha0 : a0 ∈ legal x1) :
    a0 ∈ legal x2 := by
  let M1 := maxAbsList ((legal x1).map (wcLoss x1))
  let tariff : Action → Int := fun c => if c = a0 then -(2 * M1 + 1) else 0
  obtain ⟨dec, hdec⟩ := hAll 1 (by omega) tariff
  let u := dec (T x1)
  have hu2 : u ∈ legal x2 := by
    have h2 := (hdec x2).1
    rw [← hT] at h2
    exact h2
  have hu1 : u ∈ legal x1 := (hdec x1).1
  have hBoundU : iabs (wcLoss x1 u) ≤ M1 :=
    mem_iabs_le_maxAbsList (List.mem_map.mpr ⟨u, hu1, rfl⟩)
  have hBoundA0 : iabs (wcLoss x1 a0) ≤ M1 :=
    mem_iabs_le_maxAbsList (List.mem_map.mpr ⟨a0, ha0, rfl⟩)
  have hLU := (iabs_le_iff _ _).mp hBoundU
  have hLA := (iabs_le_iff _ _).mp hBoundA0
  have hOpt := (hdec x1).2 a0 ha0
  change (1 : Int) * wcLoss x1 u + (if u = a0 then -(2 * M1 + 1) else 0) ≤
    (1 : Int) * wcLoss x1 a0 + (if a0 = a0 then -(2 * M1 + 1) else 0) at hOpt
  rw [if_pos rfl] at hOpt
  by_cases hEq : u = a0
  · rw [← hEq]
    exact hu2
  · rw [if_neg hEq] at hOpt
    omega

private theorem same_fiber_diff_le {X Z Action : Type} [DecidableEq Action]
    {legal : X → List Action} {wcLoss : X → Action → Int} {T : X → Z}
    (hAll : ∀ (scale : Nat), 0 < scale → ∀ (tariff : Action → Int),
      ∃ dec : Z → Action, ∀ x : X,
        dec (T x) ∈ legal x ∧
        ∀ b ∈ legal x,
          (scale : Int) * wcLoss x (dec (T x)) + tariff (dec (T x)) ≤
            (scale : Int) * wcLoss x b + tariff b)
    {x1 x2 : X} (hT : T x1 = T x2) {a b : Action}
    (ha1 : a ∈ legal x1) (hb1 : b ∈ legal x1)
    (ha2 : a ∈ legal x2) :
    wcLoss x1 a - wcLoss x1 b ≤ wcLoss x2 a - wcLoss x2 b := by
  by_cases hab : a = b
  · subst hab
    omega
  · by_cases hLe : wcLoss x1 a - wcLoss x1 b ≤ wcLoss x2 a - wcLoss x2 b
    · exact hLe
    · apply False.elim
      let M1 := maxAbsList ((legal x1).map (wcLoss x1))
      let M2 := maxAbsList ((legal x2).map (wcLoss x2))
      let M := M1 + M2
      have hM1nn : 0 ≤ M1 := maxAbsList_nonneg _
      have hM2nn : 0 ≤ M2 := maxAbsList_nonneg _
      let d2 := wcLoss x2 a - wcLoss x2 b
      let tariff : Action → Int := fun c =>
        if c = a then 0 else if c = b then 2 * d2 + 1 else 8 * M + 10
      obtain ⟨dec, hdec⟩ := hAll 2 (by omega) tariff
      let u := dec (T x1)
      have hDec2 : dec (T x2) = u := by rw [← hT]
      have hu1 : u ∈ legal x1 := (hdec x1).1
      have hBoundU1 : iabs (wcLoss x1 u) ≤ M1 :=
        mem_iabs_le_maxAbsList (List.mem_map.mpr ⟨u, hu1, rfl⟩)
      have hBoundA1 : iabs (wcLoss x1 a) ≤ M1 :=
        mem_iabs_le_maxAbsList (List.mem_map.mpr ⟨a, ha1, rfl⟩)
      have hLU1 := (iabs_le_iff _ _).mp hBoundU1
      have hLA1 := (iabs_le_iff _ _).mp hBoundA1
      have hba : b ≠ a := Ne.symm hab
      by_cases hua : u = a
      · have hOpt1 := (hdec x1).2 b hb1
        change (2 : Int) * wcLoss x1 u + tariff u ≤ (2 : Int) * wcLoss x1 b + tariff b at hOpt1
        rw [hua] at hOpt1
        have hTa : tariff a = 0 := by simp [tariff]
        have hTb : tariff b = 2 * d2 + 1 := by simp [tariff, hba]
        rw [hTa, hTb] at hOpt1
        change (2 : Int) * wcLoss x1 a + 0 ≤ (2 : Int) * wcLoss x1 b + (2 * (wcLoss x2 a - wcLoss x2 b) + 1) at hOpt1
        omega
      · by_cases hub : u = b
        · have hOpt2 := (hdec x2).2 a ha2
          rw [hDec2, hub] at hOpt2
          have hTa : tariff a = 0 := by simp [tariff]
          have hTb : tariff b = 2 * d2 + 1 := by simp [tariff, hba]
          change (2 : Int) * wcLoss x2 b + tariff b ≤ (2 : Int) * wcLoss x2 a + tariff a at hOpt2
          rw [hTa, hTb] at hOpt2
          change (2 : Int) * wcLoss x2 b + (2 * (wcLoss x2 a - wcLoss x2 b) + 1) ≤
            (2 : Int) * wcLoss x2 a + 0 at hOpt2
          omega
        · have hOptOther := (hdec x1).2 a ha1
          change (2 : Int) * wcLoss x1 u + tariff u ≤ (2 : Int) * wcLoss x1 a + tariff a at hOptOther
          have hTu : tariff u = 8 * M + 10 := by simp [tariff, hua, hub]
          have hTa : tariff a = 0 := by simp [tariff]
          rw [hTu, hTa] at hOptOther
          change (2 : Int) * wcLoss x1 u + (8 * (M1 + M2) + 10) ≤ (2 : Int) * wcLoss x1 a + 0 at hOptOther
          omega

/-- **Universal Task-Family Worst-Case Zero-Excess Decision Loss Necessary AND Sufficient (`↔`) Theorem**:
    for any domain `X` with non-empty legal menus `legal x` and worst-case loss `wcLoss`
    (e.g. `fun x a => worstCaseLoss19 loss (outcomes x) a`), representation `T : X → Z`
    achieves zero-excess worst-case decision loss across all positive-scaled action-tariff
    objectives `(scale, tariff)` **if and only if** `T x1 = T x2 → TaskEquiv19 legal wcLoss x1 x2`
    (BOTH directions `→` and `←` proved completely!). -/
theorem worstCase_family_zeroExcess_iff_taskEquiv {X Z Action : Type} [DecidableEq Action]
    (legal : X → List Action) (hNonempty : ∀ x : X, legal x ≠ [])
    (wcLoss : X → Action → Int) (T : X → Z) (defaultAct : Action) :
    (∀ (scale : Nat), 0 < scale → ∀ (tariff : Action → Int),
      ∃ dec : Z → Action, ∀ x : X,
        dec (T x) ∈ legal x ∧
        ∀ b ∈ legal x,
          (scale : Int) * wcLoss x (dec (T x)) + tariff (dec (T x)) ≤
            (scale : Int) * wcLoss x b + tariff b) ↔
    (∀ x1 x2 : X, T x1 = T x2 → TaskEquiv19 legal wcLoss x1 x2) := by
  constructor
  · intro hAll x1 x2 hT
    have hMenu : ∀ a : Action, a ∈ legal x1 ↔ a ∈ legal x2 := fun a =>
      ⟨same_fiber_menu_mem hAll hT, same_fiber_menu_mem hAll hT.symm⟩
    refine ⟨hMenu, ?_⟩
    intro a ha1 b hb1
    have ha2 : a ∈ legal x2 := (hMenu a).mp ha1
    have hb2 : b ∈ legal x2 := (hMenu b).mp hb1
    have h12 := same_fiber_diff_le hAll hT ha1 hb1 ha2
    have h21 := same_fiber_diff_le hAll hT.symm ha2 hb2 ha1
    omega
  · intro hEquiv scale _ tariff
    classical
    let pickAt : X → Action := fun x0 =>
      match legal x0 with
      | [] => defaultAct
      | a0 :: rest =>
        Rate.pick (fun (_ : Unit) a => (scale : Int) * wcLoss x0 a + tariff a) () a0 rest
    have hPickSpec : ∀ x0 : X,
        pickAt x0 ∈ legal x0 ∧
        ∀ b ∈ legal x0,
          (scale : Int) * wcLoss x0 (pickAt x0) + tariff (pickAt x0) ≤
            (scale : Int) * wcLoss x0 b + tariff b := by
      intro x0
      unfold pickAt
      cases hL : legal x0 with
      | nil =>
        exact False.elim (hNonempty x0 hL)
      | cons a0 rest =>
        exact Rate.pickBest (fun (_ : Unit) a => (scale : Int) * wcLoss x0 a + tariff a) () a0 rest
    refine ⟨fun z => if hz : ∃ x : X, T x = z then pickAt (Classical.choose hz) else defaultAct, ?_⟩
    intro x
    have hz : ∃ x' : X, T x' = T x := ⟨x, rfl⟩
    simp only [dif_pos hz]
    let x0 := Classical.choose hz
    have hTx0 : T x0 = T x := Classical.choose_spec hz
    have hEq := hEquiv x0 x hTx0
    obtain ⟨hMem0, hOpt0⟩ := hPickSpec x0
    refine ⟨(hEq.1 (pickAt x0)).mp hMem0, ?_⟩
    intro b hb
    have hb0 : b ∈ legal x0 := (hEq.1 b).mpr hb
    have hDiff : wcLoss x0 (pickAt x0) - wcLoss x0 b = wcLoss x (pickAt x0) - wcLoss x b :=
      hEq.2 (pickAt x0) hMem0 b hb0
    have hScaledDiff :
        (scale : Int) * wcLoss x0 (pickAt x0) - (scale : Int) * wcLoss x0 b =
          (scale : Int) * wcLoss x (pickAt x0) - (scale : Int) * wcLoss x b := by
      rw [← Int.mul_sub, ← Int.mul_sub, hDiff]
    have h0 := hOpt0 b hb0
    change (scale : Int) * wcLoss x (pickAt x0) + tariff (pickAt x0) ≤ (scale : Int) * wcLoss x b + tariff b; omega

/-- Exact denominator-cleared integer-weighted conditional loss `∑_{y ∈ outcomes} w(x, y) * loss(a, y)`. -/
def weightedOutcomeLoss19 {Action Outcome : Type}
    (w : Outcome → Nat) (loss : Action → Outcome → Int) (a : Action) : List Outcome → Int
  | [] => 0
  | y :: ys => (w y : Int) * loss a y + weightedOutcomeLoss19 w loss a ys

def sampleMass19 {Outcome : Type} (w : Outcome → Nat) : List Outcome → Nat
  | [] => 0
  | y :: ys => w y + sampleMass19 w ys

private theorem weightedOutcomeLoss19_eq_zero_of_mass_zero {Action Outcome : Type}
    (w : Outcome → Nat) (loss : Action → Outcome → Int) (a : Action) :
    ∀ (outcomes : List Outcome),
      sampleMass19 w outcomes = 0 → weightedOutcomeLoss19 w loss a outcomes = 0 := by
  intro outcomes
  induction outcomes with
  | nil =>
    intro _
    rfl
  | cons y ys ih =>
    intro hMass
    unfold sampleMass19 at hMass
    have hwy : w y = 0 := by omega
    have hRest : sampleMass19 w ys = 0 := by omega
    unfold weightedOutcomeLoss19
    rw [hwy, ih hRest]
    simp

/-- Minimum of `cost : Action → Int` over a possibly per-input action menu (`0` on empty list). -/
def listMinMenu19 {Action : Type} (cost : Action → Int) : List Action → Int
  | [] => 0
  | a0 :: rest => cost (Rate.pick (fun (_ : Unit) a => cost a) () a0 rest)

private theorem listMinMenu19_le {Action : Type} (cost : Action → Int)
    (menu : List Action) {a : Action} (ha : a ∈ menu) :
    listMinMenu19 cost menu ≤ cost a := by
  cases menu with
  | nil =>
    cases ha
  | cons a0 rest =>
    unfold listMinMenu19
    exact (Rate.pickBest (fun (_ : Unit) u => cost u) () a0 rest).2 a ha

private theorem listMinMenu19_eq_zero_of_const_zero {Action : Type}
    (cost : Action → Int) (menu : List Action) (hZero : ∀ a : Action, cost a = 0) :
    listMinMenu19 cost menu = 0 := by
  cases menu with
  | nil => rfl
  | cons _ _ =>
    unfold listMinMenu19
    exact hZero _

private theorem rate_total_le_and_eq_iff {X : Type} (xs : List X) (f g : X → Int)
    (hPointwise : ∀ x ∈ xs, f x ≤ g x) :
    Rate.total xs f ≤ Rate.total xs g ∧
    (Rate.total xs g ≤ Rate.total xs f ↔ ∀ x ∈ xs, g x = f x) := by
  induction xs with
  | nil =>
    simp [Rate.total]
  | cons x rest ih =>
    have hx : f x ≤ g x := hPointwise x (List.mem_cons.mpr (Or.inl rfl))
    obtain ⟨hRestLe, hRestIff⟩ := ih (fun y hy => hPointwise y (List.mem_cons.mpr (Or.inr hy)))
    simp only [Rate.total]
    refine ⟨by omega, ?_⟩
    constructor
    · intro hSumLe y hy
      rcases List.mem_cons.mp hy with rfl | hInRest
      · omega
      · have hTailLe : Rate.total rest g ≤ Rate.total rest f := by omega
        exact hRestIff.mp hTailLe y hInRest
    · intro hAllEq
      have hHeadEq : g x = f x := hAllEq x (List.mem_cons.mpr (Or.inl rfl))
      have hTailLe : Rate.total rest g ≤ Rate.total rest f :=
        hRestIff.mpr (fun y hy => hAllEq y (List.mem_cons.mpr (Or.inr hy)))
      omega

/-- Data-Processing Inequality (DPI) for exact integer-weighted discrete Bayes decision loss
    with per-input admissible menus `legal : X → List Action`: any representation `T : X → Z`
    and fiber-legal decoder `dec : Z → Action` incurs weighted Bayes risk `≥` full-observation
    optimal weighted Bayes risk. -/
theorem bayes_weighted_dpi19 {X Z Action Outcome : Type}
    (xs : List X) (outcomes : List Outcome)
    (w : X → Outcome → Nat) (loss : Action → Outcome → Int)
    (legal : X → List Action) (T : X → Z) (dec : Z → Action)
    (hLegal : ∀ x ∈ xs, 0 < sampleMass19 (w x) outcomes → dec (T x) ∈ legal x) :
    let condLoss := fun x a => weightedOutcomeLoss19 (w x) loss a outcomes
    let optLoss := fun x => listMinMenu19 (condLoss x) (legal x)
    Rate.total xs optLoss ≤ Rate.total xs (fun x => condLoss x (dec (T x))) := by
  dsimp only
  refine (rate_total_le_and_eq_iff xs
    (fun x => listMinMenu19 (fun a => weightedOutcomeLoss19 (w x) loss a outcomes) (legal x))
    (fun x => weightedOutcomeLoss19 (w x) loss (dec (T x)) outcomes) ?_).1
  intro x hx; dsimp only
  by_cases hPos : 0 < sampleMass19 (w x) outcomes
  · exact listMinMenu19_le _ _ (hLegal x hx hPos)
  · have hMass0 : sampleMass19 (w x) outcomes = 0 := by omega
    have hZeroAll : ∀ a : Action, weightedOutcomeLoss19 (w x) loss a outcomes = 0 :=
      fun a => weightedOutcomeLoss19_eq_zero_of_mass_zero (w x) loss a outcomes hMass0
    rw [listMinMenu19_eq_zero_of_const_zero _ _ hZeroAll, hZeroAll]
    exact Int.le_refl 0

/-- **Discrete Weighted Bayes Zero-Excess Decision Loss Necessary AND Sufficient (`↔`) Theorem**:
    using exact denominator-cleared integer weights `w : X → Outcome → Nat` and per-input
    admissible menus `legal : X → List Action`, representation `T : X → Z` allows a fiber-legal
    decoder achieving zero excess weighted Bayes decision loss **if and only if** every inhabited
    positive-mass fiber `T⁻¹(z)` shares at least one common action simultaneously legal and
    Bayes-optimal for every positive-mass `x` in that fiber (BOTH directions `→` and `←`!). -/
theorem bayes_weighted_zeroExcess_iff {X Z Action Outcome : Type}
    (xs : List X) (outcomes : List Outcome)
    (w : X → Outcome → Nat) (loss : Action → Outcome → Int)
    (legal : X → List Action) (T : X → Z) (defaultAct : Action) :
    let condLoss := fun x a => weightedOutcomeLoss19 (w x) loss a outcomes
    let optLoss := fun x => listMinMenu19 (condLoss x) (legal x)
    (∃ dec : Z → Action,
      (∀ x ∈ xs, 0 < sampleMass19 (w x) outcomes → dec (T x) ∈ legal x) ∧
      Rate.total xs (fun x => condLoss x (dec (T x))) = Rate.total xs optLoss) ↔
    (∀ z : Z, (∃ x ∈ xs, T x = z ∧ 0 < sampleMass19 (w x) outcomes) →
      ∃ a : Action, ∀ x ∈ xs, T x = z → 0 < sampleMass19 (w x) outcomes →
        a ∈ legal x ∧ condLoss x a = optLoss x) := by
  dsimp only
  let condLoss := fun x a => weightedOutcomeLoss19 (w x) loss a outcomes
  let optLoss := fun x => listMinMenu19 (condLoss x) (legal x)
  constructor
  · rintro ⟨dec, hLegal, hEqSum⟩ z ⟨_, _, _, _⟩
    have hPointwiseLe : ∀ x ∈ xs, optLoss x ≤ condLoss x (dec (T x)) := by
      intro x hx
      by_cases hPos : 0 < sampleMass19 (w x) outcomes
      · exact listMinMenu19_le (condLoss x) (legal x) (hLegal x hx hPos)
      · have hMass0 : sampleMass19 (w x) outcomes = 0 := by omega
        have hZeroAll : ∀ a : Action, condLoss x a = 0 :=
          fun a => weightedOutcomeLoss19_eq_zero_of_mass_zero (w x) loss a outcomes hMass0
        dsimp only [optLoss]
        rw [listMinMenu19_eq_zero_of_const_zero _ _ hZeroAll, hZeroAll]
        exact Int.le_refl 0
    have hAllEq : ∀ x ∈ xs, condLoss x (dec (T x)) = optLoss x :=
      (rate_total_le_and_eq_iff xs optLoss (fun x => condLoss x (dec (T x))) hPointwiseLe).2.mp
        (by have hEq' : Rate.total xs (fun x => condLoss x (dec (T x))) = Rate.total xs optLoss := hEqSum; omega)
    refine ⟨dec z, ?_⟩
    intro x hx hTx hPos
    rw [← hTx]
    exact ⟨hLegal x hx hPos, hAllEq x hx⟩
  · intro hFib
    classical
    let dec : Z → Action := fun z =>
      if hz : ∃ x ∈ xs, T x = z ∧ 0 < sampleMass19 (w x) outcomes then
        Classical.choose (hFib z hz)
      else defaultAct
    have hDecLegal : ∀ x ∈ xs, 0 < sampleMass19 (w x) outcomes → dec (T x) ∈ legal x := by
      intro x hx hPos
      have hz : ∃ x' ∈ xs, T x' = T x ∧ 0 < sampleMass19 (w x') outcomes := ⟨x, hx, rfl, hPos⟩
      dsimp only [dec]
      rw [dif_pos hz]
      exact (Classical.choose_spec (hFib (T x) hz) x hx rfl hPos).1
    refine ⟨dec, hDecLegal, ?_⟩
    have hPointwiseLe : ∀ x ∈ xs, optLoss x ≤ condLoss x (dec (T x)) := by
      intro x hx
      by_cases hPos : 0 < sampleMass19 (w x) outcomes
      · exact listMinMenu19_le (condLoss x) (legal x) (hDecLegal x hx hPos)
      · have hMass0 : sampleMass19 (w x) outcomes = 0 := by omega
        have hZeroAll : ∀ a : Action, condLoss x a = 0 :=
          fun a => weightedOutcomeLoss19_eq_zero_of_mass_zero (w x) loss a outcomes hMass0
        dsimp only [optLoss]
        rw [listMinMenu19_eq_zero_of_const_zero _ _ hZeroAll, hZeroAll]
        exact Int.le_refl 0
    have hDpi := (rate_total_le_and_eq_iff xs optLoss (fun x => condLoss x (dec (T x))) hPointwiseLe).1
    have hRev : Rate.total xs (fun x => condLoss x (dec (T x))) ≤ Rate.total xs optLoss := by
      apply (rate_total_le_and_eq_iff xs optLoss (fun x => condLoss x (dec (T x))) hPointwiseLe).2.mpr
      intro x hx
      by_cases hPos : 0 < sampleMass19 (w x) outcomes
      · have hz : ∃ x' ∈ xs, T x' = T x ∧ 0 < sampleMass19 (w x') outcomes := ⟨x, hx, rfl, hPos⟩
        have hSpec := (Classical.choose_spec (hFib (T x) hz) x hx rfl hPos).2
        dsimp only [dec]
        rw [dif_pos hz]
        exact hSpec
      · have hMass0 : sampleMass19 (w x) outcomes = 0 := by omega
        have hZeroAll : ∀ a : Action, condLoss x a = 0 :=
          fun a => weightedOutcomeLoss19_eq_zero_of_mass_zero (w x) loss a outcomes hMass0
        dsimp only [optLoss]
        rw [listMinMenu19_eq_zero_of_const_zero _ _ hZeroAll, hZeroAll]
    change Rate.total xs (fun x => condLoss x (dec (T x))) = Rate.total xs optLoss; omega

/-- Separation between decision sufficiency (polyhedral Bayes risk) and full posterior
    sufficiency (strictly proper Brier scoring rule, even-sum witness `(s, p1, p2, r) = (20, 12, 18, 15)`):
    coarsening posteriors `12/20` and `18/20` to mean `15/20` incurs strictly positive Brier
    excess `360 > 0` (`Meaning.coarsening`), yet achieves **exact zero** 0-1 Bayes decision
    excess (`8 + 2 = 10 = 10`). -/
theorem decision_sufficient_not_posterior_sufficient :
    let s : Int := 20
    let p1 : Int := 12
    let p2 : Int := 18
    let r : Int := 15
    p1 ≠ p2 ∧
    Rate.total [p1, p2] (fun p => r - p) = 0 ∧
    Meaning.brier s r [p1, p2] - Rate.total [p1, p2] (fun p => Meaning.brier s p [p]) = 360 ∧
    0 < Meaning.brier s r [p1, p2] - Rate.total [p1, p2] (fun p => Meaning.brier s p [p]) ∧
    min (s - p1) p1 + min (s - p2) p2 = min ((s - p1) + (s - p2)) (p1 + p2) := by
  have hMean : Rate.total [(12 : Int), 18] (fun p => 15 - p) = 0 := by
    simp [Rate.total]
  have hCoarse := (Meaning.coarsening 20 15 15 [12, 18] (by omega) hMean).2
  have hRhs : (20 : Int) * Rate.total [(12 : Int), 18] (fun p => (15 - p) * (15 - p)) = 360 := by
    simp [Rate.total]
  rw [hRhs] at hCoarse
  refine ⟨by omega, hMean, hCoarse, by omega, ?_⟩
  decide

/-- Non-minimality of unnormalized likelihood vectors:
    proportional discrete weights `(2, 4)` vs `(4, 8)` have distinct raw likelihood vectors
    yet identical normalized posterior (`ScaledQ19.eqVal`) and identical Bayes optimal actions. -/
theorem unnormalized_likelihood_not_minimal_counterexample :
    let w1 : Bool → Nat := fun b => if b then 4 else 2
    let w2 : Bool → Nat := fun b => if b then 8 else 4
    let post1 : ScaledQ19 := ⟨4, 6, by omega⟩
    let post2 : ScaledQ19 := ⟨8, 12, by omega⟩
    let loss01 : Bool → Bool → Int := fun a y => if a = y then 0 else 1
    (w1 false, w1 true) ≠ (w2 false, w2 true) ∧
    post1.eqVal post2 ∧
    weightedOutcomeLoss19 w1 loss01 true [false, true] <
      weightedOutcomeLoss19 w1 loss01 false [false, true] ∧
    weightedOutcomeLoss19 w2 loss01 true [false, true] <
      weightedOutcomeLoss19 w2 loss01 false [false, true] := by
  refine ⟨by decide, rfl, by decide, by decide⟩

/-- Machine-proved counterexample showing `Meaning.sufficient` (requiring identical raw neural
    `Clocked.front`) is **strictly stronger** than task sufficiency (not necessary!):
    two valid checked inputs `x1, x2 : Clocked.Input sampleImg19` differ in irrelevant background
    slot 0 (`1 != 2`, so `Clocked.front x1 != Clocked.front x2`) while agreeing on operative legal
    slot 1 (`5 = 5`), so they satisfy `TaskEquiv19` and a 1-state representation `T : Input → Unit`
    achieves exact zero excess decision loss on both! -/
theorem meaning_sufficient_strictly_stronger_counterexample :
    ∃ (x1 x2 : Clocked.Input sampleImg19)
      (legal : Clocked.Input sampleImg19 → List Bool)
      (wcLoss : Clocked.Input sampleImg19 → Bool → Int)
      (T : Clocked.Input sampleImg19 → Unit)
      (dec : Unit → Bool),
      Clocked.front x1 ≠ Clocked.front x2 ∧
      TaskEquiv19 legal wcLoss x1 x2 ∧
      T x1 = T x2 ∧
      ∀ x ∈ [x1, x2],
        dec (T x) ∈ legal x ∧ ∀ b ∈ legal x, wcLoss x (dec (T x)) ≤ wcLoss x b := by
  let x1 := mkSampleInput19 1 [5] ⟨by omega, by omega⟩
  let x2 := mkSampleInput19 2 [5] ⟨by omega, by omega⟩
  let legal : Clocked.Input sampleImg19 → List Bool := fun _ => [false, true]
  let wcLoss : Clocked.Input sampleImg19 → Bool → Int := fun z act =>
    let operativeFact := (z.val.raw[1]?).getD 0
    if act then iabs (operativeFact - 5) else iabs (operativeFact - 5) + 10
  refine ⟨x1, x2, legal, wcLoss, (fun _ => ()), (fun _ => true), ?_, ?_, rfl, ?_⟩
  · intro hEqFront
    have h0 : Clocked.front x1 ⟨0, by decide⟩ = Clocked.front x2 ⟨0, by decide⟩ :=
      congrFun hEqFront ⟨0, by decide⟩
    rw [mkSampleInput19_front0 1 [5] ⟨by omega, by omega⟩,
        mkSampleInput19_front0 2 [5] ⟨by omega, by omega⟩] at h0
    omega
  · refine ⟨fun _ => Iff.rfl, ?_⟩
    intro a _ b _
    have hLossEq : ∀ u : Bool, wcLoss x1 u = wcLoss x2 u := by
      intro u
      cases u <;> rfl
    rw [hLossEq a, hLossEq b]
  · intro x hx
    rcases List.mem_cons.mp hx with rfl | hTail
    · refine ⟨by decide, ?_⟩
      intro b _
      cases b <;> decide
    · rcases List.mem_cons.mp hTail with rfl | hNil
      · refine ⟨by decide, ?_⟩
        intro b _
        cases b <;> decide
      · cases hNil

/-! ## 4. World-Level Causal Non-Clairvoyance & Anti-Prefill Smuggling Refutation -/

/-- Equality of observable world prefix at step `t`: identical observable input `xObs`
    and identical past external receipts `s < t`, leaving `yGold`, `teacherPriv`, and
    all present/future receipts `u >= t` completely unconstrained. -/
def SameObservablePrefix19 {f : Origin.Image} (t : Nat) (w1 w2 : World19 f) : Prop :=
  w1.xObs = w2.xObs ∧ ∀ s : Nat, s < t → w1.receipts s = w2.receipts s

/-- Semantic world-level causal non-clairvoyance predicate. -/
def NonClairvoyant19 {f : Origin.Image} {α : Type} (t : Nat) (op : World19 f → α) : Prop :=
  ∀ w1 w2 : World19 f, SameObservablePrefix19 t w1 w2 → op w1 = op w2

def collectPastReceipts19 {f : Origin.Image} (w : World19 f) : Nat → List Int
  | 0 => []
  | s + 1 => collectPastReceipts19 w s ++ [w.receipts s]

def prefixPacketAt19 {f : Origin.Image} (w : World19 f) (t : Nat) : Origin.Packet :=
  ⟨w.xObs.val.raw, w.xObs.val.seen ++ collectPastReceipts19 w t⟩

def evalCausalOperator19 {f : Origin.Image} {α : Type}
    (t : Nat) (kernel : Clocked.Input f → List Int → α) (w : World19 f) : α :=
  kernel w.xObs (collectPastReceipts19 w t)

/-- Arbitrary mutation of hidden gold truth, private teacher state, and future receipts `u >= t`. -/
def mutateHiddenAndFuture19 {f : Origin.Image} (w : World19 f) (t : Nat)
    (newGold newTeacherPriv : Int) (futurePatch : Nat → Int) : World19 f where
  xObs        := w.xObs
  yGold       := newGold
  teacherPriv := newTeacherPriv
  receipts    := fun u => if u < t then w.receipts u else futurePatch u

private theorem collectPastReceipts19_eq_of_samePrefix {f : Origin.Image}
    {w1 w2 : World19 f} :
    ∀ (t : Nat), (∀ s : Nat, s < t → w1.receipts s = w2.receipts s) →
      collectPastReceipts19 w1 t = collectPastReceipts19 w2 t := by
  intro t
  induction t with
  | zero =>
    intro _
    rfl
  | succ s ih =>
    intro hPast
    unfold collectPastReceipts19
    rw [ih (fun u hu => hPast u (by omega)), hPast s (by omega)]

theorem causal_operator_nonClairvoyant19 {f : Origin.Image} {α : Type}
    (t : Nat) (kernel : Clocked.Input f → List Int → α) :
    NonClairvoyant19 t (evalCausalOperator19 t kernel) := by
  intro w1 w2 hSame
  unfold evalCausalOperator19
  rw [hSame.1, collectPastReceipts19_eq_of_samePrefix t hSame.2]

/-- World-level causal invariance across `Spine19.evalMulti19`, `Spine19.evalMultiChecked19`,
    `Choice18.teacher`, and `Pack18.exec` (`Closure18` + `Spine19` unified carrier). -/
theorem causal_multiDAG_and_closure18_invariance19 {f : Origin.Image} {V : Type}
    (sem : Cell18.Sem V) (lift : Int → V) (g18 : Graph18.Graph) (extra : List Nat)
    (dag19 : MultiDAG19) (t : Nat) (w1 w2 : World19 f)
    (hSame : SameObservablePrefix19 t w1 w2) :
    let pkt1 := prefixPacketAt19 w1 t
    let pkt2 := prefixPacketAt19 w2 t
    pkt1 = pkt2 ∧
    evalMulti19 dag19 (Heads18.raw pkt1) = evalMulti19 dag19 (Heads18.raw pkt2) ∧
    evalMultiChecked19 dag19 (Heads18.raw pkt1) = evalMultiChecked19 dag19 (Heads18.raw pkt2) ∧
    Choice18.teacher sem (Closure18.feed lift) g18 pkt1 =
      Choice18.teacher sem (Closure18.feed lift) g18 pkt2 ∧
    Pack18.exec (Pack18.pack f extra g18) pkt1 =
      Pack18.exec (Pack18.pack f extra g18) pkt2 := by
  have hPkt : prefixPacketAt19 w1 t = prefixPacketAt19 w2 t := by
    unfold prefixPacketAt19
    have hRaw : w1.xObs.val = w2.xObs.val := congrArg Subtype.val hSame.1
    rw [hRaw, collectPastReceipts19_eq_of_samePrefix t hSame.2]
  dsimp only
  rw [hPkt]
  exact ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- **Main Causal Non-Clairvoyance Mutation Invariance Theorem**:
    any `NonClairvoyant19 t op` (in particular any `evalCausalOperator19 t kernel`) is strictly
    invariant under arbitrary mutations of `w.yGold`, `w.teacherPriv`, and all present/future
    receipts `w.receipts u` (`u >= t`). -/
theorem causal_mutation_invariance19 {f : Origin.Image} {α : Type}
    (t : Nat) (op : World19 f → α) (hNC : NonClairvoyant19 t op)
    (w : World19 f) (newGold newTeacherPriv : Int) (futurePatch : Nat → Int) :
    op (mutateHiddenAndFuture19 w t newGold newTeacherPriv futurePatch) = op w := by
  apply hNC
  refine ⟨rfl, ?_⟩
  intro s hs
  unfold mutateHiddenAndFuture19
  dsimp only
  rw [if_pos hs]

/-- Zero predictive advantage on unarrived receipt at step `t`:
    any `NonClairvoyant19 t` binary predictor guessing `w.receipts t ∈ {0, 1}` incurs weighted
    error at least `min wt0 wt1` across worlds differing solely at time `t`. -/
theorem nonClairvoyant_future_receipt_blindFloor19 {f : Origin.Image}
    (t : Nat) (pred : World19 f → Int) (hNC : NonClairvoyant19 t pred)
    (w : World19 f) (wt0 wt1 : Nat) :
    let w0 := mutateHiddenAndFuture19 w t w.yGold w.teacherPriv (fun u => if u = t then 0 else w.receipts u)
    let w1 := mutateHiddenAndFuture19 w t w.yGold w.teacherPriv (fun u => if u = t then 1 else w.receipts u)
    min wt0 wt1 ≤
      wt0 * (if pred w0 = w0.receipts t then 0 else 1) +
      wt1 * (if pred w1 = w1.receipts t then 0 else 1) := by
  dsimp only
  let w0 := mutateHiddenAndFuture19 w t w.yGold w.teacherPriv (fun u => if u = t then 0 else w.receipts u)
  let w1 := mutateHiddenAndFuture19 w t w.yGold w.teacherPriv (fun u => if u = t then 1 else w.receipts u)
  have hPred0 : pred w0 = pred w := causal_mutation_invariance19 t pred hNC w _ _ _
  have hPred1 : pred w1 = pred w := causal_mutation_invariance19 t pred hNC w _ _ _
  have hR0 : w0.receipts t = 0 := by
    unfold w0 mutateHiddenAndFuture19
    simp
  have hR1 : w1.receipts t = 1 := by
    unfold w1 mutateHiddenAndFuture19
    simp
  rw [hPred0, hPred1, hR0, hR1]
  by_cases hp0 : pred w = 0
  · rw [if_pos hp0, if_neg (by omega)]
    omega
  · rw [if_neg hp0]
    by_cases hp1 : pred w = 1
    · rw [if_pos hp1]
      omega
    · rw [if_neg hp1]
      omega

/-- Record with completely benign field names used in `fieldName_safe_still_smuggles_gold`. -/
structure BenignFeatureRecord19 where
  publicHeaderSlot : Int
  normalizedHint   : Int
  deriving DecidableEq

def benignLookingSmuggler19 (w : World19 sampleImg19) : BenignFeatureRecord19 where
  publicHeaderSlot := (w.xObs.val.raw[0]?).getD 0
  normalizedHint   := Teacher.clamp 7 w.yGold

def smuggledRawPacket19 (w : World19 sampleImg19) : Origin.Packet where
  raw  := [Teacher.clamp 7 w.yGold]
  seen := []

/-- **Syntactic Address-Check vs Semantic Non-Clairvoyance Counterexample (`fieldName_safe_still_smuggles_gold`)**:
    1. `sampleImg19` passes `Origin.screen = true`, `Origin.valid = true`, zero `.answer`,
       `.future`, `.table`, `.rerun`, or future `.receipt` addresses (`Clocked.blockAnswer` and
       `Clocked.blockFuture` clean!), and `Closure18.framed` holds on every packet;
    2. `benignLookingSmuggler19` uses only benign field names (`publicHeaderSlot`, `normalizedHint`);
    3. Yet `benignLookingSmuggler19` and `Origin.load sampleImg19 (smuggledRawPacket19 w)` vary
       directly with hidden `w.yGold` (`0` vs `1`) across worlds sharing identical `xObs` and
       identical `receipts`, and are **caught and refuted by `NonClairvoyant19`**! -/
theorem fieldName_safe_still_smuggles_gold (t : Nat) :
    let semInt : Cell18.Sem Int := ⟨id, fun _ x _ => x⟩
    Origin.screen sampleImg19 sampleImg19.code = true ∧
    Origin.valid sampleImg19.version 0 sampleImg19.code = true ∧
    (∀ n ∈ sampleImg19.code,
      n.left ≠ .answer ∧ n.left ≠ .future ∧ n.left ≠ .table ∧ n.left ≠ .rerun ∧
      n.right ≠ .answer ∧ n.right ≠ .future ∧ n.right ≠ .table ∧ n.right ≠ .rerun ∧
      ∀ j : Nat, n.tag.tick ≤ j → n.left ≠ .receipt j ∧ n.right ≠ .receipt j) ∧
    (∀ w : World19 sampleImg19,
      Choice18.Inputs semInt (Closure18.feed id) 0 (smuggledRawPacket19 w)) ∧
    (∃ w0 w1 : World19 sampleImg19,
      SameObservablePrefix19 t w0 w1 ∧
      Origin.load sampleImg19 (smuggledRawPacket19 w0) sampleImg19.code =
        some [(⟨1, 0, 0, 0, 0⟩, 0)] ∧
      Origin.load sampleImg19 (smuggledRawPacket19 w1) sampleImg19.code =
        some [(⟨1, 0, 0, 0, 0⟩, 1)] ∧
      benignLookingSmuggler19 w0 ≠ benignLookingSmuggler19 w1) ∧
    ¬ NonClairvoyant19 t benignLookingSmuggler19 ∧
    ¬ NonClairvoyant19 t (fun w =>
        Origin.load sampleImg19 (smuggledRawPacket19 w) sampleImg19.code) := by
  let semInt : Cell18.Sem Int := ⟨id, fun _ x _ => x⟩
  let xBase := mkSampleInput19 5 [] ⟨by omega, by omega⟩
  let w0 : World19 sampleImg19 := ⟨xBase, 0, 0, fun _ => 0⟩
  let w1 : World19 sampleImg19 := ⟨xBase, 1, 0, fun _ => 0⟩
  have hSame : SameObservablePrefix19 t w0 w1 := ⟨rfl, fun _ _ => rfl⟩
  have hLoad0 : Origin.load sampleImg19 (smuggledRawPacket19 w0) sampleImg19.code =
      some [(⟨1, 0, 0, 0, 0⟩, 0)] :=
    sampleImg19_load_eq 0 [] ⟨by omega, by omega⟩
  have hLoad1 : Origin.load sampleImg19 (smuggledRawPacket19 w1) sampleImg19.code =
      some [(⟨1, 0, 0, 0, 0⟩, 1)] :=
    sampleImg19_load_eq 1 [] ⟨by omega, by omega⟩
  have hBenignNe : benignLookingSmuggler19 w0 ≠ benignLookingSmuggler19 w1 := by decide
  refine ⟨rfl, rfl, ?_, ?_, ⟨w0, w1, hSame, hLoad0, hLoad1, hBenignNe⟩, ?_, ?_⟩
  · intro n hn
    simp only [sampleImg19] at hn
    rcases List.mem_cons.mp hn with rfl | hNil
    · refine ⟨by decide, by decide, by decide, by decide,
              by decide, by decide, by decide, by decide, ?_⟩
      intro _ _
      exact ⟨fun h => by cases h, fun h => by cases h⟩
    · cases hNil
  · intro w
    exact Closure18.framed semInt id (fun _ => rfl) (smuggledRawPacket19 w)
  · intro hNC
    exact hBenignNe (hNC w0 w1 hSame)
  · intro hNC
    have hEq := hNC w0 w1 hSame
    dsimp only at hEq; rw [hLoad0, hLoad1] at hEq
    cases hEq

/-! ## 5. Multi-Trajectory Viability, Unknown Legal Receipts, Viable-Set Margin & Teacher Error -/

/-- Teacher-independent normative task specification across all admissible unknown legal receipts. -/
structure TrueTaskSpec19 (State Action Receipt : Type) where
  admissibleReceipts : List Receipt
  stepLegal          : State → Action → Bool
  transition         : State → Action → Receipt → State
  terminalGoal       : State → Bool

def SatisfiesTrueTask19 {State Action Receipt : Type}
    (spec : TrueTaskSpec19 State Action Receipt) : State → List Action → Bool
  | s, [] => spec.terminalGoal s
  | s, a :: tr =>
    !spec.admissibleReceipts.isEmpty &&
    spec.stepLegal s a &&
    spec.admissibleReceipts.all (fun r =>
      SatisfiesTrueTask19 spec (spec.transition s a r) tr)

/-- Commutative two-obligation legal verification task (`checkTitle`, `checkPayment`, or
    `luckyShortcut`) facing unknown external agency receipt codes `[101, 202]`. -/
inductive VerificationAction19 where
  | checkTitle
  | checkPayment
  | luckyShortcut
  deriving DecidableEq

def dualObligationSpec19 : TrueTaskSpec19 (Bool × Bool) VerificationAction19 Int where
  admissibleReceipts := [101, 202]
  stepLegal          := fun _ _ => true
  transition         := fun s a r =>
    match a with
    | .checkTitle    => (true, s.2)
    | .checkPayment  => (s.1, true)
    | .luckyShortcut => if r = 101 then (true, true) else s
  terminalGoal       := fun s => s.1 && s.2

/-- **Multi-Trajectory & Unknown-Receipt Viability Theorem**:
    two distinct action trajectories `tr1 != tr2` (`[.checkTitle, .checkPayment]` vs
    `[.checkPayment, .checkTitle]`) both satisfy independent `TrueTaskSpec19` across ALL
    admissible unknown legal receipts `[101, 202]` (whereas naive step-0 imitation against
    `tr1` falsely penalizes `tr2`), while `luckyShortcut` succeeds on historical receipt `101`
    yet fails `SatisfiesTrueTask19` under unknown receipt `202`! -/
theorem multi_trajectory_unknown_receipt_viability19 :
    let s0 : Bool × Bool := (false, false)
    let tr1 : List VerificationAction19 := [.checkTitle, .checkPayment]
    let tr2 : List VerificationAction19 := [.checkPayment, .checkTitle]
    let trLucky : List VerificationAction19 := [.luckyShortcut]
    tr1 ≠ tr2 ∧
    tr1[0]? ≠ tr2[0]? ∧
    SatisfiesTrueTask19 dualObligationSpec19 s0 tr1 = true ∧
    SatisfiesTrueTask19 dualObligationSpec19 s0 tr2 = true ∧
    dualObligationSpec19.terminalGoal
      (dualObligationSpec19.transition s0 .luckyShortcut 101) = true ∧
    SatisfiesTrueTask19 dualObligationSpec19 s0 trLucky = false := by
  decide

/-- Action type for teacher-blindspot counterexample:
    `fastIssueOnRevoked` skips ancestor re-verification; `recheckAndRebind` re-acquires valid
    provenance before delivery. -/
inductive ProvenanceAction19 where
  | fastIssueOnRevoked
  | recheckAndRebind
  deriving DecidableEq

def provenanceTaskSpec19 : TrueTaskSpec19 Bool ProvenanceAction19 Int where
  admissibleReceipts := [0, 1]
  stepLegal          := fun parentValid act =>
    match act with
    | .fastIssueOnRevoked => parentValid
    | .recheckAndRebind   => true
  transition         := fun parentValid act _ =>
    match act with
    | .fastIssueOnRevoked => parentValid
    | .recheckAndRebind   => true
  terminalGoal       := fun validAtEnd => validAtEnd

/-- **Teacher-Error vs Independent Normative Acceptance Counterexample (`teacher_match_fails_true_task`)**:
    on state `parentValid = false` (revoked ancestor evidence), imperfect teacher `tErr`
    scores `.fastIssueOnRevoked ↦ 10 > 2 ↦ .recheckAndRebind`:
    1. Clone candidate `sClone` matches `tErr` with **zero imitation error** (`iabs = 0` on all
       actions, identical `Swap17.ballot` action choice), yet **fails `TrueTaskSpec19`**;
    2. Normatively guarded candidate `sGuarded` enforces `stepLegal` filtering, **disagrees**
       with `tErr`'s action choice, and **satisfies `TrueTaskSpec19`** across all receipts! -/
theorem teacher_match_fails_true_task :
    let sRevoked : Bool := false
    let fullMenu : List ProvenanceAction19 := [.fastIssueOnRevoked, .recheckAndRebind]
    let guardedMenu : List ProvenanceAction19 :=
      fullMenu.filter (provenanceTaskSpec19.stepLegal sRevoked)
    let tErr : ProvenanceAction19 → Int
      | .fastIssueOnRevoked => 10
      | .recheckAndRebind   => 2
    let sClone : ProvenanceAction19 → Int := tErr
    let sGuarded : ProvenanceAction19 → Int
      | .fastIssueOnRevoked => 0
      | .recheckAndRebind   => 5
    (∀ a : ProvenanceAction19, iabs (sClone a - tErr a) = 0) ∧
    Swap17.ballot sClone fullMenu = Swap17.ballot tErr fullMenu ∧
    Swap17.ballot sClone fullMenu = some .fastIssueOnRevoked ∧
    SatisfiesTrueTask19 provenanceTaskSpec19 sRevoked [.fastIssueOnRevoked] = false ∧
    Swap17.ballot sGuarded guardedMenu ≠ Swap17.ballot tErr fullMenu ∧
    Swap17.ballot sGuarded guardedMenu = some .recheckAndRebind ∧
    SatisfiesTrueTask19 provenanceTaskSpec19 sRevoked [.recheckAndRebind] = true := by
  refine ⟨?_, rfl, by decide, by decide, by decide, by decide, by decide⟩
  intro a
  cases a <;> rfl

/-- Concrete `Finite.Data` backend for teacher-decoupled terminal verification (`Closure18` bridge):
    initial state `false` represents revoked parent provenance; `.fastIssueOnRevoked` preserves
    `false`, whereas `.recheckAndRebind` establishes valid provenance `true`. -/
def provenanceBackend19 : Finite.Data Bool ProvenanceAction19 Unit Unit where
  initial   := [false]
  registers := [.fastIssueOnRevoked, .recheckAndRebind]
  program   := fun _ =>
    { ops      := []
      old      := fun _ => 0
      proposed := fun _ => 0
      center   := fun _ => 0
      width    := fun _ => 0
      focus    := .recheckAndRebind
      protect  := fun _ => 1 = 0
      permit   := 1 = 0
      setup    := 0
      resident := 0
      budget   := ⟨10, 10, 10⟩
      price    := 0 }
  propose   := fun _ => [.fastIssueOnRevoked, .recheckAndRebind]
  permit    := fun _ => false
  keep      := fun _ _ => false
  rights    := fun _ _ => true
  need      := fun _ => [()]
  check     := fun s _ => s
  cost      := fun _ _ _ _ => 0
  maximum   := 1
  env       := fun s a =>
    match a with
    | .fastIssueOnRevoked => [((), s)]
    | .recheckAndRebind   => [((), true)]

def provenanceInterfaceTask19 : Interfaces.Task Bool Unit where
  root     := ()
  required := fun _ u => u = ()
  holds    := fun z _ => z = true

/-- Direct wiring of teacher-decoupled terminal verification into `Closure18`'s `Interfaces.Task`
    and `Repair.traces`: zero-error teacher imitation fails `Interfaces.met`, while the guarded
    controller disagrees with the teacher and satisfies `Interfaces.met` on every trace. -/
theorem teacher_clone_fails_interfaces_met19 :
    let piTeacher : Repair.Controller Bool ProvenanceAction19 :=
      fun _ => some .fastIssueOnRevoked
    let piClone : Repair.Controller Bool ProvenanceAction19 := piTeacher
    let piGuarded : Repair.Controller Bool ProvenanceAction19 :=
      fun _ => some .recheckAndRebind
    piClone = piTeacher ∧
    piGuarded ≠ piTeacher ∧
    Rescue18.passes provenanceBackend19 piClone 1 = false ∧
    Rescue18.passes provenanceBackend19 piGuarded 1 = true ∧
    (∀ tr ∈ Repair.traces provenanceBackend19 piClone 1 provenanceBackend19.initial false,
      ¬ Interfaces.met provenanceInterfaceTask19 tr.2.2) ∧
    (∀ tr ∈ Repair.traces provenanceBackend19 piGuarded 1 provenanceBackend19.initial false,
      Interfaces.met provenanceInterfaceTask19 tr.2.2) := by
  let piClone : Repair.Controller Bool ProvenanceAction19 := fun _ => some .fastIssueOnRevoked
  let piGuarded : Repair.Controller Bool ProvenanceAction19 := fun _ => some .recheckAndRebind
  have hCloneTraces :
      Repair.traces provenanceBackend19 piClone 1 provenanceBackend19.initial false =
        [([(.fastIssueOnRevoked, (), false)], [false], false)] := rfl
  have hGuardedTraces :
      Repair.traces provenanceBackend19 piGuarded 1 provenanceBackend19.initial false =
        [([(.recheckAndRebind, (), true)], [true], true)] := rfl
  refine ⟨rfl, ?_, rfl, rfl, ?_, ?_⟩
  · intro hEq
    have hAt : (some ProvenanceAction19.recheckAndRebind) =
        (some ProvenanceAction19.fastIssueOnRevoked) :=
      congrFun hEq [false]
    cases hAt
  · intro tr hMem
    rw [hCloneTraces] at hMem
    rcases List.mem_cons.mp hMem with rfl | hNil
    · intro hMet
      cases hMet.1
    · cases hNil
  · intro tr hMem
    rw [hGuardedTraces] at hMem
    rcases List.mem_cons.mp hMem with rfl | hNil
    · exact ⟨rfl, fun _ _ => rfl⟩
    · cases hNil

/-- Counterexample refuting `Panel.separate` over-strength:
    on a 3-register image where `Reg 0` scores `10`, `Reg 1` scores `0`, and auxiliary `Reg 2`
    scores `0` with tolerance `E = 1`, `Panel.separate a 1 j` returns `false` (due to the tie
    between `Reg 1` and `Reg 2`), even though `Swap17.ballot` 100% uniquely selects `Reg 0`! -/
theorem panel_separate_overstrong_counterexample19 (f : Origin.Image) (a : Bridge.Slice f)
    (hLen : f.code.length = 3) (hd : Tickets.full a = true) (j : Nat)
    (v0 : Panel.value a j ⟨0, by omega⟩ = 10)
    (v1 : Panel.value a j ⟨1, by omega⟩ = 0)
    (v2 : Panel.value a j ⟨2, by omega⟩ = 0) :
    Panel.separate a 1 j = false ∧
    ∀ scores : Clocked.Reg f → Int, Heads18.Near scores (Panel.value a j) 1 →
      Swap17.ballot scores [⟨0, by omega⟩, ⟨1, by omega⟩] = some ⟨0, by omega⟩ := by
  let r0 : Clocked.Reg f := ⟨0, by omega⟩
  let r1 : Clocked.Reg f := ⟨1, by omega⟩
  let r2 : Clocked.Reg f := ⟨2, by omega⟩
  refine ⟨?_, ?_⟩
  · apply Bool.eq_false_iff.mpr
    intro hSep
    simp only [Panel.separate, List.all_eq_true, decide_eq_true_eq] at hSep
    have hPair := hSep r1 (Tickets.allHeads a hd r1) r2 (Tickets.allHeads a hd r2)
    rcases hPair with hEq | hLt | hGap
    · have hVal : r2.val = r1.val := congrArg Fin.val hEq
      dsimp only [r1, r2] at hVal
      omega
    · change Panel.value a j ⟨1, _⟩ < Panel.value a j ⟨2, _⟩ at hLt
      rw [v1, v2] at hLt
      omega
    · change 2 * 1 < Panel.value a j ⟨1, _⟩ - Panel.value a j ⟨2, _⟩ at hGap
      rw [v1, v2] at hGap
      omega
  · intro scores hNear
    have h0 := (iabs_le_iff _ _).mp (hNear r0)
    have h1 := (iabs_le_iff _ _).mp (hNear r1)
    change -1 ≤ scores r0 - Panel.value a j ⟨0, _⟩ ∧ scores r0 - Panel.value a j ⟨0, _⟩ ≤ 1 at h0
    change -1 ≤ scores r1 - Panel.value a j ⟨1, _⟩ ∧ scores r1 - Panel.value a j ⟨1, _⟩ ≤ 1 at h1
    rw [v0] at h0
    rw [v1] at h1
    have hNotLe : ¬ (-scores r1 ≤ -scores r0) := by omega
    change some (if -scores r1 ≤ -scores r0 then r1 else r0) = some r0
    rw [if_neg hNotLe]

/-- **Viable-Set vs Non-Viable-Set Necessary AND Sufficient (`↔`) Margin Theorem**:
    allowing multiple tied viable optimal trajectories `|viable| >= 2` and arbitrary ties among
    non-viable actions (fixing `Panel.separate`), EVERY perturbed score vector
    `|muHat(u) - mu(u)| <= rad(u)` places ALL `menu` maximizers inside `viable`
    **if and only if** every non-viable menu option `b ∉ viable` is strictly beaten by some
    `a ∈ viable` with margin `mu(a) - mu(b) > rad(a) + rad(b)` (BOTH directions proved!). -/
theorem viableSet_margin_iff19 {Action : Type} [DecidableEq Action]
    (menu viable : List Action)
    (hSub : ∀ a ∈ viable, a ∈ menu)
    (mu : Action → Int) (rad : Action → Nat) :
    (∀ muHat : Action → Int,
      (∀ u ∈ menu, iabs (muHat u - mu u) ≤ (rad u : Int)) →
      ∀ uStar ∈ menu, (∀ v ∈ menu, muHat v ≤ muHat uStar) → uStar ∈ viable) ↔
    (∀ b ∈ menu, b ∉ viable →
      ∃ a ∈ viable, (rad a : Int) + (rad b : Int) < mu a - mu b) := by
  constructor
  · intro hRobust b hbMenu hbNotViable
    apply Classical.byContradiction
    intro hNoMargin
    have hAllLe : ∀ a ∈ viable, mu a - (rad a : Int) ≤ mu b + (rad b : Int) := by
      intro a haViable
      by_cases hGt : (rad a : Int) + (rad b : Int) < mu a - mu b
      · exact False.elim (hNoMargin ⟨a, haViable, hGt⟩)
      · omega
    let muHat : Action → Int := fun u =>
      if u = b then mu b + (rad b : Int) else mu u - (rad u : Int)
    have hPerturb : ∀ u ∈ menu, iabs (muHat u - mu u) ≤ (rad u : Int) := by
      intro u _
      dsimp only [muHat]
      by_cases hub : u = b
      · subst hub
        rw [if_pos rfl]
        apply (iabs_le_iff _ _).mpr
        omega
      · rw [if_neg hub]
        apply (iabs_le_iff _ _).mpr
        omega
    cases hMenuEq : menu with
    | nil =>
      rw [hMenuEq] at hbMenu
      cases hbMenu
    | cons m0 mRest =>
      let uMax := Rate.pick (fun (_ : Unit) u => -muHat u) () m0 mRest
      have hPick := Rate.pickBest (fun (_ : Unit) u => -muHat u) () m0 mRest
      have huMaxMenu : uMax ∈ menu := by
        rw [hMenuEq]
        exact hPick.1
      have huMaxTop : ∀ v ∈ menu, muHat v ≤ muHat uMax := by
        intro v hv
        rw [hMenuEq] at hv
        have hNeg := hPick.2 v hv
        change -muHat uMax ≤ -muHat v at hNeg; omega
      have huMaxViable : uMax ∈ viable :=
        hRobust muHat hPerturb uMax huMaxMenu huMaxTop
      have huMaxNeB : uMax ≠ b := fun hEq => hbNotViable (hEq ▸ huMaxViable)
      have huMaxVal : muHat uMax = mu uMax - (rad uMax : Int) := by
        dsimp only [muHat]
        rw [if_neg huMaxNeB]
      have hbVal : muHat b = mu b + (rad b : Int) := by
        dsimp only [muHat]
        rw [if_pos rfl]
      have huMaxLeB : muHat uMax ≤ muHat b := by
        rw [huMaxVal, hbVal]
        exact hAllLe uMax huMaxViable
      have hbTop : ∀ v ∈ menu, muHat v ≤ muHat b :=
        fun v hv => Int.le_trans (huMaxTop v hv) huMaxLeB
      exact hbNotViable (hRobust muHat hPerturb b hbMenu hbTop)
  · intro hMargin muHat hPerturb uStar huStarMenu huStarTop
    apply Classical.byContradiction
    intro huNotViable
    obtain ⟨a, haViable, hGap⟩ := hMargin uStar huStarMenu huNotViable
    have haMenu : a ∈ menu := hSub a haViable
    have hBoundA := (iabs_le_iff _ _).mp (hPerturb a haMenu)
    have hBoundU := (iabs_le_iff _ _).mp (hPerturb uStar huStarMenu)
    have hTopA := huStarTop a haMenu
    omega

/-! ## 6. Explicit `Prop`-Parameterized `ExternalLegalObligationsA19` & Non-Vacuity Proof -/

/-- Explicit `Prop`-parameterized external legal, institutional, and physical provenance
    obligations for Group A: captures real-world normative and cryptographic preconditions
    that mathematics cannot invent, with concrete parameter bindings to `World19` and `State19`. -/
structure ExternalLegalObligationsA19 {f : Origin.Image}
    (w : World19 f)
    (ext : LegalStateExt19)
    (rule : StatuteRule19)
    (stageClosed : Bool)
    (authenticSourcePacket : Origin.Packet → Prop)
    (humanPrincipalAuthorized : Nat → Nat → Nat → Prop)
    (promulgatedStatuteEntry : Nat → Int → Int → Nat → Prop)
    (authorizedAdjudicator : Nat → Prop) : Prop where
  sourcePacketAuthenticated :
    authenticSourcePacket w.xObs.val
  authorityGrantedByHumanPrincipal :
    ∀ actCode ∈ ext.authorityMask,
      humanPrincipalAuthorized ext.matterId ext.matterVersion actCode
  statuteRegistryVerified :
    promulgatedStatuteEntry rule.ruleId rule.effFrom rule.effTo rule.authRank
  frozenVersionNoSameIdAliasSwap :
    ∀ e1 ∈ ext.evidenceLedger, ∀ e2 ∈ ext.evidenceLedger, e1.evId = e2.evId → e1 = e2
  stageClosureDispositionAuthorized :
    stageClosed = true → authorizedAdjudicator ext.matterId

/-- Non-vacuity AND non-triviality witness theorem for `ExternalLegalObligationsA19`:
    1. Satisfiable on an explicit inhabited Civil Code Art. 586 deposit case instance
       (reusable directly by `Closure19.nonVacuousConcreteInstance`);
    2. Refutable (`¬ ExternalLegalObligationsA19 ...`) when same-ID evidence meaning swap is
       injected, proving it is genuinely constraining! -/
theorem externalLegalObligationsA19_satisfiable_and_nontrivial :
    let pkt0 := mkSampleInput19 1 [28600, 30000] ⟨by omega, by omega⟩
    let w0 : World19 sampleImg19 := ⟨pkt0, 57200, 57200, fun _ => 0⟩
    let stamp0 : Panel.Stamp := ⟨1001, 1, 586, 1, 1, 0⟩
    let ev1 : EvidenceItem19 :=
      { evId := 1, sourceHash := 501, parentId := none, validStamp := stamp0,
        eventTime := 20260110, authRank := 3, claimKey := 1, claimVal := 30000, acknowledged := true }
    let ev1Tampered : EvidenceItem19 :=
      { evId := 1, sourceHash := 501, parentId := none, validStamp := stamp0,
        eventTime := 20260110, authRank := 3, claimKey := 1, claimVal := 99999, acknowledged := true }
    let claims0 := evalDepositDualClaims19 28600 30000 true 4200 1500
    let rule586 : StatuteRule19 :=
      { ruleId := 586, effFrom := 20210101, effTo := 20991231, authRank := 5, reqKeys := [1] }
    let extValid : LegalStateExt19 :=
      { matterId := 160, matterVersion := 1, caseTime := 20260115,
        subjects := [1, 2], relations := [(1, 1, 2)],
        evidenceLedger := [ev1], identifiedView := [],
        determination := .determined [(1, 30000)] claims0,
        phase := ⟨1, 2, false⟩, authorityMask := [10],
        repairRemaining := 1, openObligations := [],
        mode := .primary, stamp := stamp0 }
    let extAliasSwap : LegalStateExt19 :=
      { extValid with evidenceLedger := [ev1, ev1Tampered] }
    let authPkt : Origin.Packet → Prop := fun p => p.raw = [1, 28600, 30000]
    let humanAuth : Nat → Nat → Nat → Prop := fun m v act => m = 160 ∧ v = 1 ∧ act = 10
    let statuteReg : Nat → Int → Int → Nat → Prop :=
      fun rid lo hi rk => rid = 586 ∧ lo = 20210101 ∧ hi = 20991231 ∧ rk = 5
    let adjAuth : Nat → Prop := fun m => m = 160
    ExternalLegalObligationsA19 w0 extValid rule586 false authPkt humanAuth statuteReg adjAuth ∧
    ¬ ExternalLegalObligationsA19 w0 extAliasSwap rule586 false authPkt humanAuth statuteReg adjAuth := by
  refine ⟨?_, ?_⟩
  · refine ⟨rfl, ?_, ⟨rfl, rfl, rfl, rfl⟩, ?_, ?_⟩
    · intro actCode hMem
      rcases List.mem_cons.mp hMem with rfl | hNil
      · exact ⟨rfl, rfl, rfl⟩
      · cases hNil
    · intro e1 h1 e2 h2 _
      rcases List.mem_cons.mp h1 with rfl | hNil1
      · rcases List.mem_cons.mp h2 with rfl | hNil2
        · rfl
        · cases hNil2
      · cases hNil1
    · intro hClosed
      cases hClosed
  · intro hBad
    have hSwap := hBad.frozenVersionNoSameIdAliasSwap
      _ (List.mem_cons.mpr (Or.inl rfl))
      _ (List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl rfl)))) rfl
    have hVal : (30000 : Int) = 99999 := congrArg EvidenceItem19.claimVal hSwap
    omega

end GroupA19
