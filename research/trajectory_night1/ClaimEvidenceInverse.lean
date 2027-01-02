import Std

namespace ClaimEvidenceInverse

inductive Role where
  | plaintiff
  | defendant
  | thirdParty
  deriving DecidableEq

inductive ExemptReason where
  | admittedByBoth
  | commonKnowledge
  | statutoryPresumption
  | effectiveJudgment
  deriving DecidableEq

inductive FactStatus where
  | alleged
  | admitted
  | proved
  | exempt (reason : ExemptReason)
  deriving DecidableEq

inductive Currency where
  | cny
  | usd
  | eur
  deriving DecidableEq

inductive DatePurpose where
  | filingDeadline
  | performanceDate
  | hearingDate
  | limitationStart
  deriving DecidableEq

inductive ReqTree where
  | leaf (sid : Nat)
  | merge (left right : ReqTree)
  | alternative (left right : ReqTree)
  deriving DecidableEq

structure QuoteSpan where
  start : Nat
  stop : Nat
  deriving DecidableEq

structure Claim where
  sid : Nat
  quote : QuoteSpan
  evs : List Nat
  deriving DecidableEq

structure EvEntry where
  eid : Nat
  targetSid : Nat
  deriving DecidableEq

structure Doc where
  role : Role
  tree : ReqTree
  currency : Currency
  amount : Nat
  day : Nat
  datePurpose : DatePurpose
  fact : FactStatus
  claims : List Claim
  evidence : List EvEntry
  deriving DecidableEq

/-- All exemption cases are enumerated here. -/
def exemptCatalog : List ExemptReason :=
  [ .admittedByBoth, .commonKnowledge, .statutoryPresumption, .effectiveJudgment ]

theorem exemptCatalog_complete (r : ExemptReason) : r ∈ exemptCatalog := by
  cases r <;> simp [exemptCatalog]

def requiresEvidence : FactStatus → Bool
  | .exempt _ => false
  | .alleged => true
  | .admitted => true
  | .proved => true

theorem exempt_does_not_require_evidence (r : ExemptReason) :
    requiresEvidence (.exempt r) = false := by
  rfl

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => (x == y) || memNat x ys

def nodupNat : List Nat → Bool
  | [] => true
  | x :: xs => !(memNat x xs) && nodupNat xs

def allB {α : Type} (p : α → Bool) : List α → Bool
  | [] => true
  | x :: xs => p x && allB p xs

def hasItems {α : Type} : List α → Bool
  | [] => false
  | _ :: _ => true

def claimSids : List Claim → List Nat
  | [] => []
  | c :: cs => c.sid :: claimSids cs

def evEntryIds : List EvEntry → List Nat
  | [] => []
  | e :: es => e.eid :: evEntryIds es

def treeLeaves : ReqTree → List Nat
  | .leaf sid => [sid]
  | .merge l r => treeLeaves l ++ treeLeaves r
  | .alternative l r => treeLeaves l ++ treeLeaves r

def lookupEv (eid : Nat) : List EvEntry → Option EvEntry
  | [] => none
  | e :: es => if e.eid = eid then some e else lookupEv eid es

def findClaim (sid : Nat) : List Claim → Option Claim
  | [] => none
  | c :: cs => if c.sid = sid then some c else findClaim sid cs

def quoteValidClaims : List Claim → Bool
  | [] => true
  | c :: cs => decide (c.quote.start ≤ c.quote.stop) && quoteValidClaims cs

def claimsNoDupSid (cs : List Claim) : Bool :=
  nodupNat (claimSids cs)

def claimsNoDupEvs : List Claim → Bool
  | [] => true
  | c :: cs => nodupNat c.evs && claimsNoDupEvs cs

def claimsHaveEvidence : List Claim → Bool
  | [] => true
  | c :: cs => hasItems c.evs && claimsHaveEvidence cs

def treeRefsValid (cs : List Claim) (t : ReqTree) : Bool :=
  allB (fun sid => memNat sid (claimSids cs)) (treeLeaves t)

def evsBoundIn (es : List EvEntry) (evs : List Nat) : Bool :=
  allB (fun eid =>
    match lookupEv eid es with
    | some _ => true
    | none => false) evs

def evsTargetAgree (sid : Nat) (es : List EvEntry) (evs : List Nat) : Bool :=
  allB (fun eid =>
    match lookupEv eid es with
    | some e => e.targetSid == sid
    | none => false) evs

def claimEvRefsBound (cs : List Claim) (es : List EvEntry) : Bool :=
  allB (fun c => evsBoundIn es c.evs) cs

def claimEvTargetsAgree (cs : List Claim) (es : List EvEntry) : Bool :=
  allB (fun c => evsTargetAgree c.sid es c.evs) cs

def evReferencedBy (cs : List Claim) (e : EvEntry) : Bool :=
  match findClaim e.targetSid cs with
  | some c => memNat e.eid c.evs
  | none => false

def evidenceTargetsReferenced (cs : List Claim) (es : List EvEntry) : Bool :=
  allB (evReferencedBy cs) es

inductive Error where
  | malformed
  | badQuoteSpan
  | duplicateClaimIds
  | duplicateEvidenceIds
  | duplicateEvidenceRef
  | badTreeReference
  | badEvidenceReference
  | wrongEvidenceTarget
  | missingEvidence
  deriving DecidableEq

def validateDoc (d : Doc) : Option Error :=
  if !(quoteValidClaims d.claims) then some .badQuoteSpan
  else if !(claimsNoDupSid d.claims) then some .duplicateClaimIds
  else if !(nodupNat (evEntryIds d.evidence)) then some .duplicateEvidenceIds
  else if !(claimsNoDupEvs d.claims) then some .duplicateEvidenceRef
  else if !(treeRefsValid d.claims d.tree) then some .badTreeReference
  else if !(claimEvRefsBound d.claims d.evidence) then some .badEvidenceReference
  else if !(claimEvTargetsAgree d.claims d.evidence) then some .wrongEvidenceTarget
  else if !(evidenceTargetsReferenced d.claims d.evidence) then some .wrongEvidenceTarget
  else if requiresEvidence d.fact && !(claimsHaveEvidence d.claims) then some .missingEvidence
  else none

def claimLinks : List Claim → List (Nat × Nat)
  | [] => []
  | c :: rest => c.evs.map (fun eid => (c.sid, eid)) ++ claimLinks rest

def docLinks (d : Doc) : List (Nat × Nat) :=
  claimLinks d.claims

def claimQuoteMap (d : Doc) : List (Nat × QuoteSpan) :=
  d.claims.map (fun c => (c.sid, c.quote))

def claimEvidenceMap (d : Doc) : List (Nat × List Nat) :=
  d.claims.map (fun c => (c.sid, c.evs))

def refIds (d : Doc) : List Nat :=
  (docLinks d).map (fun p => p.2)

def insertSorted (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y :: ys =>
      if x == y then y :: ys
      else if x < y then x :: y :: ys
      else y :: insertSorted x ys

def unionRefs : List Nat → List Nat
  | [] => []
  | x :: xs => insertSorted x (unionRefs xs)

def refUnion (d : Doc) : List Nat :=
  unionRefs (refIds d)

inductive Sym where
  | docOpen
  | docClose
  | fieldOpen
  | fieldClose
  | colon
  | listOpen
  | listClose
  | itemOpen
  | itemClose
  | tagRole
  | tagTree
  | tagCurrency
  | tagAmount
  | tagDate
  | tagFact
  | tagClaims
  | tagEvidence
  | roleTok (r : Role)
  | treeLeaf (sid : Nat)
  | treeMerge
  | treeAlternative
  | currencyTok (c : Currency)
  | numTok (n : Nat)
  | dateTok (day : Nat) (purpose : DatePurpose)
  | factTok (f : FactStatus)
  | claimTok (c : Claim)
  | evTok (e : EvEntry)
  deriving DecidableEq

def encTree : ReqTree → List Sym
  | .leaf sid => [Sym.treeLeaf sid]
  | .merge l r => encTree l ++ encTree r ++ [Sym.treeMerge]
  | .alternative l r => encTree l ++ encTree r ++ [Sym.treeAlternative]

def encField (tag : Sym) (payload : List Sym) : List Sym :=
  Sym.fieldOpen :: tag :: Sym.colon :: (payload ++ [Sym.fieldClose])

def encClaimItems : List Claim → List Sym
  | [] => []
  | c :: cs => Sym.itemOpen :: Sym.claimTok c :: Sym.itemClose :: encClaimItems cs

def encClaims (cs : List Claim) : List Sym :=
  Sym.listOpen :: (encClaimItems cs ++ [Sym.listClose])

def encEvItems : List EvEntry → List Sym
  | [] => []
  | e :: es => Sym.itemOpen :: Sym.evTok e :: Sym.itemClose :: encEvItems es

def encEvidence (es : List EvEntry) : List Sym :=
  Sym.listOpen :: (encEvItems es ++ [Sym.listClose])

def encAfterRole (d : Doc) : List Sym :=
  encField Sym.tagTree (encTree d.tree) ++
    (encField Sym.tagCurrency [Sym.currencyTok d.currency] ++
      (encField Sym.tagAmount [Sym.numTok d.amount] ++
        (encField Sym.tagDate [Sym.dateTok d.day d.datePurpose] ++
          (encField Sym.tagFact [Sym.factTok d.fact] ++
            (encField Sym.tagClaims (encClaims d.claims) ++
              (encField Sym.tagEvidence (encEvidence d.evidence) ++
                [Sym.docClose]))))))

def encDoc (d : Doc) : List Sym :=
  Sym.docOpen :: (encField Sym.tagRole [Sym.roleTok d.role] ++ encAfterRole d)

theorem encField_append (tag : Sym) (payload rest : List Sym) :
    encField tag payload ++ rest =
      Sym.fieldOpen :: tag :: Sym.colon :: (payload ++ (Sym.fieldClose :: rest)) := by
  simp [encField, List.append_assoc]

def parseTreeStack (st : List ReqTree) : List Sym → Option (ReqTree × List Sym)
  | Sym.treeLeaf sid :: rest => parseTreeStack (.leaf sid :: st) rest
  | Sym.treeMerge :: rest =>
      match st with
      | right :: left :: st' => parseTreeStack (.merge left right :: st') rest
      | _ => none
  | Sym.treeAlternative :: rest =>
      match st with
      | right :: left :: st' => parseTreeStack (.alternative left right :: st') rest
      | _ => none
  | Sym.fieldClose :: rest =>
      match st with
      | [t] => some (t, rest)
      | _ => none
  | _ => none

theorem parseTreeStack_append (t : ReqTree) (st : List ReqTree) (rest : List Sym) :
    parseTreeStack st (encTree t ++ rest) = parseTreeStack (t :: st) rest := by
  induction t generalizing st rest with
  | leaf sid =>
      simp [encTree, parseTreeStack]
  | merge l r ihl ihr =>
      calc
        parseTreeStack st (encTree (.merge l r) ++ rest)
            = parseTreeStack st (encTree l ++ (encTree r ++ (Sym.treeMerge :: rest))) := by
                simp [encTree, List.append_assoc]
        _ = parseTreeStack (l :: st) (encTree r ++ (Sym.treeMerge :: rest)) :=
              ihl st (encTree r ++ (Sym.treeMerge :: rest))
        _ = parseTreeStack (r :: l :: st) (Sym.treeMerge :: rest) :=
              ihr (l :: st) (Sym.treeMerge :: rest)
        _ = parseTreeStack (.merge l r :: st) rest := by
              simp [parseTreeStack]
  | alternative l r ihl ihr =>
      calc
        parseTreeStack st (encTree (.alternative l r) ++ rest)
            = parseTreeStack st (encTree l ++ (encTree r ++ (Sym.treeAlternative :: rest))) := by
                simp [encTree, List.append_assoc]
        _ = parseTreeStack (l :: st) (encTree r ++ (Sym.treeAlternative :: rest)) :=
              ihl st (encTree r ++ (Sym.treeAlternative :: rest))
        _ = parseTreeStack (r :: l :: st) (Sym.treeAlternative :: rest) :=
              ihr (l :: st) (Sym.treeAlternative :: rest)
        _ = parseTreeStack (.alternative l r :: st) rest := by
              simp [parseTreeStack]

theorem parseTree_payload_enc (t : ReqTree) (rest : List Sym) :
    parseTreeStack [] (encTree t ++ (Sym.fieldClose :: rest)) = some (t, rest) := by
  rw [parseTreeStack_append t [] (Sym.fieldClose :: rest)]
  simp [parseTreeStack]

def parseTreeField : List Sym → Option (ReqTree × List Sym)
  | Sym.fieldOpen :: Sym.tagTree :: Sym.colon :: rest => parseTreeStack [] rest
  | _ => none

theorem parseTreeField_enc (t : ReqTree) (rest : List Sym) :
    parseTreeField (encField Sym.tagTree (encTree t) ++ rest) = some (t, rest) := by
  simp [encField_append, parseTreeField, parseTree_payload_enc]

def parseClaimItems : List Sym → Option (List Claim × List Sym)
  | Sym.listClose :: rest => some ([], rest)
  | Sym.itemOpen :: Sym.claimTok c :: Sym.itemClose :: rest =>
      match parseClaimItems rest with
      | some (cs, rest2) => some (c :: cs, rest2)
      | none => none
  | _ => none

theorem parseClaimItems_enc (cs : List Claim) (rest : List Sym) :
    parseClaimItems (encClaimItems cs ++ (Sym.listClose :: rest)) = some (cs, rest) := by
  induction cs with
  | nil => simp [encClaimItems, parseClaimItems]
  | cons c cs ih =>
      simp [encClaimItems, parseClaimItems, ih]

def parseClaimsList : List Sym → Option (List Claim × List Sym)
  | Sym.listOpen :: rest => parseClaimItems rest
  | _ => none

theorem parseClaimsList_enc (cs : List Claim) (rest : List Sym) :
    parseClaimsList (encClaims cs ++ rest) = some (cs, rest) := by
  have h : encClaims cs ++ rest =
      Sym.listOpen :: (encClaimItems cs ++ (Sym.listClose :: rest)) := by
    simp [encClaims, List.append_assoc]
  rw [h]
  simp [parseClaimsList, parseClaimItems_enc]

def parseClaimsField : List Sym → Option (List Claim × List Sym)
  | Sym.fieldOpen :: Sym.tagClaims :: Sym.colon :: rest =>
      match parseClaimsList rest with
      | some (cs, Sym.fieldClose :: rest2) => some (cs, rest2)
      | _ => none
  | _ => none

theorem parseClaimsField_enc (cs : List Claim) (rest : List Sym) :
    parseClaimsField (encField Sym.tagClaims (encClaims cs) ++ rest) = some (cs, rest) := by
  simp [encField_append, parseClaimsField, parseClaimsList_enc]

def parseEvItems : List Sym → Option (List EvEntry × List Sym)
  | Sym.listClose :: rest => some ([], rest)
  | Sym.itemOpen :: Sym.evTok e :: Sym.itemClose :: rest =>
      match parseEvItems rest with
      | some (es, rest2) => some (e :: es, rest2)
      | none => none
  | _ => none

theorem parseEvItems_enc (es : List EvEntry) (rest : List Sym) :
    parseEvItems (encEvItems es ++ (Sym.listClose :: rest)) = some (es, rest) := by
  induction es with
  | nil => simp [encEvItems, parseEvItems]
  | cons e es ih =>
      simp [encEvItems, parseEvItems, ih]

def parseEvidenceList : List Sym → Option (List EvEntry × List Sym)
  | Sym.listOpen :: rest => parseEvItems rest
  | _ => none

theorem parseEvidenceList_enc (es : List EvEntry) (rest : List Sym) :
    parseEvidenceList (encEvidence es ++ rest) = some (es, rest) := by
  have h : encEvidence es ++ rest =
      Sym.listOpen :: (encEvItems es ++ (Sym.listClose :: rest)) := by
    simp [encEvidence, List.append_assoc]
  rw [h]
  simp [parseEvidenceList, parseEvItems_enc]

def parseEvidenceField : List Sym → Option (List EvEntry × List Sym)
  | Sym.fieldOpen :: Sym.tagEvidence :: Sym.colon :: rest =>
      match parseEvidenceList rest with
      | some (es, Sym.fieldClose :: rest2) => some (es, rest2)
      | _ => none
  | _ => none

theorem parseEvidenceField_enc (es : List EvEntry) (rest : List Sym) :
    parseEvidenceField (encField Sym.tagEvidence (encEvidence es) ++ rest) = some (es, rest) := by
  simp [encField_append, parseEvidenceField, parseEvidenceList_enc]

def parseRoleField : List Sym → Option (Role × List Sym)
  | Sym.fieldOpen :: Sym.tagRole :: Sym.colon :: Sym.roleTok r :: Sym.fieldClose :: rest =>
      some (r, rest)
  | _ => none

theorem parseRoleField_enc (r : Role) (rest : List Sym) :
    parseRoleField (encField Sym.tagRole [Sym.roleTok r] ++ rest) = some (r, rest) := by
  simp [encField_append, parseRoleField]

def parseCurrencyField : List Sym → Option (Currency × List Sym)
  | Sym.fieldOpen :: Sym.tagCurrency :: Sym.colon :: Sym.currencyTok c :: Sym.fieldClose :: rest =>
      some (c, rest)
  | _ => none

theorem parseCurrencyField_enc (c : Currency) (rest : List Sym) :
    parseCurrencyField (encField Sym.tagCurrency [Sym.currencyTok c] ++ rest) =
      some (c, rest) := by
  simp [encField_append, parseCurrencyField]

def parseAmountField : List Sym → Option (Nat × List Sym)
  | Sym.fieldOpen :: Sym.tagAmount :: Sym.colon :: Sym.numTok n :: Sym.fieldClose :: rest =>
      some (n, rest)
  | _ => none

theorem parseAmountField_enc (n : Nat) (rest : List Sym) :
    parseAmountField (encField Sym.tagAmount [Sym.numTok n] ++ rest) = some (n, rest) := by
  simp [encField_append, parseAmountField]

def parseDateField : List Sym → Option ((Nat × DatePurpose) × List Sym)
  | Sym.fieldOpen :: Sym.tagDate :: Sym.colon :: Sym.dateTok day p :: Sym.fieldClose :: rest =>
      some ((day, p), rest)
  | _ => none

theorem parseDateField_enc (day : Nat) (p : DatePurpose) (rest : List Sym) :
    parseDateField (encField Sym.tagDate [Sym.dateTok day p] ++ rest) =
      some ((day, p), rest) := by
  simp [encField_append, parseDateField]

def parseFactField : List Sym → Option (FactStatus × List Sym)
  | Sym.fieldOpen :: Sym.tagFact :: Sym.colon :: Sym.factTok f :: Sym.fieldClose :: rest =>
      some (f, rest)
  | _ => none

theorem parseFactField_enc (f : FactStatus) (rest : List Sym) :
    parseFactField (encField Sym.tagFact [Sym.factTok f] ++ rest) = some (f, rest) := by
  simp [encField_append, parseFactField]

def parseRaw : List Sym → Option Doc
  | Sym.docOpen :: rest =>
      match parseRoleField rest with
      | none => none
      | some (role, rest1) =>
          match parseTreeField rest1 with
          | none => none
          | some (tree, rest2) =>
              match parseCurrencyField rest2 with
              | none => none
              | some (currency, rest3) =>
                  match parseAmountField rest3 with
                  | none => none
                  | some (amount, rest4) =>
                      match parseDateField rest4 with
                      | none => none
                      | some ((day, datePurpose), rest5) =>
                          match parseFactField rest5 with
                          | none => none
                          | some (fact, rest6) =>
                              match parseClaimsField rest6 with
                              | none => none
                              | some (claims, rest7) =>
                                  match parseEvidenceField rest7 with
                                  | none => none
                                  | some (evidence, rest8) =>
                                      match rest8 with
                                      | [Sym.docClose] =>
                                          some {
                                            role := role,
                                            tree := tree,
                                            currency := currency,
                                            amount := amount,
                                            day := day,
                                            datePurpose := datePurpose,
                                            fact := fact,
                                            claims := claims,
                                            evidence := evidence
                                          }
                                      | _ => none
  | _ => none

theorem doc_eta (d : Doc) :
    ({ role := d.role,
       tree := d.tree,
       currency := d.currency,
       amount := d.amount,
       day := d.day,
       datePurpose := d.datePurpose,
       fact := d.fact,
       claims := d.claims,
       evidence := d.evidence } : Doc) = d := by
  cases d
  rfl

theorem parseRaw_encDoc (d : Doc) : parseRaw (encDoc d) = some d := by
  simp [encDoc, encAfterRole, parseRaw,
    parseRoleField_enc, parseTreeField_enc, parseCurrencyField_enc,
    parseAmountField_enc, parseDateField_enc, parseFactField_enc,
    parseClaimsField_enc, parseEvidenceField_enc]

def decode (ts : List Sym) : Except Error Doc :=
  match parseRaw ts with
  | none => .error .malformed
  | some d =>
      match validateDoc d with
      | none => .ok d
      | some e => .error e

def compareDoc (baseline cand : Doc) : Bool :=
  if cand = baseline then true else false

theorem compareDoc_true_iff (baseline cand : Doc) :
    compareDoc baseline cand = true ↔ cand = baseline := by
  unfold compareDoc
  by_cases h : cand = baseline
  · simp [h]
  · simp [h]

def checkAgainst (baseline : Doc) (ts : List Sym) : Bool :=
  match decode ts with
  | .ok cand => compareDoc baseline cand
  | .error _ => false

theorem decode_encode (d : Doc) (h : validateDoc d = none) :
    decode (encDoc d) = .ok d := by
  simp [decode, parseRaw_encDoc, h]

theorem checkAgainst_encoded_iff (baseline d : Doc) (hd : validateDoc d = none) :
    checkAgainst baseline (encDoc d) = true ↔ d = baseline := by
  unfold checkAgainst
  rw [decode_encode d hd]
  exact compareDoc_true_iff baseline d

theorem checkAgainst_pass_imp_eq (baseline : Doc) (ts : List Sym)
    (h : checkAgainst baseline ts = true) :
    ∃ cand : Doc, decode ts = .ok cand ∧ cand = baseline := by
  unfold checkAgainst at h
  cases hdec : decode ts with
  | error e =>
      simp [hdec] at h
  | ok cand =>
      have hcmp : compareDoc baseline cand = true := by
        simpa [hdec] using h
      refine ⟨cand, ?_⟩
      exact ⟨rfl, (compareDoc_true_iff baseline cand).mp hcmp⟩

theorem check_pass_fields_and_links (baseline : Doc) (ts : List Sym)
    (h : checkAgainst baseline ts = true) :
    ∃ cand : Doc,
      decode ts = .ok cand ∧
      cand.role = baseline.role ∧
      cand.tree = baseline.tree ∧
      cand.currency = baseline.currency ∧
      cand.amount = baseline.amount ∧
      cand.day = baseline.day ∧
      cand.datePurpose = baseline.datePurpose ∧
      cand.fact = baseline.fact ∧
      cand.claims = baseline.claims ∧
      cand.evidence = baseline.evidence ∧
      claimQuoteMap cand = claimQuoteMap baseline ∧
      claimEvidenceMap cand = claimEvidenceMap baseline ∧
      docLinks cand = docLinks baseline := by
  obtain ⟨cand, hrest⟩ := checkAgainst_pass_imp_eq baseline ts h
  obtain ⟨hdec, hEq⟩ := hrest
  refine ⟨cand, ?_⟩
  refine ⟨hdec, ?_⟩
  cases hEq
  simp

def missingRoleEncoding (d : Doc) : List Sym :=
  Sym.docOpen :: encAfterRole d

theorem missing_role_rejected (d : Doc) :
    decode (missingRoleEncoding d) = .error .malformed := by
  simp [missingRoleEncoding, decode, parseRaw, encAfterRole, encField, parseRoleField]

def duplicateRoleEncoding (d : Doc) : List Sym :=
  Sym.docOpen :: (encField Sym.tagRole [Sym.roleTok d.role] ++
    (encField Sym.tagRole [Sym.roleTok d.role] ++ encAfterRole d))

theorem duplicate_role_rejected (d : Doc) :
    decode (duplicateRoleEncoding d) = .error .malformed := by
  simp [duplicateRoleEncoding, decode, parseRaw, parseRoleField, parseTreeField, encField]

def q1 : QuoteSpan := { start := 0, stop := 10 }
def q2 : QuoteSpan := { start := 10, stop := 20 }

def c1 : Claim := { sid := 1, quote := q1, evs := [10, 11] }
def c2 : Claim := { sid := 2, quote := q2, evs := [20] }

def e10 : EvEntry := { eid := 10, targetSid := 1 }
def e11 : EvEntry := { eid := 11, targetSid := 1 }
def e20 : EvEntry := { eid := 20, targetSid := 2 }

def baseDoc : Doc :=
  { role := .plaintiff
    tree := .merge (.leaf 1) (.alternative (.leaf 2) (.leaf 1))
    currency := .cny
    amount := 100000
    day := 20260101
    datePurpose := .filingDeadline
    fact := .alleged
    claims := [c1, c2]
    evidence := [e10, e11, e20] }

theorem baseDoc_valid : validateDoc baseDoc = none := by
  decide

def c1Swap : Claim := { sid := 1, quote := q1, evs := [20] }
def c2Swap : Claim := { sid := 2, quote := q2, evs := [10, 11] }

def e10Swap : EvEntry := { eid := 10, targetSid := 2 }
def e11Swap : EvEntry := { eid := 11, targetSid := 2 }
def e20Swap : EvEntry := { eid := 20, targetSid := 1 }

def swapDoc : Doc :=
  { baseDoc with
    claims := [c1Swap, c2Swap]
    evidence := [e10Swap, e11Swap, e20Swap] }

theorem swap_valid : validateDoc swapDoc = none := by
  decide

theorem swap_refUnion_same : refUnion swapDoc = refUnion baseDoc := by
  decide

theorem swap_links_differ : docLinks swapDoc ≠ docLinks baseDoc := by
  decide

theorem swap_quote_positions_same : claimQuoteMap swapDoc = claimQuoteMap baseDoc := by
  decide

theorem swap_union_same_links_differ :
    refUnion swapDoc = refUnion baseDoc ∧ docLinks swapDoc ≠ docLinks baseDoc :=
  ⟨swap_refUnion_same, swap_links_differ⟩

/-
The counterexample keeps the quote spans and the union of evidence numbers fixed,
but swaps which sentence owns evidence 20 and evidence 10,11.  A union-only
summary therefore cannot distinguish baseDoc and swapDoc.  The comparison below
rejects the swap because it checks sentence-evidence links.  The model stores
only quote positions, not the free text inside those positions, so none of these
theorems asserts anything about free-text meaning.
-/
theorem swap_compare_fails :
    checkAgainst baseDoc (encDoc swapDoc) = false := by
  have hne : swapDoc ≠ baseDoc := by
    intro hEq
    exact swap_links_differ (congrArg docLinks hEq)
  simp [checkAgainst, decode_encode swapDoc swap_valid, compareDoc, hne]

def danglingDoc : Doc :=
  { role := .plaintiff
    tree := .leaf 1
    currency := .cny
    amount := 100
    day := 20260101
    datePurpose := .filingDeadline
    fact := .alleged
    claims :=
      [ { sid := 1, quote := { start := 0, stop := 5 }, evs := [99] } ]
    evidence := [] }

theorem dangling_validate : validateDoc danglingDoc = some .badEvidenceReference := by
  decide

theorem dangling_evidence_rejected :
    decode (encDoc danglingDoc) = .error .badEvidenceReference := by
  simp [decode, parseRaw_encDoc, dangling_validate]

def wrongTargetDoc : Doc :=
  { role := .plaintiff
    tree := .alternative (.leaf 1) (.leaf 2)
    currency := .cny
    amount := 100
    day := 20260101
    datePurpose := .filingDeadline
    fact := .alleged
    claims :=
      [ { sid := 1, quote := { start := 0, stop := 5 }, evs := [7] },
        { sid := 2, quote := { start := 5, stop := 9 }, evs := [8] } ]
    evidence :=
      [ { eid := 7, targetSid := 2 },
        { eid := 8, targetSid := 2 } ] }

theorem wrong_target_validate : validateDoc wrongTargetDoc = some .wrongEvidenceTarget := by
  decide

theorem wrong_target_rejected :
    decode (encDoc wrongTargetDoc) = .error .wrongEvidenceTarget := by
  simp [decode, parseRaw_encDoc, wrong_target_validate]

def badTreeDoc : Doc :=
  { baseDoc with tree := .leaf 9 }

theorem bad_tree_validate : validateDoc badTreeDoc = some .badTreeReference := by
  decide

theorem bad_tree_ref_rejected :
    decode (encDoc badTreeDoc) = .error .badTreeReference := by
  simp [decode, parseRaw_encDoc, bad_tree_validate]

def duplicateClaimDoc : Doc :=
  { baseDoc with claims := [c1, c1, c2] }

theorem duplicate_claim_validate : validateDoc duplicateClaimDoc = some .duplicateClaimIds := by
  decide

theorem duplicate_claim_rejected :
    decode (encDoc duplicateClaimDoc) = .error .duplicateClaimIds := by
  simp [decode, parseRaw_encDoc, duplicate_claim_validate]

def noEvidenceDoc : Doc :=
  { role := .plaintiff
    tree := .merge (.leaf 1) (.leaf 2)
    currency := .cny
    amount := 100
    day := 20260101
    datePurpose := .filingDeadline
    fact := .alleged
    claims :=
      [ { sid := 1, quote := { start := 0, stop := 3 }, evs := [] },
        { sid := 2, quote := { start := 3, stop := 6 }, evs := [] } ]
    evidence := [] }

theorem no_evidence_validate : validateDoc noEvidenceDoc = some .missingEvidence := by
  decide

theorem missing_evidence_rejected :
    decode (encDoc noEvidenceDoc) = .error .missingEvidence := by
  simp [decode, parseRaw_encDoc, no_evidence_validate]

def exemptDoc : Doc :=
  { noEvidenceDoc with fact := .exempt .admittedByBoth }

theorem exempt_doc_valid : validateDoc exemptDoc = none := by
  decide

theorem exempt_doc_decodes :
    decode (encDoc exemptDoc) = .ok exemptDoc := by
  exact decode_encode exemptDoc exempt_doc_valid

end ClaimEvidenceInverse
