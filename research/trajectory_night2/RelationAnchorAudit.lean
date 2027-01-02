import AliasFence36

namespace RelationAnchorAudit
open LinkedRedactionCheck AliasFence36

-- Existing typed source edge is retained; the independent additional fields
-- attach to exactly that stable edge ID. Group keys are not actual bank digits.
structure Row where
  edge : Edge
  tailGroup : Nat
  debtGroup : Nat
  currency : Nat
  rate : Rat
  arabicValue : Rat
  wordsValue : Rat
  deriving DecidableEq,Repr

abbrev Table := List (Nat × Nat)

def forwardGroup (t : Table) (k : Nat) : Option Nat :=
  (t.find? (fun p => p.1 == k)).map Prod.snd

def backwardGroup (t : Table) (k : Nat) : Option Nat :=
  (t.find? (fun p => p.2 == k)).map Prod.fst

def groupCode (t : Table) (k : Nat) : Nat := (forwardGroup t k).getD 0

def groupOK (t : Table) (k : Nat) : Bool :=
  (forwardGroup t k).isSome && decide (backwardGroup t (groupCode t k) = some k)

theorem group_roundtrip (t : Table) (k : Nat) (h : groupOK t k = true) :
    backwardGroup t (groupCode t k) = some k := by
  exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

theorem group_no_merge (t : Table) (a b : Nat)
    (ha : groupOK t a = true) (hb : groupOK t b = true)
    (e : groupCode t a = groupCode t b) : a = b := by
  have x := group_roundtrip t a ha
  rw [e,group_roundtrip t b hb] at x
  exact (Option.some.inj x).symm

def unmapEntity (p : Plan) (k : Nat) : Nat := ((undo p k).map Cand.ent).getD 0

theorem endpoint_roundtrip {s : Source} {w : World} {plans : List Plan} {p : Plan}
    (h : p ∈ screen s w plans) {i : Nat} {c : Cand}
    (hc : findCand p.choices i = some c) :
    unmapEntity p (mapEnt p i) = i := by
  have mc := findCand_some_mem hc
  have eq := lookup_id hc
  have back := ((row_cert h mc).2 c.fake (by simp [symbols])).2
  simp [unmapEntity,mapEnt,hc,back,eq]

def encode (p : Plan) (tail debt : Table) (r : Row) : Row :=
  ⟨mapEdge p r.edge, groupCode tail r.tailGroup, groupCode debt r.debtGroup,
    r.currency,r.rate,r.arabicValue,r.wordsValue⟩

def recover (p : Plan) (tail debt : Table) (r : Row) : Row :=
  ⟨{ r.edge with srcEnt := unmapEntity p r.edge.srcEnt, dstEnt := unmapEntity p r.edge.dstEnt },
    (backwardGroup tail r.tailGroup).getD 0, (backwardGroup debt r.debtGroup).getD 0,
    r.currency,r.rate,r.arabicValue,r.wordsValue⟩

theorem row_roundtrip {s : Source} {w : World} {plans : List Plan} {p : Plan}
    (accepted : p ∈ screen s w plans) (tail debt : Table) (r : Row)
    (he : r.edge ∈ w.edges) (ht : groupOK tail r.tailGroup = true)
    (hd : groupOK debt r.debtGroup = true) :
    recover p tail debt (encode p tail debt r) = r := by
  have old := (selected_iff s w plans p).mp accepted |>.1.2
  obtain ⟨⟨cs,hs⟩,⟨ct,ht'⟩⟩ := qualified_edge_endpoints old he
  have rs := endpoint_roundtrip accepted hs
  have rt := endpoint_roundtrip accepted ht'
  cases r with
  | mk e tg dg currency rate ar wo =>
    simp only [encode,recover,mapEdge] at *
    rw [group_roundtrip tail tg ht,group_roundtrip debt dg hd]
    simp [rs,rt]

def independentlyAnchored (w : World) (rows : List Row) : Bool :=
  decide (w.edges = rows.map Row.edge ∧ (rows.map (fun r => r.edge.id)).Nodup)

def keptRows (p : Plan) (tail debt : Table) (rows : List Row) : List Row :=
  rows.map (encode p tail debt)

def approved (s : Source) (w : World) (plans : List Plan) (p : Plan)
    (tail debt : Table) (rows candidate : List Row) : Bool :=
  (screen s w plans).contains p && decide (p.shift = 0) &&
  independentlyAnchored w rows &&
  rows.all (fun r => groupOK tail r.tailGroup && groupOK debt r.debtGroup) &&
  decide (candidate = keptRows p tail debt rows)

theorem approved_iff (s : Source) (w : World) (plans : List Plan) (p : Plan)
    (tail debt : Table) (rows candidate : List Row) :
    approved s w plans p tail debt rows candidate = true ↔
    (p ∈ screen s w plans ∧ p.shift = 0) ∧
    (w.edges = rows.map Row.edge ∧ (rows.map (fun r => r.edge.id)).Nodup) ∧
    (∀ r ∈ rows, groupOK tail r.tailGroup = true ∧ groupOK debt r.debtGroup = true) ∧
    candidate = keptRows p tail debt rows := by
  simp [approved,independentlyAnchored,List.all_eq_true,Bool.and_eq_true, and_assoc]

theorem all_source_rows {s : Source} {w : World} {plans : List Plan} {p : Plan}
    {tail debt : Table} {rows candidate : List Row}
    (h : approved s w plans p tail debt rows candidate = true) :
    candidate.map (recover p tail debt) = rows := by
  obtain ⟨⟨pOK,zero⟩,⟨edgeEq,ids⟩,keys,eq⟩ :=
    (approved_iff s w plans p tail debt rows candidate).mp h
  rw [eq]
  unfold keptRows
  rw [List.map_map]
  have each (r : Row) (m : r ∈ rows) : recover p tail debt (encode p tail debt r) = r := by
    have e : r.edge ∈ w.edges := by
      rw [edgeEq]; exact List.mem_map.mpr ⟨r,m,rfl⟩
    exact row_roundtrip pOK tail debt r e (keys r m).1 (keys r m).2
  calc
    List.map (recover p tail debt ∘ encode p tail debt) rows = List.map id rows := by
      apply List.map_congr_left
      exact each
    _ = rows := List.map_id _

theorem no_shift {s : Source} {w : World} {plans : List Plan} {p : Plan}
    {tail debt : Table} {rows candidate : List Row}
    (h : approved s w plans p tail debt rows candidate = true) : p.shift = 0 :=
  ((approved_iff s w plans p tail debt rows candidate).mp h).1.2

theorem same_financial_fields (p : Plan) (tail debt : Table) (r : Row) :
    (encode p tail debt r).edge.id = r.edge.id ∧
    (encode p tail debt r).edge.srcDoc = r.edge.srcDoc ∧
    (encode p tail debt r).edge.dstDoc = r.edge.dstDoc ∧
    (encode p tail debt r).edge.kind = r.edge.kind ∧
    (encode p tail debt r).edge.amount = r.edge.amount ∧
    (encode p tail debt r).currency = r.currency ∧
    (encode p tail debt r).rate = r.rate ∧
    (encode p tail debt r).arabicValue = r.arabicValue ∧
    (encode p tail debt r).wordsValue = r.wordsValue := by
  exact ⟨rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem distinct_rows {s : Source} {w : World} {plans : List Plan} {p : Plan}
    {tail debt : Table} {rows candidate : List Row}
    (h : approved s w plans p tail debt rows candidate = true) {a b : Row}
    (ha : a ∈ rows) (hb : b ∈ rows)
    (same : encode p tail debt a = encode p tail debt b) : a = b := by
  obtain ⟨⟨pOK,zero⟩,⟨edgeEq,ids⟩,keys,eq⟩ :=
    (approved_iff s w plans p tail debt rows candidate).mp h
  have recoverRow (r : Row) (m : r ∈ rows) : recover p tail debt (encode p tail debt r) = r := by
    have e : r.edge ∈ w.edges := by
      rw [edgeEq]; exact List.mem_map.mpr ⟨r,m,rfl⟩
    exact row_roundtrip pOK tail debt r e (keys r m).1 (keys r m).2
  have x := recoverRow a ha
  rw [same,recoverRow b hb] at x
  exact x.symm

-- Two source groups with a shared public token cannot both be certified.
theorem collision : groupOK [(1,7),(2,7)] 1 = true ∧ groupOK [(1,7),(2,7)] 2 = false := by decide

end RelationAnchorAudit
