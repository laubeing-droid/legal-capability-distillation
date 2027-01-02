import ScanMeter285
namespace ScanGlobalBound285
open LiteralBoundaryScan ScanMeter285

def L (dict : List Word) := (dict.map hitLimit).sum
def meterUnit (dict : List Word) (K H : Nat) := 1+3*K+H+L dict

theorem token_mono (dict : List Word) (K : Nat) (st : State) (x : Tagged) :
    st.hits.length ≤ (feedToken dict K st x).hits.length := by
  by_cases h : st.pending.length = K
  · cases hp : st.pending with
    | nil => simp [hp] at h; simp [feedToken,hp,h]
    | cons y rest => simp [hp] at h; simp [feedToken,hp,h]
  · simp [feedToken,h]

theorem token_pending (dict : List Word) (K : Nat) (st : State) (x : Tagged)
    (h : st.pending.length ≤ K) : (feedToken dict K st x).pending.length ≤ K := by
  by_cases e : st.pending.length = K
  · cases hp : st.pending with
    | nil => simp [hp] at e; simp [feedToken,hp,e]
    | cons y rest => simp [hp] at e; simp [feedToken,hp,e]
  · simp [feedToken,e]; omega

theorem token_upper (dict : List Word) (K : Nat) (st : State) (x : Tagged)
    (h : st.pending.length ≤ K) :
    feedTokenWork dict K st x ≤ meterUnit dict K st.hits.length := by
  by_cases e : st.pending.length = K
  · cases hp : st.pending with
    | nil =>
      have b := hitsWork_bound dict st.nextPos [x]
      simp [hp] at e
      simp [feedTokenWork,meterUnit,L,hp,e]
      omega
    | cons y rest =>
      have b := hitsWork_bound dict st.nextPos (y::(rest++[x]))
      simp [hp] at e
      simp [feedTokenWork,meterUnit,L,hp,e]
      omega
  · simp [feedTokenWork,e,meterUnit]; omega

theorem list_properties (dict : List Word) (K : Nat) (xs : List Tagged) (st : State)
    (h : st.pending.length ≤ K) :
    st.hits.length ≤ (feedList dict K xs st).hits.length ∧
    (feedList dict K xs st).pending.length ≤ K ∧
    feedListWork dict K xs st ≤ xs.length * meterUnit dict K (feedList dict K xs st).hits.length := by
  induction xs generalizing st with
  | nil => simp [feedList,feedListWork,h]
  | cons x xs ih =>
    let mid := feedToken dict K st x
    let final := feedList dict K xs mid
    obtain ⟨hm,hp,hc⟩ := ih mid (token_pending dict K st x h)
    have hm0 := token_mono dict K st x
    change st.hits.length ≤ mid.hits.length at hm0
    change mid.hits.length ≤ final.hits.length at hm
    change final.pending.length ≤ K at hp
    change feedListWork dict K xs mid ≤ xs.length * meterUnit dict K final.hits.length at hc
    have hu := token_upper dict K st x h
    have m : meterUnit dict K st.hits.length ≤ meterUnit dict K final.hits.length := by
      unfold meterUnit; omega
    simp only [feedList,feedListWork,List.length_cons,Nat.add_mul,Nat.one_mul]
    change st.hits.length ≤ final.hits.length ∧ final.pending.length ≤ K ∧
      feedTokenWork dict K st x + feedListWork dict K xs mid ≤
        xs.length * meterUnit dict K final.hits.length + meterUnit dict K final.hits.length
    exact ⟨Nat.le_trans hm0 hm,hp,by omega⟩

def lookups (tbl : Table) (fs : List Frag) := (fs.map (lookupCells tbl)).sum

theorem frag_properties (tbl : Table) (dict : List Word) (K i : Nat) (fs : List Frag) (st : State)
    (h : st.pending.length ≤ K) :
    st.hits.length ≤ (feedFrags tbl dict K i fs st).hits.length ∧
    (feedFrags tbl dict K i fs st).pending.length ≤ K ∧
    feedFragsWork tbl dict K i fs st ≤ lookups tbl fs + readCost tbl fs +
      readCost tbl fs * meterUnit dict K (feedFrags tbl dict K i fs st).hits.length := by
  induction fs generalizing i st with
  | nil => simp [feedFrags,feedFragsWork,lookups,readCost,sumLen,h]
  | cons f fs ih =>
    let chunk := (expandFrag tbl f).map (fun s => (s,i))
    let mid := feedChunk dict K i (expandFrag tbl f) st
    let final := feedFrags tbl dict K (i+1) fs mid
    obtain ⟨m0,p0,c0⟩ := list_properties dict K chunk st h
    change st.hits.length ≤ mid.hits.length at m0
    change mid.pending.length ≤ K at p0
    change feedListWork dict K chunk st ≤ chunk.length * meterUnit dict K mid.hits.length at c0
    obtain ⟨m1,p1,c1⟩ := ih (i+1) mid p0
    change mid.hits.length ≤ final.hits.length at m1
    change final.pending.length ≤ K at p1
    change feedFragsWork tbl dict K (i+1) fs mid ≤ lookups tbl fs + readCost tbl fs +
      readCost tbl fs * meterUnit dict K final.hits.length at c1
    have hUnit : meterUnit dict K mid.hits.length ≤ meterUnit dict K final.hits.length := by
      unfold meterUnit; omega
    have c0' := Nat.le_trans c0 (Nat.mul_le_mul_left chunk.length hUnit)
    simp only [feedFrags,feedFragsWork,lookups,List.map_cons,List.sum_cons,readCost,sumLen,Nat.add_mul]
    change st.hits.length ≤ final.hits.length ∧ final.pending.length ≤ K ∧
      lookupCells tbl f + chunk.length + feedListWork dict K chunk st +
        feedFragsWork tbl dict K (i+1) fs mid ≤
      lookupCells tbl f + lookups tbl fs + ((expandFrag tbl f).length + readCost tbl fs) +
      ((expandFrag tbl f).length * meterUnit dict K final.hits.length +
      readCost tbl fs * meterUnit dict K final.hits.length)
    have cl : chunk.length = (expandFrag tbl f).length := by simp [chunk]
    rw [← cl]
    exact ⟨Nat.le_trans m0 m1,p1,by omega⟩

theorem flush_bound (dict : List Word) (pos : Nat) (hits : List Hit) (xs : List Tagged) :
    hits.length ≤ (flushAux dict pos hits xs).length ∧
    flushWork dict pos hits xs ≤ xs.length * ((flushAux dict pos hits xs).length + L dict) := by
  induction xs generalizing pos hits with
  | nil => simp [flushAux,flushWork]
  | cons x xs ih =>
    let mid := hits ++ hitsAt dict pos (x::xs)
    let out := flushAux dict (pos+1) mid xs
    obtain ⟨m,c⟩ := ih (pos+1) mid
    change mid.length ≤ out.length at m
    change flushWork dict (pos+1) mid xs ≤ xs.length * (out.length+L dict) at c
    have hm : hits.length ≤ mid.length := by simp [mid]
    have h := Nat.le_trans hm m
    have b := hitsWork_bound dict pos (x::xs)
    simp only [flushAux,flushWork,List.length_cons,Nat.add_mul,Nat.one_mul]
    change hits.length ≤ out.length ∧
      hits.length + hitsWork dict pos (x::xs) + flushWork dict (pos+1) mid xs ≤
      xs.length * (out.length + L dict) + (out.length + L dict)
    exact ⟨h,by unfold L at *; omega⟩

theorem total_output_sensitive (tbl : Table) (dict : List Word) (fs : List Frag) :
    let H := (segScan tbl dict fs).length
    let N := readCost tbl fs
    let K := maxLen dict
    (billedScan tbl dict fs).2 ≤ tableBuildCost tbl + (dict.map (fun w=>1+w.length)).sum +
      lookups tbl fs + N + N * meterUnit dict K H + K * (H+L dict) := by
  let K := maxLen dict
  let st := segScanState tbl dict fs
  let H := (segScan tbl dict fs).length
  obtain ⟨_,hp,fc⟩ := frag_properties tbl dict K 0 fs initialState (by simp [initialState])
  obtain ⟨hm,fl⟩ := flush_bound dict st.nextPos st.hits st.pending
  change st.pending.length ≤ K at hp
  change st.hits.length ≤ H at hm
  change flushWork dict st.nextPos st.hits st.pending ≤ st.pending.length * (H+L dict) at fl
  have fl' := Nat.le_trans fl (Nat.mul_le_mul_right (H+L dict) hp)
  have hUnit : meterUnit dict K st.hits.length ≤ meterUnit dict K H := by unfold meterUnit; omega
  have hmul := Nat.mul_le_mul_left (readCost tbl fs) hUnit
  change feedFragsWork tbl dict K 0 fs initialState ≤ lookups tbl fs + readCost tbl fs +
    readCost tbl fs * meterUnit dict K st.hits.length at fc
  change tableBuildCost tbl + (dict.map (fun w=>1+w.length)).sum +
    feedFragsWork tbl dict K 0 fs initialState + flushWork dict st.nextPos st.hits st.pending ≤
      tableBuildCost tbl + (dict.map (fun w=>1+w.length)).sum +
      lookups tbl fs + readCost tbl fs + readCost tbl fs * meterUnit dict K H + K * (H+L dict)
  omega
end ScanGlobalBound285
