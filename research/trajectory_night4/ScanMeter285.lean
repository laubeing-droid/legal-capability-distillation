import SourceAnchors285
namespace ScanMeter285
open LiteralBoundaryScan

-- Unit list-cell visits/comparisons/materialization. Nat bit widths are billed externally.
def wordCmp : Word → List Tagged → Nat
  | [],_ => 0
  | _::_,[] => 0
  | a::as,(b,_)::bs => 1 + if a=b then wordCmp as bs else 0

theorem wordCmp_bound (w : Word) (xs : List Tagged) : wordCmp w xs ≤ w.length := by
  induction w generalizing xs with
  | nil => simp [wordCmp]
  | cons a as ih =>
    cases xs with
    | nil => simp [wordCmp]
    | cons b bs =>
      rcases b with ⟨s,t⟩
      by_cases h : a=s
      · simp [wordCmp,h]; have p := ih bs; omega
      · simp [wordCmp,h]

def tagLookup : Nat → List Nat → Nat
  | _,[] => 0
  | a,b::bs => 1 + if a=b then 0 else tagLookup a bs

theorem tagLookup_bound (a : Nat) (xs : List Nat) : tagLookup a xs ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons b bs ih => by_cases h : a=b <;> simp [tagLookup,h] <;> omega

theorem dedup_size (xs : List Nat) : (dedup xs).length ≤ xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    unfold dedup
    cases h : memNat x (dedup xs) <;> simp [h] <;> omega

def dedupWork : List Nat → Nat
  | [] => 0
  | x::xs => 1 + dedupWork xs + tagLookup x (dedup xs)

theorem dedupWork_quadratic (xs : List Nat) : dedupWork xs ≤ xs.length*xs.length := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have tag := Nat.le_trans (tagLookup_bound x (dedup xs)) (dedup_size xs)
    simp only [dedupWork,List.length_cons,Nat.add_mul,Nat.mul_add,Nat.one_mul,Nat.mul_one]
    omega

def reportWrite (h : Hit) : Nat := 1 + h.pat.length + h.frags.length

def hitsWork (dict : List Word) (pos : Nat) (xs : List Tagged) : Nat :=
  match dict with
  | [] => 0
  | w::ws =>
    1 + wordCmp w xs +
      (if startsWithT w xs then
        (rawTags w.length xs).length + dedupWork (rawTags w.length xs) +
          reportWrite ⟨pos,pos+w.length,w,hitFrags w.length xs⟩
       else 0) + hitsWork ws pos xs

theorem rawTag_bound (n : Nat) (xs : List Tagged) : (rawTags n xs).length ≤ n := by
  rw [SourceAnchors285.rawTags_exact,List.length_map,List.length_take]
  exact Nat.min_le_left _ _

def hitLimit (w : Word) : Nat := 2+4*w.length+w.length*w.length

theorem hitsWork_bound (dict : List Word) (pos : Nat) (xs : List Tagged) :
    hitsWork dict pos xs ≤ (dict.map hitLimit).sum := by
  induction dict with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    have c := wordCmp_bound w xs
    have ht := rawTag_bound w.length xs
    have hd := dedupWork_quadratic (rawTags w.length xs)
    have hsq := Nat.mul_le_mul ht ht
    have hf : (hitFrags w.length xs).length ≤ w.length :=
      Nat.le_trans (dedup_size _) ht
    by_cases h : startsWithT w xs = true
    · simp only [hitsWork,h,if_true,List.map_cons,List.sum_cons,hitLimit,reportWrite]
      omega
    · simp [hitsWork,h,hitLimit]
      omega

theorem hits_write_lower (dict : List Word) (pos : Nat) (xs : List Tagged) :
    (hitsAt dict pos xs).length ≤ hitsWork dict pos xs := by
  induction dict with
  | nil => exact Nat.le_refl _
  | cons w ws ih =>
    by_cases h : startsWithT w xs = true
    · simp only [hitsAt,h,if_true,List.length_cons,hitsWork,reportWrite]
      omega
    · simp [hitsAt,h,hitsWork]
      omega

def feedTokenWork (dict : List Word) (K : Nat) (st : State) (x : Tagged) : Nat :=
  1 + st.pending.length +
  if st.pending.length = K then
    match st.pending with
    | [] => st.hits.length + hitsWork dict st.nextPos [x]
    | y::rest => rest.length + st.pending.length + st.hits.length +
      hitsWork dict st.nextPos ((y::rest)++[x])
  else st.pending.length

def feedListWork (dict : List Word) (K : Nat) : List Tagged → State → Nat
  | [],_ => 0
  | x::xs,st => feedTokenWork dict K st x + feedListWork dict K xs (feedToken dict K st x)

def lookupCells (tbl : Table) (f : Frag) : Nat := min (f.lit+1) tbl.length

def feedFragsWork (tbl : Table) (dict : List Word) (K : Nat) : Nat → List Frag → State → Nat
  | _,[],_ => 0
  | i,f::fs,st =>
    let chunk := (expandFrag tbl f).map (fun s => (s,i))
    lookupCells tbl f + chunk.length + feedListWork dict K chunk st +
      feedFragsWork tbl dict K (i+1) fs (feedChunk dict K i (expandFrag tbl f) st)

def flushWork (dict : List Word) : Nat → List Hit → List Tagged → Nat
  | _,_,[] => 0
  | pos,hits,x::xs => hits.length + hitsWork dict pos (x::xs) +
    flushWork dict (pos+1) (hits ++ hitsAt dict pos (x::xs)) xs

def billedScan (tbl : Table) (dict : List Word) (fs : List Frag) : List Hit × Nat :=
  let K := maxLen dict
  let st := segScanState tbl dict fs
  (flushAux dict st.nextPos st.hits st.pending,
    tableBuildCost tbl + (dict.map (fun w => 1+w.length)).sum +
    feedFragsWork tbl dict K 0 fs initialState + flushWork dict st.nextPos st.hits st.pending)

theorem billedScan_same_actual (tbl : Table) (dict : List Word) (fs : List Frag) :
    (billedScan tbl dict fs).1 = segScan tbl dict fs := rfl

theorem feedToken_writes (dict : List Word) (K : Nat) (st : State) (x : Tagged) :
    (feedToken dict K st x).hits.length ≤ st.hits.length + feedTokenWork dict K st x := by
  by_cases h : st.pending.length = K
  · cases hp : st.pending with
    | nil =>
      have b := hits_write_lower dict st.nextPos [x]
      simp [hp] at h
      simp [feedToken,feedTokenWork,hp,h]; omega
    | cons y rest =>
      have b := hits_write_lower dict st.nextPos (y::(rest++[x]))
      simp [hp] at h
      simp [feedToken,feedTokenWork,hp,h]; omega
  · simp [feedToken,feedTokenWork,h]

theorem feedList_writes (dict : List Word) (K : Nat) (xs : List Tagged) (st : State) :
    (feedList dict K xs st).hits.length ≤ st.hits.length + feedListWork dict K xs st := by
  induction xs generalizing st with
  | nil => simp [feedList,feedListWork]
  | cons x xs ih =>
    have h := ih (feedToken dict K st x)
    have b := feedToken_writes dict K st x
    simp only [feedList,feedListWork]
    omega

theorem feedFrags_writes (tbl : Table) (dict : List Word) (K i : Nat) (fs : List Frag) (st : State) :
    (feedFrags tbl dict K i fs st).hits.length ≤ st.hits.length + feedFragsWork tbl dict K i fs st := by
  induction fs generalizing i st with
  | nil => simp [feedFrags,feedFragsWork]
  | cons f fs ih =>
    let w := expandFrag tbl f
    let chunk := w.map fun s => (s,i)
    have h := ih (i+1) (feedChunk dict K i w st)
    have b : (feedChunk dict K i w st).hits.length ≤
      st.hits.length + feedListWork dict K chunk st := feedList_writes dict K chunk st
    simp only [feedFrags,feedFragsWork]
    change (feedFrags tbl dict K (i+1) fs (feedChunk dict K i w st)).hits.length ≤
      st.hits.length + (lookupCells tbl f + chunk.length + feedListWork dict K chunk st +
       feedFragsWork tbl dict K (i+1) fs (feedChunk dict K i w st))
    omega

theorem flush_writes (dict : List Word) (pos : Nat) (hits : List Hit) (xs : List Tagged) :
    (flushAux dict pos hits xs).length ≤ hits.length + flushWork dict pos hits xs := by
  induction xs generalizing pos hits with
  | nil => simp [flushAux,flushWork]
  | cons x xs ih =>
    have h := ih (pos+1) (hits ++ hitsAt dict pos (x::xs))
    have b := hits_write_lower dict pos (x::xs)
    simp only [flushAux,flushWork]
    rw [List.length_append] at h
    omega

theorem billed_output_lower (tbl : Table) (dict : List Word) (fs : List Frag) :
    (billedScan tbl dict fs).1.length ≤ (billedScan tbl dict fs).2 := by
  let st := segScanState tbl dict fs
  have hb := feedFrags_writes tbl dict (maxLen dict) 0 fs initialState
  have hf := flush_writes dict st.nextPos st.hits st.pending
  change (flushAux dict st.nextPos st.hits st.pending).length ≤
    tableBuildCost tbl + (dict.map (fun w => 1+w.length)).sum +
      feedFragsWork tbl dict (maxLen dict) 0 fs initialState + flushWork dict st.nextPos st.hits st.pending
  change st.hits.length ≤ 0 + feedFragsWork tbl dict (maxLen dict) 0 fs initialState at hb
  omega

theorem repeated_prefix (m n : Nat) (h : m ≤ n) :
    startsWithT (List.replicate m 1) (List.replicate n (1,0)) = true := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n => simp [List.replicate_succ,startsWithT,ih n (by omega)]

def patternFamily (m : Nat) : List Word := (List.range m).map (fun k => List.replicate (k+1) 1)

theorem every_word_reports (dict : List Word) (pos : Nat) (xs : List Tagged)
    (h : ∀ w ∈ dict, startsWithT w xs = true) :
    (hitsAt dict pos xs).length = dict.length := by
  induction dict with
  | nil => rfl
  | cons w ws ih =>
    have hw := h w (by simp)
    have ht := ih (fun w hm => h w (List.mem_cons_of_mem _ hm))
    simp [hitsAt,hw,ht]

theorem repeated_at_least_m (m n pos : Nat) (h : m ≤ n) :
    (hitsAt (patternFamily m) pos (List.replicate n (1,0))).length = m := by
  have all : ∀ w ∈ patternFamily m, startsWithT w (List.replicate n (1,0)) = true := by
    intro w hw
    obtain ⟨k,hk,rfl⟩ := List.mem_map.mp hw
    have lt := List.mem_range.mp hk
    exact repeated_prefix (k+1) n (by omega)
  rw [every_word_reports _ _ _ all]
  simp [patternFamily]

theorem output_family_lower (m n k pos : Nat) (hm : 0 < m) (h : m+k ≤ n) :
    k*m ≤ (fullScanFrom (patternFamily m) pos (List.replicate n (1,0))).length := by
  induction k generalizing n pos with
  | zero => simp
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have head := repeated_at_least_m m (n+1) pos (by omega)
      have rest := ih n (pos+1) (by omega)
      rw [List.replicate_succ] at head
      simp only [List.replicate_succ,fullScanFrom,List.length_append,head,Nat.succ_mul]
      omega

theorem nine_symbols_twentyfour_reports :
    (fullScan (patternFamily 3) (List.replicate 9 (1,0))).length = 24 := by decide
end ScanMeter285
