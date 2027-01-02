import Std

namespace LiteralBoundaryScan

abbrev Sym := Nat
abbrev Word := List Sym
abbrev Tagged := Sym × Nat

structure Entry where
  kind : Nat
  word : Word

structure Frag where
  kind : Nat
  len : Nat
  lit : Nat

abbrev Table := List Entry

def expandFrag (tbl : Table) (f : Frag) : Word :=
  match tbl[f.lit]? with
  | some e => e.word
  | none => []

def Frag.Legal (tbl : Table) (f : Frag) : Prop :=
  ∃ e : Entry, tbl[f.lit]? = some e ∧ e.kind = f.kind ∧ e.word.length = f.len

def FragsLegal (tbl : Table) (fs : List Frag) : Prop :=
  ∀ f, f ∈ fs → Frag.Legal tbl f

theorem legal_expand_length {tbl : Table} {f : Frag} (h : Frag.Legal tbl f) :
    (expandFrag tbl f).length = f.len := by
  rcases h with ⟨e, hget, _hkind, hlen⟩
  simp only [expandFrag, hget]
  exact hlen

def sumNat : List Nat → Nat
  | [] => 0
  | n :: ns => n + sumNat ns

def sumLen : List Word → Nat
  | [] => 0
  | w :: ws => w.length + sumLen ws

def readCost (tbl : Table) (fs : List Frag) : Nat :=
  sumLen (fs.map (fun f => expandFrag tbl f))

def tableBuildCost (tbl : Table) : Nat :=
  tbl.length + sumLen (tbl.map (fun e => e.word))

def maxLen : List Word → Nat
  | [] => 0
  | w :: ws => Nat.max w.length (maxLen ws)

theorem length_le_maxLen (w : Word) (dict : List Word) (h : w ∈ dict) :
    w.length ≤ maxLen dict := by
  revert h
  induction dict with
  | nil =>
      intro h
      cases h
  | cons v vs ih =>
      intro h
      simp only [List.mem_cons] at h
      rcases h with rfl | htail
      · exact Nat.le_max_left _ _
      · exact Nat.le_trans (ih htail) (Nat.le_max_right _ _)

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else memNat x ys

def dedup : List Nat → List Nat
  | [] => []
  | x :: xs =>
      let rest := dedup xs
      if memNat x rest = true then rest else x :: rest

def rawTags : Nat → List Tagged → List Nat
  | 0, _ => []
  | Nat.succ _, [] => []
  | Nat.succ n, (_, t) :: rest => t :: rawTags n rest

def hitFrags (n : Nat) (xs : List Tagged) : List Nat :=
  dedup (rawTags n xs)

def startsWithT : Word → List Tagged → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, (b, _) :: bs => if a = b then startsWithT as bs else false

structure Hit where
  start : Nat
  stop : Nat
  pat : Word
  frags : List Nat

def hitsAt (dict : List Word) (pos : Nat) (xs : List Tagged) : List Hit :=
  match dict with
  | [] => []
  | w :: ws =>
      if startsWithT w xs = true then
        { start := pos
          stop := pos + w.length
          pat := w
          frags := hitFrags w.length xs } :: hitsAt ws pos xs
      else
        hitsAt ws pos xs

theorem startsWithT_append_of_le (w : Word) (xs ys : List Tagged)
    (h : w.length ≤ xs.length) :
    startsWithT w (xs ++ ys) = startsWithT w xs := by
  revert h
  revert xs
  induction w with
  | nil =>
      intro xs h
      rfl
  | cons a as ih =>
      intro xs h
      cases xs with
      | nil =>
          simp only [List.length_cons, List.length_nil] at h
          omega
      | cons x rest =>
          rcases x with ⟨b, tag⟩
          simp only [List.length_cons] at h
          have h' : as.length ≤ rest.length := by omega
          change (if a = b then startsWithT as (rest ++ ys) else false) =
            (if a = b then startsWithT as rest else false)
          rw [ih rest h']

theorem rawTags_append_of_le (n : Nat) (xs ys : List Tagged)
    (h : n ≤ xs.length) :
    rawTags n (xs ++ ys) = rawTags n xs := by
  revert h
  revert xs
  induction n with
  | zero =>
      intro xs h
      rfl
  | succ n ih =>
      intro xs h
      cases xs with
      | nil =>
          simp only [List.length_nil] at h
          omega
      | cons x rest =>
          rcases x with ⟨s, t⟩
          simp only [List.length_cons] at h
          have h' : n ≤ rest.length := by omega
          change t :: rawTags n (rest ++ ys) = t :: rawTags n rest
          rw [ih rest h']

theorem hitFrags_append_of_le (n : Nat) (xs ys : List Tagged)
    (h : n ≤ xs.length) :
    hitFrags n (xs ++ ys) = hitFrags n xs := by
  simp only [hitFrags, rawTags_append_of_le n xs ys h]

theorem hitsAt_append_of_maxLen_le (dict : List Word) (pos : Nat)
    (xs ys : List Tagged) (h : maxLen dict ≤ xs.length) :
    hitsAt dict pos (xs ++ ys) = hitsAt dict pos xs := by
  revert h
  revert xs
  induction dict with
  | nil =>
      intro xs h
      rfl
  | cons w ws ih =>
      intro xs h
      have hw : w.length ≤ xs.length :=
        Nat.le_trans (length_le_maxLen w (w :: ws) (by simp)) h
      have hws : maxLen ws ≤ xs.length :=
        Nat.le_trans (Nat.le_max_right w.length (maxLen ws)) h
      dsimp only [hitsAt]
      rw [startsWithT_append_of_le w xs ys hw]
      by_cases hm : startsWithT w xs = true
      · rw [if_pos hm, if_pos hm]
        simp [hitFrags_append_of_le w.length xs ys hw, ih xs hws]
      · rw [if_neg hm, if_neg hm]
        exact ih xs hws

def fullScanFrom (dict : List Word) : Nat → List Tagged → List Hit
  | _, [] => []
  | pos, x :: rest =>
      hitsAt dict pos (x :: rest) ++ fullScanFrom dict (pos + 1) rest

def fullScan (dict : List Word) (xs : List Tagged) : List Hit :=
  fullScanFrom dict 0 xs

theorem append_singleton_append {α : Type} (xs ys : List α) (x : α) :
    (xs ++ [x]) ++ ys = xs ++ x :: ys :=
  List.append_assoc xs [x] ys

theorem drop_succ_eq_tail {α : Type} (n : Nat) (xs : List α) :
    xs.drop (n + 1) = (xs.drop n).drop 1 := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
      cases xs with
      | nil => rfl
      | cons x rest => exact ih rest

structure State where
  pending : List Tagged
  nextPos : Nat
  hits : List Hit

def initialState : State :=
  { pending := [], nextPos := 0, hits := [] }

def feedToken (dict : List Word) (K : Nat) (st : State) (x : Tagged) : State :=
  if st.pending.length = K then
    match st.pending with
    | [] =>
        { pending := []
          nextPos := st.nextPos + 1
          hits := st.hits ++ hitsAt dict st.nextPos [x] }
    | y :: rest =>
        { pending := rest ++ [x]
          nextPos := st.nextPos + 1
          hits := st.hits ++ hitsAt dict st.nextPos ((y :: rest) ++ [x]) }
  else
    { pending := st.pending ++ [x]
      nextPos := st.nextPos
      hits := st.hits }

def feedList (dict : List Word) (K : Nat) :
    List Tagged → State → State
  | [], st => st
  | x :: xs, st => feedList dict K xs (feedToken dict K st x)

def feedChunk (dict : List Word) (K i : Nat) (w : Word) (st : State) : State :=
  feedList dict K (w.map (fun s => (s, i))) st

def taggedFrom (tbl : Table) : Nat → List Frag → List Tagged
  | _, [] => []
  | i, f :: fs =>
      (expandFrag tbl f).map (fun s => (s, i)) ++ taggedFrom tbl (i + 1) fs

def taggedRender (tbl : Table) (fs : List Frag) : List Tagged :=
  taggedFrom tbl 0 fs

def feedFrags (tbl : Table) (dict : List Word) (K : Nat) :
    Nat → List Frag → State → State
  | _, [], st => st
  | i, f :: fs, st =>
      feedFrags tbl dict K (i + 1) fs
        (feedChunk dict K i (expandFrag tbl f) st)

def flushAux (dict : List Word) :
    Nat → List Hit → List Tagged → List Hit
  | _, hits, [] => hits
  | pos, hits, x :: rest =>
      flushAux dict (pos + 1)
        (hits ++ hitsAt dict pos (x :: rest)) rest

def segScanState (tbl : Table) (dict : List Word) (fs : List Frag) : State :=
  feedFrags tbl dict (maxLen dict) 0 fs initialState

def segScan (tbl : Table) (dict : List Word) (fs : List Frag) : List Hit :=
  let st := segScanState tbl dict fs
  flushAux dict st.nextPos st.hits st.pending

def naiveSegScanAux (tbl : Table) (dict : List Word) :
    Nat → Nat → List Frag → List Hit
  | _, _, [] => []
  | base, i, f :: fs =>
      let chunk := (expandFrag tbl f).map (fun s => (s, i))
      fullScanFrom dict base chunk ++
        naiveSegScanAux tbl dict (base + chunk.length) (i + 1) fs

def naiveSegScan (tbl : Table) (dict : List Word) (fs : List Frag) : List Hit :=
  naiveSegScanAux tbl dict 0 0 fs

theorem flushAux_eq (dict : List Word) (pos : Nat) (hits : List Hit)
    (pending : List Tagged) :
    flushAux dict pos hits pending = hits ++ fullScanFrom dict pos pending := by
  induction pending generalizing pos hits with
  | nil =>
      simp [flushAux, fullScanFrom]
  | cons x rest ih =>
      simp only [flushAux]
      rw [ih (pos + 1) (hits ++ hitsAt dict pos (x :: rest))]
      exact List.append_assoc hits (hitsAt dict pos (x :: rest))
        (fullScanFrom dict (pos + 1) rest)

theorem feedToken_preserves
    (dict : List Word) (full : List Tagged) (K : Nat) (st : State)
    (x : Tagged) (rest : List Tagged)
    (hK : K = maxLen dict)
    (hbound : st.pending.length ≤ K)
    (hsuf : full.drop st.nextPos = st.pending ++ x :: rest)
    (hinv : st.hits ++ fullScanFrom dict st.nextPos (full.drop st.nextPos)
              = fullScan dict full) :
    (feedToken dict K st x).pending.length ≤ K ∧
    full.drop (feedToken dict K st x).nextPos =
      (feedToken dict K st x).pending ++ rest ∧
    (feedToken dict K st x).hits ++
      fullScanFrom dict (feedToken dict K st x).nextPos
        (full.drop (feedToken dict K st x).nextPos)
      = fullScan dict full := by
  by_cases hlen : st.pending.length = K
  · cases hp : st.pending with
    | nil =>
        have hK0 : K = 0 := by
          rw [hp] at hlen
          simpa using hlen.symm
        have hstep : feedToken dict K st x =
            { pending := []
              nextPos := st.nextPos + 1
              hits := st.hits ++ hitsAt dict st.nextPos [x] } := by
          simp [feedToken, hp, hK0]
        rw [hstep]
        have hsuf' : full.drop st.nextPos = x :: rest := by
          simpa [hp] using hsuf
        have hnewSuf : full.drop (st.nextPos + 1) = rest :=
          (drop_succ_eq_tail st.nextPos full).trans
            (congrArg (fun zs : List Tagged => zs.drop 1) hsuf')
        have hmax0 : maxLen dict = 0 := by omega
        have hhit : hitsAt dict st.nextPos [x] =
            hitsAt dict st.nextPos (x :: rest) := by
          have hle : maxLen dict ≤ ([x] : List Tagged).length := by
            simp [hmax0]
          have happ := hitsAt_append_of_maxLen_le dict st.nextPos [x] rest hle
          simpa using happ.symm
        have hfs : fullScanFrom dict st.nextPos (full.drop st.nextPos)
            = hitsAt dict st.nextPos (x :: rest)
              ++ fullScanFrom dict (st.nextPos + 1) rest :=
          congrArg (fun zs : List Tagged => fullScanFrom dict st.nextPos zs) hsuf'
        refine ⟨?_, ?_, ?_⟩
        · simp
        · simp [hnewSuf]
        · rw [hnewSuf, hhit]
          calc
            (st.hits ++ hitsAt dict st.nextPos (x :: rest))
                ++ fullScanFrom dict (st.nextPos + 1) rest
                = st.hits ++ (hitsAt dict st.nextPos (x :: rest)
                    ++ fullScanFrom dict (st.nextPos + 1) rest) :=
                  List.append_assoc _ _ _
            _ = fullScan dict full := by
                  rw [← hfs]
                  exact hinv
    | cons y restP =>
        have hlen' : restP.length + 1 = K := by
          rw [hp] at hlen
          simpa using hlen
        have hstep : feedToken dict K st x =
            { pending := restP ++ [x]
              nextPos := st.nextPos + 1
              hits := st.hits ++
                hitsAt dict st.nextPos ((y :: restP) ++ [x]) } := by
          simp [feedToken, hp, hlen']
        rw [hstep]
        have hsuf' : full.drop st.nextPos = y :: (restP ++ x :: rest) := by
          rw [hsuf, hp]
          rfl
        have hlist : (restP ++ [x]) ++ rest = restP ++ x :: rest :=
          append_singleton_append restP rest x
        have hnewSuf : full.drop (st.nextPos + 1) = (restP ++ [x]) ++ rest :=
          ((drop_succ_eq_tail st.nextPos full).trans
            (congrArg (fun zs : List Tagged => zs.drop 1) hsuf')).trans hlist.symm
        have hwinLen : (((y :: restP) ++ [x]) : List Tagged).length = K + 1 := by
          simp
          omega
        have hleMax : maxLen dict ≤ (((y :: restP) ++ [x]) : List Tagged).length := by
          omega
        have hwinEq : hitsAt dict st.nextPos ((y :: restP) ++ [x]) =
            hitsAt dict st.nextPos (y :: (restP ++ x :: rest)) := by
          have happ := hitsAt_append_of_maxLen_le dict st.nextPos
            ((y :: restP) ++ [x]) rest hleMax
          have hsuffixEq : ((y :: restP) ++ [x]) ++ rest =
              y :: (restP ++ x :: rest) := by
            simp [List.append_assoc]
          rw [hsuffixEq] at happ
          exact happ.symm
        have hfs : fullScanFrom dict st.nextPos (full.drop st.nextPos)
            = hitsAt dict st.nextPos (y :: (restP ++ x :: rest))
              ++ fullScanFrom dict (st.nextPos + 1) ((restP ++ [x]) ++ rest) := by
          have hcongr : fullScanFrom dict st.nextPos (full.drop st.nextPos) =
              hitsAt dict st.nextPos (y :: (restP ++ x :: rest))
                ++ fullScanFrom dict (st.nextPos + 1) (restP ++ x :: rest) :=
            congrArg (fun zs : List Tagged => fullScanFrom dict st.nextPos zs) hsuf'
          exact hcongr.trans (congrArg
            (fun zs : List Tagged =>
              hitsAt dict st.nextPos (y :: (restP ++ x :: rest))
                ++ fullScanFrom dict (st.nextPos + 1) zs) hlist.symm)
        refine ⟨?_, ?_, ?_⟩
        · change (restP ++ [x]).length ≤ K
          have hlenNew : (restP ++ [x]).length = K := by
            simp [hlen']
          omega
        · exact hnewSuf
        · rw [hnewSuf, hwinEq]
          calc
            (st.hits ++ hitsAt dict st.nextPos (y :: (restP ++ x :: rest)))
                ++ fullScanFrom dict (st.nextPos + 1) ((restP ++ [x]) ++ rest)
                = st.hits ++
                    (hitsAt dict st.nextPos (y :: (restP ++ x :: rest))
                      ++ fullScanFrom dict (st.nextPos + 1)
                          ((restP ++ [x]) ++ rest)) :=
                  List.append_assoc _ _ _
            _ = fullScan dict full := by
                  rw [← hfs]
                  exact hinv
  · have hlt : st.pending.length < K := by omega
    have hstep : feedToken dict K st x =
        { pending := st.pending ++ [x]
          nextPos := st.nextPos
          hits := st.hits } := by
      simp [feedToken, hlen]
    rw [hstep]
    have hnewSuf : full.drop st.nextPos = (st.pending ++ [x]) ++ rest := by
      have hlist : (st.pending ++ [x]) ++ rest = st.pending ++ x :: rest :=
        append_singleton_append st.pending rest x
      exact hsuf.trans hlist.symm
    refine ⟨?_, hnewSuf, ?_⟩
    · change (st.pending ++ [x]).length ≤ K
      have hlenNew : (st.pending ++ [x]).length = st.pending.length + 1 := by
        simp
      omega
    · exact hinv

theorem feedList_preserves
    (dict : List Word) (full : List Tagged) (K : Nat)
    (chunk rest : List Tagged) (st : State)
    (hK : K = maxLen dict)
    (hbound : st.pending.length ≤ K)
    (hsuf : full.drop st.nextPos = st.pending ++ chunk ++ rest)
    (hinv : st.hits ++ fullScanFrom dict st.nextPos (full.drop st.nextPos)
              = fullScan dict full) :
    (feedList dict K chunk st).pending.length ≤ K ∧
    full.drop (feedList dict K chunk st).nextPos =
      (feedList dict K chunk st).pending ++ rest ∧
    (feedList dict K chunk st).hits ++
      fullScanFrom dict (feedList dict K chunk st).nextPos
        (full.drop (feedList dict K chunk st).nextPos)
      = fullScan dict full := by
  revert hinv
  revert hsuf
  revert hbound
  revert st
  induction chunk with
  | nil =>
      intro st hbound hsuf hinv
      simp only [feedList]
      refine ⟨hbound, ?_, hinv⟩
      simpa using hsuf
  | cons x xs ih =>
      intro st hbound hsuf hinv
      have hsuf' : full.drop st.nextPos =
          st.pending ++ x :: (xs ++ rest) := by
        rw [hsuf]
        simp [List.append_assoc]
      have h1 := feedToken_preserves dict full K st x (xs ++ rest)
        hK hbound hsuf' hinv
      have h1suf : full.drop (feedToken dict K st x).nextPos =
          (feedToken dict K st x).pending ++ xs ++ rest := by
        simpa [List.append_assoc] using h1.2.1
      have h2 := ih (feedToken dict K st x) h1.1 h1suf h1.2.2
      simpa [feedList] using h2

theorem feedFrags_preserves
    (tbl : Table) (dict : List Word) (full : List Tagged) (K : Nat)
    (rest : List Tagged) (fs : List Frag) (i : Nat) (st : State)
    (hK : K = maxLen dict)
    (hbound : st.pending.length ≤ K)
    (hsuf : full.drop st.nextPos =
      st.pending ++ taggedFrom tbl i fs ++ rest)
    (hinv : st.hits ++ fullScanFrom dict st.nextPos (full.drop st.nextPos)
              = fullScan dict full) :
    (feedFrags tbl dict K i fs st).pending.length ≤ K ∧
    full.drop (feedFrags tbl dict K i fs st).nextPos =
      (feedFrags tbl dict K i fs st).pending ++ rest ∧
    (feedFrags tbl dict K i fs st).hits ++
      fullScanFrom dict (feedFrags tbl dict K i fs st).nextPos
        (full.drop (feedFrags tbl dict K i fs st).nextPos)
      = fullScan dict full := by
  revert hinv
  revert hsuf
  revert hbound
  revert st
  revert i
  induction fs with
  | nil =>
      intro i st hbound hsuf hinv
      dsimp only [feedFrags, taggedFrom]
      refine ⟨hbound, ?_, hinv⟩
      simpa [taggedFrom] using hsuf
  | cons f fs ih =>
      intro i st hbound hsuf hinv
      let chunk := (expandFrag tbl f).map (fun s => (s, i))
      have hsuf' : full.drop st.nextPos =
          st.pending ++ chunk ++ (taggedFrom tbl (i + 1) fs ++ rest) := by
        rw [hsuf]
        simp [taggedFrom, chunk, List.append_assoc]
      have h1 := feedList_preserves dict full K chunk
        (taggedFrom tbl (i + 1) fs ++ rest) st hK hbound hsuf' hinv
      let st1 := feedList dict K chunk st
      have h1suf : full.drop st1.nextPos =
          st1.pending ++ taggedFrom tbl (i + 1) fs ++ rest := by
        simpa [st1, List.append_assoc] using h1.2.1
      have h2 := ih (i + 1) st1 h1.1 h1suf h1.2.2
      simpa [feedFrags, feedChunk, chunk, st1] using h2

theorem segScan_eq_fullScan (tbl : Table) (dict : List Word) (fs : List Frag)
    (_hLegal : FragsLegal tbl fs) :
    segScan tbl dict fs = fullScan dict (taggedRender tbl fs) := by
  let full := taggedRender tbl fs
  let st0 := initialState
  let st := feedFrags tbl dict (maxLen dict) 0 fs st0
  have hbound0 : st0.pending.length ≤ maxLen dict := by
    simp [st0, initialState]
  have hsuf0 : full.drop st0.nextPos =
      st0.pending ++ taggedFrom tbl 0 fs ++ ([] : List Tagged) := by
    simp [full, taggedRender, st0, initialState]
  have hinv0 : st0.hits ++ fullScanFrom dict st0.nextPos (full.drop st0.nextPos)
      = fullScan dict full := by
    simp [st0, initialState, fullScan]
  have hres := feedFrags_preserves tbl dict full (maxLen dict)
    ([] : List Tagged) fs 0 st0 rfl hbound0 hsuf0 hinv0
  have hpend : full.drop st.nextPos = st.pending := by
    simpa [st] using hres.2.1
  have hinv : st.hits ++ fullScanFrom dict st.nextPos (full.drop st.nextPos)
      = fullScan dict full := by
    simpa [st] using hres.2.2
  have hfinal : st.hits ++ fullScanFrom dict st.nextPos st.pending
      = fullScan dict full := by
    rw [hpend] at hinv
    exact hinv
  have hstep : segScan tbl dict fs =
      flushAux dict st.nextPos st.hits st.pending := by
    rfl
  rw [hstep, flushAux_eq]
  exact hfinal

theorem segScanState_pending_le (tbl : Table) (dict : List Word) (fs : List Frag) :
    (segScanState tbl dict fs).pending.length ≤ maxLen dict := by
  let full := taggedRender tbl fs
  let st0 := initialState
  have hbound0 : st0.pending.length ≤ maxLen dict := by
    simp [st0, initialState]
  have hsuf0 : full.drop st0.nextPos =
      st0.pending ++ taggedFrom tbl 0 fs ++ ([] : List Tagged) := by
    simp [full, taggedRender, st0, initialState]
  have hinv0 : st0.hits ++ fullScanFrom dict st0.nextPos (full.drop st0.nextPos)
      = fullScan dict full := by
    simp [st0, initialState, fullScan]
  have hres := feedFrags_preserves tbl dict full (maxLen dict)
    ([] : List Tagged) fs 0 st0 rfl hbound0 hsuf0 hinv0
  simpa [segScanState, st0] using hres.1

theorem taggedFrom_length (tbl : Table) (i : Nat) (fs : List Frag) :
    (taggedFrom tbl i fs).length =
      sumLen (fs.map (fun f => expandFrag tbl f)) := by
  induction fs generalizing i with
  | nil => rfl
  | cons f rest ih =>
      simp [taggedFrom, sumLen, ih (i + 1)]

theorem readCost_eq_length (tbl : Table) (fs : List Frag) :
    readCost tbl fs = (taggedRender tbl fs).length := by
  unfold readCost taggedRender
  exact (taggedFrom_length tbl 0 fs).symm

theorem readCost_eq_declared (tbl : Table) (fs : List Frag)
    (h : FragsLegal tbl fs) :
    readCost tbl fs = sumNat (fs.map (fun f => f.len)) := by
  revert h
  induction fs with
  | nil =>
      intro h
      rfl
  | cons f rest ih =>
      intro h
      have hf : (expandFrag tbl f).length = f.len :=
        legal_expand_length (h f (by simp))
      have hrest : FragsLegal tbl rest := by
        intro g hg
        exact h g (by simp [hg])
      have hrec : readCost tbl (f :: rest) =
          (expandFrag tbl f).length + readCost tbl rest := by
        simp [readCost, sumLen]
      rw [hrec, hf, ih hrest]
      simp [sumNat]

def reportCount (dict : List Word) (xs : List Tagged) : Nat :=
  (fullScan dict xs).length

theorem reportCount_eq_segScan_length (tbl : Table) (dict : List Word)
    (fs : List Frag) (hLegal : FragsLegal tbl fs) :
    reportCount dict (taggedRender tbl fs) = (segScan tbl dict fs).length := by
  unfold reportCount
  exact congrArg (fun l : List Hit => l.length)
    (segScan_eq_fullScan tbl dict fs hLegal).symm

theorem cost_accounting (tbl : Table) (dict : List Word) (fs : List Frag)
    (hLegal : FragsLegal tbl fs) :
    tableBuildCost tbl =
        tbl.length + sumLen (tbl.map (fun e => e.word)) ∧
    readCost tbl fs = sumNat (fs.map (fun f => f.len)) ∧
    readCost tbl fs = (taggedRender tbl fs).length ∧
    (segScanState tbl dict fs).pending.length ≤ maxLen dict ∧
    (segScan tbl dict fs).length =
      (fullScan dict (taggedRender tbl fs)).length := by
  refine ⟨rfl, ?_⟩
  refine ⟨readCost_eq_declared tbl fs hLegal, ?_⟩
  refine ⟨readCost_eq_length tbl fs, ?_⟩
  refine ⟨segScanState_pending_le tbl dict fs, ?_⟩
  exact congrArg (fun l : List Hit => l.length)
    (segScan_eq_fullScan tbl dict fs hLegal)

def demoTable : Table :=
  [ { kind := 0, word := [1] }, { kind := 0, word := [2] } ]

def demoFrags : List Frag :=
  [ { kind := 0, len := 1, lit := 0 }, { kind := 0, len := 1, lit := 1 } ]

def demoDict : List Word := [[1, 2]]

theorem demoFrags_legal : FragsLegal demoTable demoFrags := by
  intro f hf
  simp [demoFrags] at hf
  rcases hf with rfl | rfl
  · refine ⟨{ kind := 0, word := [1] }, ?_, rfl, rfl⟩
    rfl
  · refine ⟨{ kind := 0, word := [2] }, ?_, rfl, rfl⟩
    rfl

theorem clearing_prefix_misses :
    naiveSegScan demoTable demoDict demoFrags = [] ∧
    fullScan demoDict (taggedRender demoTable demoFrags) =
      [{ start := 0, stop := 2, pat := [1, 2], frags := [0, 1] }] := by
  constructor
  · rfl
  · rfl

theorem clearing_prefix_loses_match :
    naiveSegScan demoTable demoDict demoFrags ≠
      fullScan demoDict (taggedRender demoTable demoFrags) := by
  intro h
  have hmiss := clearing_prefix_misses.1
  have hfull := clearing_prefix_misses.2
  rw [hmiss, hfull] at h
  cases h

end LiteralBoundaryScan
