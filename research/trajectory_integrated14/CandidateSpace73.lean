import CandidateCost73

namespace CandidateSpace73
open CramerMeter73 IntegerCramer73 CramerWidth73 CandidateLoop73 CandidateCost73

-- Streaming increasing d-row subsets in precisely the same order as
-- List.sublistsLen, without materializing its exponentially large output.
def chooseFold {α σ : Type} (f : List α→σ→σ) : Nat→List α→σ→σ
  | 0,_,v=>f [] v
  | _+1,[],v=>v
  | k+1,x::xs,v=>chooseFold (fun ys z=>f (x::ys) z) k xs (chooseFold f (k+1) xs v)
termination_by _ ys _ => ys.length

theorem chooseFold_same {α σ : Type} (f : List α→σ→σ) (k : Nat) (xs : List α) (z : σ) :
    chooseFold f k xs z=((xs.sublistsLen k).foldl fun a x=>f x a) z := by
  induction xs generalizing k f z with
  | nil=>cases k <;> simp [chooseFold]
  | cons x xs ih=>
    cases k with
    | zero=>simp [chooseFold]
    | succ k=>
      rw [chooseFold,List.sublistsLen_succ_cons]
      dsimp only
      rw [List.foldl_append,List.foldl_map,ih,ih]

def step {s d : Nat} (t : Bank s d) (obj : Objective d) (xs : List (Fin s)) (z : Scan d) : Scan d :=
  let r:=pickRun t xs
  let new:Scan d:={z with attempts:=z.attempts+1,work:=z.work.seq r.2}
  match r.1 with | none=>new | some p=>updateBest obj p new

theorem scan_fold {s d : Nat} (t : Bank s d) (obj : Objective d) (xs : List (List (Fin s))) (z : Scan d) :
    scan t obj xs z=xs.foldl (fun a x=>step t obj x a) z := by
  induction xs generalizing z with
  | nil=>rfl
  | cons x xs ih=>rw [scan,List.foldl_cons,←ih];rfl

def scanStream {s d : Nat} (t : Bank s d) (obj : Objective d) (z : Scan d) : Scan d :=
  chooseFold (step t obj) d (List.finRange s) z

theorem scanStream_same {s d : Nat} (t : Bank s d) (obj : Objective d) (z : Scan d) :
    scanStream t obj z=scan t obj (picks s d) z := by
  rw [scanStream,chooseFold_same,scan_fold,picks]

-- Peak of the explicit recursive control stack, measured in simultaneously
-- live frames. Recursion consumes one source input per branch, not C(s,d)
-- output slots; a prefix closure is one word per chosen row in each frame.
def frames {α : Type} : Nat→List α→Nat
  | 0,_=>1
  | _+1,[]=>1
  | k+1,_::xs=>1+max (frames k xs) (frames (k+1) xs)
termination_by _ xs => xs.length

theorem frames_le {α : Type} (k : Nat) (xs : List α) : frames k xs≤xs.length+1 := by
  induction xs generalizing k with
  | nil=>cases k <;> simp [frames]
  | cons x xs ih=>
    cases k with
    | zero=>simp [frames]
    | succ k=>
      have h : max (frames k xs) (frames (k+1) xs)≤xs.length+1:=max_le (ih _) (ih _)
      simp only [frames,List.length_cons]
      omega

-- Positive width of each signed integer word. A strict 2^W envelope
-- from CramerWidth73 bounds the number of magnitude bits, including 0.
theorem width_of_abs_lt (x : Int) (w : Nat) (hw : 0<w) (h : |x|<(2^w:Int)) : width x≤w := by
  have h':x.natAbs < 2^w:=by
    have hc : (x.natAbs:Int)<((2^w:Nat):Int) := by
      rw [Int.natCast_natAbs]
      push_cast
      exact h
    exact Int.ofNat_lt.mp hc
  by_cases z:x.natAbs=0
  · simp [width,z];omega
  · have e: x.natAbs.log2<w:=(Nat.log2_lt z).mpr h'
    unfold width;omega

def rawBits {d : Nat} (p : RawPoint d) : Nat :=
  width p.den+1+((List.finRange d).map fun j=>width (p.num j)+1).sum

theorem rawBits_bound {d : Nat} (p : RawPoint d) (w : Nat)
    (h : width p.den≤w) (hn : ∀ j,width (p.num j)≤w) :
    rawBits p≤(d+1)*(w+1) := by
  have e:∀ (xs : List (Fin d)),(xs.map fun j=>width (p.num j)+1).sum≤xs.length*(w+1):=by
    intro xs;induction xs with
    | nil=>simp
    | cons j js ih=>
      simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.add_mul,Nat.one_mul]
      have a:=hn j
      omega
  have k:=e (List.finRange d)
  simp [rawBits,List.length_finRange] at k ⊢
  rw [Nat.add_mul,Nat.one_mul]
  omega

theorem raw_width_from_determinants {d : Nat} (D : Int) (ns : Fin d→Int) (p : RawPoint d)
    (e : fromDet D ns=some p) (W : Nat) (hw : 0<W) (hd : |D|<(2^W:Int))
    (hn : ∀ j,|ns j|<(2^W:Int)) :
    width p.den≤W ∧ ∀ j,width (p.num j)≤W := by
  unfold fromDet at e
  split at e
  · contradiction
  · split at e
    · injection e with h;subst p
      refine ⟨width_of_abs_lt _ _ hw (by simpa using hd),fun j=>width_of_abs_lt _ _ hw (by simpa using hn j)⟩
    · injection e with h;subst p
      exact ⟨width_of_abs_lt _ _ hw hd,fun j=>width_of_abs_lt _ _ hw (hn j)⟩

theorem actual_candidate_retained_bits {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ)
    (pick : Fin d→Fin s) (p : RawPoint d) (B : Nat)
    (hn : ∀ i j, |(augRow (a i) (b i) j).num|≤(2^B:Int))
    (hd : ∀ i j,(augRow (a i) (b i) j).den≤2^B)
    (e : (solveRun (prepare a b) pick).1=some p) :
    rawBits p≤(d+1)*(detWidth d (B*(d+1))+1) := by
  rw [solveRun_same] at e
  have w:=augmented_width (RationalVertices73.matrix a pick) (fun i=>b (pick i)) B
    (fun i j=>hn (pick i) j) (fun i j=>hd (pick i) j)
  have pos:0<detWidth d (B*(d+1)):=by unfold detWidth;omega
  have h:=raw_width_from_determinants _ _ p e _ pos w.1 w.2
  exact rawBits_bound _ _ h.1 h.2

def scoreBits (x : Score) : Nat := width x.1+width x.2+2
def savedBits {d : Nat} : Option (RawPoint d×Score)→Nat
  | none=>1
  | some (p,q)=>rawBits p+scoreBits q+1

-- A bank is physically materialized as a rectangular vector of integer
-- cells. Count all cells, not just the currently selected d rows.
def bankBits {s d : Nat} (t : Bank s d) : Nat :=
  (((List.finRange s).flatMap fun i=>(List.finRange (d+1)).map fun j=>width (entry t i j)+1)).sum

def objectiveBits {d : Nat} (o : Objective d) : Nat :=
  width o.denom.value+1+((List.finRange d).map fun j=>width (o.coefs[j].value)+1).sum

-- Logical storage model: signed magnitude data and per-frame address words.
-- Source Rationals, qCover representation, and runtime allocation overhead
-- are additional input-resident storage, not free one-slot flag storage.
def controlBits (s d : Nat) : Nat :=
  (s+d+2)*(addressWidth s+addressWidth (d+1)+4)+(s+1)*8*(addressWidth s+addressWidth (d+1)+4)

-- Execute the same candidate step, but retain the maximum live bits of
-- input bank, objective, control frames, prior winner, new point/score and
-- arithmetic scratch. The original Work values are ghost metering records.
structure SpaceScan (d : Nat) where
  state : Scan d
  peak : Nat

def liveStep {s d : Nat} (t : Bank s d) (obj : Objective d) (xs : List (Fin s)) (z : SpaceScan d) : SpaceScan d :=
  let base:=bankBits t+objectiveBits obj+controlBits s d+savedBits z.state.best
  let r:=pickRun t xs
  let candidatePeak:=base+r.2.peakBits
  let new:Scan d:={z.state with attempts:=z.state.attempts+1,work:=z.state.work.seq r.2}
  match r.1 with
  | none=>⟨new,max z.peak candidatePeak⟩
  | some p=>
    let q:=evalGoal obj p
    let score:Score:=(q.1.value,q.2.value)
    let scorePeak:=base+rawBits p+scoreBits score+
      max (q.1.work.peakBits+q.2.work.peakBits)
        (match z.state.best with | none=>0 | some old=>(greaterRun score old.2).2.peakBits)
    ⟨updateBest obj p new,max (max z.peak candidatePeak) scorePeak⟩

theorem liveStep_same {s d : Nat} (t : Bank s d) (obj : Objective d) (xs : List (Fin s)) (z : SpaceScan d) :
    (liveStep t obj xs z).state=step t obj xs z.state := by
  unfold liveStep step
  dsimp only
  cases e:(pickRun t xs).1 <;> rfl

theorem liveStep_mono {s d : Nat} (t : Bank s d) (obj : Objective d) (xs : List (Fin s)) (z : SpaceScan d) :
    z.peak≤(liveStep t obj xs z).peak := by
  unfold liveStep
  dsimp only
  split
  · exact Nat.le_max_left _ _
  · exact (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)

theorem liveStep_candidate {s d : Nat} (t : Bank s d) (obj : Objective d) (xs : List (Fin s)) (z : SpaceScan d) :
    bankBits t+objectiveBits obj+controlBits s d+savedBits z.state.best+(pickRun t xs).2.peakBits
      ≤(liveStep t obj xs z).peak := by
  unfold liveStep
  dsimp only
  split
  · exact Nat.le_max_right _ _
  · exact (Nat.le_max_right _ _).trans (Nat.le_max_left _ _)

theorem liveFold_state {s d : Nat} (t : Bank s d) (obj : Objective d) (xs : List (List (Fin s))) (z : SpaceScan d) :
    (xs.foldl (fun a x=>liveStep t obj x a) z).state=
      xs.foldl (fun a x=>step t obj x a) z.state := by
  induction xs generalizing z with
  | nil=>rfl
  | cons x xs ih=>rw [List.foldl_cons,List.foldl_cons,ih,liveStep_same]

theorem liveFold_mono {s d : Nat} (t : Bank s d) (obj : Objective d) (xs : List (List (Fin s))) (z : SpaceScan d) :
    z.peak≤(xs.foldl (fun a x=>liveStep t obj x a) z).peak := by
  induction xs generalizing z with
  | nil=>rfl
  | cons x xs ih=>rw [List.foldl_cons];exact (liveStep_mono _ _ _ _).trans (ih _)

def liveScan {s d : Nat} (t : Bank s d) (obj : Objective d) (z : SpaceScan d) : SpaceScan d :=
  chooseFold (liveStep t obj) d (List.finRange s) z

theorem liveScan_same {s d : Nat} (t : Bank s d) (obj : Objective d) (z : SpaceScan d) :
    (liveScan t obj z).state=scanStream t obj z.state := by
  rw [liveScan,scanStream,chooseFold_same,chooseFold_same,liveFold_state]

theorem liveScan_mono {s d : Nat} (t : Bank s d) (obj : Objective d) (z : SpaceScan d) :
    z.peak≤(liveScan t obj z).peak := by
  rw [liveScan,chooseFold_same]
  exact liveFold_mono _ _ _ _

end CandidateSpace73
