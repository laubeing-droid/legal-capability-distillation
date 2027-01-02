import LocalReplay127

namespace LocalBill127
open RuleEdges29 SignedQueue26 ChangeWalk127 ReplayRows127 LocalReplay127
variable {n : Nat}

private theorem sumAdd (f g : Fin n→Nat) (xs : List (Fin n)) :
    sum (fun i => f i+g i) xs=sum f xs+sum g xs := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [sum] at ih ⊢; omega

private theorem indicator (j : Fin n) (xs : List (Fin n)) :
    sum (fun i => if i=j then 1 else 0) xs=xs.count j := by
  induction xs with
  | nil => rfl
  | cons i xs ih =>
    by_cases e : i=j
    · subst i; simp [sum] at ih ⊢; omega
    · simp [sum,e] at ih ⊢; omega

private theorem doubleCount (xs ys : List (Fin n)) :
    sum (fun j => ys.count j) xs=sum (fun j => xs.count j) ys := by
  induction ys with
  | nil =>
    induction xs with
    | nil => rfl
    | cons j xs ih => simp [sum] at ih ⊢; exact ih
  | cons i ys ih =>
    have e : (fun j : Fin n => (i::ys).count j) =
        (fun j => (if j=i then 1 else 0)+ys.count j) := by
      funext j
      by_cases h : i=j
      · subst j; simp; omega
      · simp [h,Ne.symm h]
    rw [e,sumAdd,indicator,ih]
    simp [sum]

private theorem sumConstantOne (xs : List (Fin n)) :
    sum (fun _=>1) xs=xs.length := by
  induction xs with
  | nil => rfl
  | cons i xs ih => simp [sum] at ih ⊢; omega

private theorem tallyOn (xs ys : List (Fin n)) (nd : xs.Nodup)
    (covered : ∀ i∈ys,i∈xs) :
    sum (fun j => ys.count j) xs=ys.length := by
  rw [doubleCount,← sumConstantOne ys]
  unfold sum
  apply congrArg List.sum
  apply List.map_congr_left
  intro i m
  rw [nd.count,if_pos (covered i m)]

private theorem swapSums (xs ys : List (Fin n)) (f : Fin n→Fin n→Nat) :
    sum (fun i => sum (f i) ys) xs=sum (fun j => sum (fun i => f i j) xs) ys := by
  induction xs with
  | nil =>
    induction ys with
    | nil => rfl
    | cons j ys ih => simp [sum] at ih ⊢; exact ih
  | cons i xs ih =>
    have e : (fun j => sum (fun t => f t j) (i::xs)) =
      (fun j => f i j+sum (fun t => f t j) xs) := by
      funext j; simp [sum]
    rw [e,sumAdd,← ih]
    simp [sum]

private theorem lengthsSplit (k : Fin n→Bool) (ys : List (Fin n)) :
    ys.length=(ys.filter k).length+(ys.filter (fun i=> !k i)).length := by
  induction ys with
  | nil => rfl
  | cons i ys ih => cases h : k i <;> simp [h] <;> omega

def incomingVolume (b : Rows n) (xs : List (Fin n)) :=
  sum (fun i => (b.ins i).length) xs

def boundaryVolume (b : Rows n) (k : Fin n→Bool) (xs : List (Fin n)) :=
  sum (fun i => (boundaryRow b k i).length) xs

-- All actual inbound visits equal internal-new arcs plus saved-to-work boundary arcs.
theorem inbound_exact (a b : Rows n) (k : Fin n→Bool)
    (f : Fence (net a) (net b) k) (xs : List (Fin n))
    (nd : xs.Nodup) (work : ∀ i,i∈xs↔k i=false) :
    incomingVolume b xs = sum (fun i => ((net b).fan i).length) xs + boundaryVolume b k xs := by
  have each (i : Fin n) :
      ((b.ins i).filter (fun j => !k j)).length=sum (fun j => (b.ins i).count j) xs := by
    have c : ∀ j∈(b.ins i).filter (fun j => !k j),j∈xs := by
      intro j m
      have h := (List.mem_filter.mp m).2
      apply (work j).mpr
      simpa using h
    rw [← tallyOn xs _ nd c]
    unfold sum
    apply congrArg List.sum
    apply List.map_congr_left
    intro j m
    rw [List.count_filter (l := b.ins i) (a := j) (p := fun j => !k j) (by simp [(work j).mp m])]
  have settle : sum (fun i => ((b.ins i).filter (fun j=> !k j)).length) xs =
      sum (fun i => ((net b).fan i).length) xs := by
    have e : (fun i => ((b.ins i).filter (fun j=> !k j)).length) =
        (fun i => sum (fun j=>(b.ins i).count j) xs) := funext each
    rw [e,swapSums]
    unfold sum
    apply congrArg List.sum
    apply List.map_congr_left
    intro j m
    have cover : ∀ i∈(net b).fan j,i∈xs := fun i hit =>
      (work i).mpr (no_work_edge_to_saved a b k f j i ((work j).mp m) hit)
    have u := tallyOn xs ((net b).fan j) nd cover
    unfold sum at u
    rw [← u]
    apply congrArg List.sum
    apply List.map_congr_left
    intro i _
    exact (incidence b j i).symm
  unfold incomingVolume boundaryVolume boundaryRow
  have e : (fun i => (b.ins i).length) =
      fun i => ((b.ins i).filter k).length+((b.ins i).filter (fun j=> !k j)).length :=
    funext (fun i => lengthsSplit k (b.ins i))
  rw [e,sumAdd,settle]
  omega

-- Crucially the prebuilt dual index is passed as data, not recomputed by net b.
def indexedLocal (b : Rows n) (g : Net n) (k : Fin n→Bool) (old : State n) : Net n where
  need i := if k i then 1 else b.need i-boundaryCredit b k old i
  fan i := if k i then [] else g.fan i

theorem indexed_exact (b : Rows n) (g : Net n) (k : Fin n→Bool) (old : State n)
    (valid : g=net b) : indexedLocal b g k old=localNet b k old := by subst g; rfl

def replayIndexed (b : Rows n) (g : Net n) (epoch : Nat) (s : Scan n)
    (old : State n) (r : Counter n) : Counter n × Nat :=
  let t := indexedLocal b g (saved epoch s) old
  runVec t (s.done.length+s.arcs) (seedCounters t s.done r) s.done

theorem replay_indexed_exact (b : Rows n) (g : Net n) (epoch : Nat) (s : Scan n)
    (old : State n) (r : Counter n) (valid : g=net b) :
    replayIndexed b g epoch s old r=LocalReplay127.replay b epoch s old r := by
  unfold replayIndexed LocalReplay127.replay
  rw [indexed_exact b g _ old valid]

-- Meter actual input/seed visits, epoch pops, enqueue fan copies, direct
-- boundary reads, counter initialization, and replay queue operations.
-- No whole-n allocation or scan: both direct-address buffers supplied.
def bill (d m I B replayPops : Nat) := 3*d+4*m+4*I+2*B+4*replayPops

def repairIndexed (b : Rows n) (g : Net n) (c : Changes n) (epoch edgeBudget : Nat)
    (tags : Vector Nat n) (counters old : Counter n) :
    Scan n × (Counter n × Nat) :=
  let s:=discover epoch g edgeBudget tags c
  (s,replayIndexed b g epoch s (fun i=>old[i.val]) counters)

theorem whole_pipeline (a b : Rows n) (drop : Fin n→Bool) (c : Changes n)
    (g : Net n) (epoch edgeBudget : Nat) (tags : Vector Nat n) (counters old : Counter n)
    (valid : g=net b) (complete : Complete a b drop c)
    (fresh : ∀ i : Fin n,tags[i.val]≠epoch) (budget : edges g≤edgeBudget)
    (cache : ∀ i,keep a b drop i=true → (old[i.val]=0 ↔ solve (net a) i=0)) :
    let z:=repairIndexed b g c epoch edgeBudget tags counters old
    let s:=z.1
    let k:=saved epoch s
    let m:=s.done.length
    let I:=s.arcs
    let B:=boundaryVolume b k s.done
    (∀ i, merge k (fun i=>old[i.val]) (view k z.2.1) i=0 ↔ solve (net b) i=0) ∧
    incomingVolume b s.done=I+B ∧ s.pops=(seeds c).length+I ∧ z.2.2≤m+I ∧
    bill (seeds c).length m I B z.2.2≤8*((seeds c).length+m+I+B) := by
  subst g
  obtain ⟨fin,nd,mem,same,ar,pops⟩ := discovery_correct a b drop c epoch tags complete fresh edgeBudget budget
  let s := discover epoch (net b) edgeBudget tags c
  let k := saved epoch s
  have work (i : Fin n) : i∈s.done ↔ k i=false := by simpa [k,saved] using (mem i).symm
  have f : Fence (net a) (net b) k := by rw [show k=keep a b drop from same]; exact fence a b drop
  have cost := inbound_exact a b k f s.done nd work
  change incomingVolume b s.done=volumeDone (net b) s+boundaryVolume b k s.done at cost
  rw [← ar] at cost
  obtain ⟨correct,replayCost⟩ := replay_correct a b drop epoch s (fun i=>old[i.val]) counters nd mem same ar cache
  simp only [repairIndexed,replay_indexed_exact b (net b) _ _ _ _ rfl]
  refine ⟨correct,cost,pops,replayCost,?_⟩
  change bill (seeds c).length s.done.length s.arcs (boundaryVolume b k s.done)
    (LocalReplay127.replay b epoch s (fun i=>old[i.val]) counters).2≤
    8*((seeds c).length+s.done.length+s.arcs+boundaryVolume b k s.done)
  unfold bill; omega

end LocalBill127
