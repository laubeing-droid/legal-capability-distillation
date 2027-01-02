import LocalBill127

namespace ReplayMeter127
open RuleEdges29 SignedQueue26 ChangeWalk127 ReplayRows127 LocalReplay127 LocalBill127
variable {n : Nat}

structure Meter (n : Nat) where
  state : Counter n
  pops : Nat
  sent : Nat

-- Same transition as runVec: actual enqueue copies count the fan just expanded.
def execute (g : Net n) : Nat → Counter n → List (Fin n) → Meter n
  | 0,r,_ => ⟨r,0,0⟩
  | _+1,r,[] => ⟨r,0,0⟩
  | fuel+1,r,i::q =>
    let out := if r[i.val]=1 then g.fan i else []
    let t := execute g fuel (lowerVec r i) (out++q)
    ⟨t.state,t.pops+1,t.sent+out.length⟩

theorem erases (g : Net n) (fuel : Nat) (r : Counter n) (q : List (Fin n)) :
    let t:=execute g fuel r q
    (t.state,t.pops)=runVec g fuel r q := by
  induction fuel generalizing r q with
  | zero => rfl
  | succ f ih =>
    cases q with
    | nil => rfl
    | cons i q =>
      simp only [execute,runVec]
      exact congrArg (fun p : Counter n × Nat => (p.1,p.2+1))
        (ih (lowerVec r i) ((if r[i.val]=1 then g.fan i else [])++q))

theorem exact_sent (g : Net n) (k : Fin n→Bool) (fuel : Nat)
    (r : Counter n) (q : List (Fin n))
    (fanClosed : ∀ i,k i=false → ∀ j∈g.fan i,k j=false)
    (qClosed : ∀ i∈q,k i=false) :
    let t:=execute g fuel r q
    paid g (view k t.state) List.length = paid g (view k r) List.length+t.sent := by
  induction fuel generalizing r q with
  | zero => simp [execute]
  | succ f ih =>
    cases q with
    | nil => simp [execute]
    | cons i q =>
      have ki : k i=false := qClosed i (by simp)
      let out := if r[i.val]=1 then g.fan i else []
      have closed : ∀ j∈out++q,k j=false := by
        intro j m
        rw [List.mem_append] at m
        rcases m with m|m
        · dsimp [out] at m
          split at m
          · exact fanClosed i ki j m
          · simp at m
        · exact qClosed j (by simp [m])
      have e := ih (lowerVec r i) (out++q) closed
      have v := emit g (view k r) i List.length rfl
      have same : burst g (view k r) i=out := by simp [burst,view,ki,out]
      rw [← lower_view k r i ki,same] at v
      change paid g (view k (execute g f (lowerVec r i) (out++q)).state) List.length = _ at e
      simp only [execute]
      change paid g (view k (execute g f (lowerVec r i) (out++q)).state) List.length =
        paid g (view k r) List.length+((execute g f (lowerVec r i) (out++q)).sent+out.length)
      rw [e,v]
      omega

theorem paid_cap (g : Net n) (r : State n) : paid g r List.length ≤ edges g := by
  unfold paid edges sum
  induction List.finRange n with
  | nil => exact Nat.le_refl _
  | cons i xs ih => by_cases h:r i=0 <;> simp [h] <;> omega

-- Actual enqueued new arcs never exceed the discovered local outgoing volume.
theorem sent_cap (g : Net n) (k : Fin n→Bool) (fuel : Nat)
    (r : Counter n) (q : List (Fin n))
    (fanClosed : ∀ i,k i=false → ∀ j∈g.fan i,k j=false)
    (qClosed : ∀ i∈q,k i=false) : (execute g fuel r q).sent≤edges g := by
  have e:=exact_sent g k fuel r q fanClosed qClosed
  have p:=paid_cap g (view k (execute g fuel r q).state)
  change paid g (view k (execute g fuel r q).state) List.length =
    paid g (view k r) List.length+(execute g fuel r q).sent at e
  omega

def actualRepair (b : Rows n) (g : Net n) (c : Changes n) (epoch edgeBudget : Nat)
    (tags : Vector Nat n) (counters old : Counter n) : Scan n × Meter n :=
  let s := discover epoch g edgeBudget tags c
  let t := indexedLocal b g (saved epoch s) (fun i=>old[i.val])
  (s,execute t (s.done.length+s.arcs) (seedCounters t s.done counters) s.done)

-- Unit cell operation count, including list generation, lengths, epoch marks,
-- queue pops and fan-copy cells, incoming scans, boundary credits and local writes.
-- No full-size buffer initialization, hash-table worst-case or physical time assumed.
def totalCells (d m I B discoveryPops replayPops replaySent : Nat) :=
  6*d + 6*m + 2*I + 2*(I+B) + 3*discoveryPops + 5*replayPops + 2*replaySent

theorem full_local_meter (a b : Rows n) (drop : Fin n→Bool) (c : Changes n) (g : Net n)
    (epoch edgeBudget : Nat) (tags : Vector Nat n) (counters old : Counter n)
    (valid : g=net b) (complete : Complete a b drop c)
    (fresh : ∀ i : Fin n,tags[i.val]≠epoch) (budget : edges g≤edgeBudget)
    (cache : ∀ i,keep a b drop i=true → (old[i.val]=0 ↔ solve (net a) i=0)) :
    let z:=actualRepair b g c epoch edgeBudget tags counters old
    let s:=z.1
    let k:=saved epoch s
    let m:=s.done.length
    let I:=s.arcs
    let B:=boundaryVolume b k s.done
    (∀ i,merge k (fun j=>old[j.val]) (view k z.2.state) i=0 ↔ solve (net b) i=0) ∧
    incomingVolume b s.done=I+B ∧ s.pops=(seeds c).length+I ∧
    z.2.pops≤m+I ∧ z.2.sent≤I ∧
    totalCells (seeds c).length m I B s.pops z.2.pops z.2.sent≤
      15*((seeds c).length+m+I+B) := by
  subst g
  obtain ⟨fin,nd,mem,same,ar,pop⟩ := discovery_correct a b drop c epoch tags complete fresh edgeBudget budget
  let s:=discover epoch (net b) edgeBudget tags c
  let k:=saved epoch s
  let t:=indexedLocal b (net b) k (fun i=>old[i.val])
  let init:=seedCounters t s.done counters
  let fuel:=s.done.length+s.arcs
  let mtr:=execute t fuel init s.done
  have eq : t=localNet b k (fun i=>old[i.val]) := indexed_exact b _ k _ rfl
  have work (i : Fin n) : i∈s.done ↔ k i=false := by simpa [k,saved] using (mem i).symm
  have f : Fence (net a) (net b) k := by rw [show k=keep a b drop from same]; exact fence a b drop
  have fanClosed : ∀ i,k i=false → ∀ j∈t.fan i,k j=false := by
    intro i ki j m
    apply no_work_edge_to_saved a b k f i j ki
    simpa [eq,localNet,ki] using m
  have qClosed : ∀ i∈s.done,k i=false := fun i h => (work i).mp h
  have sub:=sent_cap t k fuel init s.done fanClosed qClosed
  have edgeEq : edges t=s.arcs := by
    rw [eq,local_edges b k _ s.done nd work]
    exact ar.symm
  rw [edgeEq] at sub
  obtain ⟨correct,incoming,pops,cost,_⟩ := whole_pipeline a b drop c (net b) epoch edgeBudget
    tags counters old rfl complete fresh budget cache
  have e : (mtr.state,mtr.pops)=(repairIndexed b (net b) c epoch edgeBudget tags counters old).2 := by
    change (mtr.state,mtr.pops)=runVec t fuel init s.done
    exact erases t fuel init s.done
  have es:=congrArg Prod.fst e
  have ep:=congrArg Prod.snd e
  change mtr.state=(repairIndexed b (net b) c epoch edgeBudget tags counters old).2.1 at es
  change mtr.pops=(repairIndexed b (net b) c epoch edgeBudget tags counters old).2.2 at ep
  change (∀ i, merge k (fun j=>old[j.val]) (view k mtr.state) i=0 ↔ solve (net b) i=0) ∧
    incomingVolume b s.done=s.arcs+boundaryVolume b k s.done ∧
    s.pops=(seeds c).length+s.arcs ∧ mtr.pops≤fuel ∧ mtr.sent≤s.arcs ∧
    totalCells (seeds c).length s.done.length s.arcs (boundaryVolume b k s.done) s.pops mtr.pops mtr.sent≤_
  have cst : mtr.pops≤fuel := by rw [ep]; exact cost
  refine ⟨?_,incoming,pop,cst,sub,?_⟩
  · rw [es]; exact correct
  · change s.pops=(seeds c).length+s.arcs at pop
    change mtr.sent≤s.arcs at sub
    unfold fuel at cst
    change totalCells (seeds c).length s.done.length s.arcs (boundaryVolume b k s.done)
      s.pops mtr.pops mtr.sent ≤ 15*((seeds c).length+s.done.length+s.arcs+boundaryVolume b k s.done)
    unfold totalCells
    omega

end ReplayMeter127
