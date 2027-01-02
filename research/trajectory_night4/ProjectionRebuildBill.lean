import Std

namespace ProjectionRebuildBill

structure Candidate where
  cid : Nat
  src : Nat
  bits : List Bool
  allow : List Bool

structure Query where
  qid : Nat
  src : Nat
  proj : List Nat
  key : List Bool
  want : List Bool
  cost : List Nat

structure Bucket where
  key : List Bool
  rows : List Candidate

structure QueryGroup where
  proj : List Nat
  src : Nat
  queries : List Query

def bitAt : List Bool → Nat → Bool
  | [], _ => false
  | b :: _, 0 => b
  | _ :: bs, Nat.succ n => bitAt bs n

def extract : List Nat → List Bool → List Bool
  | [], _ => []
  | i :: is, bits => bitAt bits i :: extract is bits

def checkRemainingAux : List Bool → List Bool → List Bool → List Nat → Bool
  | b :: bs, a :: as, w :: ws, _ :: cs =>
      (if a then decide (b = w) else true) && checkRemainingAux bs as ws cs
  | _, _, _, _ => true

def checkRemaining (q : Query) (c : Candidate) : Bool :=
  checkRemainingAux c.bits c.allow q.want q.cost

def checkCostAux : List Bool → List Nat → Nat
  | a :: as, k :: ks => (if a then k else 0) + checkCostAux as ks
  | _, _ => 0

def checkCost (q : Query) (c : Candidate) : Nat :=
  checkCostAux c.allow q.cost

def evalQueryFull : List Candidate → Query → List Nat
  | [], _ => []
  | c :: cs, q =>
      if c.src = q.src then
        if extract q.proj c.bits = q.key then
          if checkRemaining q c then
            c.cid :: evalQueryFull cs q
          else
            evalQueryFull cs q
        else
          evalQueryFull cs q
      else
        evalQueryFull cs q

def filterRows (proj : List Nat) (src : Nat) (key : List Bool) :
    List Candidate → List Candidate
  | [] => []
  | c :: cs =>
      if c.src = src then
        if extract proj c.bits = key then
          c :: filterRows proj src key cs
        else
          filterRows proj src key cs
      else
        filterRows proj src key cs

def keepRemaining (q : Query) : List Candidate → List Nat
  | [] => []
  | c :: cs =>
      if checkRemaining q c then
        c.cid :: keepRemaining q cs
      else
        keepRemaining q cs

def lookupBuckets (key : List Bool) : List Bucket → List Candidate
  | [] => []
  | b :: bs =>
      if b.key = key then b.rows else lookupBuckets key bs

def addToBuckets (key : List Bool) (c : Candidate) : List Bucket → List Bucket
  | [] => [{ key := key, rows := [c] }]
  | b :: bs =>
      if b.key = key then
        { key := b.key, rows := b.rows ++ [c] } :: bs
      else
        b :: addToBuckets key c bs

def buildIndexAux (proj : List Nat) (src : Nat) :
    List Candidate → List Bucket → List Bucket
  | [], acc => acc
  | c :: cs, acc =>
      if c.src = src then
        buildIndexAux proj src cs
          (addToBuckets (extract proj c.bits) c acc)
      else
        buildIndexAux proj src cs acc

def buildIndex (tbl : List Candidate) (proj : List Nat) (src : Nat) : List Bucket :=
  buildIndexAux proj src tbl []

def answerIndex (q : Query) (idx : List Bucket) : List Nat :=
  keepRemaining q (lookupBuckets q.key idx)

theorem lookup_addToBuckets (key k : List Bool) (c : Candidate) (bs : List Bucket) :
    lookupBuckets key (addToBuckets k c bs) =
      if key = k then lookupBuckets key bs ++ [c] else lookupBuckets key bs := by
  induction bs with
  | nil =>
      by_cases h : key = k
      · have h' : k = key := Eq.symm h
        simp only [addToBuckets, lookupBuckets, if_pos h', if_pos h, List.nil_append]
      · have h' : k ≠ key := fun hk => h (Eq.symm hk)
        simp only [addToBuckets, lookupBuckets, if_neg h', if_neg h]
  | cons b bs ih =>
      by_cases hbk : b.key = k
      · by_cases hkey : b.key = key
        · have hkeyk : key = k := Eq.trans (Eq.symm hkey) hbk
          simp only [addToBuckets, lookupBuckets,
            if_pos hbk, if_pos hkey, if_pos hkeyk]
        · have hkeyk : key ≠ k := by
            intro hk
            apply hkey
            calc
              b.key = k := hbk
              _ = key := Eq.symm hk
          simp only [addToBuckets, lookupBuckets,
            if_pos hbk, if_neg hkey, if_neg hkeyk]
      · by_cases hkey : b.key = key
        · have hkeyk : key ≠ k := by
            intro hk
            apply hbk
            calc
              b.key = key := hkey
              _ = k := hk
          simp only [addToBuckets, lookupBuckets,
            if_neg hbk, if_pos hkey, if_neg hkeyk]
        · have hskip : lookupBuckets key (b :: bs) = lookupBuckets key bs := by
            simp only [lookupBuckets, if_neg hkey]
          have hskipAdd :
              lookupBuckets key (b :: addToBuckets k c bs) =
                lookupBuckets key (addToBuckets k c bs) := by
            simp only [lookupBuckets, if_neg hkey]
          have hadd : addToBuckets k c (b :: bs) = b :: addToBuckets k c bs := by
            simp only [addToBuckets, if_neg hbk]
          rw [hadd, hskipAdd, ih]
          by_cases hkeyk : key = k
          · simp only [if_pos hkeyk, hskip]
          · simp only [if_neg hkeyk, hskip]

theorem lookup_buildIndexAux (tbl : List Candidate) (proj : List Nat) (src : Nat)
    (acc : List Bucket) (key : List Bool) :
    lookupBuckets key (buildIndexAux proj src tbl acc) =
      lookupBuckets key acc ++ filterRows proj src key tbl := by
  induction tbl generalizing acc with
  | nil => simp [buildIndexAux, filterRows]
  | cons c cs ih =>
      by_cases hsrc : c.src = src
      · have hstep :
            buildIndexAux proj src (c :: cs) acc =
              buildIndexAux proj src cs
                (addToBuckets (extract proj c.bits) c acc) := by
          simp only [buildIndexAux, if_pos hsrc]
        rw [hstep, ih (addToBuckets (extract proj c.bits) c acc)]
        rw [lookup_addToBuckets key (extract proj c.bits) c acc]
        by_cases hkey : key = extract proj c.bits
        · rw [if_pos hkey]
          have hkey' : extract proj c.bits = key := Eq.symm hkey
          have hrf :
              filterRows proj src key (c :: cs) =
                c :: filterRows proj src key cs := by
            simp only [filterRows, if_pos hsrc, if_pos hkey']
          rw [hrf]
          simp [List.append_assoc]
        · rw [if_neg hkey]
          have hkey' : extract proj c.bits ≠ key := fun h => hkey (Eq.symm h)
          have hrf :
              filterRows proj src key (c :: cs) =
                filterRows proj src key cs := by
            simp only [filterRows, if_pos hsrc, if_neg hkey']
          rw [hrf]
      · have hstep :
            buildIndexAux proj src (c :: cs) acc =
              buildIndexAux proj src cs acc := by
          simp only [buildIndexAux, if_neg hsrc]
        rw [hstep, ih acc]
        have hrf :
            filterRows proj src key (c :: cs) =
              filterRows proj src key cs := by
          simp only [filterRows, if_neg hsrc]
        rw [hrf]

theorem lookup_buildIndex (tbl : List Candidate) (proj : List Nat) (src : Nat)
    (key : List Bool) :
    lookupBuckets key (buildIndex tbl proj src) = filterRows proj src key tbl := by
  have h := lookup_buildIndexAux tbl proj src [] key
  simpa [buildIndex] using h

theorem evalQueryFull_eq_filter (tbl : List Candidate) (q : Query) :
    evalQueryFull tbl q = keepRemaining q (filterRows q.proj q.src q.key tbl) := by
  induction tbl with
  | nil => simp [evalQueryFull, filterRows, keepRemaining]
  | cons c cs ih =>
      by_cases hsrc : c.src = q.src
      · by_cases hkey : extract q.proj c.bits = q.key
        · cases hrem : checkRemaining q c <;>
            simp [evalQueryFull, filterRows, keepRemaining, hsrc, hkey, hrem, ih]
        · simp [evalQueryFull, filterRows, hsrc, hkey, ih]
      · simp [evalQueryFull, filterRows, hsrc, ih]

theorem answerIndex_buildIndex (tbl : List Candidate) (q : Query) :
    answerIndex q (buildIndex tbl q.proj q.src) = evalQueryFull tbl q := by
  unfold answerIndex
  rw [lookup_buildIndex]
  exact Eq.symm (evalQueryFull_eq_filter tbl q)

def addQuery (q : Query) : List QueryGroup → List QueryGroup
  | [] => [{ proj := q.proj, src := q.src, queries := [q] }]
  | g :: gs =>
      if g.proj = q.proj ∧ g.src = q.src then
        { proj := g.proj, src := g.src, queries := g.queries ++ [q] } :: gs
      else
        g :: addQuery q gs

def groupQueriesAux : List Query → List QueryGroup → List QueryGroup
  | [], acc => acc
  | q :: qs, acc => groupQueriesAux qs (addQuery q acc)

def groupQueries (qs : List Query) : List QueryGroup :=
  groupQueriesAux qs []

def evalGroupOptimized (tbl : List Candidate) (g : QueryGroup) :
    List (Nat × List Nat) :=
  let idx := buildIndex tbl g.proj g.src
  g.queries.map (fun q => (q.qid, answerIndex q idx))

def evalGroupReference (tbl : List Candidate) (g : QueryGroup) :
    List (Nat × List Nat) :=
  g.queries.map (fun q => (q.qid, evalQueryFull tbl q))

theorem map_answerIndex_eq_map_eval (tbl : List Candidate) (proj : List Nat)
    (src : Nat) (qs : List Query) :
    (∀ q, q ∈ qs → q.proj = proj ∧ q.src = src) →
    qs.map (fun q => (q.qid, answerIndex q (buildIndex tbl proj src))) =
      qs.map (fun q => (q.qid, evalQueryFull tbl q)) := by
  induction qs with
  | nil =>
      intro h
      rfl
  | cons q qs ih =>
      intro h
      have hq : q.proj = proj ∧ q.src = src := h q (by simp)
      have hqs : ∀ x, x ∈ qs → x.proj = proj ∧ x.src = src := by
        intro x hx
        exact h x (by simp [hx])
      have hqe : answerIndex q (buildIndex tbl proj src) = evalQueryFull tbl q := by
        have hbase := answerIndex_buildIndex tbl q
        rw [hq.1, hq.2] at hbase
        exact hbase
      simp [hqe, ih hqs]

theorem evalGroupOptimized_eq_reference (tbl : List Candidate) (g : QueryGroup)
    (h : ∀ q, q ∈ g.queries → q.proj = g.proj ∧ q.src = g.src) :
    evalGroupOptimized tbl g = evalGroupReference tbl g := by
  unfold evalGroupOptimized evalGroupReference
  dsimp
  exact map_answerIndex_eq_map_eval tbl g.proj g.src g.queries h

def GroupWellFormed (g : QueryGroup) : Prop :=
  ∀ q, q ∈ g.queries → q.proj = g.proj ∧ q.src = g.src

theorem groupWellFormed_singleton (q : Query) :
    GroupWellFormed { proj := q.proj, src := q.src, queries := [q] } := by
  intro x hx
  simp at hx
  subst x
  exact ⟨rfl, rfl⟩

theorem groupWellFormed_append_singleton {b : QueryGroup} {q : Query}
    (hb : GroupWellFormed b) (hq : q.proj = b.proj ∧ q.src = b.src) :
    GroupWellFormed
      { proj := b.proj, src := b.src, queries := b.queries ++ [q] } := by
  intro x hx
  simp at hx
  cases hx with
  | inl hleft => exact hb x hleft
  | inr hright =>
      simp at hright
      subst x
      exact hq

theorem groupWellFormed_addQuery (q : Query) (gs : List QueryGroup) :
    (∀ g, g ∈ gs → GroupWellFormed g) →
    ∀ g, g ∈ addQuery q gs → GroupWellFormed g := by
  induction gs with
  | nil =>
      intro hgs g hg
      simp [addQuery] at hg
      subst g
      exact groupWellFormed_singleton q
  | cons b bs ih =>
      intro hgs
      have hb : GroupWellFormed b := hgs b (by simp)
      have hbs : ∀ g, g ∈ bs → GroupWellFormed g := by
        intro g hg
        exact hgs g (by simp [hg])
      by_cases hm : b.proj = q.proj ∧ b.src = q.src
      · have hnew : GroupWellFormed
            { proj := b.proj, src := b.src, queries := b.queries ++ [q] } :=
          groupWellFormed_append_singleton hb ⟨Eq.symm hm.1, Eq.symm hm.2⟩
        have hadd :
            addQuery q (b :: bs) =
              { proj := b.proj, src := b.src, queries := b.queries ++ [q] } :: bs := by
          simp only [addQuery, if_pos hm]
        intro g hg
        rw [hadd] at hg
        simp at hg
        cases hg with
        | inl hEq =>
            subst g
            exact hnew
        | inr hmem => exact hbs g hmem
      · have hadd : addQuery q (b :: bs) = b :: addQuery q bs := by
          simp only [addQuery, if_neg hm]
        intro g hg
        rw [hadd] at hg
        simp at hg
        cases hg with
        | inl hEq =>
            subst g
            exact hb
        | inr hmem => exact ih hbs g hmem

theorem groupWellFormed_groupQueriesAux (qs : List Query) :
    ∀ (acc : List QueryGroup),
      (∀ g, g ∈ acc → GroupWellFormed g) →
      ∀ g, g ∈ groupQueriesAux qs acc → GroupWellFormed g := by
  induction qs with
  | nil =>
      intro acc hacc g hg
      exact hacc g hg
  | cons q qs ih =>
      intro acc hacc g hg
      have hstep : g ∈ groupQueriesAux qs (addQuery q acc) := by
        simpa [groupQueriesAux] using hg
      exact ih (addQuery q acc) (groupWellFormed_addQuery q acc hacc) g hstep

theorem groupQueries_wellFormed (qs : List Query) :
    ∀ g, g ∈ groupQueries qs → GroupWellFormed g := by
  intro g hg
  exact groupWellFormed_groupQueriesAux qs []
    (by
      intro x hx
      simp at hx)
    g (by simpa [groupQueries] using hg)

theorem grouped_eval_eq_reference (tbl : List Candidate) (qs : List Query) :
    ∀ g, g ∈ groupQueries qs →
      evalGroupOptimized tbl g = evalGroupReference tbl g := by
  intro g hg
  exact evalGroupOptimized_eq_reference tbl g (groupQueries_wellFormed qs g hg)

theorem mulLeRight (a b c : Nat) (h : a ≤ b) : a * c ≤ b * c := by
  induction c with
  | zero => simp
  | succ c ih =>
      change a * (c + 1) ≤ b * (c + 1)
      rw [Nat.mul_succ, Nat.mul_succ]
      exact Nat.add_le_add ih h

def indexBuildCount (groups : List QueryGroup) : Nat := groups.length

theorem addQuery_length_le (q : Query) (gs : List QueryGroup) :
    (addQuery q gs).length ≤ gs.length + 1 := by
  induction gs with
  | nil => simp [addQuery]
  | cons b bs ih =>
      by_cases hm : b.proj = q.proj ∧ b.src = q.src
      · simp only [addQuery, if_pos hm, List.length_cons]
        omega
      · simp only [addQuery, if_neg hm, List.length_cons]
        omega

theorem length_groupQueriesAux_le (qs : List Query) (acc : List QueryGroup) :
    (groupQueriesAux qs acc).length ≤ acc.length + qs.length := by
  induction qs generalizing acc with
  | nil => simp [groupQueriesAux]
  | cons q qs ih =>
      have h1 := ih (addQuery q acc)
      have h2 := addQuery_length_le q acc
      change (groupQueriesAux qs (addQuery q acc)).length ≤
        acc.length + (q :: qs).length
      simp only [List.length_cons]
      omega

theorem indexBuildCount_groupQueries_le (qs : List Query) :
    indexBuildCount (groupQueries qs) ≤ qs.length := by
  have h := length_groupQueriesAux_le qs []
  simpa [indexBuildCount, groupQueries] using h

def countSrc : List Candidate → Nat → Nat
  | [], _ => 0
  | c :: cs, src => (if c.src = src then 1 else 0) + countSrc cs src

def projExtractTotal (tbl : List Candidate) : List QueryGroup → Nat
  | [] => 0
  | g :: gs => countSrc tbl g.src + projExtractTotal tbl gs

theorem countSrc_le_length (tbl : List Candidate) (src : Nat) :
    countSrc tbl src ≤ tbl.length := by
  induction tbl with
  | nil => simp [countSrc]
  | cons c cs ih =>
      by_cases h : c.src = src
      · simp [countSrc, h]
        omega
      · simp [countSrc, h]
        omega

theorem projExtractTotal_le (tbl : List Candidate) (groups : List QueryGroup) :
    projExtractTotal tbl groups ≤ groups.length * tbl.length := by
  induction groups with
  | nil => simp [projExtractTotal]
  | cons g gs ih =>
      have hg := countSrc_le_length tbl g.src
      simp only [projExtractTotal, List.length_cons]
      rw [Nat.add_mul, Nat.one_mul]
      omega

theorem projExtractTotal_grouped_le (tbl : List Candidate) (qs : List Query) :
    projExtractTotal tbl (groupQueries qs) ≤ qs.length * tbl.length := by
  have h1 := projExtractTotal_le tbl (groupQueries qs)
  have h2 := indexBuildCount_groupQueries_le qs
  exact Nat.le_trans h1 (mulLeRight _ _ _ h2)

def totalQueryCount : List QueryGroup → Nat
  | [] => 0
  | g :: gs => g.queries.length + totalQueryCount gs

def lookupCountTotal (groups : List QueryGroup) : Nat :=
  totalQueryCount groups

theorem totalQueryCount_addQuery (q : Query) (gs : List QueryGroup) :
    totalQueryCount (addQuery q gs) = totalQueryCount gs + 1 := by
  induction gs with
  | nil => simp [addQuery, totalQueryCount]
  | cons b bs ih =>
      by_cases hm : b.proj = q.proj ∧ b.src = q.src
      · simp only [addQuery, if_pos hm, totalQueryCount, List.length_append,
          List.length_cons, List.length_nil]
        omega
      · simp only [addQuery, if_neg hm, totalQueryCount, ih]
        omega

theorem totalQueryCount_groupQueriesAux (qs : List Query) (acc : List QueryGroup) :
    totalQueryCount (groupQueriesAux qs acc) =
      totalQueryCount acc + qs.length := by
  induction qs generalizing acc with
  | nil => simp [groupQueriesAux]
  | cons q qs ih =>
      change totalQueryCount (groupQueriesAux qs (addQuery q acc)) =
        totalQueryCount acc + (q :: qs).length
      rw [ih (addQuery q acc), totalQueryCount_addQuery q acc]
      simp only [List.length_cons]
      omega

theorem totalQueryCount_groupQueries (qs : List Query) :
    totalQueryCount (groupQueries qs) = qs.length := by
  have h := totalQueryCount_groupQueriesAux qs []
  simpa [groupQueries, totalQueryCount] using h

theorem lookupCountTotal_groupQueries (qs : List Query) :
    lookupCountTotal (groupQueries qs) = qs.length := by
  unfold lookupCountTotal
  exact totalQueryCount_groupQueries qs

def bucketVerifyCount (idx : List Bucket) : List Query → Nat
  | [] => 0
  | q :: qs => (lookupBuckets q.key idx).length + bucketVerifyCount idx qs

def collisionVerifyTotal (tbl : List Candidate) : List QueryGroup → Nat
  | [] => 0
  | g :: gs =>
      bucketVerifyCount (buildIndex tbl g.proj g.src) g.queries +
        collisionVerifyTotal tbl gs

theorem filterRows_length_le (tbl : List Candidate) (proj : List Nat)
    (src : Nat) (key : List Bool) :
    (filterRows proj src key tbl).length ≤ tbl.length := by
  induction tbl with
  | nil => simp [filterRows]
  | cons c cs ih =>
      by_cases hsrc : c.src = src
      · by_cases hkey : extract proj c.bits = key
        · simp [filterRows, hsrc, hkey]
          omega
        · simp [filterRows, hsrc, hkey]
          omega
      · simp [filterRows, hsrc]
        omega

theorem bucketVerifyCount_le (tbl : List Candidate) (proj : List Nat)
    (src : Nat) (qs : List Query) :
    bucketVerifyCount (buildIndex tbl proj src) qs ≤
      qs.length * tbl.length := by
  induction qs with
  | nil => simp [bucketVerifyCount]
  | cons q qs ih =>
      have hbucket :
          (lookupBuckets q.key (buildIndex tbl proj src)).length ≤ tbl.length := by
        rw [lookup_buildIndex]
        exact filterRows_length_le tbl proj src q.key
      calc
        bucketVerifyCount (buildIndex tbl proj src) (q :: qs) =
            (lookupBuckets q.key (buildIndex tbl proj src)).length +
              bucketVerifyCount (buildIndex tbl proj src) qs := rfl
        _ ≤ tbl.length + qs.length * tbl.length :=
              Nat.add_le_add hbucket ih
        _ = (qs.length + 1) * tbl.length := by
              rw [Nat.add_mul, Nat.one_mul]
              omega
        _ = (q :: qs).length * tbl.length := by simp [List.length_cons]

theorem collisionVerifyTotal_le (tbl : List Candidate) (groups : List QueryGroup) :
    collisionVerifyTotal tbl groups ≤ totalQueryCount groups * tbl.length := by
  induction groups with
  | nil => simp [collisionVerifyTotal, totalQueryCount]
  | cons g gs ih =>
      have hg := bucketVerifyCount_le tbl g.proj g.src g.queries
      calc
        collisionVerifyTotal tbl (g :: gs) =
            bucketVerifyCount (buildIndex tbl g.proj g.src) g.queries +
              collisionVerifyTotal tbl gs := rfl
        _ ≤ g.queries.length * tbl.length +
              totalQueryCount gs * tbl.length := Nat.add_le_add hg ih
        _ = (g.queries.length + totalQueryCount gs) * tbl.length := by
              rw [Nat.add_mul]
        _ = totalQueryCount (g :: gs) * tbl.length := rfl

theorem collisionVerifyTotal_grouped_le (tbl : List Candidate)
    (qs : List Query) :
    collisionVerifyTotal tbl (groupQueries qs) ≤ qs.length * tbl.length := by
  have h := collisionVerifyTotal_le tbl (groupQueries qs)
  rw [totalQueryCount_groupQueries qs] at h
  exact h

def witnessCount (idx : List Bucket) : List Query → Nat
  | [] => 0
  | q :: qs => (answerIndex q idx).length + witnessCount idx qs

def witnessTotal (tbl : List Candidate) : List QueryGroup → Nat
  | [] => 0
  | g :: gs =>
      witnessCount (buildIndex tbl g.proj g.src) g.queries + witnessTotal tbl gs

theorem keepRemaining_length_le (q : Query) (rows : List Candidate) :
    (keepRemaining q rows).length ≤ rows.length := by
  induction rows with
  | nil => simp [keepRemaining]
  | cons c cs ih =>
      cases hrem : checkRemaining q c <;>
        simp [keepRemaining, hrem] <;> omega

theorem answerIndex_length_le (q : Query) (idx : List Bucket) :
    (answerIndex q idx).length ≤ (lookupBuckets q.key idx).length := by
  unfold answerIndex
  exact keepRemaining_length_le q (lookupBuckets q.key idx)

theorem witnessCount_le (idx : List Bucket) (qs : List Query) :
    witnessCount idx qs ≤ bucketVerifyCount idx qs := by
  induction qs with
  | nil => simp [witnessCount, bucketVerifyCount]
  | cons q qs ih =>
      have hq := answerIndex_length_le q idx
      simp [witnessCount, bucketVerifyCount]
      omega

theorem witnessTotal_le_collisionTotal (tbl : List Candidate)
    (groups : List QueryGroup) :
    witnessTotal tbl groups ≤ collisionVerifyTotal tbl groups := by
  induction groups with
  | nil => simp [witnessTotal, collisionVerifyTotal]
  | cons g gs ih =>
      have hg := witnessCount_le
        (buildIndex tbl g.proj g.src) g.queries
      simp [witnessTotal, collisionVerifyTotal]
      omega

theorem witnessTotal_grouped_le (tbl : List Candidate) (qs : List Query) :
    witnessTotal tbl (groupQueries qs) ≤ qs.length * tbl.length := by
  exact Nat.le_trans
    (witnessTotal_le_collisionTotal tbl (groupQueries qs))
    (collisionVerifyTotal_grouped_le tbl qs)

def sumNat : List Nat → Nat
  | [] => 0
  | k :: ks => k + sumNat ks

def rowsCost (q : Query) : List Candidate → Nat
  | [] => 0
  | c :: cs => checkCost q c + rowsCost q cs

def sumQueryCost : List Query → Nat
  | [] => 0
  | q :: qs => sumNat q.cost + sumQueryCost qs

def verifyCostList (idx : List Bucket) : List Query → Nat
  | [] => 0
  | q :: qs =>
      rowsCost q (lookupBuckets q.key idx) + verifyCostList idx qs

def verifyCostTotal (tbl : List Candidate) : List QueryGroup → Nat
  | [] => 0
  | g :: gs =>
      verifyCostList (buildIndex tbl g.proj g.src) g.queries +
        verifyCostTotal tbl gs

def totalQueryCost : List QueryGroup → Nat
  | [] => 0
  | g :: gs => sumQueryCost g.queries + totalQueryCost gs

theorem checkCostAux_le_sum (allow : List Bool) (cost : List Nat) :
    checkCostAux allow cost ≤ sumNat cost := by
  induction cost generalizing allow with
  | nil => simp [checkCostAux, sumNat]
  | cons k ks ih =>
      cases allow with
      | nil => simp [checkCostAux, sumNat]
      | cons a as =>
          have h := ih as
          cases a <;> simp [checkCostAux, sumNat] <;> omega

theorem checkCost_le_sum (q : Query) (c : Candidate) :
    checkCost q c ≤ sumNat q.cost := by
  unfold checkCost
  exact checkCostAux_le_sum c.allow q.cost

theorem rowsCost_le (q : Query) (rows : List Candidate) :
    rowsCost q rows ≤ rows.length * sumNat q.cost := by
  induction rows with
  | nil => simp [rowsCost]
  | cons c cs ih =>
      have hc := checkCost_le_sum q c
      calc
        rowsCost q (c :: cs) = checkCost q c + rowsCost q cs := rfl
        _ ≤ sumNat q.cost + cs.length * sumNat q.cost :=
              Nat.add_le_add hc ih
        _ = (cs.length + 1) * sumNat q.cost := by
              rw [Nat.add_mul, Nat.one_mul]
              omega
        _ = (c :: cs).length * sumNat q.cost := by simp [List.length_cons]

theorem queryVerifyCost_le (tbl : List Candidate) (proj : List Nat)
    (src : Nat) (q : Query) :
    rowsCost q (lookupBuckets q.key (buildIndex tbl proj src)) ≤
      tbl.length * sumNat q.cost := by
  rw [lookup_buildIndex]
  have h1 := rowsCost_le q (filterRows proj src q.key tbl)
  have h2 := filterRows_length_le tbl proj src q.key
  have h3 :
      (filterRows proj src q.key tbl).length * sumNat q.cost ≤
        tbl.length * sumNat q.cost :=
    mulLeRight _ _ _ h2
  exact Nat.le_trans h1 h3

theorem verifyCostList_le (tbl : List Candidate) (proj : List Nat)
    (src : Nat) (qs : List Query) :
    verifyCostList (buildIndex tbl proj src) qs ≤
      tbl.length * sumQueryCost qs := by
  induction qs with
  | nil => simp [verifyCostList, sumQueryCost]
  | cons q qs ih =>
      have hq := queryVerifyCost_le tbl proj src q
      calc
        verifyCostList (buildIndex tbl proj src) (q :: qs) =
            rowsCost q (lookupBuckets q.key (buildIndex tbl proj src)) +
              verifyCostList (buildIndex tbl proj src) qs := rfl
        _ ≤ tbl.length * sumNat q.cost +
              tbl.length * sumQueryCost qs := Nat.add_le_add hq ih
        _ = tbl.length * (sumNat q.cost + sumQueryCost qs) := by
              rw [Nat.mul_add]
        _ = tbl.length * sumQueryCost (q :: qs) := rfl

theorem verifyCostTotal_le (tbl : List Candidate) (groups : List QueryGroup) :
    verifyCostTotal tbl groups ≤ tbl.length * totalQueryCost groups := by
  induction groups with
  | nil => simp [verifyCostTotal, totalQueryCost]
  | cons g gs ih =>
      have hg := verifyCostList_le tbl g.proj g.src g.queries
      calc
        verifyCostTotal tbl (g :: gs) =
            verifyCostList (buildIndex tbl g.proj g.src) g.queries +
              verifyCostTotal tbl gs := rfl
        _ ≤ tbl.length * sumQueryCost g.queries +
              tbl.length * totalQueryCost gs := Nat.add_le_add hg ih
        _ = tbl.length * (sumQueryCost g.queries + totalQueryCost gs) := by
              rw [Nat.mul_add]
        _ = tbl.length * totalQueryCost (g :: gs) := rfl

def counterTbl : List Candidate :=
  [ { cid := 1, src := 0, bits := [true, false], allow := [false, false] },
    { cid := 2, src := 0, bits := [true, true], allow := [false, false] },
    { cid := 3, src := 0, bits := [false, true], allow := [false, false] } ]

def qProj0 : Query :=
  { qid := 1, src := 0, proj := [0], key := [true], want := [], cost := [] }

def qProj1 : Query :=
  { qid := 2, src := 0, proj := [1], key := [true], want := [], cost := [] }

def reuseAnswer (tbl : List Candidate) (indexedQuery askedQuery : Query) : List Nat :=
  answerIndex askedQuery (buildIndex tbl indexedQuery.proj indexedQuery.src)

theorem same_key_different_proj_misreuse :
    qProj0.src = qProj1.src ∧
    qProj0.key = qProj1.key ∧
    qProj0.proj ≠ qProj1.proj ∧
    evalQueryFull counterTbl qProj0 = [1, 2] ∧
    evalQueryFull counterTbl qProj1 = [2, 3] ∧
    reuseAnswer counterTbl qProj0 qProj1 = [1, 2] ∧
    reuseAnswer counterTbl qProj0 qProj1 ≠ evalQueryFull counterTbl qProj1 := by
  decide

def filterSrc (src : Nat) : List Candidate → List Candidate
  | [] => []
  | c :: cs =>
      if c.src = src then c :: filterSrc src cs else filterSrc src cs

theorem filterRows_nil_proj (tbl : List Candidate) (src : Nat) :
    filterRows [] src [] tbl = filterSrc src tbl := by
  induction tbl with
  | nil => rfl
  | cons c cs ih =>
      by_cases hsrc : c.src = src
      · simp [filterRows, filterSrc, extract, hsrc, ih]
      · simp [filterRows, filterSrc, hsrc, ih]

theorem lookup_nil_proj (tbl : List Candidate) (src : Nat) :
    lookupBuckets [] (buildIndex tbl [] src) = filterSrc src tbl := by
  rw [lookup_buildIndex]
  exact filterRows_nil_proj tbl src

theorem filterSrc_eq_self (src : Nat) (tbl : List Candidate) :
    (∀ c, c ∈ tbl → c.src = src) → filterSrc src tbl = tbl := by
  induction tbl with
  | nil =>
      intro h
      simp [filterSrc]
  | cons c cs ih =>
      intro h
      have hc : c.src = src := h c (by simp)
      have hcs : ∀ x, x ∈ cs → x.src = src := by
        intro x hx
        exact h x (by simp [hx])
      simp [filterSrc, hc, ih hcs]

theorem empty_projection_scans_all (tbl : List Candidate) (src : Nat)
    (h : ∀ c, c ∈ tbl → c.src = src) :
    (lookupBuckets [] (buildIndex tbl [] src)).length = tbl.length := by
  rw [lookup_nil_proj, filterSrc_eq_self src tbl h]

theorem empty_projection_many_queries (tbl : List Candidate) (src : Nat)
    (qs : List Query) :
    (∀ c, c ∈ tbl → c.src = src) →
    (∀ q, q ∈ qs → q.key = []) →
    bucketVerifyCount (buildIndex tbl [] src) qs = qs.length * tbl.length := by
  induction qs with
  | nil =>
      intro hsrc hkey
      simp [bucketVerifyCount]
  | cons q qs ih =>
      intro hsrc hkey
      have hq : q.key = [] := hkey q (by simp)
      have hqs : ∀ x, x ∈ qs → x.key = [] := by
        intro x hx
        exact hkey x (by simp [hx])
      have hlen :
          (lookupBuckets q.key (buildIndex tbl [] src)).length = tbl.length := by
        rw [hq]
        exact empty_projection_scans_all tbl src hsrc
      have hrec := ih hsrc hqs
      calc
        bucketVerifyCount (buildIndex tbl [] src) (q :: qs) =
            (lookupBuckets q.key (buildIndex tbl [] src)).length +
              bucketVerifyCount (buildIndex tbl [] src) qs := rfl
        _ = tbl.length + qs.length * tbl.length := by rw [hlen, hrec]
        _ = (qs.length + 1) * tbl.length := by
              rw [Nat.add_mul, Nat.one_mul]
              omega
        _ = (q :: qs).length * tbl.length := by simp [List.length_cons]

end ProjectionRebuildBill
