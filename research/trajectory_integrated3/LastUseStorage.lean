import Std

namespace LastUseStorage

structure Node where
  reads : List Nat
  size : Nat

structure Program where
  nodes : List Node
  deliver : List Nat

def Valid (p : Program) : Prop :=
  (∀ (i : Nat) (nd : Node), p.nodes[i]? = some nd →
    (∀ j ∈ nd.reads, j < i) ∧ 0 < nd.size) ∧
  (∀ j ∈ p.deliver, j < p.nodes.length)

def usedInNodes (xs : List Node) (j : Nat) : Bool :=
  match xs with
  | [] => false
  | nd :: rest => decide (j ∈ nd.reads) || usedInNodes rest j

def usedFrom (p : Program) (i j : Nat) : Bool :=
  usedInNodes (p.nodes.drop i) j || decide (j ∈ p.deliver)

def neededAfter (p : Program) (i j : Nat) : Bool :=
  usedFrom p (i + 1) j

def itemSize (p : Program) (j : Nat) : Nat :=
  match p.nodes[j]? with
  | some nd => nd.size
  | none => 0

def sumOld (p : Program) (f : Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => sumOld p f n + (if f n then itemSize p n else 0)

def oldLoad (p : Program) (old : Nat → Nat → Bool) (i : Nat) : Nat :=
  sumOld p (old i) i

def writeLoad (p : Program) (old : Nat → Nat → Bool) (i : Nat) : Nat :=
  oldLoad p old i + itemSize p i

def maxNat (a b : Nat) : Nat :=
  if a ≤ b then b else a

def peakFrom (p : Program) (old : Nat → Nat → Bool) : Nat → Nat
  | 0 => 0
  | n + 1 => maxNat (peakFrom p old n) (writeLoad p old n)

def peak (p : Program) (old : Nat → Nat → Bool) : Nat :=
  peakFrom p old p.nodes.length

def canonOld (p : Program) (i j : Nat) : Bool :=
  if j < i then neededAfter p i j else false

structure LegalPolicy (p : Program) where
  res : Nat → Nat → Bool
  onlyProduced : ∀ t j, t ≤ j → res t j = false
  outputPresent : ∀ i, i < p.nodes.length → res (i + 1) i = true
  noReacquire : ∀ i, i < p.nodes.length → ∀ j, j < i →
    res (i + 1) j = true → res i j = true
  readsAvailable : ∀ (i : Nat) (nd : Node) (j : Nat), p.nodes[i]? = some nd → j ∈ nd.reads →
    res i j = true
  deliverAvailable : ∀ j ∈ p.deliver, res p.nodes.length j = true

def canonRes (p : Program) (t j : Nat) : Bool :=
  if t = 0 then false
  else if j = t - 1 then true
  else if j < t - 1 then neededAfter p (t - 1) j
  else false

def policyOld {p : Program} (pol : LegalPolicy p) : Nat → Nat → Bool :=
  fun i j => pol.res (i + 1) j

def policyPeak (p : Program) (pol : LegalPolicy p) : Nat :=
  peak p (policyOld pol)

def canonicalPeak (p : Program) : Nat :=
  peak p (canonOld p)

theorem usedInNodes_drop_succ_imp :
    ∀ (i : Nat) (xs : List Node) (j : Nat),
      usedInNodes (xs.drop (i + 1)) j = true →
      usedInNodes (xs.drop i) j = true := by
  intro i
  induction i with
  | zero =>
      intro xs j h
      cases xs with
      | nil =>
          change false = true at h
          cases h
      | cons nd rest =>
          have h' : usedInNodes rest j = true := by
            simpa using h
          simp [usedInNodes, h']
  | succ i ih =>
      intro xs j h
      cases xs with
      | nil =>
          change false = true at h
          cases h
      | cons nd rest =>
          have h' : usedInNodes (rest.drop (i + 1)) j = true := by
            simpa using h
          have hprev : usedInNodes (rest.drop i) j = true :=
            ih rest j h'
          simpa using hprev

theorem usedInNodes_drop_of_get? :
    ∀ (i : Nat) (xs : List Node) (nd : Node) (j : Nat),
      xs[i]? = some nd → j ∈ nd.reads →
      usedInNodes (xs.drop i) j = true := by
  intro i
  induction i with
  | zero =>
      intro xs nd j hget hmem
      cases xs with
      | nil =>
          change none = some nd at hget
          cases hget
      | cons a rest =>
          change some a = some nd at hget
          injection hget with ha
          subst a
          have hd : decide (j ∈ nd.reads) = true := decide_eq_true hmem
          simp [usedInNodes, hd]
  | succ i ih =>
      intro xs nd j hget hmem
      cases xs with
      | nil =>
          change none = some nd at hget
          cases hget
      | cons a rest =>
          have hget' : rest[i]? = some nd := by
            simpa using hget
          have huse : usedInNodes (rest.drop i) j = true :=
            ih rest nd j hget' hmem
          simpa using huse

theorem usedFrom_of_node (p : Program) (i : Nat) (nd : Node) (j : Nat)
    (hget : p.nodes[i]? = some nd) (hmem : j ∈ nd.reads) :
    usedFrom p i j = true := by
  have huse : usedInNodes (p.nodes.drop i) j = true :=
    usedInNodes_drop_of_get? i p.nodes nd j hget hmem
  unfold usedFrom
  simp [huse]

theorem usedFrom_succ_imp (p : Program) (i j : Nat)
    (h : usedFrom p (i + 1) j = true) :
    usedFrom p i j = true := by
  unfold usedFrom at h ⊢
  cases hu : usedInNodes (p.nodes.drop (i + 1)) j with
  | false =>
      cases hd : decide (j ∈ p.deliver) with
      | false =>
          rw [hu, hd] at h
          change false = true at h
          cases h
      | true =>
          simp
  | true =>
      have hprev : usedInNodes (p.nodes.drop i) j = true :=
        usedInNodes_drop_succ_imp i p.nodes j hu
      simp [hprev]

theorem usedInNodes_imp_exists_get? :
    ∀ (xs : List Node) (j : Nat),
      usedInNodes xs j = true →
      ∃ (k : Nat) (nd : Node), xs[k]? = some nd ∧ j ∈ nd.reads := by
  intro xs
  induction xs with
  | nil =>
      intro j h
      change false = true at h
      cases h
  | cons a rest ih =>
      intro j h
      change (decide (j ∈ a.reads) || usedInNodes rest j) = true at h
      cases hd : decide (j ∈ a.reads) with
      | true =>
          have hmem : j ∈ a.reads := of_decide_eq_true hd
          exact ⟨0, a, rfl, hmem⟩
      | false =>
          rw [hd] at h
          have hrest : usedInNodes rest j = true := by
            simpa using h
          obtain ⟨k, nd, hget, hmem⟩ := ih j hrest
          exact ⟨k + 1, nd, by simpa only [List.getElem?_cons_succ] using hget, hmem⟩

theorem usedInNodes_drop_imp_exists_get? :
    ∀ (s : Nat) (xs : List Node) (j : Nat),
      usedInNodes (xs.drop s) j = true →
      ∃ (k : Nat) (nd : Node), s ≤ k ∧ xs[k]? = some nd ∧ j ∈ nd.reads := by
  intro s
  induction s with
  | zero =>
      intro xs j h
      have h' : usedInNodes xs j = true := by
        simpa using h
      obtain ⟨k, nd, hget, hmem⟩ := usedInNodes_imp_exists_get? xs j h'
      exact ⟨k, nd, by omega, hget, hmem⟩
  | succ s ih =>
      intro xs j h
      cases xs with
      | nil =>
          change false = true at h
          cases h
      | cons a rest =>
          have h' : usedInNodes (rest.drop s) j = true := by
            simpa using h
          obtain ⟨k, nd, hk, hget, hmem⟩ := ih rest j h'
          refine ⟨k + 1, nd, ?_, ?_, hmem⟩
          · omega
          · simpa using hget

theorem get?_some_lt_length :
    ∀ (xs : List Node) (k : Nat) (nd : Node),
      xs[k]? = some nd → k < xs.length := by
  intro xs
  induction xs with
  | nil =>
      intro k nd h
      cases k with
      | zero =>
          change none = some nd at h
          cases h
      | succ k =>
          change none = some nd at h
          cases h
  | cons a rest ih =>
      intro k nd h
      cases k with
      | zero =>
          change 0 < rest.length + 1
          omega
      | succ k =>
          have h' : rest[k]? = some nd := by
            simpa using h
          have hk := ih k nd h'
          change k + 1 < rest.length + 1
          omega

theorem res_backward (p : Program) (pol : LegalPolicy p) :
    ∀ (t s : Nat), t ≤ p.nodes.length → s ≤ t → ∀ j, j < s →
      pol.res t j = true → pol.res s j = true := by
  intro t
  induction t with
  | zero =>
      intro s ht hs j hjs h
      omega
  | succ t ih =>
      intro s ht hs j hjs h
      have htn : t < p.nodes.length := by omega
      by_cases hst : s = t + 1
      · rw [hst]
        exact h
      · have hstle : s ≤ t := by omega
        have hjt : j < t := by omega
        have hprev : pol.res t j = true :=
          pol.noReacquire t htn j hjt h
        exact ih s (by omega) hstle j hjs hprev

theorem neededAfter_must_be_kept (p : Program) (pol : LegalPolicy p)
    (i : Nat) (hi : i < p.nodes.length) (j : Nat) (hj : j < i)
    (hneed : neededAfter p i j = true) :
    pol.res (i + 1) j = true := by
  unfold neededAfter usedFrom at hneed
  cases hu : usedInNodes (p.nodes.drop (i + 1)) j with
  | true =>
      obtain ⟨k, nd, hk, hget, hmem⟩ :=
        usedInNodes_drop_imp_exists_get? (i + 1) p.nodes j hu
      have hklen : k < p.nodes.length :=
        get?_some_lt_length p.nodes k nd hget
      have hresk : pol.res k j = true :=
        pol.readsAvailable k nd j hget hmem
      exact res_backward p pol k (i + 1) (by omega) hk j (by omega) hresk
  | false =>
      cases hd : decide (j ∈ p.deliver) with
      | false =>
          rw [hu, hd] at hneed
          change false = true at hneed
          cases hneed
      | true =>
          have hdel : j ∈ p.deliver := of_decide_eq_true hd
          have hresn : pol.res p.nodes.length j = true :=
            pol.deliverAvailable j hdel
          exact res_backward p pol p.nodes.length (i + 1)
            (Nat.le_refl p.nodes.length) (by omega) j (by omega) hresn

theorem canonOld_true_iff (p : Program) (i j : Nat) :
    canonOld p i j = true ↔ j < i ∧ neededAfter p i j = true := by
  unfold canonOld
  by_cases hj : j < i
  · simp [hj]
  · simp [hj]

theorem canonRes_succ_of_lt (p : Program) (i j : Nat) (hj : j < i) :
    canonRes p (i + 1) j = neededAfter p i j := by
  unfold canonRes
  have h1 : i + 1 ≠ 0 := by omega
  have hsub : i + 1 - 1 = i := by omega
  have h2 : j ≠ i := by omega
  have h3 : j < i := hj
  simp [hsub, h2, h3]

theorem canonRes_succ_eq_canonOld (p : Program) (i j : Nat) (hj : j < i) :
    canonRes p (i + 1) j = canonOld p i j := by
  rw [canonRes_succ_of_lt p i j hj]
  unfold canonOld
  simp [hj]

theorem canonRes_output (p : Program) (i : Nat) :
    canonRes p (i + 1) i = true := by
  have h1 : i + 1 ≠ 0 := by omega
  have hsub : i + 1 - 1 = i := by omega
  unfold canonRes
  simp [hsub]

theorem canonRes_onlyProduced (p : Program) (t j : Nat) (htj : t ≤ j) :
    canonRes p t j = false := by
  unfold canonRes
  by_cases ht : t = 0
  · simp [ht]
  · have hne : j ≠ t - 1 := by omega
    have hnlt : ¬ j < t - 1 := by omega
    simp [ht, hne, hnlt]

theorem canonRes_noReacquire (p : Program) (i : Nat) (j : Nat)
    (hj : j < i) (hres : canonRes p (i + 1) j = true) :
    canonRes p i j = true := by
  have hneed : neededAfter p i j = true := by
    have h := canonRes_succ_of_lt p i j hj
    rw [h] at hres
    exact hres
  by_cases hi0 : i = 0
  · omega
  · have hsub : i - 1 + 1 = i := by omega
    by_cases hjeq : j = i - 1
    · unfold canonRes
      simp [hi0, hjeq]
    · have hjprev : j < i - 1 := by omega
      have hused_i : usedFrom p i j = true := by
        have hrep : usedFrom p (i + 1) j = true := by
          unfold neededAfter at hneed
          exact hneed
        exact usedFrom_succ_imp p i j hrep
      have hneedprev : neededAfter p (i - 1) j = true := by
        unfold neededAfter
        rw [hsub]
        exact hused_i
      have hcan := canonRes_succ_of_lt p (i - 1) j hjprev
      rw [hsub] at hcan
      rw [hcan]
      exact hneedprev

theorem canonRes_readsAvailable (p : Program) (hvalid : Valid p)
    (i : Nat) (nd : Node) (j : Nat)
    (hget : p.nodes[i]? = some nd) (hmem : j ∈ nd.reads) :
    canonRes p i j = true := by
  have hjlt : j < i := (hvalid.1 i nd hget).1 j hmem
  have hused : usedFrom p i j = true :=
    usedFrom_of_node p i nd j hget hmem
  by_cases hi0 : i = 0
  · omega
  · have hsub : i - 1 + 1 = i := by omega
    by_cases hjeq : j = i - 1
    · unfold canonRes
      simp [hi0, hjeq]
    · have hjprev : j < i - 1 := by omega
      have hneed : neededAfter p (i - 1) j = true := by
        unfold neededAfter
        rw [hsub]
        exact hused
      have hcan := canonRes_succ_of_lt p (i - 1) j hjprev
      rw [hsub] at hcan
      rw [hcan]
      exact hneed

theorem canonRes_deliverAvailable (p : Program) (hvalid : Valid p)
    (j : Nat) (hdel : j ∈ p.deliver) :
    canonRes p p.nodes.length j = true := by
  have hjlt : j < p.nodes.length := hvalid.2 j hdel
  by_cases hn0 : p.nodes.length = 0
  · omega
  · have hsub : p.nodes.length - 1 + 1 = p.nodes.length := by omega
    by_cases hjeq : j = p.nodes.length - 1
    · unfold canonRes
      simp [hn0, hjeq]
    · have hjprev : j < p.nodes.length - 1 := by omega
      have hneed : neededAfter p (p.nodes.length - 1) j = true := by
        have hd : decide (j ∈ p.deliver) = true := decide_eq_true hdel
        unfold neededAfter usedFrom
        simp [hd]
      have hcan := canonRes_succ_of_lt p (p.nodes.length - 1) j hjprev
      rw [hsub] at hcan
      rw [hcan]
      exact hneed

def canonicalPolicy (p : Program) (hvalid : Valid p) : LegalPolicy p where
  res := canonRes p
  onlyProduced := by
    intro t j htj
    exact canonRes_onlyProduced p t j htj
  outputPresent := by
    intro i _hi
    exact canonRes_output p i
  noReacquire := by
    intro i _hi j hj hres
    exact canonRes_noReacquire p i j hj hres
  readsAvailable := by
    intro i nd j hget hmem
    exact canonRes_readsAvailable p hvalid i nd j hget hmem
  deliverAvailable := by
    intro j hdel
    exact canonRes_deliverAvailable p hvalid j hdel

theorem canonical_release_matches_last_use (p : Program) (hvalid : Valid p)
    (i : Nat) (nd : Node) (j : Nat)
    (hget : p.nodes[i]? = some nd) (hmem : j ∈ nd.reads) :
    canonRes p (i + 1) j = neededAfter p i j := by
  have hjlt : j < i := (hvalid.1 i nd hget).1 j hmem
  exact canonRes_succ_of_lt p i j hjlt

theorem canonical_releases_at_last_use (p : Program) (hvalid : Valid p)
    (i : Nat) (nd : Node) (j : Nat)
    (hget : p.nodes[i]? = some nd) (hmem : j ∈ nd.reads)
    (hlast : neededAfter p i j = false) :
    canonRes p (i + 1) j = false := by
  rw [canonical_release_matches_last_use p hvalid i nd j hget hmem]
  exact hlast

theorem canonical_keeps_delivery_item (p : Program) (i j : Nat)
    (hjlt : j < i) (hdel : j ∈ p.deliver) :
    canonOld p i j = true := by
  apply (canonOld_true_iff p i j).mpr
  constructor
  · exact hjlt
  · have hd : decide (j ∈ p.deliver) = true := decide_eq_true hdel
    unfold neededAfter usedFrom
    simp [hd]

theorem sumOld_mono (p : Program) (f g : Nat → Bool) :
    ∀ (n : Nat),
      (∀ j, j < n → f j = true → g j = true) →
      sumOld p f n ≤ sumOld p g n := by
  intro n
  induction n with
  | zero =>
      intro h
      simp [sumOld]
  | succ n ih =>
      intro h
      have hprev : sumOld p f n ≤ sumOld p g n :=
        ih (by
          intro j hj hfj
          exact h j (by omega) hfj)
      have hstep : (if f n then itemSize p n else 0) ≤
                   (if g n then itemSize p n else 0) := by
        cases hf : f n with
        | false =>
            simp
        | true =>
            have hg : g n = true := h n (by omega) hf
            simp [hg]
      change sumOld p f n + (if f n then itemSize p n else 0) ≤
             sumOld p g n + (if g n then itemSize p n else 0)
      omega

theorem sumOld_congr (p : Program) (f g : Nat → Bool) :
    ∀ (n : Nat),
      (∀ j, j < n → f j = g j) →
      sumOld p f n = sumOld p g n := by
  intro n
  induction n with
  | zero =>
      intro h
      simp [sumOld]
  | succ n ih =>
      intro h
      have hprev : sumOld p f n = sumOld p g n :=
        ih (by
          intro j hj
          exact h j (by omega))
      have hstep : (if f n then itemSize p n else 0) =
                   (if g n then itemSize p n else 0) := by
        have hfg : f n = g n := h n (by omega)
        rw [hfg]
      change sumOld p f n + (if f n then itemSize p n else 0) =
             sumOld p g n + (if g n then itemSize p n else 0)
      rw [hprev, hstep]

theorem oldLoad_canon_le_policy (p : Program) (pol : LegalPolicy p)
    (i : Nat) (hi : i < p.nodes.length) :
    oldLoad p (canonOld p) i ≤ oldLoad p (policyOld pol) i := by
  unfold oldLoad
  apply sumOld_mono p (canonOld p i) (policyOld pol i) i
  intro j hj hcanon
  have hneed : neededAfter p i j = true :=
    ((canonOld_true_iff p i j).mp hcanon).2
  exact neededAfter_must_be_kept p pol i hi j hj hneed

theorem writeLoad_canon_le_policy (p : Program) (pol : LegalPolicy p)
    (i : Nat) (hi : i < p.nodes.length) :
    writeLoad p (canonOld p) i ≤ writeLoad p (policyOld pol) i := by
  have h := oldLoad_canon_le_policy p pol i hi
  unfold writeLoad
  omega

theorem maxNat_mono {a b c d : Nat} (h1 : a ≤ b) (h2 : c ≤ d) :
    maxNat a c ≤ maxNat b d := by
  unfold maxNat
  by_cases hac : a ≤ c
  · rw [if_pos hac]
    by_cases hbd : b ≤ d
    · rw [if_pos hbd]
      exact h2
    · rw [if_neg hbd]
      omega
  · rw [if_neg hac]
    by_cases hbd : b ≤ d
    · rw [if_pos hbd]
      omega
    · rw [if_neg hbd]
      exact h1

theorem peakFrom_canon_le (p : Program) (pol : LegalPolicy p) :
    ∀ (n : Nat), n ≤ p.nodes.length →
      peakFrom p (canonOld p) n ≤ peakFrom p (policyOld pol) n := by
  intro n
  induction n with
  | zero =>
      intro hn
      simp [peakFrom]
  | succ n ih =>
      intro hn
      have hnlt : n < p.nodes.length := by omega
      have hprev : peakFrom p (canonOld p) n ≤
          peakFrom p (policyOld pol) n :=
        ih (by omega)
      have hstep : writeLoad p (canonOld p) n ≤
          writeLoad p (policyOld pol) n :=
        writeLoad_canon_le_policy p pol n hnlt
      change maxNat (peakFrom p (canonOld p) n) (writeLoad p (canonOld p) n) ≤
             maxNat (peakFrom p (policyOld pol) n) (writeLoad p (policyOld pol) n)
      exact maxNat_mono hprev hstep

theorem canonicalPeak_is_min (p : Program) (pol : LegalPolicy p) :
    canonicalPeak p ≤ policyPeak p pol := by
  unfold canonicalPeak policyPeak peak
  exact peakFrom_canon_le p pol p.nodes.length (Nat.le_refl p.nodes.length)

theorem peakFrom_eq_of_pointwise (p : Program) (old1 old2 : Nat → Nat → Bool)
    (n : Nat)
    (h : ∀ i, i < n → writeLoad p old1 i = writeLoad p old2 i) :
    peakFrom p old1 n = peakFrom p old2 n := by
  revert h
  induction n with
  | zero =>
      intro h
      simp [peakFrom]
  | succ n ih =>
      intro h
      have hprev : peakFrom p old1 n = peakFrom p old2 n :=
        ih (by
          intro i hi
          exact h i (by omega))
      have hstep : writeLoad p old1 n = writeLoad p old2 n :=
        h n (by omega)
      change maxNat (peakFrom p old1 n) (writeLoad p old1 n) =
             maxNat (peakFrom p old2 n) (writeLoad p old2 n)
      rw [hprev, hstep]

theorem oldLoad_policyOld_canonical (p : Program) (hvalid : Valid p) (i : Nat) :
    oldLoad p (policyOld (canonicalPolicy p hvalid)) i =
      oldLoad p (canonOld p) i := by
  unfold oldLoad
  apply sumOld_congr p
    (policyOld (canonicalPolicy p hvalid) i)
    (canonOld p i) i
  intro j hj
  change canonRes p (i + 1) j = canonOld p i j
  exact canonRes_succ_eq_canonOld p i j hj

theorem policyPeak_canonicalPolicy_eq (p : Program) (hvalid : Valid p) :
    policyPeak p (canonicalPolicy p hvalid) = canonicalPeak p := by
  unfold policyPeak canonicalPeak peak
  apply peakFrom_eq_of_pointwise p
    (policyOld (canonicalPolicy p hvalid)) (canonOld p) p.nodes.length
  intro i _hi
  unfold writeLoad
  rw [oldLoad_policyOld_canonical p hvalid i]

theorem canonicalPolicy_optimal (p : Program) (hvalid : Valid p)
    (pol : LegalPolicy p) :
    policyPeak p (canonicalPolicy p hvalid) ≤ policyPeak p pol := by
  rw [policyPeak_canonicalPolicy_eq p hvalid]
  exact canonicalPeak_is_min p pol

def emptyProgram : Program :=
  { nodes := [], deliver := [] }

theorem empty_program_peak_zero (old : Nat → Nat → Bool) :
    peak emptyProgram old = 0 := by
  unfold peak
  change peakFrom emptyProgram old 0 = 0
  rfl

theorem empty_program_canonical_peak_zero :
    canonicalPeak emptyProgram = 0 := by
  unfold canonicalPeak
  exact empty_program_peak_zero (canonOld emptyProgram)

def earlyExample : Program :=
  { nodes := [
      { reads := [], size := 3 },
      { reads := [0], size := 1 },
      { reads := [0], size := 1 }
    ],
    deliver := [] }

def earlyRes : Nat → Nat → Bool
  | 1, 0 => true
  | 2, 1 => true
  | _, _ => false

theorem earlyExample_node2_reads_zero :
    ∃ (nd : Node), earlyExample.nodes[2]? = some nd ∧ 0 ∈ nd.reads := by
  refine ⟨{ reads := [0], size := 1 }, ?_, ?_⟩
  · rfl
  · simp

theorem early_release_misses_read :
    canonRes earlyExample 2 0 = true ∧
      earlyRes 2 0 = false ∧
      (∃ (nd : Node), earlyExample.nodes[2]? = some nd ∧ 0 ∈ nd.reads) := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · rfl
  · exact earlyExample_node2_reads_zero

theorem early_release_violates_reads :
    ¬ (∀ (i : Nat) (nd : Node) (j : Nat), earlyExample.nodes[i]? = some nd → j ∈ nd.reads →
        earlyRes i j = true) := by
  intro h
  obtain ⟨nd, hget, hmem⟩ := earlyExample_node2_reads_zero
  have hreq : earlyRes 2 0 = true := h 2 nd 0 hget hmem
  have hfalse : earlyRes 2 0 = false := rfl
  rw [hfalse] at hreq
  cases hreq

end LastUseStorage
