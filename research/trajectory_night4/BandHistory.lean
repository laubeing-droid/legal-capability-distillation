import Std

namespace BandHistory

structure BandTable where
  bands : List (Nat × Nat)

def HeadZero : List (Nat × Nat) → Prop
  | [] => False
  | (b, _) :: _ => b = 0

def StrictBoundsFrom : List (Nat × Nat) → Prop
  | [] => True
  | _ :: [] => True
  | (b, _) :: (tl@((nb, _) :: _)) => b < nb ∧ StrictBoundsFrom tl

def Valid (t : BandTable) : Prop :=
  HeadZero t.bands ∧ StrictBoundsFrom t.bands

def CapsNondecFrom : List (Nat × Nat) → Prop
  | [] => True
  | _ :: [] => True
  | (_, c) :: (tl@((_, nc) :: _)) => c ≤ nc ∧ CapsNondecFrom tl

def CapsNondecreasing (t : BandTable) : Prop :=
  CapsNondecFrom t.bands

def rawCapFrom : List (Nat × Nat) → Nat → Nat
  | [], _ => 0
  | (_, c) :: [], _ => c
  | (_, c) :: (tl@((nextBound, _) :: _)), x =>
      if x < nextBound then c else rawCapFrom tl x

def rawCap (t : BandTable) (x : Nat) : Nat :=
  rawCapFrom t.bands x

def capAt (t : BandTable) (priorAgreement categoryExcluded : Bool) (x : Nat) : Nat :=
  if priorAgreement || categoryExcluded then 0 else rawCap t x

def excess (t : BandTable) (priorAgreement categoryExcluded : Bool) (history : Nat) : Nat :=
  history - capAt t priorAgreement categoryExcluded history

def query (t : BandTable) (priorAgreement categoryExcluded : Bool)
    (history request : Nat) : Nat × Nat :=
  (min request (capAt t priorAgreement categoryExcluded history),
   excess t priorAgreement categoryExcluded history)

def IntervalSpec (t : BandTable) (x lo c : Nat) : Prop :=
  ∃ (before after : List (Nat × Nat)),
    t.bands = before ++ (lo, c) :: after ∧
    lo ≤ x ∧
    (∀ q ∈ before, q.1 < lo) ∧
    (match after with
     | [] => True
     | (hi, _) :: _ => x < hi)

theorem rawCapFrom_here (lo c : Nat) (after : List (Nat × Nat)) (x : Nat) :
    (match after with
     | [] => True
     | (hi, _) :: _ => x < hi) →
    rawCapFrom ((lo, c) :: after) x = c := by
  intro hupper
  cases after with
  | nil =>
      simp [rawCapFrom]
  | cons p rest =>
      rcases p with ⟨hi, ch⟩
      have hxhi : x < hi := hupper
      simp [rawCapFrom, hxhi]

theorem rawCapFrom_skip_head (b d lo c : Nat) (qs after : List (Nat × Nat)) (x : Nat) :
    (∀ p ∈ qs, p.1 < lo) → lo ≤ x →
    rawCapFrom (((b, d) :: qs) ++ (lo, c) :: after) x =
      rawCapFrom (qs ++ (lo, c) :: after) x := by
  intro hqs hlo
  cases qs with
  | nil =>
      have hnot : ¬ x < lo := by omega
      simp [rawCapFrom, hnot]
  | cons r rs =>
      rcases r with ⟨rb, rc⟩
      have hrlo : rb < lo := hqs (rb, rc) (List.mem_cons.mpr (Or.inl rfl))
      have hnot : ¬ x < rb := by omega
      simp [rawCapFrom, hnot]

theorem rawCapFrom_interval (before : List (Nat × Nat)) (lo c : Nat)
    (after : List (Nat × Nat)) (x : Nat) :
    (∀ q ∈ before, q.1 < lo) → lo ≤ x →
    (match after with
     | [] => True
     | (hi, _) :: _ => x < hi) →
    rawCapFrom (before ++ (lo, c) :: after) x = c := by
  induction before with
  | nil =>
      intro hprev hlo hupper
      exact rawCapFrom_here lo c after x hupper
  | cons q qs ih =>
      intro hprev hlo hupper
      rcases q with ⟨b, d⟩
      have hprev_qs : ∀ p ∈ qs, p.1 < lo := by
        intro p hp
        exact hprev p (List.mem_cons.mpr (Or.inr hp))
      have hskip := rawCapFrom_skip_head b d lo c qs after x hprev_qs hlo
      rw [hskip]
      exact ih hprev_qs hlo hupper

theorem rawCap_eq_of_interval (t : BandTable) (x lo c : Nat)
    (h : IntervalSpec t x lo c) :
    rawCap t x = c := by
  rcases h with ⟨before, after, hbands, hlo, hprev, hupper⟩
  unfold rawCap
  rw [hbands]
  exact rawCapFrom_interval before lo c after x hprev hlo hupper

theorem capAt_eq_of_interval (t : BandTable)
    (priorAgreement categoryExcluded : Bool) (x lo c : Nat)
    (h : IntervalSpec t x lo c) :
    capAt t priorAgreement categoryExcluded x =
      if priorAgreement || categoryExcluded then 0 else c := by
  unfold capAt
  exact congrArg (fun v => if priorAgreement || categoryExcluded then 0 else v)
    (rawCap_eq_of_interval t x lo c h)

theorem strict_head_lt_of_mem (b c : Nat) (tl : List (Nat × Nat)) (p : Nat × Nat) :
    p ∈ tl → StrictBoundsFrom ((b, c) :: tl) → b < p.1 := by
  revert b c p
  induction tl with
  | nil =>
      intro b c p hp _hstrict
      cases hp
  | cons q qs ih =>
      intro b c p hp hstrict
      rcases q with ⟨qb, qc⟩
      rw [StrictBoundsFrom] at hstrict
      rcases hstrict with ⟨hbq, htail⟩
      rw [List.mem_cons] at hp
      rcases hp with hp_eq | hp_mem
      · have hp1 : p.1 = qb := congrArg Prod.fst hp_eq
        rw [hp1]
        exact hbq
      · have hqp : qb < p.1 := ih qb qc p hp_mem htail
        omega

theorem strict_head_le_of_mem (b c : Nat) (tl : List (Nat × Nat)) (p : Nat × Nat) :
    p ∈ (b, c) :: tl → StrictBoundsFrom ((b, c) :: tl) → b ≤ p.1 := by
  intro hp hstrict
  rw [List.mem_cons] at hp
  rcases hp with hp_head | hp_tail
  · rw [hp_head]
    exact Nat.le_refl b
  · have hlt : b < p.1 := strict_head_lt_of_mem b c tl p hp_tail hstrict
    omega

theorem exists_interval_aux (bands : List (Nat × Nat)) (x : Nat) :
    StrictBoundsFrom bands →
    (match bands with
     | [] => False
     | (b, _) :: _ => b ≤ x) →
    ∃ (before after : List (Nat × Nat)) (lo c : Nat),
      bands = before ++ (lo, c) :: after ∧
      lo ≤ x ∧
      (∀ q ∈ before, q.1 < lo) ∧
      (match after with
       | [] => True
       | (hi, _) :: _ => x < hi) := by
  induction bands with
  | nil =>
      intro hstrict hhead
      exact False.elim hhead
  | cons p rest ih =>
      rcases p with ⟨b, c⟩
      cases rest with
      | nil =>
          intro hstrict hhead
          refine ⟨[], [], b, c, ?_, hhead, ?_, ?_⟩
          · rfl
          · intro q hq
            cases hq
          · trivial
      | cons q rest' =>
          rcases q with ⟨nb, nc⟩
          intro hstrict hhead
          rw [StrictBoundsFrom] at hstrict
          rcases hstrict with ⟨hb_nb, hstrict_tail⟩
          by_cases hx : x < nb
          · refine ⟨[], (nb, nc) :: rest', b, c, ?_, hhead, ?_, hx⟩
            · rfl
            · intro q hq
              cases hq
          · have hnbx : nb ≤ x := by omega
            rcases ih hstrict_tail hnbx with
              ⟨before, after, lo, cc, hbands, hlo, hprev, hupper⟩
            have hb_lt_lo : b < lo := by
              have hmem_rhs : (lo, cc) ∈ before ++ (lo, cc) :: after := by simp
              have hmem : (lo, cc) ∈ (nb, nc) :: rest' := by
                rw [hbands]
                exact hmem_rhs
              have hnb_le_lo : nb ≤ lo :=
                strict_head_le_of_mem nb nc rest' (lo, cc) hmem hstrict_tail
              omega
            refine ⟨(b, c) :: before, after, lo, cc, ?_, hlo, ?_, hupper⟩
            · rw [hbands]
              rfl
            · intro q hq
              rw [List.mem_cons] at hq
              rcases hq with hq_head | hq_before
              · rw [hq_head]
                exact hb_lt_lo
              · exact hprev q hq_before

theorem exists_interval_of_valid (t : BandTable) (hvalid : Valid t) (x : Nat) :
    ∃ lo c, IntervalSpec t x lo c := by
  change HeadZero t.bands ∧ StrictBoundsFrom t.bands at hvalid
  rcases hvalid with ⟨hhead, hstrict⟩
  cases hband : t.bands with
  | nil =>
      rw [hband] at hhead
      cases hhead
  | cons p rest =>
      rcases p with ⟨b, c⟩
      rw [hband] at hhead
      rw [hband] at hstrict
      have hb0 : b = 0 := hhead
      have hbx : b ≤ x := by omega
      rcases exists_interval_aux ((b, c) :: rest) x hstrict hbx with
        ⟨before, after, lo, cc, hbands, hlo, hprev, hupper⟩
      refine ⟨lo, cc, ?_⟩
      unfold IntervalSpec
      refine ⟨before, after, ?_, hlo, hprev, hupper⟩
      rw [hband]
      exact hbands

theorem rawCapFrom_ge_head (b c : Nat) (rest : List (Nat × Nat)) (x : Nat) :
    CapsNondecFrom ((b, c) :: rest) → c ≤ rawCapFrom ((b, c) :: rest) x := by
  revert b c x
  induction rest with
  | nil =>
      intro b c x _hcap
      simp [rawCapFrom]
  | cons q rest ih =>
      intro b c x hcap
      rcases q with ⟨nb, nc⟩
      rw [CapsNondecFrom] at hcap
      rcases hcap with ⟨hc_nc, htail⟩
      have hrec : nc ≤ rawCapFrom ((nb, nc) :: rest) x := ih nb nc x htail
      by_cases hx : x < nb
      · simp [rawCapFrom, hx]
      · have hraw : rawCapFrom ((b, c) :: (nb, nc) :: rest) x =
            rawCapFrom ((nb, nc) :: rest) x := by
          simp [rawCapFrom, hx]
        rw [hraw]
        exact Nat.le_trans hc_nc hrec

theorem rawCapFrom_mono (bands : List (Nat × Nat)) (x y : Nat) :
    CapsNondecFrom bands → x ≤ y →
    rawCapFrom bands x ≤ rawCapFrom bands y := by
  revert x y
  induction bands with
  | nil =>
      intro x y hcap hxy
      simp [rawCapFrom]
  | cons p rest ih =>
      rcases p with ⟨b, c⟩
      cases rest with
      | nil =>
          intro x y hcap hxy
          simp [rawCapFrom]
      | cons q rest' =>
          rcases q with ⟨nb, nc⟩
          intro x y hcap hxy
          rw [CapsNondecFrom] at hcap
          rcases hcap with ⟨hc_nc, htail⟩
          by_cases hx : x < nb
          · by_cases hy : y < nb
            · simp [rawCapFrom, hx, hy]
            · have hrec : nc ≤ rawCapFrom ((nb, nc) :: rest') y :=
                rawCapFrom_ge_head nb nc rest' y htail
              have hleft : rawCapFrom ((b, c) :: (nb, nc) :: rest') x = c := by
                simp [rawCapFrom, hx]
              have hright : rawCapFrom ((b, c) :: (nb, nc) :: rest') y =
                  rawCapFrom ((nb, nc) :: rest') y := by
                simp [rawCapFrom, hy]
              rw [hleft, hright]
              exact Nat.le_trans hc_nc hrec
          · have hy : ¬ y < nb := by omega
            have hleft : rawCapFrom ((b, c) :: (nb, nc) :: rest') x =
                rawCapFrom ((nb, nc) :: rest') x := by
              simp [rawCapFrom, hx]
            have hright : rawCapFrom ((b, c) :: (nb, nc) :: rest') y =
                rawCapFrom ((nb, nc) :: rest') y := by
              simp [rawCapFrom, hy]
            rw [hleft, hright]
            exact ih x y htail hxy

theorem rawCap_mono (t : BandTable) (x y : Nat)
    (hcap : CapsNondecreasing t) (hxy : x ≤ y) :
    rawCap t x ≤ rawCap t y :=
  rawCapFrom_mono t.bands x y hcap hxy

theorem capAt_mono (t : BandTable)
    (priorAgreement categoryExcluded : Bool) (x y : Nat)
    (hxy : x ≤ y) (hcap : CapsNondecreasing t) :
    capAt t priorAgreement categoryExcluded x ≤
      capAt t priorAgreement categoryExcluded y := by
  unfold capAt
  cases hflag : (priorAgreement || categoryExcluded) with
  | true =>
      simp
  | false =>
      simp
      exact rawCap_mono t x y hcap hxy

theorem query_fst_eq (t : BandTable)
    (priorAgreement categoryExcluded : Bool) (history request : Nat) :
    (query t priorAgreement categoryExcluded history request).1 =
      min request (capAt t priorAgreement categoryExcluded history) := rfl

theorem query_snd_eq_excess (t : BandTable)
    (priorAgreement categoryExcluded : Bool) (history request : Nat) :
    (query t priorAgreement categoryExcluded history request).2 =
      excess t priorAgreement categoryExcluded history := rfl

theorem query_excess_independent_of_request (t : BandTable)
    (priorAgreement categoryExcluded : Bool) (history r1 r2 : Nat) :
    (query t priorAgreement categoryExcluded history r1).2 =
      (query t priorAgreement categoryExcluded history r2).2 := rfl

theorem query_fst_eq_of_interval (t : BandTable)
    (priorAgreement categoryExcluded : Bool)
    (history request lo c : Nat) (h : IntervalSpec t history lo c) :
    (query t priorAgreement categoryExcluded history request).1 =
      min request (if priorAgreement || categoryExcluded then 0 else c) := by
  show min request (capAt t priorAgreement categoryExcluded history) =
    min request (if priorAgreement || categoryExcluded then 0 else c)
  exact congrArg (fun v => min request v)
    (capAt_eq_of_interval t priorAgreement categoryExcluded history lo c h)

theorem query_snd_eq_of_interval (t : BandTable)
    (priorAgreement categoryExcluded : Bool)
    (history request lo c : Nat) (h : IntervalSpec t history lo c) :
    (query t priorAgreement categoryExcluded history request).2 =
      history - (if priorAgreement || categoryExcluded then 0 else c) := by
  show excess t priorAgreement categoryExcluded history =
    history - (if priorAgreement || categoryExcluded then 0 else c)
  unfold excess
  exact congrArg (fun v => history - v)
    (capAt_eq_of_interval t priorAgreement categoryExcluded history lo c h)

theorem query_eq_of_interval (t : BandTable)
    (priorAgreement categoryExcluded : Bool)
    (history request lo c : Nat) (h : IntervalSpec t history lo c) :
    query t priorAgreement categoryExcluded history request =
      (min request (if priorAgreement || categoryExcluded then 0 else c),
       history - (if priorAgreement || categoryExcluded then 0 else c)) :=
  Prod.ext
    (query_fst_eq_of_interval t priorAgreement categoryExcluded history request lo c h)
    (query_snd_eq_of_interval t priorAgreement categoryExcluded history request lo c h)

theorem query_correct_of_valid (t : BandTable) (hvalid : Valid t)
    (priorAgreement categoryExcluded : Bool) (history request : Nat) :
    ∃ lo c, IntervalSpec t history lo c ∧
      query t priorAgreement categoryExcluded history request =
        (min request (if priorAgreement || categoryExcluded then 0 else c),
         history - (if priorAgreement || categoryExcluded then 0 else c)) := by
  rcases exists_interval_of_valid t hvalid history with ⟨lo, c, hspec⟩
  refine ⟨lo, c, hspec, ?_⟩
  exact query_eq_of_interval t priorAgreement categoryExcluded history request lo c hspec

theorem capAt_eq_zero_of_prior (t : BandTable) (x : Nat) :
    capAt t true false x = 0 := by
  simp [capAt]

theorem capAt_eq_zero_of_excluded (t : BandTable) (x : Nat) :
    capAt t false true x = 0 := by
  simp [capAt]

def demo : BandTable :=
  { bands := [(0, 5), (10, 8), (20, 13)] }

theorem demo_valid : Valid demo := by
  simp [Valid, demo, HeadZero, StrictBoundsFrom]

theorem demo_caps_nondecreasing : CapsNondecreasing demo := by
  simp [CapsNondecreasing, demo, CapsNondecFrom]

theorem demo_one_before_ten : rawCap demo 9 = 5 := by simp [rawCap, demo, rawCapFrom]

theorem demo_at_ten : rawCap demo 10 = 8 := by simp [rawCap, demo, rawCapFrom]

theorem demo_one_before_twenty : rawCap demo 19 = 8 := by simp [rawCap, demo, rawCapFrom]

theorem demo_at_twenty : rawCap demo 20 = 13 := by simp [rawCap, demo, rawCapFrom]

theorem demo_prior_agreement_zero : capAt demo true false 10 = 0 := by decide

theorem demo_prior_agreement_query :
    query demo true false 10 100 = (0, 10) := by decide

theorem demo_category_excluded_zero : capAt demo false true 10 = 0 := by decide

theorem demo_history_greater_than_request :
    query demo false false 25 4 = (4, 12) := by
  simp [query, excess, capAt, rawCap, demo, rawCapFrom]

end BandHistory
