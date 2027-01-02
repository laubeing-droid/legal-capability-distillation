import Std

namespace OverlappingBuckets

structure Row where
  probe : Nat
  candidate : Nat
  answer : Nat
  deriving DecidableEq, Repr

def admissible (table : List Row) (p c a : Nat) : Bool :=
  table.contains ⟨p,c,a⟩

def bucket (table : List Row) (p a : Nat) (live : List Nat) : List Nat :=
  live.filter (fun c => admissible table p c a)

def present (table : List Row) (p : Nat) (live : List Nat) : List Nat :=
  ((table.filter fun r => r.probe == p && live.contains r.candidate).map Row.answer).eraseDups

def update (table : List Row) (p a : Nat) (live : List Nat) : Option (List Nat) :=
  let next := bucket table p a live
  if next.isEmpty then none else some next

theorem member_bucket (table : List Row) (p a : Nat) (live : List Nat) (c : Nat) :
    c ∈ bucket table p a live ↔ c ∈ live ∧ (⟨p,c,a⟩ : Row) ∈ table := by
  simp [bucket,admissible,List.mem_filter]

theorem present_iff (table : List Row) (p : Nat) (live : List Nat) (a : Nat) :
    a ∈ present table p live ↔ ∃ c ∈ live, (⟨p,c,a⟩ : Row) ∈ table := by
  constructor
  · intro h
    obtain ⟨r,hm,he⟩ := List.mem_map.mp (List.mem_eraseDups.mp h)
    obtain ⟨hr,hfilter⟩ := List.mem_filter.mp hm
    have hh : r.probe = p ∧ r.candidate ∈ live := by simpa using hfilter
    cases r with
    | mk probe candidate answer =>
      dsimp at hh he
      obtain ⟨hp,hc⟩ := hh
      subst probe
      subst answer
      exact ⟨candidate,hc,hr⟩
  · rintro ⟨c,hc,hm⟩
    apply List.mem_eraseDups.mpr
    exact List.mem_map.mpr ⟨⟨p,c,a⟩,List.mem_filter.mpr ⟨hm,by simpa using hc⟩,rfl⟩

theorem update_impossible (table : List Row) (p a : Nat) (live : List Nat) :
    update table p a live = none ↔ a ∉ present table p live := by
  rw [present_iff]
  cases h : bucket table p a live with
  | nil =>
      simp [update,h]
      intro c hc hrow
      have hm := (member_bucket table p a live c).mpr ⟨hc,hrow⟩
      simp [h] at hm
  | cons c cs =>
      simp [update,h]
      have hm : c ∈ bucket table p a live := by rw [h];simp
      have hh := (member_bucket _ _ _ _ _).mp hm
      exact ⟨c,hh.1,hh.2⟩

theorem true_candidate_preserved (table : List Row) (p a : Nat) (live : List Nat) (truth : Nat)
    (h : truth ∈ live) (hr : (⟨p,truth,a⟩ : Row) ∈ table) :
    update table p a live = some (bucket table p a live) ∧
      truth ∈ bucket table p a live := by
  have hm := (member_bucket _ _ _ _ _).mpr ⟨h,hr⟩
  refine ⟨?_,hm⟩
  cases he : bucket table p a live with
  | nil => simp [he] at hm
  | cons c cs => simp [update,he]

theorem common_response_does_not_shrink (table : List Row) (p a : Nat) (live : List Nat)
    (h : live ≠ []) (ha : ∀ c ∈ live, (⟨p,c,a⟩ : Row) ∈ table) :
    update table p a live = some live := by
  have hb : bucket table p a live = live :=
    List.filter_eq_self.mpr (fun c hc => by simpa [admissible] using ha c hc)
  cases live <;> simp_all [update]

theorem bucket_size_le (table : List Row) (p a : Nat) (live : List Nat) :
    (bucket table p a live).length ≤ live.length :=
  List.length_filter_le _ _

-- A legal split meets the balance limit for every feasible response,
-- not merely for a single favorable answer. pnum/qden is the ratio.
def balanced (table : List Row) (probe pnum qden : Nat) (live : List Nat) : Prop :=
  ∀ a ∈ present table probe live,
    qden * (bucket table probe a live).length ≤ pnum * live.length

inductive Transcript (table : List Row) (truth pnum qden : Nat) :
    List Nat → Nat → List Nat → Prop where
  | done (xs : List Nat) : Transcript table truth pnum qden xs 0 xs
  | ask (xs mid final : List Nat) (n probe answer : Nat)
      (hs : balanced table probe pnum qden xs)
      (ha : (⟨probe,truth,answer⟩ : Row) ∈ table)
      (hu : update table probe answer xs = some mid)
      (rest : Transcript table truth pnum qden mid n final) :
      Transcript table truth pnum qden xs (n+1) final

theorem transcript_preserves_truth (table : List Row) (truth pnum qden : Nat)
    (xs final : List Nat) (n : Nat)
    (ht : truth ∈ xs) (h : Transcript table truth pnum qden xs n final) :
    truth ∈ final := by
  induction h with
  | done => exact ht
  | ask xs mid final n p a hs ha hu rest ih =>
      have hp := true_candidate_preserved table p a xs truth ht ha
      rw [hp.1] at hu
      cases hu
      exact ih hp.2

theorem transcript_balance_bound (table : List Row) (truth pnum qden : Nat)
    (xs final : List Nat) (n : Nat) (ht : truth ∈ xs)
    (h : Transcript table truth pnum qden xs n final) :
    qden^n * final.length ≤ pnum^n * xs.length := by
  induction h with
  | done => simp
  | ask xs mid final n p a hs ha hu rest ih =>
      have hp := true_candidate_preserved table p a xs truth ht ha
      rw [hp.1] at hu
      cases hu
      have hv := ih hp.2
      have hb := hs a ((present_iff _ _ _ _).mpr ⟨truth,ht,ha⟩)
      calc
        qden^(n+1) * final.length = qden * (qden^n * final.length) := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ qden * (pnum^n * (bucket table p a xs).length) := Nat.mul_le_mul_left _ hv
        _ = pnum^n * (qden * (bucket table p a xs).length) := by ac_rfl
        _ ≤ pnum^n * (pnum * xs.length) := Nat.mul_le_mul_left _ hb
        _ = pnum^(n+1) * xs.length := by rw [Nat.pow_succ]; ac_rfl

theorem singleton_when_ratio_threshold (table : List Row) (truth pnum qden : Nat)
    (xs final : List Nat) (n : Nat) (hq : 0 < qden)
    (ht : truth ∈ xs) (h : Transcript table truth pnum qden xs n final)
    (hthreshold : pnum^n * xs.length ≤ qden^n) :
    final = [truth] := by
  have hb := Nat.le_trans (transcript_balance_bound _ _ _ _ _ _ _ ht h) hthreshold
  have hpos : 0 < qden^n := Nat.pow_pos hq
  have hlen : final.length ≤ 1 := by
    by_cases he : final.length ≤ 1
    · exact he
    · have hmul : qden^n * 1 < qden^n * final.length :=
        Nat.mul_lt_mul_of_pos_left (by omega) hpos
      simp at hmul
      omega
  have hmem := transcript_preserves_truth _ _ _ _ _ _ _ ht h
  cases final with
  | nil => simp at hmem
  | cons x rest =>
      cases rest with
      | nil =>
          have hx : truth = x := by simpa using hmem
          simp [hx]
      | cons y ys => simp at hlen

private theorem bernoulli_integer (p q n : Nat) (hpq : p < q) :
    (p+n) * p^n ≤ p * q^n := by
  induction n with
  | zero => simp
  | succ n ih =>
      have hmul : p*(p+(n+1)) ≤ q*(p+n) := by
        calc
          p*(p+(n+1)) ≤ (p+1)*(p+n) := by simp [Nat.add_mul,Nat.mul_add]; omega
          _ ≤ q*(p+n) := Nat.mul_le_mul_right _ (by omega)
      calc
        (p+(n+1))*p^(n+1) = (p*(p+(n+1)))*p^n := by rw [Nat.pow_succ]; ac_rfl
        _ ≤ (q*(p+n))*p^n := Nat.mul_le_mul_right _ hmul
        _ = q*((p+n)*p^n) := by ac_rfl
        _ ≤ q*(p*q^n) := Nat.mul_le_mul_left _ ih
        _ = p*q^(n+1) := by rw [Nat.pow_succ]; ac_rfl

theorem ratio_threshold_exists (p q K : Nat) (h : p < q) :
    ∃ k : Nat, p^k * K ≤ q^k := by
  by_cases hp : p = 0
  · exact ⟨1,by simp [hp]⟩
  · refine ⟨p*K,?_⟩
    apply Nat.le_of_mul_le_mul_left _ (by omega : 0 < p)
    calc
      p*(p^(p*K)*K) = (p*K)*p^(p*K) := by ac_rfl
      _ ≤ (p+p*K)*p^(p*K) := Nat.mul_le_mul_right _ (by omega)
      _ ≤ p*q^(p*K) := bernoulli_integer _ _ _ h

def available (table : List Row) (pnum qden : Nat) (live : List Nat) (probe : Nat) : Bool :=
    live.all (fun c => table.any (fun r => r.probe == probe && r.candidate == c)) &&
    (present table probe live).all (fun a => decide
      (qden * (bucket table probe a live).length ≤ pnum * live.length))

theorem available_balanced (table : List Row) (pnum qden : Nat) (live : List Nat) (p : Nat)
    (h : available table pnum qden live p = true) : balanced table p pnum qden live := by
  simp [available,balanced,List.all_eq_true] at h ⊢
  exact h.2

def selectProbe (table : List Row) (pnum qden : Nat) (registry live : List Nat) : Option Nat :=
  registry.find? (available table pnum qden live)

def drive (table : List Row) (pnum qden : Nat) (registry : List Nat)
    (oracle : List Nat → Nat → Nat) : Nat → List Nat → List Nat × Nat
  | 0, live => (live,0)
  | n+1, live =>
      if live.length ≤ 1 then (live,0) else
        match selectProbe table pnum qden registry live with
        | none => (live,0)
        | some p =>
          match update table p (oracle live p) live with
          | none => (live,0)
          | some next =>
              let f := drive table pnum qden registry oracle n next
              (f.1,f.2+1)

theorem drive_real_transcript (table : List Row) (pnum qden : Nat)
    (registry : List Nat) (oracle : List Nat → Nat → Nat) (truth : Nat)
    (havailable : ∀ live, truth ∈ live → 1 < live.length →
        ∃ p ∈ registry, available table pnum qden live p = true)
    (horacle : ∀ live, truth ∈ live → ∀ p ∈ registry,
        available table pnum qden live p = true → (⟨p,truth,oracle live p⟩ : Row) ∈ table)
    (n : Nat) (live : List Nat) (ht : truth ∈ live) :
    let f := drive table pnum qden registry oracle n live
    Transcript table truth pnum qden live f.2 f.1 ∧ f.2 ≤ n ∧
      (f.2 < n → f.1.length ≤ 1) := by
  induction n generalizing live with
  | zero => simp [drive]; exact Transcript.done live
  | succ n ih =>
      by_cases hlen : live.length ≤ 1
      · simp [drive,hlen]; exact Transcript.done live
      · cases hsel : selectProbe table pnum qden registry live with
        | none =>
          obtain ⟨p,hp,ha⟩ := havailable live ht (by omega)
          have hs : registry.find? (available table pnum qden live) = none := hsel
          have hh := (List.find?_eq_none.mp hs) p hp
          simp [ha] at hh
        | some p =>
          have hs : registry.find? (available table pnum qden live) = some p := hsel
          have hmem := List.mem_of_find?_eq_some hs
          have hav := List.find?_some hs
          have hrow := horacle live ht p hmem hav
          have ht' := true_candidate_preserved table p (oracle live p) live truth ht hrow
          obtain ⟨htr,hcount,hstop⟩ := ih _ ht'.2
          simp only [drive,if_neg hlen,hsel,ht'.1]
          exact ⟨Transcript.ask _ _ _ _ p (oracle live p) (available_balanced _ _ _ _ _ hav) hrow ht'.1 htr,
            by omega,fun h => hstop (by omega)⟩

theorem balance_policy_finishes_at_threshold (table : List Row) (pnum qden : Nat)
    (registry : List Nat) (oracle : List Nat → Nat → Nat) (truth : Nat)
    (havailable : ∀ live, truth ∈ live → 1 < live.length →
        ∃ p ∈ registry, available table pnum qden live p = true)
    (horacle : ∀ live, truth ∈ live → ∀ p ∈ registry,
        available table pnum qden live p = true → (⟨p,truth,oracle live p⟩ : Row) ∈ table)
    (n : Nat) (live : List Nat) (ht : truth ∈ live) (hq : 0 < qden)
    (threshold : pnum^n * live.length ≤ qden^n) :
    (drive table pnum qden registry oracle n live).1 = [truth] := by
  obtain ⟨htr,hcount,hstop⟩ := drive_real_transcript table pnum qden registry oracle truth havailable horacle n live ht
  by_cases he : (drive table pnum qden registry oracle n live).2 = n
  · rw [← he] at threshold
    exact singleton_when_ratio_threshold _ _ _ _ _ _ _ hq ht htr threshold
  · have hlo : (drive table pnum qden registry oracle n live).1.length ≤ 1 := hstop (by omega)
    have hmem := transcript_preserves_truth _ _ _ _ _ _ _ ht htr
    generalize heq : (drive table pnum qden registry oracle n live).1 = final at hlo hmem ⊢
    cases final with
    | nil => simp at hmem
    | cons x xs =>
      cases xs with
      | nil =>
          have hx : truth = x := by simpa using hmem
          simp [hx]
      | cons y ys => simp at hlo

def demoTable : List Row :=
  [⟨7,1,0⟩,⟨7,1,1⟩,⟨7,2,0⟩,⟨7,2,2⟩]

theorem overlapping_observation_counterexample :
    update demoTable 7 0 [1,2] = some [1,2] ∧
    update demoTable 7 1 [1,2] = some [1] ∧
    update demoTable 7 9 [1,2] = none := by decide

end OverlappingBuckets
