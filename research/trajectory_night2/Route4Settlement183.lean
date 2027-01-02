import Std
import Transfer10
import WorldSettlementJoin

namespace Route4Settlement183
open Lean.Grind

structure Raw where
  key : List Bool
  recognized : Nat
  weight : Rat
  deriving DecidableEq, Repr

def branch (bit : Bool) (offset : Nat) (factor : Rat) (r : Raw) : Raw :=
  ⟨bit::r.key,offset+r.recognized,factor*r.weight⟩

def enumerate : List Transfer10.Item → List Raw
  | [] => [⟨[],0,1⟩]
  | j::js =>
    let tail := enumerate js
    tail.map (branch false 0 (1-j.prob)) ++ tail.map (branch true j.units j.prob)

def expectation (v : Nat → Rat) (base : Nat) : List Raw → Rat
  | [] => 0
  | r::rs => r.weight*v (base+r.recognized) + expectation v base rs

theorem expect_append (v : Nat → Rat) (s : Nat) (a b : List Raw) :
    expectation v s (a++b) = expectation v s a + expectation v s b := by
  induction a with
  | nil => simp [expectation,Rat.zero_add]
  | cons r rs ih => simp [expectation,ih,Rat.add_assoc]

theorem expect_branch (v : Nat → Rat) (s offset : Nat) (factor : Rat) (bit : Bool) (rs : List Raw) :
    expectation v s (rs.map (branch bit offset factor)) =
      factor * expectation v (s+offset) rs := by
  induction rs with
  | nil => simp [expectation,Rat.mul_zero]
  | cons r rs ih =>
    simp only [List.map_cons,expectation,branch,ih,Nat.add_assoc]
    grind

theorem enumeration_expectation (v : Nat → Rat) (js : List Transfer10.Item) (base : Nat) :
    expectation v base (enumerate js) = Transfer10.worlds v js base := by
  induction js generalizing base with
  | nil => simp [enumerate,expectation,Transfer10.worlds,Rat.one_mul,Rat.add_zero]
  | cons j js ih =>
    simp only [enumerate,Transfer10.worlds,expect_append,expect_branch,Nat.add_zero,ih]

theorem enum_keys (js : List Transfer10.Item) : ((enumerate js).map Raw.key).Nodup := by
  induction js with
  | nil => simp [enumerate]
  | cons j js ih =>
    have hfalse : ((enumerate js).map (fun r => false::r.key)).Nodup := by
      have h : (((enumerate js).map Raw.key).map (false::·)).Nodup := by
        apply List.pairwise_map.mpr
        exact ih.imp (fun ne e => ne (List.cons.inj e).2)
      simpa [List.map_map,Function.comp_def] using h
    have htrue : ((enumerate js).map (fun r => true::r.key)).Nodup := by
      have h : (((enumerate js).map Raw.key).map (true::·)).Nodup := by
        apply List.pairwise_map.mpr
        exact ih.imp (fun ne e => ne (List.cons.inj e).2)
      simpa [List.map_map,Function.comp_def] using h
    simp only [enumerate,List.map_append,List.map_map,Function.comp_def,branch]
    apply List.nodup_append.mpr
    exact ⟨hfalse,htrue,by
      intro k hk l hl eq
      obtain ⟨r,_,e⟩ := List.mem_map.mp hk
      obtain ⟨s,_,f⟩ := List.mem_map.mp hl
      have eq := e.trans (eq.trans f.symm)
      simp at eq⟩

theorem enum_nonneg (js : List Transfer10.Item) (r : Raw) (h : r ∈ enumerate js) :
    0 ≤ r.weight := by
  induction js generalizing r with
  | nil => simp [enumerate] at h; subst r; decide
  | cons j js ih =>
    simp only [enumerate,List.mem_append,List.mem_map] at h
    rcases h with ⟨t,ht,rfl⟩ | ⟨t,ht,rfl⟩
    · have nn := ih t ht
      have hi := j.high
      simp only [branch]
      exact Rat.mul_nonneg (by grind) nn
    · have nn := ih t ht
      have lo := j.low
      simp only [branch]
      exact Rat.mul_nonneg lo nn

def totalWeight : List Raw → Rat
  | [] => 0
  | r::rs => r.weight + totalWeight rs

theorem expect_one (rs : List Raw) (s : Nat) :
    expectation (fun _ => 1) s rs = totalWeight rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [expectation,totalWeight,ih,Rat.mul_one]

theorem worlds_one (js : List Transfer10.Item) (s : Nat) :
    Transfer10.worlds (fun _ => 1) js s = 1 := by
  induction js generalizing s with
  | nil => rfl
  | cons j js ih => rw [Transfer10.worlds,ih,ih]; grind

theorem enum_weight_one (js : List Transfer10.Item) : totalWeight (enumerate js) = 1 := by
  rw [← expect_one _ 0,enumeration_expectation,worlds_one]

structure Context where
  firstPool : Nat
  secondPool : Nat
  cap : Nat
  secondAllowed : Bool
  deriving DecidableEq, Repr

structure Joined where
  raw : Raw
  principal : Nat
  context : Context
  deriving DecidableEq, Repr

def join (p : Nat) (ctx : List Bool → Context) (r : Raw) : Joined :=
  ⟨r,p,ctx r.key⟩

structure Result where
  key : List Bool
  debt : Nat
  surplus : Nat
  recognized : Nat
  actualPaid : Nat
  firstRemaining : Nat
  secondRemaining : Nat
  deriving DecidableEq, Repr

def calculate (r : Joined) : Result :=
  let c := r.principal-r.raw.recognized
  let s := WorldSettlementJoin.step r.context.secondAllowed c r.context.firstPool r.context.secondPool
  ⟨r.raw.key,c,r.raw.recognized-r.principal,r.raw.recognized,s.2.2,s.1,s.2.1⟩

theorem joined_world_balance (r : Joined) :
    (calculate r).debt + (calculate r).recognized = r.principal + (calculate r).surplus := by
  have h := WorldSettlementJoin.principal_plus_deficit_eq_claim_plus_surplus r.raw.recognized r.principal
  simp only [calculate]
  omega

theorem joined_tier_balance (r : Joined) (hc : r.context.firstPool+r.context.secondPool ≤ r.context.cap) :
    (calculate r).actualPaid + (calculate r).firstRemaining + (calculate r).secondRemaining =
      r.context.firstPool+r.context.secondPool ∧
    (calculate r).actualPaid ≤ r.context.cap ∧ (calculate r).actualPaid ≤ (calculate r).debt := by
  have a := WorldSettlementJoin.step_conserves r.context.secondAllowed
    (r.principal-r.raw.recognized) r.context.firstPool r.context.secondPool
  have b := WorldSettlementJoin.step_paid_never_exceeds_demand r.context.secondAllowed
    (r.principal-r.raw.recognized) r.context.firstPool r.context.secondPool
  simp only [calculate]
  omega

theorem joined_blocked_second (r : Joined) (h : r.context.secondAllowed = false) :
    (calculate r).secondRemaining = r.context.secondPool := by
  simp [calculate,WorldSettlementJoin.step,h]

-- Independent read path: filter the raw list by the exact output projection.
def weightAt [DecidableEq α] (tag : α) : List (α × Rat) → Rat
  | [] => 0
  | (k,w)::rs => (if k = tag then w else 0) + weightAt tag rs

def mass : List (α × Rat) → Rat
  | [] => 0
  | (_,w)::rs => w + mass rs

-- Actual aggregated histogram path, updating one exact key.
def bump [DecidableEq α] (tag : α) (w : Rat) : List (α × Rat) → List (α × Rat)
  | [] => [(tag,w)]
  | (k,v)::rs => if k = tag then (k,v+w)::rs else (k,v)::bump tag w rs

def histogram [DecidableEq α] : List (α × Rat) → List (α × Rat)
  | [] => []
  | (k,w)::rs => bump k w (histogram rs)

theorem bump_bucket [DecidableEq α] (tag q : α) (w : Rat) (rs : List (α × Rat)) :
    weightAt q (bump tag w rs) = weightAt q rs + if tag = q then w else 0 := by
  induction rs with
  | nil => simp [bump,weightAt,Rat.add_zero,Rat.zero_add]
  | cons a rs ih =>
    rcases a with ⟨k,v⟩
    by_cases e : k = tag
    · subst k
      by_cases f : tag = q <;> simp [bump,weightAt,f,Rat.zero_add,Rat.add_comm,Rat.add_assoc]
    · simp [bump,e,weightAt,ih,Rat.add_assoc]

theorem bump_mass [DecidableEq α] (tag : α) (w : Rat) (rs : List (α × Rat)) :
    mass (bump tag w rs) = mass rs+w := by
  induction rs with
  | nil => simp [bump,mass,Rat.zero_add,Rat.add_zero]
  | cons r rs ih =>
    rcases r with ⟨k,v⟩
    by_cases e : k = tag <;> simp [e,bump,mass,ih,Rat.add_comm,Rat.add_assoc,Rat.add_left_comm]

theorem histogram_bucket [DecidableEq α] (q : α) (rs : List (α × Rat)) :
    weightAt q (histogram rs) = weightAt q rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k,w⟩
    simp [histogram,bump_bucket,ih,weightAt,Rat.add_comm]

theorem histogram_mass [DecidableEq α] (rs : List (α × Rat)) :
    mass (histogram rs) = mass rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    rcases r with ⟨k,w⟩
    simp [histogram,bump_mass,mass,ih,Rat.add_comm]

theorem bump_keys [DecidableEq α] (tag : α) (w : Rat) (rs : List (α × Rat)) :
    ∀ k, k ∈ (bump tag w rs).map Prod.fst ↔ k = tag ∨ k ∈ rs.map Prod.fst := by
  induction rs with
  | nil => simp [bump]
  | cons r rs ih =>
    rcases r with ⟨k,v⟩
    by_cases e : k = tag <;> intro x
    · subst k; simp [bump]
    · simp [bump,e,ih]
      grind

theorem bump_unique [DecidableEq α] (tag : α) (w : Rat) (rs : List (α × Rat))
    (h : (rs.map Prod.fst).Nodup) : ((bump tag w rs).map Prod.fst).Nodup := by
  induction rs with
  | nil => simp [bump]
  | cons r rs ih =>
    rcases r with ⟨k,v⟩
    have q := List.nodup_cons.mp h
    by_cases e : k = tag
    · subst k
      simpa [bump] using h
    · simp only [bump,e,if_false,List.map_cons,List.nodup_cons]
      exact ⟨fun hm => ((bump_keys tag w rs k).mp hm).elim e q.1,ih q.2⟩

theorem histogram_unique [DecidableEq α] (rs : List (α × Rat)) :
    ((histogram rs).map Prod.fst).Nodup := by
  induction rs with
  | nil => simp [histogram]
  | cons r rs ih => exact bump_unique _ _ _ ih

theorem bucket_nonnegative [DecidableEq α] (q : α) (rs : List (α × Rat))
    (hs : ∀ r ∈ rs, 0 ≤ r.2) : 0 ≤ weightAt q rs := by
  induction rs with
  | nil => exact Rat.le_refl
  | cons r rs ih =>
    have a := hs r List.mem_cons_self
    have b := ih (fun t ht => hs t (List.mem_cons_of_mem _ ht))
    unfold weightAt
    split <;> grind

def buckets (p : Nat) (ctx : List Bool → Context) (js : List Transfer10.Item)
    (tag : Result → α) : List (α × Rat) :=
  (enumerate js).map (fun r => (tag (calculate (join p ctx r)),r.weight))

theorem bucket_mass_total (p : Nat) (ctx : List Bool → Context) (tag : Result → α) (rs : List Raw) :
    mass (rs.map (fun r => (tag (calculate (join p ctx r)),r.weight))) = totalWeight rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [mass,totalWeight,ih]

theorem joined_mass_distribution [DecidableEq α] (p : Nat) (ctx : List Bool → Context)
    (js : List Transfer10.Item) (tag : Result → α) :
    (∀ q, weightAt q (histogram (buckets p ctx js tag)) = weightAt q (buckets p ctx js tag)) ∧
    mass (histogram (buckets p ctx js tag)) = 1 := by
  refine ⟨fun q => histogram_bucket q _,?_⟩
  rw [histogram_mass,buckets,bucket_mass_total,enum_weight_one]

theorem joined_bucket_nonnegative [DecidableEq α] (p : Nat) (ctx : List Bool → Context)
    (js : List Transfer10.Item) (tag : Result → α) (q : α) :
    0 ≤ weightAt q (histogram (buckets p ctx js tag)) := by
  rw [histogram_bucket]
  apply bucket_nonnegative
  intro r hr
  obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hr
  exact enum_nonneg js x hx

def joinedBuckets (tag : Result → α) (rs : List Joined) : List (α × Rat) :=
  rs.map (fun r => (tag (calculate r),r.raw.weight))

theorem joined_table_keys (rs : List Joined) :
    (rs.map (fun r => (calculate r).key)) = rs.map (fun r => r.raw.key) := by rfl

theorem joined_table_source_exact [DecidableEq α] (tag : Result → α) (rs : List Joined)
    (unique : (rs.map (fun r => r.raw.key)).Nodup) :
    (∀ q, weightAt q (histogram (joinedBuckets tag rs)) = weightAt q (joinedBuckets tag rs)) ∧
    (rs.map (fun r => (calculate r).key)).Nodup := by
  exact ⟨fun q => histogram_bucket q _,by rw [joined_table_keys]; exact unique⟩

theorem joined_table_weight (tag : Result → α) (rs : List Joined) :
    mass (joinedBuckets tag rs) = (rs.map (fun r => r.raw.weight)).sum := by
  induction rs with
  | nil => rfl
  | cons r rs ih => simp [joinedBuckets,mass] at ih ⊢; rw [ih]

theorem recognized_expect (q : Nat) (rs : List Raw) :
    weightAt q (rs.map (fun r => (r.recognized,r.weight))) =
      expectation (Transfer10.point q) 0 rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    by_cases h : r.recognized = q <;>
      simp [weightAt,expectation,Transfer10.point,h,ih,Rat.mul_one,Rat.mul_zero]

theorem recognized_table (p q : Nat) (ctx : List Bool → Context)
    (js : List Transfer10.Item) (hq : q < p) :
    weightAt q (histogram (buckets p ctx js (fun o => o.recognized))) =
      Transfer10.read (Transfer10.poly p js) q := by
  rw [histogram_bucket]
  change weightAt q ((enumerate js).map (fun r => (r.recognized,r.weight))) = _
  rw [recognized_expect,enumeration_expectation,Transfer10.coefficients p js q hq]

def saturated : Nat → Result → Nat := fun p o => min p o.recognized

theorem saturated_below_exact (p q : Nat) (ctx : List Bool → Context)
    (js : List Transfer10.Item) (hq : q < p) :
    weightAt q (histogram (buckets p ctx js (saturated p))) =
      Transfer10.read (Transfer10.poly p js) q := by
  rw [histogram_bucket,← recognized_table p q ctx js hq,histogram_bucket]
  unfold buckets saturated
  induction enumerate js with
  | nil => rfl
  | cons r rs ih =>
    change weightAt q (rs.map (fun r => (min p r.recognized,r.weight))) = weightAt q (rs.map (fun r => (r.recognized,r.weight))) at ih
    simp only [List.map_cons,weightAt,calculate,join,ih]
    have eq : min p r.recognized = q ↔ r.recognized = q := by omega
    simp [eq]

def below (p s : Nat) : Rat := if s < p then 1 else 0

theorem saturated_tail_expect (p : Nat) (rs : List Raw) :
    weightAt p (rs.map (fun r => (min p r.recognized,r.weight))) +
      expectation (below p) 0 rs = totalWeight rs := by
  induction rs with
  | nil => simp [weightAt,expectation,totalWeight,Rat.zero_add]
  | cons r rs ih =>
    by_cases h : r.recognized < p
    · have hn : min p r.recognized ≠ p := by omega
      simp [weightAt,expectation,totalWeight,below,h,hn,Rat.mul_one,Rat.zero_add] at *
      grind
    · have he : min p r.recognized = p := by omega
      simp [weightAt,expectation,totalWeight,below,h,he,Rat.mul_zero,Rat.zero_add] at *
      grind

theorem saturated_tail_exact (p : Nat) (ctx : List Bool → Context) (js : List Transfer10.Item) :
    weightAt p (histogram (buckets p ctx js (saturated p))) =
      1 - Transfer10.read (Transfer10.dp p (below p) js) 0 := by
  have h := saturated_tail_expect p (enumerate js)
  rw [enumeration_expectation,enum_weight_one] at h
  rw [histogram_bucket]
  change weightAt p ((enumerate js).map (fun r => (min p r.recognized,r.weight))) = _
  have vanish : ∀ s, p ≤ s → below p s = 0 := by intro s hs; simp [below,Nat.not_lt.mpr hs]
  rw [Transfer10.truncated p (below p) vanish js 0]
  grind

theorem saturated_above_zero (p q : Nat) (ctx : List Bool → Context)
    (js : List Transfer10.Item) (h : p < q) :
    weightAt q (histogram (buckets p ctx js (saturated p))) = 0 := by
  rw [histogram_bucket]
  unfold buckets saturated
  induction enumerate js with
  | nil => rfl
  | cons r rs ih =>
    change weightAt q (rs.map (fun r => (min p r.recognized,r.weight))) = 0 at ih
    simp only [List.map_cons,weightAt,calculate,join,ih]
    have ne : min p r.recognized ≠ q := by omega
    simp [ne,Rat.zero_add]

-- Actual equal weighted totals do not force equal pointwise distributions.
theorem mass_vs_mean_counterexample :
    mass ([(0,1),(2,1)] : List (Nat × Rat)) = mass [(1,1),(1,1)] ∧
    ((0:Rat)+2) = 1+1 ∧
    weightAt 0 ([(0,1),(2,1)] : List (Nat × Rat)) ≠ weightAt 0 [(1,1),(1,1)] := by simp [mass,weightAt]; grind

end Route4Settlement183
