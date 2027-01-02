import Std
import TwoClockIndexCost

namespace TwoClockIndexFamily
open TwoClockIndexCore TwoClockIndexCost

-- Output ID uniqueness, even when duplicate rows arrive via distinct prefix buckets.
private theorem dedup_nodup_nat (xs : List Nat) : xs.eraseDups.Nodup := by
  cases xs with
  | nil => simp
  | cons x xs =>
    rw [List.eraseDups_cons,List.nodup_cons]
    constructor
    · intro h
      have hm := List.mem_filter.mp (List.mem_eraseDups.mp h)
      simp at hm
    · exact dedup_nodup_nat _
termination_by xs.length
decreasing_by exact Nat.lt_succ_of_le (List.length_filter_le _ _)

theorem queryM_unique_ids (hash : Nat → Fin (w+1)) (bs : List (Bucket (w+1))) (q : Query) :
    ((queryM hash bs q).1).Nodup := by
  rw [queryM_value]
  exact dedup_nodup_nat _

private theorem eraseDupsConst [BEq β] [LawfulBEq β] (k : β) (n : Nat) :
    (List.replicate (n+1) k).eraseDups = [k] := by
  rw [List.replicate_succ,List.eraseDups_cons]
  simp

private theorem eraseDupsTwo [BEq β] [LawfulBEq β] (k l : β) (h : k ≠ l) (m n : Nat) :
    (List.replicate (m+1) k ++ List.replicate (n+1) l).eraseDups = [k,l] := by
  rw [List.replicate_succ,List.cons_append,List.eraseDups_cons,List.filter_append]
  have hl : ¬ l = k := Ne.symm h
  simp [hl,eraseDupsConst]

private theorem mapKeys [BEq β] (key : α → β) (xs : List α) (k : β)
    (h : ∀ x ∈ xs, key x = k) : xs.map key = List.replicate xs.length k := by
  have he := List.map_congr_left (l := xs) (g := fun _ => k) h
  simpa only [List.map_const'] using he

private theorem filterKeysSame [BEq β] [LawfulBEq β] (key : α → β) (xs : List α) (k : β)
    (h : ∀ x ∈ xs, key x = k) : xs.filter (fun x => key x == k) = xs := by
  apply List.filter_eq_self.mpr
  intro x hx
  simp [h x hx]

private theorem filterKeysOther [BEq β] [LawfulBEq β] (key : α → β) (xs : List α) (k l : β)
    (h : ∀ x ∈ xs, key x = k) (hne : k ≠ l) : xs.filter (fun x => key x == l) = [] := by
  apply List.filter_eq_nil_iff.mpr
  intro x hx
  simp [h x hx,hne]

private theorem groupOne [BEq β] [LawfulBEq β] (key : α → β) (xs : List α) (k : β)
    (hne : xs ≠ []) (h : ∀ x ∈ xs, key x = k) : group key xs = [(k,xs)] := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    have hm := mapKeys key (x::xs) k h
    have hf := filterKeysSame key (x::xs) k h
    simp only [group,hm,List.length_cons,eraseDupsConst,List.map_cons,List.map_nil,hf]

private theorem groupTwo [BEq β] [LawfulBEq β] (key : α → β) (as bs : List α) (k l : β)
    (hne : k ≠ l) (ha : as ≠ []) (hb : bs ≠ [])
    (hka : ∀ x ∈ as, key x = k) (hkb : ∀ x ∈ bs, key x = l) :
      group key (as ++ bs) = [(k,as),(l,bs)] := by
  cases as with
  | nil => contradiction
  | cons a as =>
    cases bs with
    | nil => contradiction
    | cons b bs =>
      have hmapA := mapKeys key (a::as) k hka
      have hmapB := mapKeys key (b::bs) l hkb
      have hfa := filterKeysSame key (a::as) k hka
      have hfb := filterKeysSame key (b::bs) l hkb
      have hfab := filterKeysOther key (a::as) k l hka hne
      have hfba := filterKeysOther key (b::bs) l k hkb (Ne.symm hne)
      simp only [group,List.map_append,hmapA,hmapB,List.length_cons,eraseDupsTwo k l hne,
        List.map_cons,List.map_nil,List.filter_append,hfa,hfb,hfab,hfba,List.append_nil,List.nil_append]

def fa (hash : Nat → Fin (w+1)) (n : Nat) := (familyA n).map (freeze hash)
def fb (hash : Nat → Fin (w+1)) (n : Nat) := (familyB n).map (freeze hash)

private theorem fa_props (hash : Nat → Fin (w+1)) (n : Nat) (e : Entry (w+1)) (he : e ∈ fa hash n) :
    e.row.cat = [] ∧ e.row.w1 = (0,1) ∧ e.row.w2 = (1,2) := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨rfl,rfl,rfl⟩

private theorem fb_props (hash : Nat → Fin (w+1)) (n : Nat) (e : Entry (w+1)) (he : e ∈ fb hash n) :
    e.row.cat = [] ∧ e.row.w1 = (1,2) ∧ e.row.w2 = (0,1) := by
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  exact ⟨rfl,rfl,rfl⟩

private theorem actual_family_bucket (hash : Nat → Fin (w+1)) (n : Nat) :
    build hash (family (n+1)) =
    [⟨[],[((0,1),fa hash (n+1)),((1,2),fb hash (n+1))],
          [((1,2),fa hash (n+1)),((0,1),fb hash (n+1))]⟩] := by
  let a := fa hash (n+1)
  let b := fb hash (n+1)
  have ha : a.length = n+1 := by simp [a,fa,familyA]
  have hb : b.length = n+1 := by simp [b,fb,familyB]
  have hna : a ≠ [] := by intro hn; simp [hn] at ha
  have hnb : b ≠ [] := by intro hn; simp [hn] at hb
  have hnap : a ++ b ≠ [] := by intro hn; have := congrArg List.length hn; simp [ha,hb] at this
  have hk : ∀ e ∈ a ++ b, e.row.cat = [] := by
    intro e he
    rcases List.mem_append.mp he with h | h
    · exact (fa_props hash (n+1) e h).1
    · exact (fb_props hash (n+1) e h).1
  have h1 := groupTwo (fun e : Entry (w+1) => e.row.w1) a b (0,1) (1,2) (by decide) hna hnb
    (fun e he => (fa_props hash (n+1) e he).2.1) (fun e he => (fb_props hash (n+1) e he).2.1)
  have h2 := groupTwo (fun e : Entry (w+1) => e.row.w2) a b (1,2) (0,1) (by decide) hna hnb
    (fun e he => (fa_props hash (n+1) e he).2.2) (fun e he => (fb_props hash (n+1) e he).2.2)
  have hmap : (family (n+1)).map (freeze hash) = a ++ b := by simp [family,a,b,fa,fb]
  rw [build,hmap,groupOne _ _ [] hnap hk]
  simp only [List.map_cons,List.map_nil,makeBucket,h1,h2] <;> rfl

-- Actual built index, not merely a scan of the baseline, has two large lists
-- before they are intersected. The same query's actual joint candidates are empty.
theorem actual_family_hits (hash : Nat → Fin (w+1)) (n : Nat) :
    ∃ b : Bucket (w+1), (buildM hash (family (n+1))).1 = [b] ∧
      b.cat.isPrefixOf q0.cat = true ∧ (axisHits b.axis1 q0.t1).length = n+1 ∧
      (axisHits b.axis2 q0.t2).length = n+1 := by
  let a := fa hash (n+1)
  let b := fb hash (n+1)
  refine ⟨⟨[],[((0,1),a),((1,2),b)],[((1,2),a),((0,1),b)]⟩,?_,?_,?_,?_⟩
  · rw [buildM_value,actual_family_bucket]
  · rfl
  · simp [axisHits,selectGroups,q0,active,a,fa,familyA]
  · simp [axisHits,selectGroups,q0,active,b,fb,familyB]

theorem actual_family_joint_empty (hash : Nat → Fin (w+1)) (n : Nat) :
    (candidatesM q0 (buildM hash (family n)).1).1 = [] := by
  rw [buildM_value,candidatesM_value]
  apply List.eq_nil_iff_forall_not_mem.mpr
  intro e he
  obtain ⟨hm,_,h1,h2⟩ := (candidate_mem hash (family n) q0 e).mp he
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hm
  exact family_no_joint n r hr ⟨h1,h2⟩

-- Even though this actual indexed query is empty, the instrumented
-- implementation pays at least (n+1)^2 charged intermediate comparisons.
theorem actual_family_quadratic_charge (hash : Nat → Fin (w+1)) (n : Nat) :
    (n+1)*(n+1) ≤ (queryM hash (buildM hash (family (n+1))).1 q0).2 ∧
      (queryM hash (buildM hash (family (n+1))).1 q0).1 = [] := by
  obtain ⟨b,hb,hp,h1,h2⟩ := actual_family_hits hash n
  constructor
  · rw [queryM_cost_exact,hb,candidatesM_cost]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    rw [bucketHitsM_match_cost b q0 hp]
    simp only [h1,h2]
    have hmul : (n+1)*(n+1) ≤ (n+1)*(n+1+1) :=
      Nat.mul_le_mul_left (n+1) (Nat.le_succ (n+1))
    exact Nat.le_trans hmul (by omega)
  · rw [queryM_value,buildM_value,family_query_empty]

end TwoClockIndexFamily
