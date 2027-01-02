import Std
import TaggedRecovery

namespace Route4Recovery578
open TaggedRecovery

theorem distinct_consistent (rs : List Row) (h : DistinctTags rs) : Consistent rs := by
  induction rs with
  | nil => simp [Consistent]
  | cons r rs ih =>
    have h' : DistinctTags rs ∧ ∀ s ∈ rs, s.tag ≠ r.tag := h
    apply consistent_cons_of_cross r rs (ih h'.1)
    intro s hs eq
    exact False.elim (h'.2 s hs eq.symm)

theorem insert_success (seen out : List Row) (r : Row)
    (dist : DistinctTags seen) (h : insertChecked seen r = some out) :
    DistinctTags out ∧ ∀ x, x ∈ out ↔ x = r ∨ x ∈ seen := by
  unfold insertChecked at h
  cases hl : lookupRow r.tag seen with
  | none =>
    simp [hl] at h; subst out
    exact ⟨⟨dist,(lookupRow_none_iff r.tag seen).mp hl⟩,fun _ => List.mem_cons⟩
  | some s =>
    simp only [hl] at h
    split at h
    · rename_i eq
      cases h
      have mem := (lookupRow_some_mem _ _ _ hl).1
      subst s
      exact ⟨dist,fun x => ⟨fun m => Or.inr m, fun h => h.elim (fun eq => eq ▸ mem) id⟩⟩
    · contradiction

theorem checkAux_sound (xs seen out : List Row) (dist : DistinctTags seen)
    (h : checkAux xs seen = some out) :
    DistinctTags out ∧ ∀ x, x ∈ out ↔ x ∈ xs ∨ x ∈ seen := by
  induction xs generalizing seen with
  | nil =>
    cases h
    simp [dist]
  | cons r rs ih =>
    simp only [checkAux] at h
    cases hi : insertChecked seen r with
    | none => simp [hi] at h
    | some next =>
      simp only [hi] at h
      have a := insert_success seen next r dist hi
      obtain ⟨dd,hm⟩ := ih next a.1 h
      refine ⟨dd,fun x => ?_⟩
      rw [hm x,a.2 x,List.mem_cons]
      simp [or_assoc,or_left_comm]

theorem check_success_sound (xs out : List Row) (h : check xs = some out) :
    Consistent xs ∧ DistinctTags out ∧ ∀ r, r ∈ out ↔ r ∈ xs := by
  obtain ⟨dist,hm⟩ := checkAux_sound xs [] out (by simp [DistinctTags]) h
  have mem : ∀ r, r ∈ out ↔ r ∈ xs := by intro r; simpa using hm r
  have con := distinct_consistent out dist
  exact ⟨fun r hr s hs eq => con r ((mem r).mpr hr) s ((mem s).mpr hs) eq,dist,mem⟩

theorem arbitrary_check_iff (xs : List Row) :
    (∃ ds, check xs = some ds) ↔ Consistent xs := by
  constructor
  · rintro ⟨ds,h⟩; exact (check_success_sound xs ds h).1
  · intro hc; obtain ⟨ds,h,_,_,_⟩ := check_spec xs hc; exact ⟨ds,h⟩

theorem arbitrary_run_iff (limits : Limits) (xs : List Row) :
    (∃ s, run limits xs = some s) ↔ Consistent xs := by
  constructor
  · rintro ⟨s,h⟩
    cases hc : check xs with
    | none => simp [run,hc] at h
    | some ds => exact (check_success_sound xs ds hc).1
  · intro hc
    obtain ⟨ds,hd,_,_,_⟩ := check_spec xs hc
    exact ⟨stepRows limits initAcc ds,by simp [run,hd]⟩

theorem arbitrary_conflict_rejects (limits : Limits) (xs : List Row) (r s : Row)
    (hr : r ∈ xs) (hs : s ∈ xs) (eq : r.tag = s.tag) (ne : r ≠ s) :
    run limits xs = none := by
  cases he : run limits xs with
  | none => rfl
  | some u => exact False.elim (ne ((arbitrary_run_iff limits xs).mp ⟨u,he⟩ r hr s hs eq))

def sumOn (ts : List Nat) (f : Nat → Nat) : Nat := (ts.map f).sum

theorem sumOn_congr (ts : List Nat) (a b : Nat → Nat)
    (h : ∀ t ∈ ts, a t = b t) : sumOn ts a = sumOn ts b := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    simp only [sumOn,List.map_cons,List.sum_cons]
    change a t + sumOn ts a = b t + sumOn ts b
    rw [h t List.mem_cons_self,ih (fun t ht => h t (List.mem_cons_of_mem _ ht))]

theorem sumOn_update (ts : List Nat) (f : Nat → Nat) (t v : Nat)
    (nodup : ts.Nodup) (mem : t ∈ ts) :
    sumOn ts (setAt f t v) + f t = sumOn ts f + v := by
  induction ts with
  | nil => simp at mem
  | cons a ts ih =>
    have hn := List.nodup_cons.mp nodup
    rcases List.mem_cons.mp mem with eq | hm
    · subst a
      have htail : sumOn ts (setAt f t v) = sumOn ts f :=
        sumOn_congr ts _ _ (fun z hz => setAt_ne f t v z (fun eq => hn.1 (eq ▸ hz)))
      simp only [sumOn,List.map_cons,List.sum_cons,setAt_same]
      change v + sumOn ts (setAt f t v) + f t = f t + sumOn ts f + v
      rw [htail]; omega
    · have a_ne : a ≠ t := fun e => hn.1 (e ▸ hm)
      have h := ih hn.2 hm
      simp only [sumOn,List.map_cons,List.sum_cons,setAt_ne _ _ _ _ a_ne]
      change f a + sumOn ts (setAt f t v) + f t = f a + sumOn ts f + v
      omega

def excessTotal (limits : Limits) (ts : List Nat) (s : Acc) : Nat :=
  sumOn ts (fun t => s.fills t - limits t)

def deductionTotal (limits : Limits) (ts : List Nat) (s : Acc) : Nat :=
  sumOn ts (deductedOf limits s)

def fillTotal (ts : List Nat) (s : Acc) : Nat := sumOn ts s.fills

theorem step_overflow_exact (limits : Limits) (ts : List Nat) (s : Acc) (r : Row)
    (nodup : ts.Nodup) (cover : r.mode = .fill → r.target ∈ ts)
    (before : s.overflow = excessTotal limits ts s) :
    (step limits s r).overflow = excessTotal limits ts (step limits s r) := by
  cases hm : r.mode with
  | fixed => simpa [step,hm,excessTotal] using before
  | fill =>
    let t := r.target
    let f := fun i => s.fills i - limits i
    let v := (s.fills t+r.amount)-limits t
    have m := cover hm
    have hu := sumOn_update ts f t v nodup m
    have hf : excessTotal limits ts (step limits s r) = sumOn ts (setAt f t v) := by
      unfold excessTotal; apply sumOn_congr
      intro i hi
      by_cases eq : i = t
      · subst i; simp [step,hm,fillUpdate,t,f,v]
      · have n' : i ≠ r.target := eq
        simp [step,hm,fillUpdate,setAt_ne s.fills r.target _ i n',setAt_ne f t v i eq,f]
    have mono : f t ≤ v := by dsimp [f,v]; omega
    rw [hf]
    simp only [step,hm,fillUpdate]
    change s.overflow + (v - f t) = sumOn ts (setAt f t v)
    have b : s.overflow = sumOn ts f := before
    rw [b]
    omega

theorem rows_overflow_exact (limits : Limits) (ts : List Nat) (s : Acc) (rs : List Row)
    (nodup : ts.Nodup) (cover : ∀ r ∈ rs, r.mode = .fill → r.target ∈ ts)
    (before : s.overflow = excessTotal limits ts s) :
    (stepRows limits s rs).overflow = excessTotal limits ts (stepRows limits s rs) := by
  induction rs generalizing s with
  | nil => exact before
  | cons r rs ih =>
    exact ih (step limits s r) (fun q hq => cover q (List.mem_cons_of_mem _ hq))
      (step_overflow_exact limits ts s r nodup (cover r List.mem_cons_self) before)

theorem zero_overflow (limits : Limits) (ts : List Nat) :
    initAcc.overflow = excessTotal limits ts initAcc := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [initAcc,excessTotal,sumOn] using ih

theorem per_target_balance (limits : Limits) (s : Acc) (t : Nat) :
    s.fills t = deductedOf limits s t + (s.fills t-limits t) ∧ deductedOf limits s t ≤ limits t := by
  unfold deductedOf; omega

theorem total_balance (limits : Limits) (ts : List Nat) (s : Acc) :
    fillTotal ts s = deductionTotal limits ts s + excessTotal limits ts s := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have h := (per_target_balance limits s t).1
    unfold fillTotal deductionTotal excessTotal sumOn at *
    simp only [List.map_cons,List.sum_cons]
    omega

theorem run_full_conservation (limits : Limits) (ts : List Nat) (xs : List Row) (s : Acc)
    (nodup : ts.Nodup) (cover : ∀ r ∈ xs, r.mode = .fill → r.target ∈ ts)
    (ok : run limits xs = some s) :
    ∃ ds, check xs = some ds ∧ DistinctTags ds ∧
      (s.overflow = sumOn ts (fun t => fillSum t ds-limits t)) ∧
      fillTotal ts s = deductionTotal limits ts s + s.overflow ∧
      s.fixed = fixedSum ds ∧
      ∀ t, deductedOf limits s t ≤ limits t := by
  cases hc : check xs with
  | none => simp [run,hc] at ok
  | some ds =>
    have ev := check_success_sound xs ds hc
    simp [run,hc] at ok
    subst s
    have hov := rows_overflow_exact limits ts initAcc ds nodup
      (fun r hr => cover r ((ev.2.2 r).mp hr)) (zero_overflow limits ts)
    refine ⟨ds,rfl,ev.2.1,?_,?_,?_,fun t => (per_target_balance limits _ t).2⟩
    · rw [hov]
      unfold excessTotal
      exact sumOn_congr ts _ _ (fun t _ => by rw [stepRows_init_fills])
    · rw [hov]
      exact total_balance limits ts _
    · simpa [initAcc] using stepRows_fixed limits ds initAcc

theorem fixed_does_not_change_deduction (limits : Limits) (s : Acc) (r : Row) (t : Nat)
    (h : r.mode = .fixed) :
    deductedOf limits (step limits s r) t = deductedOf limits s t ∧
    (step limits s r).overflow = s.overflow ∧ (step limits s r).fixed = s.fixed+r.amount := by
  simp [step,h,deductedOf]


def grossRows (rs : List Row) : Nat := (rs.map Row.amount).sum

theorem step_gross_exact (limits : Limits) (ts : List Nat) (s : Acc) (r : Row)
    (nodup : ts.Nodup) (cover : r.mode = .fill → r.target ∈ ts) :
    fillTotal ts (step limits s r) + (step limits s r).fixed =
      fillTotal ts s + s.fixed + r.amount := by
  cases hm : r.mode with
  | fixed =>
    simp [step,hm,fillTotal]; omega
  | fill =>
    have hu := sumOn_update ts s.fills r.target (s.fills r.target+r.amount) nodup (cover hm)
    simp only [step,hm,fillUpdate,fillTotal]
    omega

theorem rows_gross_exact (limits : Limits) (ts : List Nat) (rs : List Row) (s : Acc)
    (nodup : ts.Nodup) (cover : ∀ r ∈ rs, r.mode = .fill → r.target ∈ ts) :
    fillTotal ts (stepRows limits s rs) + (stepRows limits s rs).fixed =
      fillTotal ts s + s.fixed + grossRows rs := by
  induction rs generalizing s with
  | nil => simp [stepRows,grossRows]
  | cons r rs ih =>
    simp only [stepRows,grossRows,List.map_cons,List.sum_cons]
    have h := ih (step limits s r) (fun q hq => cover q (List.mem_cons_of_mem _ hq))
    unfold grossRows at h
    rw [h,step_gross_exact limits ts s r nodup (cover r List.mem_cons_self)]
    omega

theorem zero_fill_total (ts : List Nat) : fillTotal ts initAcc = 0 := by
  induction ts with
  | nil => rfl
  | cons t ts ih => simpa [fillTotal,sumOn,initAcc] using ih

theorem full_gross_partition (limits : Limits) (ts : List Nat) (xs : List Row) (s : Acc)
    (nodup : ts.Nodup) (cover : ∀ r ∈ xs, r.mode = .fill → r.target ∈ ts)
    (ok : run limits xs = some s) :
    ∃ ds, check xs = some ds ∧
      grossRows ds = deductionTotal limits ts s + s.overflow + s.fixed := by
  obtain ⟨ds,hd,_,_,bal,_,_⟩ := run_full_conservation limits ts xs s nodup cover ok
  have ev := check_success_sound xs ds hd
  simp [run,hd] at ok
  subst s
  have ha := rows_gross_exact limits ts ds initAcc nodup (fun r hr => cover r ((ev.2.2 r).mp hr))
  have haf : fillTotal ts (stepRows limits initAcc ds) + (stepRows limits initAcc ds).fixed = grossRows ds := by
    simpa only [zero_fill_total,show initAcc.fixed = 0 from rfl,Nat.zero_add] using ha
  refine ⟨ds,hd,?_⟩
  rw [← bal]
  exact haf.symm

end Route4Recovery578
