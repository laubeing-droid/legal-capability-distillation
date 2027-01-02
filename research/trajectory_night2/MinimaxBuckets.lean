import OverlappingBuckets

namespace MinimaxBuckets
open OverlappingBuckets

structure Probe where
  id : Nat
  debit : Nat
  fee : Rat
  deriving DecidableEq, Repr

structure Context where
  table : List Row
  registry : List Probe
  grants : List Nat
  stopLoss : List Nat → Rat

def covered (ctx : Context) (p : Probe) (live : List Nat) : Bool :=
  live.all (fun c => ctx.table.any (fun x => x.probe == p.id && x.candidate == c))

def legal (ctx : Context) (budget : Nat) (live : List Nat) : List Probe :=
  ctx.registry.filter fun p =>
    ctx.grants.contains p.id && decide (0 < p.debit ∧ p.debit ≤ budget ∧ 0 ≤ p.fee) &&
      covered ctx p live && !(present ctx.table p.id live).isEmpty

theorem legal_exact (ctx : Context) (budget : Nat) (live : List Nat) (p : Probe) :
    p ∈ legal ctx budget live ↔
    p ∈ ctx.registry ∧ p.id ∈ ctx.grants ∧
    0 < p.debit ∧ p.debit ≤ budget ∧ 0 ≤ p.fee ∧
    (∀ c ∈ live, ∃ row ∈ ctx.table, row.probe = p.id ∧ row.candidate = c) ∧
      present ctx.table p.id live ≠ [] := by
  simp [legal,covered,List.mem_filter,List.all_eq_true,List.any_eq_true,and_assoc]

theorem legal_child_decreases (ctx : Context) (budget fuel : Nat) (live : List Nat)
    (p : Probe) (h : p ∈ legal ctx budget live) (hb : budget ≤ fuel+1) :
    budget-p.debit < budget ∧ budget-p.debit ≤ fuel := by
  have hp := ((legal_exact _ _ _ _).mp h).2.2.1
  have hm := ((legal_exact _ _ _ _).mp h).2.2.2.1
  omega

theorem no_legal_zero_budget (ctx : Context) (live : List Nat) :
    legal ctx 0 live = [] := by
  cases h : legal ctx 0 live with
  | nil => rfl
  | cons p ps =>
      have hp := (legal_exact ctx 0 live p).mp (by simp [h])
      omega

def maxFrom (x : Rat) : List Rat → Rat
  | [] => x
  | y::ys => maxFrom (if x < y then y else x) ys

theorem maxFrom_spec (x : Rat) (xs : List Rat) :
    x ≤ maxFrom x xs ∧ (∀ y ∈ xs, y ≤ maxFrom x xs) ∧
      (maxFrom x xs = x ∨ maxFrom x xs ∈ xs) := by
  induction xs generalizing x with
  | nil => simp [maxFrom]
  | cons y ys ih =>
      by_cases h : x < y
      · simp only [maxFrom,if_pos h]
        obtain ⟨hy,hys,he⟩ := ih y
        refine ⟨Rat.le_trans (by grind : x ≤ y) hy,?_,?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact hy
          · exact hys _ hz
        · exact Or.inr (List.mem_cons.mpr (he.imp id id))
      · simp only [maxFrom,if_neg h]
        obtain ⟨hx,hys,he⟩ := ih x
        refine ⟨hx,?_,?_⟩
        · intro z hz
          rcases List.mem_cons.mp hz with rfl|hz
          · exact Rat.le_trans (by grind) hx
          · exact hys _ hz
        · exact he.imp id (List.mem_cons_of_mem _)

def worst : List Rat → Rat
  | [] => 0
  | x::xs => maxFrom x xs

theorem worst_le_iff (xs : List Rat) (B : Rat) (h : xs ≠ []) :
    worst xs ≤ B ↔ ∀ x ∈ xs, x ≤ B := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
      obtain ⟨hx,hxs,he⟩ := maxFrom_spec x xs
      simp only [worst]
      constructor
      · intro hb y hy
        rcases List.mem_cons.mp hy with rfl|hy
        · exact Rat.le_trans hx hb
        · exact Rat.le_trans (hxs _ hy) hb
      · intro h
        rcases he with he|he
        · rw [he];exact h _ (by simp)
        · exact h _ (List.mem_cons_of_mem _ he)

structure Decision where
  selected : Option Probe
  value : Rat
  deriving DecidableEq, Repr

abbrev Offer := Probe × Rat

def choose (base : Decision) : List Offer → Decision
  | [] => base
  | (p,c)::xs => choose (if c < base.value then ⟨some p,c⟩ else base) xs

theorem choose_spec (base : Decision) (offers : List Offer) :
    (choose base offers).value ≤ base.value ∧
    (∀ o ∈ offers, (choose base offers).value ≤ o.2) ∧
      (choose base offers = base ∨ ∃ o ∈ offers, choose base offers = ⟨some o.1,o.2⟩) := by
  induction offers generalizing base with
  | nil => simp [choose]
  | cons o rest ih =>
      rcases o with ⟨p,c⟩
      by_cases h : c < base.value
      · simp only [choose,if_pos h]
        obtain ⟨hval,hothers,horigin⟩ := ih ⟨some p,c⟩
        refine ⟨Rat.le_trans hval (by grind),?_,?_⟩
        · intro o ho
          rcases List.mem_cons.mp ho with rfl|ho
          · exact hval
          · exact hothers _ ho
        · rcases horigin with he|⟨o,ho,he⟩
          · exact Or.inr ⟨(p,c),by simp,he⟩
          · exact Or.inr ⟨o,List.mem_cons_of_mem _ ho,he⟩
      · simp only [choose,if_neg h]
        obtain ⟨hval,hothers,horigin⟩ := ih base
        refine ⟨hval,?_,?_⟩
        · intro o ho
          rcases List.mem_cons.mp ho with rfl|ho
          · exact Rat.le_trans hval (by grind)
          · exact hothers _ ho
        · exact horigin.imp id (fun ⟨o,ho,he⟩ => ⟨o,List.mem_cons_of_mem _ ho,he⟩)

theorem choose_value_le_iff (stop B : Rat) (offers : List Offer) :
    (choose ⟨none,stop⟩ offers).value ≤ B ↔ stop ≤ B ∨ ∃ o ∈ offers, o.2 ≤ B := by
  obtain ⟨hval,hother,horigin⟩ := choose_spec ⟨none,stop⟩ offers
  constructor
  · intro h
    rcases horigin with he|⟨o,ho,he⟩
    · rw [he] at h; exact Or.inl h
    · rw [he] at h; exact Or.inr ⟨o,ho,h⟩
  · rintro (h|⟨o,ho,h⟩)
    · exact Rat.le_trans hval h
    · exact Rat.le_trans (hother _ ho) h

theorem choose_stop_on_tie (stop : Rat) (offers : List Offer) :
    (choose ⟨none,stop⟩ offers).selected = none ↔ ∀ o ∈ offers, stop ≤ o.2 := by
  constructor
  · intro hn
    obtain ⟨_,hothers,horigin⟩ := choose_spec ⟨none,stop⟩ offers
    rcases horigin with he|⟨o,ho,he⟩
    · simpa [he] using hothers
    · simp [he] at hn
  · intro h
    induction offers with
    | nil => rfl
    | cons o os ih =>
        rcases o with ⟨p,c⟩
        have hc := h (p,c) (by simp)
        have hn : ¬ c < stop := by grind
        simp only [choose,if_neg hn]
        exact ih (fun o ho => h _ (List.mem_cons_of_mem _ ho))

def continuation (ctx : Context) (children : Nat → List Nat → Rat)
    (budget : Nat) (live : List Nat) (p : Probe) : Rat :=
  p.fee + worst ((present ctx.table p.id live).map fun a =>
    children (budget-p.debit) (bucket ctx.table p.id a live))

theorem continuation_le_iff (ctx : Context) (children : Nat → List Nat → Rat)
    (budget : Nat) (live : List Nat) (p : Probe) (hp : p ∈ legal ctx budget live) (B : Rat) :
    continuation ctx children budget live p ≤ B ↔
      ∀ a ∈ present ctx.table p.id live,
        children (budget-p.debit) (bucket ctx.table p.id a live) ≤ B-p.fee := by
  have hm := ((legal_exact _ _ _ _).mp hp).2.2.2.2.2.2
  have hn : ((present ctx.table p.id live).map (fun a =>
    children (budget-p.debit) (bucket ctx.table p.id a live))) ≠ [] := by
    simpa using hm
  unfold continuation
  have he (x : Rat) : p.fee+x ≤ B ↔ x ≤ B-p.fee := by grind
  rw [he,(worst_le_iff _ _ hn)]
  simp [List.mem_map]

def solve (ctx : Context) : Nat → Nat → List Nat → Decision
  | 0, _, live => ⟨none,ctx.stopLoss live⟩
  | n+1, budget, live =>
      choose ⟨none,ctx.stopLoss live⟩
        ((legal ctx budget live).map fun p =>
          (p,continuation ctx (fun b v => (solve ctx n b v).value) budget live p))

-- Existential choice of legal probe, universal actual possible response;
-- impossible observations absent, exact cap applies to every reachable child.
def PolicyBound (ctx : Context) : Nat → Nat → List Nat → Rat → Prop
  | 0, _, live, B => ctx.stopLoss live ≤ B
  | n+1, budget, live, B =>
      ctx.stopLoss live ≤ B ∨
      ∃ p ∈ legal ctx budget live, ∀ a ∈ present ctx.table p.id live,
        PolicyBound ctx n (budget-p.debit) (bucket ctx.table p.id a live) (B-p.fee)

theorem solve_minimax_exact (ctx : Context) (fuel budget : Nat) (live : List Nat) (B : Rat) :
    (solve ctx fuel budget live).value ≤ B ↔ PolicyBound ctx fuel budget live B := by
  induction fuel generalizing budget live B with
  | zero => rfl
  | succ n ih =>
      rw [solve,PolicyBound,choose_value_le_iff]
      constructor
      · rintro (he|⟨o,ho,hcost⟩)
        · exact Or.inl he
        · obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ho
          have hc := (continuation_le_iff _ _ _ _ _ hp _).mp hcost
          exact Or.inr ⟨p,hp,fun a ha => (ih _ _ _).mp (hc a ha)⟩
      · rintro (he|⟨p,hp,hpolicy⟩)
        · exact Or.inl he
        · refine Or.inr ⟨_,List.mem_map.mpr ⟨p,hp,rfl⟩,?_⟩
          exact (continuation_le_iff _ _ _ _ _ hp _).mpr (fun a ha => (ih _ _ _).mpr (hpolicy a ha))

theorem stop_iff_every_continuation (ctx : Context) (fuel budget : Nat) (live : List Nat) :
    (solve ctx (fuel+1) budget live).selected = none ↔
      ∀ p ∈ legal ctx budget live,
        ctx.stopLoss live ≤ continuation ctx (fun b v => (solve ctx fuel b v).value) budget live p := by
  rw [solve,choose_stop_on_tie]
  simp [List.mem_map]

theorem solve_exact_positive_budget_horizon (ctx : Context) (budget : Nat) (live : List Nat) :
    let d := solve ctx budget budget live
    PolicyBound ctx budget budget live d.value ∧
      ∀ B, PolicyBound ctx budget budget live B → d.value ≤ B := by
  constructor
  · exact (solve_minimax_exact _ _ _ _ _).mp (by grind)
  · intro B h
    exact (solve_minimax_exact _ _ _ _ _).mpr h

theorem reached_fuel_zero_has_no_legal_move (ctx : Context) (budget : Nat) (live : List Nat)
    (h : budget ≤ 0) : legal ctx budget live = [] := by
  have hb : budget = 0 := by omega
  simpa [hb] using no_legal_zero_budget ctx live

theorem legal_budget_monotone (ctx : Context) (live : List Nat) (b c : Nat) (h : b ≤ c)
    (p : Probe) (hp : p ∈ legal ctx b live) : p ∈ legal ctx c live := by
  obtain ⟨hreg,hgr,hpos,hle,hfee,hcovered,hpresent⟩ := (legal_exact _ _ _ _).mp hp
  exact (legal_exact _ _ _ _).mpr ⟨hreg,hgr,hpos,Nat.le_trans hle h,hfee,hcovered,hpresent⟩

theorem policy_budget_monotone (ctx : Context) (n b c : Nat) (live : List Nat) (B : Rat)
    (hbc : b ≤ c) (h : PolicyBound ctx n b live B) :
    PolicyBound ctx n c live B := by
  induction n generalizing b c live B with
  | zero => exact h
  | succ n ih =>
      rcases h with h|⟨p,hp,hpBound⟩
      · exact Or.inl h
      · exact Or.inr ⟨p,legal_budget_monotone _ _ _ _ hbc _ hp,
          fun a ha => ih _ _ _ _ (Nat.sub_le_sub_right hbc _) (hpBound a ha)⟩

theorem policy_fuel_monotone_one (ctx : Context) (n b : Nat) (live : List Nat) (B : Rat)
    (h : PolicyBound ctx n b live B) : PolicyBound ctx (n+1) b live B := by
  induction n generalizing b live B with
  | zero => exact Or.inl h
  | succ n ih =>
      rcases h with h|⟨p,hp,hpBound⟩
      · exact Or.inl h
      · exact Or.inr ⟨p,hp,fun a ha => ih _ _ _ (hpBound a ha)⟩

private theorem maxFrom_constant (v : Rat) (xs : List Nat) :
    maxFrom v (xs.map fun _ => v) = v := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [maxFrom,ih]

theorem worst_constant_nonempty (v : Rat) (xs : List Nat) (h : xs ≠ []) :
    worst (xs.map fun _ => v) = v := by
  cases xs with
  | nil => contradiction
  | cons x xs => exact maxFrom_constant _ _

theorem positive_fee_no_information_strictly_dominated (ctx : Context) (n b : Nat)
    (live : List Nat) (p : Probe) (hp : p ∈ legal ctx b live)
    (hpos : 0 < p.fee)
    (hnoinfo : ∀ a ∈ present ctx.table p.id live, bucket ctx.table p.id a live = live) :
    (solve ctx (n+1) b live).value <
      continuation ctx (fun k v => (solve ctx n k v).value) b live p := by
  let child := (solve ctx n (b-p.debit) live).value
  have hb : PolicyBound ctx n (b-p.debit) live child :=
    (solve_minimax_exact _ _ _ _ _).mp (by grind)
  have hsame := policy_budget_monotone ctx n (b-p.debit) b live child (by omega) hb
  have hafter := policy_fuel_monotone_one ctx n b live child hsame
  have hvalue := (solve_minimax_exact ctx (n+1) b live child).mpr hafter
  have hm :
      (present ctx.table p.id live).map (fun a => (solve ctx n (b-p.debit) (bucket ctx.table p.id a live)).value) =
      (present ctx.table p.id live).map (fun _ => child) :=
    List.map_congr_left (fun a ha => by rw [hnoinfo a ha])
  have hnonempty := ((legal_exact _ _ _ _).mp hp).2.2.2.2.2.2
  unfold continuation
  rw [hm,worst_constant_nonempty child _ hnonempty]
  grind

end MinimaxBuckets
