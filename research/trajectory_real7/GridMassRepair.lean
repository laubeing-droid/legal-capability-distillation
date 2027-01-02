import FeasibleGrid
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Data.Rat.Floor
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Data.List.Nodup

namespace GridMassRepair
open FeasibleGrid

def chooseMin (loss : Nat→Rat) (a : Nat) : List Nat→Nat
  | [] => a
  | b::bs => chooseMin loss (if loss b≤loss a then b else a) bs

theorem chosen_member (loss : Nat→Rat) (a : Nat) (xs : List Nat) :
    chooseMin loss a xs∈a::xs := by
  induction xs generalizing a with
  | nil => simp [chooseMin]
  | cons b bs ih =>
    simp only [chooseMin]
    split
    · exact List.mem_cons_of_mem _ (ih b)
    · rcases List.mem_cons.1 (ih a) with he|hm
      · exact List.mem_cons.2 (Or.inl he)
      · exact List.mem_cons.2 (Or.inr (List.mem_cons_of_mem _ hm))

theorem chosen_is_min (loss : Nat→Rat) (a : Nat) (xs : List Nat) (o : Nat) (ho : o∈a::xs) :
    loss (chooseMin loss a xs)≤loss o := by
  induction xs generalizing a o with
  | nil => simp at ho; simp [chooseMin,ho]
  | cons b bs ih =>
    simp only [chooseMin]
    split
    next h =>
      rcases List.mem_cons.1 ho with rfl|hb
      · exact le_trans (ih b b List.mem_cons_self) h
      · exact ih b o hb
    next h =>
      rcases List.mem_cons.1 ho with rfl|hb
      · exact ih _ _ List.mem_cons_self
      · rcases List.mem_cons.1 hb with rfl|ht
        · exact le_trans (ih a a List.mem_cons_self) (le_of_not_ge h)
        · exact ih a o (List.mem_cons_of_mem _ ht)

theorem rsum_erase_selected (p : Nat→Rat) (xs : List Nat) (a : Nat) (ha : a∈xs) :
    rsum p xs=p a+rsum p (xs.erase a) := by
  induction xs with
  | nil => simp at ha
  | cons b bs ih =>
    by_cases h : b=a
    · subst b
      simp [List.erase_cons_head]
    · rcases List.mem_cons.1 ha with he|hm
      · exact (h he.symm).elim
      · rw [List.erase_cons_tail (a:=a) (b:=b) (show ¬ (b==a)=true by simpa using h)]
        simp only [rsum_cons,ih hm]
        ring

theorem chosen_erase_partition (xs : List Nat) (a : Nat) (h : xs.Nodup) (ha : a∈xs) :
    (a∉xs.erase a) ∧ (xs.erase a).Nodup ∧
      (∀ o, o∈xs ↔ o=a ∨ o∈xs.erase a) := by
  refine ⟨?_,h.erase _,?_⟩
  · exact (List.Nodup.not_mem_erase h : a∉xs.erase a)
  · intro o
    by_cases he : o=a
    · subst o; simp [ha]
    · simp [he,List.mem_erase_of_ne he]

-- Raw finite input table: probability outside its declared supportDomain actually
-- vanishes in the representation, rather than asking an unbounded callback.
structure RawGridRow where
  allowed : List Nat
  supportDomain : List Nat
  massAt : Nat→Rat
  loss : Nat→Rat
  weight : Rat

def rawMass (r : RawGridRow) (o : Nat) : Rat :=
  if o∈r.supportDomain then r.massAt o else 0

def rawCheck (r : RawGridRow) : Bool :=
  decide r.allowed.Nodup &&
  decide (0≤r.weight) &&
  r.allowed.all (fun o=>decide (0≤r.loss o)) &&
  r.supportDomain.all (fun o=>decide (0≤r.massAt o) && (decide (o∈r.allowed) || decide (r.massAt o=0))) &&
  decide (rsum (rawMass r) r.allowed=1)

theorem checked_row_properties (r : RawGridRow) (h : rawCheck r=true) :
    r.allowed.Nodup ∧ 0≤r.weight ∧
      (∀ o∈r.allowed,0≤r.loss o) ∧
      (∀ o,0≤rawMass r o) ∧
      (∀ o,o∉r.allowed → rawMass r o=0) ∧
      rsum (rawMass r) r.allowed=1 := by
  simp only [rawCheck,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true,Bool.or_eq_true] at h
  rcases h with ⟨⟨⟨⟨hn,hw⟩,hl⟩,hp⟩,hs⟩
  refine ⟨hn,hw,hl,?_,?_,hs⟩
  · intro o; by_cases hu : o∈r.supportDomain
    · simpa [rawMass,hu] using (hp o hu).1
    · simp [rawMass,hu]
  · intro o ho; by_cases hu : o∈r.supportDomain
    · rcases (hp o hu).2 with ha|hz
      · exact (ho ha).elim
      · simp [rawMass,hu,hz]
    · simp [rawMass,hu]

-- Actual sorted-choice construction using old validated InputRow unchanged.
def toCheckedRow (r : RawGridRow) (h : rawCheck r=true) (a : Nat) (xs : List Nat)
    (he : r.allowed=a::xs) : InputRow := by
  let o := chooseMin r.loss a xs
  have hp := checked_row_properties r h
  have hm : o∈r.allowed := he ▸ chosen_member r.loss a xs
  have hpart := chosen_erase_partition r.allowed o hp.1 hm
  refine ⟨r.weight,hp.2.1,o,r.allowed.erase o,hpart.1,hpart.2.1,rawMass r,hp.2.2.2.1,?_,?_,r.loss,?_,?_⟩
  · intro i hi hj
    exact hp.2.2.2.2.1 i (fun hx=>(List.mem_erase_of_ne hi).2 hx |> hj)
  · rw [←rsum_erase_selected _ _ _ hm]
    exact hp.2.2.2.2.2
  · intro i hi
    exact hp.2.2.1 i ((hpart.2.2 i).2 hi)
  · intro i hi
    exact chosen_is_min r.loss a xs i (he ▸ ((hpart.2.2 i).2 (Or.inr hi)))

def prepare (r : RawGridRow) : Option InputRow :=
  if h : rawCheck r=true then
    match he : r.allowed with
    | [] => none
    | a::xs => some (toCheckedRow r h a xs he)
  else none

theorem invalid_input_rejected (r : RawGridRow) (h : rawCheck r=false) : prepare r=none := by simp [prepare,h]
theorem empty_allowed_rejected (r : RawGridRow) (h : r.allowed=[]) : prepare r=none := by
  have hn : rawCheck r=false := by simp [rawCheck,h]
  exact invalid_input_rejected r hn

theorem nonempty_valid_prepared (r : RawGridRow) (h : rawCheck r=true) (hn : r.allowed≠[]) :
    ∃ R, prepare r=some R ∧ R.selected∈r.allowed ∧
      (∀ o∈r.allowed, R.loss R.selected≤R.loss o) ∧
      (∀ o,R.p o=rawMass r o) ∧
      (∀ o,o∈R.selected::R.others ↔ o∈r.allowed) := by
  cases r with
  | mk al sd mass loss weight =>
    cases al with
    | nil => exact (hn rfl).elim
    | cons a as =>
      let r : RawGridRow := ⟨a::as,sd,mass,loss,weight⟩
      let R := toCheckedRow r h a as rfl
      have hm : chooseMin loss a as∈a::as := chosen_member loss a as
      have hp := checked_row_properties r h
      have hpart := chosen_erase_partition (a::as) _ hp.1 hm
      refine ⟨R,?_,?_,?_,?_,?_⟩
      · change prepare r=some R
        unfold prepare
        rw [dif_pos h]
      · exact hm
      · intro o ho; exact chosen_is_min loss a as o ho
      · intro o; rfl
      · intro o
        change o∈chooseMin loss a as::(a::as).erase (chooseMin loss a as) ↔ o∈a::as
        rw [List.mem_cons]; exact (hpart.2.2 o).symm

def iSum (f : Nat→Int) : List Nat→Int
  | [] => 0
  | i::is => f i+iSum f is

def floorCount (R : InputRow) (m : Nat) (o : Nat) : Int :=
  Rat.floor (R.p o*(m:Rat))

-- Store one common denominator m and nonnegative integer numerators.
def shares (R : InputRow) (m : Nat) (o : Nat) : Int :=
  if o=R.selected then (m:Int)-iSum (floorCount R m) R.others
  else if o∈R.others then floorCount R m o else 0

theorem cast_isum (f : Nat→Int) (xs : List Nat) :
    (iSum f xs:Rat)=rsum (fun o=>(f o:Rat)) xs := by
  induction xs with
  | nil => rfl
  | cons i is ih => simp [iSum,rsum,ih]

theorem grid_sum_cast (R : InputRow) (m : Nat) (xs : List Nat) :
    rsum (rowGrid R m) xs=(iSum (floorCount R m) xs:Rat)*(m:Rat)⁻¹ := by
  rw [cast_isum,←rsum_mul_const]
  exact rsum_congr _ _ xs (fun _ _=>rfl)

theorem numerator_denominator_exact (R : InputRow) (m : Nat) (hm : (0:Rat)<m) (o : Nat) :
    (shares R m o:Rat)*(m:Rat)⁻¹=rowQ R m o := by
  by_cases hs : o=R.selected
  · subst o
    simp [shares,rowQ_selected,grid_sum_cast]
    field_simp
  · by_cases ho : o∈R.others
    · simp [shares,hs,ho,rowQ_others R m ho,rowGrid,gridPoint,floorCount]
    · simp [shares,hs,ho,rowQ]

theorem numerator_nonnegative (R : InputRow) (m : Nat) (hm : (0:Rat)<m) (o : Nat) :
    0≤shares R m o := by
  have hq : 0≤rowQ R m o := by
    by_cases ho : o∈R.selected::R.others
    · exact rowQ_nonneg_on_allowed R m hm ho
    · simp [rowQ_outside R m ho]
  have he := numerator_denominator_exact R m hm o
  rw [←he] at hq
  have hi : 0<(m:Rat)⁻¹ := inv_den_pos _ hm
  exact_mod_cast (nonneg_of_mul_nonneg_left hq hi)

theorem numerator_sum_exact (R : InputRow) (m : Nat) (hm : (0:Rat)<m) :
    iSum (shares R m) (R.selected::R.others)=(m:Int) := by
  have h := rowQ_normalized R m
  have he : rsum (rowQ R m) (R.selected::R.others) =
     (iSum (shares R m) (R.selected::R.others):Rat)*(m:Rat)⁻¹ := by
    rw [cast_isum,←rsum_mul_const]
    exact rsum_congr _ _ _ (fun o _=>(numerator_denominator_exact R m hm o).symm)
  rw [he] at h
  have h2 : (iSum (shares R m) (R.selected::R.others):Rat)=(m:Rat) := by
    field_simp at h
    exact h
  exact_mod_cast h2

theorem numerator_outside_zero (R : InputRow) (m : Nat) (o : Nat) (h : o∉R.selected::R.others) :
    shares R m o=0 := by
  have ho : o≠R.selected ∧ o∉R.others := by simpa using h
  simp [shares,ho.1,ho.2]

def residue (R : InputRow) (m : Nat) : Int :=
  (m:Int)-iSum (floorCount R m) (R.selected::R.others)

theorem selected_gets_exact_residue (R : InputRow) (m : Nat) :
    shares R m R.selected=floorCount R m R.selected+residue R m := by
  simp [shares,residue,iSum]
  omega

theorem every_other_gets_floor (R : InputRow) (m : Nat) (o : Nat) (h : o∈R.others) :
    shares R m o=floorCount R m o := by
  have hne : o≠R.selected := fun he=>R.hSelectedNotMem (he ▸ h)
  simp [shares,hne,h]

-- Bind the actual prepared row and common-integer output to old semantic bounds.
structure GridOutput where
  row : InputRow
  denominator : Nat
  numerators : List (Nat×Int)

def run (r : RawGridRow) (m : Nat) : Option GridOutput :=
  if m=0 then none else (prepare r).map fun R=>
    ⟨R,m,(R.selected::R.others).map fun o=>(o,shares R m o)⟩

theorem zero_denominator_rejected (r : RawGridRow) : run r 0=none := by simp [run]
theorem accepted_output_exact (r : RawGridRow) (m : Nat) (g : GridOutput)
    (h : run r m=some g) :
    g.denominator=m ∧ 0<m ∧ g.numerators=(g.row.selected::g.row.others).map (fun o=>(o,shares g.row m o)) ∧
    (∀ o,0≤shares g.row m o) ∧
    iSum (shares g.row m) (g.row.selected::g.row.others)=(m:Int) ∧
    rowExpectedQ g.row m≤rowExpectedP g.row ∧
    rowL1 g.row m≤((2:Rat)*rlength g.row.others)/(m:Rat) := by
  by_cases hm : m=0
  · simp [run,hm] at h
  · unfold run at h
    simp only [if_neg hm] at h
    cases hr : prepare r with
    | none => simp [hr] at h
    | some R =>
      simp [hr] at h
      subst g
      have hn : 0<m := Nat.pos_of_ne_zero hm
      have hrat : (0:Rat)<m := by exact_mod_cast hn
      exact ⟨rfl,hn,rfl,numerator_nonnegative R m hrat,numerator_sum_exact R m hrat,
        row_expected_loss_nonincrease R m hrat,row_l1_bound R m hrat⟩

def demoRaw : RawGridRow :=
  ⟨[0,1],[0,1],(fun i=>if i=0 then (3:Rat)/4 else 1/4),(fun i=>if i=0 then 0 else 1),1⟩

private theorem floor_three_halves : Rat.floor ((3:Rat)/2)=1 := by
  apply le_antisymm
  · apply Int.lt_add_one_iff.mp
    apply Rat.floor_lt_iff.mpr
    norm_num
  · apply Rat.le_floor_iff.mpr
    norm_num

private theorem floor_one_half : Rat.floor ((1:Rat)/2)=0 := by
  apply le_antisymm
  · apply Int.lt_add_one_iff.mp
    apply Rat.floor_lt_iff.mpr
    norm_num
  · apply Rat.le_floor_iff.mpr
    norm_num

-- Actual floors are (1,0), there really is one remaining integer count.
theorem genuine_residue_counterexample :
    (Rat.floor (rawMass demoRaw 0*2)=1 ∧ Rat.floor (rawMass demoRaw 1*2)=0) ∧
    (rawMass demoRaw 1*demoRaw.loss 1=1/4) ∧
    (1:Rat)/2*demoRaw.loss 1>1/4 ∧ (0:Rat)≤1/4 := by
  norm_num [demoRaw,rawMass,floor_three_halves,floor_one_half]

theorem demo_output_is_low_loss :
    (run demoRaw 2).map GridOutput.numerators=some [(0,2),(1,0)] := by
  have hh : rawCheck demoRaw=true := by
    norm_num [rawCheck,demoRaw,rawMass,List.nodup_cons,rsum]
  let R := toCheckedRow demoRaw hh 0 [1] rfl
  have hp : prepare demoRaw=some R := by
    unfold prepare
    rw [dif_pos hh]
    rfl
  unfold run
  rw [if_neg (by decide : (2:Nat)≠0),hp]
  have hs : R.selected=0 := by norm_num [R,toCheckedRow,chooseMin,demoRaw]
  have ho : R.others=[1] := by norm_num [R,toCheckedRow,chooseMin,demoRaw]
  have hf : floorCount R 2 1=0 := by
    change Rat.floor (rawMass demoRaw 1*2)=0
    norm_num [demoRaw,rawMass,floor_one_half]
  change some ((R.selected::R.others).map fun o=>(o,shares R 2 o))=some [(0,2),(1,0)]
  simp [hs,ho,shares,iSum,hf]

theorem forbidden_positive_mass_rejects (r : RawGridRow) (m o : Nat) (ho : o∉r.allowed)
    (hn : rawMass r o≠0) : run r m=none := by
  have hb : rawCheck r=false := Bool.eq_false_iff.2 (fun h=>hn ((checked_row_properties r h).2.2.2.2.1 o ho))
  simp [run,invalid_input_rejected r hb]

end GridMassRepair
