import ActualBill
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.GCongr

namespace ActualCost471
open Spine19 PrimitiveWidth OperatorTrace GraphTrace PrefixMeter481

-- These are exactly the two absolute magnitudes whose sum the actual
-- width-selection kernel consumes, not an assumed node or final-result width.
def inputMag : Primitive → Nat
  | .add a b | .sub a b | .mul a b _ | .round a b _ | .chooseMax a b | .leTest a b => a.natAbs+b.natAbs
  | .abs a | .half a => a.natAbs

def bounded (t : Trace) (m : Nat) : Prop := ∀ e ∈ t.events, inputMag e ≤ m

theorem width_exact (e : Primitive) :
    bitWidth e = (inputMag e).log2+1 := by cases e <;> simp [bitWidth,width,inputMag]

theorem bound_mono (t : Trace) {m n : Nat} (h : bounded t m) (hm : m≤n) : bounded t n :=
  fun e he => le_trans (h e he) hm

theorem pure_bounded (x : Int) (M : Nat) : bounded (PrimitiveWidth.pure x) M := by
  simp [bounded,PrimitiveWidth.pure]

theorem combine_bounded (t : Trace) (f : Int → Trace) (M : Nat)
    (h : bounded t M) (hf : bounded (f t.out) M) : bounded (combine t f) M := by
  intro e he
  rcases List.mem_append.mp he with he|he
  · exact h _ he
  · exact hf _ he

theorem plus_bounded (a b : Trace) (M : Nat) (ha : bounded a M) (hb : bounded b M)
    (h : a.out.natAbs+b.out.natAbs≤M) : bounded (plus a b) M := by
  exact combine_bounded _ _ _ ha (combine_bounded _ _ _ hb (by simpa [bounded,add,issue,inputMag] using h))

theorem times_bounded (a b : Trace) (M : Nat) (ha : bounded a M) (hb : bounded b M)
    (h : a.out.natAbs+b.out.natAbs≤M) : bounded (times a b) M := by
  exact combine_bounded _ _ _ ha (combine_bounded _ _ _ hb (by simpa [bounded,mul,issue,inputMag] using h))

theorem plus_out (a b : Trace) : (plus a b).out.natAbs ≤ a.out.natAbs+b.out.natAbs := by
  rw [plus_value]; exact Int.natAbs_add_le _ _
theorem times_out (a b : Trace) : (times a b).out.natAbs = a.out.natAbs*b.out.natAbs := by
  rw [times_value,Int.natAbs_mul]

theorem sum_bounds (xs : List Int) (M : Nat) (h : ∀ x∈xs,x.natAbs≤M) :
    (OperatorTrace.sum xs).out.natAbs ≤ xs.length*M ∧
    bounded (OperatorTrace.sum xs) (xs.length*M) := by
  induction xs with
  | nil => simp [OperatorTrace.sum,PrimitiveWidth.pure,bounded]
  | cons x xs ih =>
      have hx := h x (by simp)
      have ht := ih (fun y hy => h y (by simp [hy]))
      change (plus (PrimitiveWidth.pure x) (OperatorTrace.sum xs)).out.natAbs ≤ (xs.length+1)*M ∧
        bounded (plus (PrimitiveWidth.pure x) (OperatorTrace.sum xs)) ((xs.length+1)*M)
      have hu : x.natAbs+(OperatorTrace.sum xs).out.natAbs ≤ (xs.length+1)*M := by
        rw [Nat.add_mul]; omega
      exact ⟨le_trans (plus_out _ _) hu,plus_bounded _ _ _ (pure_bounded _ _)
        (bound_mono _ ht.2 (by rw [Nat.add_mul]; omega)) hu⟩

-- A single term consumes two raw inputs and one actual product; the
-- recursive reduction contributes exactly one addition per paired port.
theorem dot_bounds (xs ws : List Int) (M : Nat) (hp : ∀ x∈xs,x.natAbs≤M)
    (hw : ∀ w∈ws,w.natAbs≤M) :
    (OperatorTrace.dot ws xs).out.natAbs ≤ ws.length*M*M ∧
    bounded (OperatorTrace.dot ws xs) ((ws.length+1)*2*(M+1)*(M+1)) := by
  induction ws generalizing xs with
  | nil => simp [OperatorTrace.dot,PrimitiveWidth.pure,bounded]
  | cons w ws ih =>
    cases xs with
    | nil => simp [OperatorTrace.dot,PrimitiveWidth.pure,bounded]
    | cons x xs =>
      have hx:=hp x (by simp)
      have hh:=hw w (by simp)
      have ht:=ih xs (fun q hq=>hp q (by simp [hq])) (fun q hq=>hw q (by simp [hq]))
      have hmul : (PrimitiveWidth.mul w x).out.natAbs ≤ M*M := by
        rw [mul_value,Int.natAbs_mul]; exact Nat.mul_le_mul hh hx
      have hsum : (PrimitiveWidth.mul w x).out.natAbs + (OperatorTrace.dot ws xs).out.natAbs ≤ (ws.length+1)*M*M := by
        simp only [Nat.add_mul,Nat.one_mul]; omega
      change (plus (PrimitiveWidth.mul w x) (OperatorTrace.dot ws xs)).out.natAbs ≤ (ws.length+1)*M*M ∧
        bounded (plus (PrimitiveWidth.mul w x) (OperatorTrace.dot ws xs)) (((ws.length+1)+1)*2*(M+1)*(M+1))
      refine ⟨(plus_out _ _).trans hsum,plus_bounded _ _ _ ?_ ?_ ?_⟩
      · simp [bounded,PrimitiveWidth.mul,issue,inputMag]
        calc
          w.natAbs+x.natAbs ≤ 2*M := by omega
          _ = 1*2*M*1 := by omega
          _ ≤ ((ws.length+1)+1)*2*(M+1)*(M+1) := by
            gcongr <;> omega
      · exact bound_mono _ ht.2 (by gcongr <;> omega)
      · exact hsum.trans (by gcongr <;> omega)

theorem hinge_bounds (x k : Int) (M : Nat) (hx:x.natAbs≤M) (hk:k.natAbs≤M) :
    (hinge x k).out.natAbs ≤ 2*M ∧ bounded (hinge x k) (2*M) := by
  have hd : (x-k).natAbs≤2*M := (Int.natAbs_sub_le _ _).trans (by omega)
  have ho : (hinge x k).out = if (0:Int)<x-k then x-k else 0 := rfl
  refine ⟨?_,?_⟩
  · rw [ho]; split <;> simp_all
  · apply combine_bounded
    · simpa [bounded,PrimitiveWidth.sub,issue,inputMag] using (show x.natAbs+k.natAbs≤2*M by omega)
    · simpa [bounded,chooseMax,issue,inputMag,PrimitiveWidth.sub,value] using hd

-- Generic, nonuniform (threshold,coefficient) folding: every hinge is
-- executed; thresholds and weights are charged, even if the hinge is zero.
theorem pieces_bounds (x : Int) (ks : Cell18.Knots) (M : Nat)
    (hx:x.natAbs≤M) (hk:∀ p∈ks,p.1.natAbs≤M ∧ p.2.natAbs≤M) :
    (pieces x ks).out.natAbs ≤ ks.length*2*M*M ∧
    bounded (pieces x ks) ((ks.length+1)*4*(M+1)*(M+1)) := by
  induction ks with
  | nil => simp [pieces,PrimitiveWidth.pure,bounded]
  | cons p ks ih =>
      obtain ⟨k,w⟩:=p
      have hh:=hk (k,w) (by simp)
      have ht:=ih (fun q hq=>hk q (by simp [hq]))
      have hhinge := hinge_bounds x k M hx hh.1
      let a := times (PrimitiveWidth.pure w) (hinge x k)
      have ha : a.out.natAbs ≤ 2*M*M := by
        dsimp [a]
        rw [times_out]; change w.natAbs*(hinge x k).out.natAbs≤2*M*M
        calc
         _ ≤ M*(2*M) := Nat.mul_le_mul hh.2 hhinge.1
         _ = _ := by ring
      have hsum : a.out.natAbs+(pieces x ks).out.natAbs≤(ks.length+1)*2*M*M := by
        simp only [Nat.add_mul,Nat.one_mul]; omega
      change (plus a (pieces x ks)).out.natAbs ≤ (ks.length+1)*2*M*M ∧
        bounded (plus a (pieces x ks)) (((ks.length+1)+1)*4*(M+1)*(M+1))
      refine ⟨(plus_out _ _).trans hsum,plus_bounded _ _ _ ?_ ?_ ?_⟩
      · have h3 : 3*M≤((ks.length+1)+1)*4*(M+1)*(M+1) := by
          calc
            _ ≤ 1*4*M*1 := by omega
            _ ≤ _ := by gcongr <;> omega
        apply times_bounded _ _ _ (pure_bounded _ _) (bound_mono _ hhinge.2 (by omega))
        change w.natAbs+(hinge x k).out.natAbs≤_
        omega
      · exact bound_mono _ ht.2 (by gcongr <;> omega)
      · exact hsum.trans (by gcongr <;> omega)

theorem plus_len (a b : Trace) : (plus a b).events.length=a.events.length+b.events.length+1 := by
  simp [plus,combine,PrimitiveWidth.add,issue,List.length_append,Nat.add_assoc]
theorem times_len (a b : Trace) : (times a b).events.length=a.events.length+b.events.length+1 := by
  simp [times,combine,PrimitiveWidth.mul,issue,List.length_append,Nat.add_assoc]
theorem sum_len (xs : List Int) : (OperatorTrace.sum xs).events.length=xs.length := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [OperatorTrace.sum,plus_len,PrimitiveWidth.pure,ih]
theorem dot_len (xs ws : List Int) : (OperatorTrace.dot ws xs).events.length≤2*ws.length := by
  induction ws generalizing xs with
  | nil => simp [OperatorTrace.dot,PrimitiveWidth.pure]
  | cons w ws ih =>
      cases xs with
      | nil => simp [OperatorTrace.dot,PrimitiveWidth.pure]
      | cons x xs =>
        have h:=ih xs
        simp [OperatorTrace.dot,plus_len,PrimitiveWidth.mul,issue]
        omega
theorem pieces_len (x : Int) (ks : Cell18.Knots) : (pieces x ks).events.length=4*ks.length := by
  induction ks with
  | nil => rfl
  | cons p ks ih =>
    obtain ⟨k,w⟩:=p
    simp [pieces,plus_len,times_len,hinge,combine,PrimitiveWidth.pure,PrimitiveWidth.sub,chooseMax,issue,ih]
    omega

-- Explicit full scan and width bounds for the actual old PWL evaluation,
-- not a direct equal-grid lookup. Rounding divisor is also charged.
theorem pwl_bounds (sc : Nat) (bias : Int) (ks : Cell18.Knots) (x : Int) (M : Nat)
    (hx:x.natAbs≤M) (hb:bias.natAbs≤M) (hs:(effScale19 sc).natAbs≤M)
    (hk:∀ p∈ks,p.1.natAbs≤M ∧ p.2.natAbs≤M) :
    bounded (pwl sc bias ks x) ((ks.length+1)*8*(M+1)*(M+1)) ∧
    (pwl sc bias ks x).events.length=4*ks.length+2 := by
  have h := pieces_bounds x ks M hx hk
  let a := plus (PrimitiveWidth.pure bias) (pieces x ks)
  have ha := plus_out (PrimitiveWidth.pure bias) (pieces x ks)
  change a.out.natAbs ≤ bias.natAbs+(pieces x ks).out.natAbs at ha
  have hlim : M+M+ks.length*2*M*M≤(ks.length+1)*8*(M+1)*(M+1) := by
    calc
      _ ≤ (ks.length+1)*2*(M+1)*(M+1) := by nlinarith
      _ ≤ _ := by gcongr <;> omega
  refine ⟨?_,?_⟩
  · unfold pwl
    apply combine_bounded
    · apply plus_bounded _ _ _ (pure_bounded _ _)
        (bound_mono _ h.2 (by gcongr <;> omega))
      change bias.natAbs+(pieces x ks).out.natAbs≤_
      omega
    · change bounded (PrimitiveWidth.round (effScale19 sc) a.out) _
      simp [bounded,PrimitiveWidth.round,issue,inputMag]
      omega
  · simp [pwl,combine,plus_len,PrimitiveWidth.pure,PrimitiveWidth.round,issue,pieces_len]

-- The old ledger itself is polynomial in the true count of weights/knots,
-- but this is only its stated logical budget and not proof that it bounds
-- our actual bit-kernel fees (481 counterexample).
def weightCount19 : MultiOp19 → Nat
  | .affineDot _ _ ws => ws.length
  | .pwlUnary _ _ ks => ks.length
  | _ => 0
def nodeSize19 (n : MultiNode19) : Nat := n.parents.length + weightCount19 n.op+1
def effectiveWidth (b : Nat) : Nat := if b=0 then 1 else b

theorem old_node_bit_polynomial (b : Nat) (n : MultiNode19) :
    (multiNodeArrayExecCost19 b n).bitOps≤4*nodeSize19 n*(effectiveWidth b)*(effectiveWidth b) := by
  have hb : 0<effectiveWidth b := by unfold effectiveWidth; split <;> omega
  have hh : effectiveWidth b≤effectiveWidth b*effectiveWidth b := by
    conv_lhs => rw [← Nat.mul_one (effectiveWidth b)]
    exact Nat.mul_le_mul_left _ (by omega)
  cases h : n.op <;> by_cases hz : b=0 <;>
    simp [multiNodeArrayExecCost19,nodeSize19,weightCount19,h,effectiveWidth,hz] at *
  all_goals try omega
  all_goals try (gcongr <;> omega)
  all_goals
    first
    | calc
        b ≤ 1*b*b := by simpa using hh
        _ ≤ _ := by gcongr <;> omega
    | calc
        (n.parents.length+1)*b = (n.parents.length+1)*b*1 := by simp
        _ ≤ _ := by gcongr <;> omega


theorem old_graph_bit_polynomial (b : Nat) (g : MultiDAG19) :
    (dagArrayExecCost19 b g).bitOps ≤ 4*(g.map nodeSize19).sum*effectiveWidth b*effectiveWidth b := by
  induction g with
  | nil => simp [dagArrayExecCost19,CostVec19.zero]
  | cons n ns ih =>
      have hn:=old_node_bit_polynomial b n
      simp [dagArrayExecCost19,CostVec19.add,Nat.mul_add,Nat.add_mul] at *
      omega

end ActualCost471
