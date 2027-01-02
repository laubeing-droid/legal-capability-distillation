import NormArithmetic
import ActualBill

namespace ParameterLink
open Spine19 GroupE19 PrimitiveWidth OperatorTrace NormArithmetic ActualBill GraphTrace

def actualProduct (a b : Int) : Primitive :=
  .mul a b (Binary.times a (width a b) b)

def actualRound (d a : Int) : Primitive :=
  .round d a (Binary.divide d (width d a+1) (a+d/2))

theorem affine_round_reaches_exact_parameters (sc : Nat) (bias : Int) (ws xs : List Int) :
    actualRound (sc:Int) (bias+dotInt ws xs) ∈ (affine sc bias ws xs).events := by
  simp [affine,combine,plus_value,PrimitiveWidth.pure,dot_value,round,issue,actualRound]

theorem pwl_round_reaches_exact_parameters (sc : Nat) (bias : Int) (ks : Cell18.Knots) (x : Int) :
    actualRound (effScale19 sc) (bias+Cell18.pieces x ks) ∈ (pwl sc bias ks x).events := by
  simp [pwl,combine,plus_value,PrimitiveWidth.pure,pieces_value,round,issue,actualRound]

theorem norm_node_uses_real_gamma (sc eps : Nat) (g b u d : Int) :
    actualProduct g u ∈ (normalizeNode sc eps g b u d).events := by
  simp [normalizeNode,combine,mul,issue,actualProduct]

theorem norm_node_uses_real_scale_floor (sc eps : Nat) (d : Int) :
    actualProduct (if effScale19 eps < iabs d then iabs d else effScale19 eps) (effScale19 sc) ∈
      (denominator sc eps d).events := by
  simp [denominator,combine,PrimitiveWidth.abs,chooseMax,issue,value,mul,actualProduct]

theorem norm_node_uses_real_divisor_numerator (sc eps : Nat) (g b u d : Int) :
    actualRound (layerNormDenom19 sc eps [u,d]) (g*u) ∈ (normalizeNode sc eps g b u d).events := by
  simp only [normalizeNode,combine,denominator_value sc eps u,mul_value,List.mem_append]
  right
  right
  left
  simp [round,issue,actualRound]

theorem norm_node_uses_real_beta (sc eps : Nat) (g b u d : Int) :
    Primitive.add b (Delta.nearest (layerNormDenom19 sc eps [u,d]) (g*u)) ∈
      (normalizeNode sc eps g b u d).events := by
  simp only [normalizeNode,combine,denominator_value sc eps u,mul_value,
    round_value _ _ (layerNormDenom19_pos sc eps [u,d]),List.mem_append]
  right
  right
  right
  simp [add,issue]

theorem gamma_width_not_capped_by_old_guard (w : Nat) :
    w < width ((2^w:Int)) 1 := by
  have h := (operands_fit ((2^w:Int)) 1).1.2
  by_cases hh : w < width ((2^w:Int)) 1
  · exact hh
  · have hw : width ((2^w:Int)) 1 ≤ w := by omega
    have hn : (2^width ((2^w:Int)) 1 : Nat) ≤ 2^w := Nat.pow_le_pow_right (by decide) hw
    have hi := Int.ofNat_le.mpr hn
    simp only [Int.natCast_pow] at hi
    change (2^width ((2^w:Int)) 1 : Int) ≤ 2^w at hi
    omega

theorem arbitrary_gamma_scan_visible (w : Nat) :
    nodeWeightsAndBoxesFit19 1 1 (normNode 1 1 (2^w:Int) 0) = true ∧
    ∃ p ∈ (normalizeNode 1 1 (2^w:Int) 0 1 1).events, w < scans p ∧ Sound p := by
  refine ⟨old_guard_ignores_norm_parameters _ _ _ _,?_⟩
  let p := actualProduct (2^w:Int) 1
  have hm : p ∈ (normalizeNode 1 1 (2^w:Int) 0 1 1).events := norm_node_uses_real_gamma _ _ _ _ _ _
  have hs := normalizeNode_sound 1 1 (2^w:Int) 0 1 1 _ hm
  have h := gamma_width_not_capped_by_old_guard w
  have hscan : scans p = width ((2^w:Int)) 1 + 1 :=
    (Binary.product_scan _ _ _ (fit_span _ _ (operands_fit (2^w:Int) 1).2)).2
  exact ⟨p,hm,by omega,hs⟩

theorem shared_bit_ledger_exact (sc eps : Nat) (gamma beta : Int) (xs : List Int) :
    let r := shared sc eps gamma beta xs
    let s := summarize r.events
    r.values = fullLayerNormVec19 sc eps gamma beta xs ∧
      (∀ e ∈ r.events, Sound e) ∧
      s.scanFrames = scanCalls r.events ∧ s.logicalBitCharge = bitBill r.events ∧
      r.rootSteps = sqrtBits (fullLayerNormRadicand19 eps xs) := by
  have h := ledger_exact (shared sc eps gamma beta xs).events
  exact ⟨shared_values_exact _ _ _ _ _,shared_sound _ _ _ _ _,h.1,h.2.2.1,shared_root_count _ _ _ _ _⟩

end ParameterLink
