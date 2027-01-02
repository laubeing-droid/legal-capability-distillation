import PrimitiveWidth

namespace OperatorTrace
open Spine19 PrimitiveWidth GroupE19

def plus (a b : Trace) : Trace := combine a fun x => combine b fun y => add x y
def times (a b : Trace) : Trace := combine a fun x => combine b fun y => mul x y

theorem plus_value (a b : Trace) : (plus a b).out = a.out+b.out := rfl
theorem times_value (a b : Trace) : (times a b).out = a.out*b.out := mul_value _ _
theorem plus_sound (a b : Trace) (ha : allSound a) (hb : allSound b) :
    allSound (plus a b) := combined_sound _ _ ha (combined_sound _ _ hb (add_sound _ _))
theorem times_sound (a b : Trace) (ha : allSound a) (hb : allSound b) :
    allSound (times a b) := combined_sound _ _ ha (combined_sound _ _ hb (mul_sound _ _))

def sum : List Int → Trace
  | [] => PrimitiveWidth.pure 0
  | x::xs => plus (PrimitiveWidth.pure x) (sum xs)

theorem sum_value (xs : List Int) : (sum xs).out = listSumInt xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [sum,plus_value,PrimitiveWidth.pure,ih,listSumInt]

theorem sum_sound (xs : List Int) : allSound (sum xs) := by
  induction xs with
  | nil => exact pure_sound _
  | cons x xs ih => exact plus_sound _ _ (pure_sound _) ih

def dot : List Int → List Int → Trace
  | w::ws,x::xs => plus (mul w x) (dot ws xs)
  | _,_ => PrimitiveWidth.pure 0

theorem dot_value (ws xs : List Int) : (dot ws xs).out = dotInt ws xs := by
  induction ws generalizing xs with
  | nil => rfl
  | cons w ws ih => cases xs <;> simp [dot,plus_value,PrimitiveWidth.pure,mul_value,dotInt,ih]

theorem dot_sound (ws xs : List Int) : allSound (dot ws xs) := by
  induction ws generalizing xs with
  | nil => exact pure_sound _
  | cons w ws ih =>
      cases xs with
      | nil => exact pure_sound _
      | cons x xs => exact plus_sound _ _ (mul_sound _ _) (ih _)

def hinge (x k : Int) : Trace := combine (sub x k) (chooseMax 0)

theorem hinge_value (x k : Int) : (hinge x k).out = Program.act true (x-k) := by
  simp [hinge,combine,sub,chooseMax,issue,value,Program.act,Controlled.relu]
  split <;> split <;> omega

theorem hinge_sound (x k : Int) : allSound (hinge x k) :=
  combined_sound _ _ (sub_sound _ _) (max_sound _ _)

def pieces (x : Int) : Cell18.Knots → Trace
  | [] => PrimitiveWidth.pure 0
  | (k,w)::ks => plus (times (PrimitiveWidth.pure w) (hinge x k)) (pieces x ks)

theorem pieces_value (x : Int) (ks : Cell18.Knots) :
    (pieces x ks).out = Cell18.pieces x ks := by
  induction ks with
  | nil => rfl
  | cons p ks ih => cases p; simp [pieces,plus_value,times_value,PrimitiveWidth.pure,hinge_value,ih,Cell18.pieces]

theorem pieces_sound (x : Int) (ks : Cell18.Knots) : allSound (pieces x ks) := by
  induction ks with
  | nil => exact pure_sound _
  | cons p ks ih =>
      cases p with
      | mk k w => exact plus_sound _ _ (times_sound _ _ (pure_sound _) (hinge_sound _ _)) ih

def affine (sc : Nat) (bias : Int) (ws xs : List Int) : Trace :=
  combine (plus (PrimitiveWidth.pure bias) (dot ws xs)) (round (sc : Int))

theorem affine_value (sc : Nat) (bias : Int) (ws xs : List Int) (hs : sc ≠ 0) :
    (affine sc bias ws xs).out = Delta.nearest (sc : Int) (bias+dotInt ws xs) := by
  have hp : (0:Int) < (sc:Int) := by omega
  simp [affine,combine,plus_value,PrimitiveWidth.pure,dot_value,round_value _ _ hp]

theorem affine_sound (sc : Nat) (bias : Int) (ws xs : List Int) (hs : sc ≠ 0) :
    allSound (affine sc bias ws xs) :=
  combined_sound _ _ (plus_sound _ _ (pure_sound _) (dot_sound _ _))
    (round_sound _ _ (by omega))

def product (sc : Nat) (x y : Int) : Trace :=
  combine (mul x y) (round (sc : Int))

theorem product_value (sc : Nat) (x y : Int) (hs : sc ≠ 0) :
    (product sc x y).out = Delta.nearest (sc : Int) (x*y) := by
  have hp : (0:Int) < (sc:Int) := by omega
  simp [product,combine,mul_value,round_value _ _ hp]

theorem product_sound (sc : Nat) (x y : Int) (hs : sc ≠ 0) :
    allSound (product sc x y) := combined_sound _ _ (mul_sound _ _) (round_sound _ _ (by omega))

def denominator (sc eps : Nat) (d : Int) : Trace :=
  combine (PrimitiveWidth.abs d) fun m =>
    combine (chooseMax (effScale19 eps) m) fun den =>
      mul den (effScale19 sc)

theorem denominator_value (sc eps : Nat) (u d : Int) :
    (denominator sc eps d).out = layerNormDenom19 sc eps [u,d] := by
  simp [denominator,combine,PrimitiveWidth.abs,chooseMax,issue,value,mul_value,layerNormDenom19,layerNormRawMag19]
  have he : (if effScale19 eps < iabs d then iabs d else effScale19 eps) =
      (if iabs d < effScale19 eps then effScale19 eps else iabs d) := by
    split <;> split <;> omega
  rw [he]

theorem denominator_sound (sc eps : Nat) (d : Int) : allSound (denominator sc eps d) :=
  combined_sound _ _ (abs_sound _) (combined_sound _ _ (max_sound _ _) (mul_sound _ _))

def normalizeNode (sc eps : Nat) (gamma beta u d : Int) : Trace :=
  combine (denominator sc eps d) fun den =>
    combine (mul gamma u) fun num =>
      combine (round den num) (add beta)

theorem normalizeNode_value (sc eps : Nat) (gamma beta u d : Int) :
    (normalizeNode sc eps gamma beta u d).out =
      beta+Delta.nearest (layerNormDenom19 sc eps [u,d]) (gamma*u) := by
  simp [normalizeNode,combine,denominator_value sc eps u,mul_value,round_value,layerNormDenom19_pos,add,issue,value]

theorem normalizeNode_sound (sc eps : Nat) (gamma beta u d : Int) :
    allSound (normalizeNode sc eps gamma beta u d) := by
  have hd : 0 < (denominator sc eps d).out := by
    rw [denominator_value sc eps u]
    exact layerNormDenom19_pos _ _ _
  exact combined_sound _ _ (denominator_sound _ _ _)
    (combined_sound _ _ (mul_sound _ _)
      (combined_sound _ _ (round_sound _ _ hd) (add_sound _ _)))

def pwl (sc : Nat) (bias : Int) (ks : Cell18.Knots) (x : Int) : Trace :=
  combine (plus (PrimitiveWidth.pure bias) (pieces x ks)) (round (effScale19 sc))

theorem pwl_value (sc : Nat) (bias : Int) (ks : Cell18.Knots) (x : Int) :
    (pwl sc bias ks x).out = evalPWL19 sc bias ks x := by
  simp [pwl,combine,plus_value,PrimitiveWidth.pure,pieces_value,round_value,effScale19_pos,evalPWL19]

theorem pwl_sound (sc : Nat) (bias : Int) (ks : Cell18.Knots) (x : Int) :
    allSound (pwl sc bias ks x) :=
  combined_sound _ _ (plus_sound _ _ (pure_sound _) (pieces_sound _ _))
    (round_sound _ _ (effScale19_pos _))

def operator (inputs : Array Int) (op : MultiOp19) (ps : List Int) : Option Trace :=
  match op with
  | .inputSlot i => match ps with | [] => (inputs[i]?).map PrimitiveWidth.pure | _ => none
  | .constVal w => match ps with | [] => some (PrimitiveWidth.pure w) | _ => none
  | .affineDot sc bias ws =>
      if sc=0 then none else if ws.length=ps.length then some (affine sc bias ws ps) else none
  | .elemMul sc =>
      if sc=0 then none else match ps with | [x,y] => some (product sc x y) | _ => none
  | .layerNorm sc eps gamma beta =>
      if sc=0 || eps=0 then none else
        match ps with | [u,d] => some (normalizeNode sc eps gamma beta u d) | _ => none
  | .pwlUnary sc bias ks =>
      if sc=0 then none else match ps with | [x] => some (pwl sc bias ks x) | _ => none
  | .residualAdd => match ps with | [] => none | _::_ => some (sum ps)

theorem op_value (inputs : Array Int) (op : MultiOp19) (ps : List Int) :
    (operator inputs op ps).map Trace.out = evalMultiOpArrayChecked19 inputs op ps := by
  cases op with
  | inputSlot i => cases ps <;> simp [operator,evalMultiOpArrayChecked19,PrimitiveWidth.pure,Option.map_map,Function.comp_def]
  | constVal w => cases ps <;> simp [operator,evalMultiOpArrayChecked19,PrimitiveWidth.pure]
  | affineDot sc bias ws =>
      by_cases hz : sc=0
      · simp [operator,evalMultiOpArrayChecked19,hz]
      · by_cases h : ws.length=ps.length
        · simp [operator,evalMultiOpArrayChecked19,hz,h,dotIntChecked_eq_some _ _ h,affine_value _ _ _ _ hz]
        · simp [operator,evalMultiOpArrayChecked19,hz,h,dotIntChecked_mismatch_none _ _ h]
  | elemMul sc =>
      by_cases hz : sc=0
      · simp [operator,evalMultiOpArrayChecked19,hz]
      · cases ps with
        | nil => simp [operator,evalMultiOpArrayChecked19,hz]
        | cons x xs => cases xs with
          | nil => simp [operator,evalMultiOpArrayChecked19,hz]
          | cons y ys => cases ys <;> simp [operator,evalMultiOpArrayChecked19,hz,product_value _ _ _ hz]
  | layerNorm sc eps gamma beta =>
      by_cases hz : sc=0 ∨ eps=0
      · simp [operator,evalMultiOpArrayChecked19,hz]
      · cases ps with
        | nil => simp [operator,evalMultiOpArrayChecked19,hz]
        | cons x xs => cases xs with
          | nil => simp [operator,evalMultiOpArrayChecked19,hz]
          | cons y ys => cases ys <;> simp [operator,evalMultiOpArrayChecked19,hz,normalizeNode_value]
  | pwlUnary sc bias ks =>
      by_cases hz : sc=0
      · simp [operator,evalMultiOpArrayChecked19,hz]
      · cases ps with
        | nil => simp [operator,evalMultiOpArrayChecked19,hz]
        | cons x xs => cases xs <;> simp [operator,evalMultiOpArrayChecked19,hz,pwl_value]
  | residualAdd => cases ps <;> simp [operator,evalMultiOpArrayChecked19,sum_value]

theorem op_sound (inputs : Array Int) (op : MultiOp19) (ps : List Int) (t : Trace)
    (h : operator inputs op ps = some t) : allSound t := by
  cases op with
  | inputSlot i =>
    cases ps <;> simp [operator] at h
    cases hv : inputs[i]? <;> simp [hv] at h
    subst t; exact pure_sound _
  | constVal w => cases ps <;> simp [operator] at h
                  subst t; exact pure_sound _
  | affineDot sc bias ws =>
      by_cases hz : sc=0
      · simp [operator,hz] at h
      · by_cases he : ws.length=ps.length
        · simp [operator,hz,he] at h; subst t; exact affine_sound _ _ _ _ hz
        · simp [operator,hz,he] at h
  | elemMul sc =>
      by_cases hz : sc=0
      · simp [operator,hz] at h
      · cases ps with
        | nil => simp [operator,hz] at h
        | cons x xs => cases xs with
          | nil => simp [operator,hz] at h
          | cons y ys => cases ys <;> simp [operator,hz] at h
                         subst t; exact product_sound _ _ _ hz
  | layerNorm sc eps gamma beta =>
      by_cases hz : sc=0 ∨ eps=0
      · simp [operator,hz] at h
      · cases ps with
        | nil => simp [operator,hz] at h
        | cons x xs => cases xs with
          | nil => simp [operator,hz] at h
          | cons y ys => cases ys <;> simp [operator,hz] at h
                         subst t; exact normalizeNode_sound _ _ _ _ _ _
  | pwlUnary sc bias ks =>
      by_cases hz : sc=0
      · simp [operator,hz] at h
      · cases ps with
        | nil => simp [operator,hz] at h
        | cons x xs => cases xs <;> simp [operator,hz] at h
                       subst t; exact pwl_sound _ _ _ _
  | residualAdd => cases ps <;> simp [operator] at h
                   subst t; exact sum_sound _

end OperatorTrace
