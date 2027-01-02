import Spine19
import BitPrimitives500
namespace Composite500
open Spine19 BitPrimitives500

instance (w : Nat) (v : Int) : Decidable (Binary.span w v) := by unfold Binary.span; infer_instance

inductive Op where
  | add | sub | mul | maximum | nearest | absolute | relu
  deriving DecidableEq

def Op.eval : Op→Int→Int→Int
  | .add,a,b=>a+b
  | .sub,a,b=>a-b
  | .mul,a,b=>a*b
  | .maximum,a,b=>if a<b then b else a
  | .nearest,a,b=>Delta.nearest a b
  | .absolute,a,_=>iabs a
  | .relu,a,_=>Program.act true a

def Op.value (w : Nat) : Op→Int→Int→Int
  | .add,a,b=>(addScan w a b 0).value
  | .sub,a,b=>(addScan (w+1) a (-b) 0).value
  | .mul,a,b=>Binary.mul w a b
  | .nearest,a,b=>Binary.nearest w a b
  | o,a,b=>o.eval a b

def Op.domain (w : Nat) (o : Op) (a b : Int) : Prop :=
  Binary.span w a ∧ Binary.span w b ∧
  (o=.nearest → 0<a ∧ -(2^w:Int)<b)

instance (w : Nat) (o : Op) (a b : Int) : Decidable (o.domain w a b) := by
  unfold Op.domain Binary.span
  infer_instance

def Op.fee (w : Nat) : Op→Int→Int→Nat
  | .add,a,b=>Binary.scanFee w (addScan w a b 0).calls
  | .sub,a,b=>Binary.scanFee (w+1) (addScan (w+1) a (-b) 0).calls
  | .mul,a,b=>Binary.scanFee w (Binary.times a w b).calls
  | .nearest,a,b=>Binary.scanFee w (Binary.divide a (w+1) (b+a/2)).calls
  | _,_,_=>128*Binary.frameBits w

structure Result where
  value : Int
  fee : Nat

def Op.run (w : Nat) (o : Op) (a b : Int) : Option Result :=
  if o.domain w a b then
    let v:=o.value w a b
    if Binary.span w v then some ⟨v,o.fee w a b⟩ else none
  else none

theorem op_value_exact (w : Nat) (o : Op) (a b : Int)
    (h : o.domain w a b) : o.value w a b=o.eval a b := by
  cases o with
  | add=>simp [Op.value,Op.eval,(add_scan_exact w a b 0).1]
  | sub=>simp [Op.value,Op.eval,(add_scan_exact (w+1) a (-b) 0).1,Int.sub_eq_add_neg]
  | mul=>exact (Binary.product_scan a w b h.2.1).1
  | nearest=>exact Binary.nearest_eq w a b ⟨(h.2.2 rfl).1,h.1.2⟩ ⟨(h.2.2 rfl).2,h.2.1.2⟩
  | maximum=>rfl
  | absolute=>rfl
  | relu=>rfl

theorem op_run_exact (w : Nat) (o : Op) (a b : Int) (r : Result)
    (h : o.run w a b=some r) :
    r.value=o.eval a b ∧ Binary.span w r.value ∧ r.fee=o.fee w a b := by
  unfold Op.run at h
  split at h
  next hd =>
    dsimp only at h
    split at h
    next hv =>
      cases h
      exact ⟨op_value_exact w o a b hd,hv,rfl⟩
    next => contradiction
  next => contradiction

theorem op_run_accept (w : Nat) (o : Op) (a b : Int)
    (h : o.domain w a b) (hs : Binary.span w (o.eval a b)) :
    o.run w a b=some ⟨o.eval a b,o.fee w a b⟩ := by
  simp [Op.run,h,op_value_exact _ _ _ _ h,hs]

inductive Expr where
  | literal (v : Int)
  | input (index : Nat)
  | bin (o : Op) (a b : Expr)

def Expr.eval (a : Array Int) : Expr→Int
  | .literal v=>v
  | .input i=>(a[i]?).getD 0
  | .bin o x y=>o.eval (x.eval a) (y.eval a)

def Expr.run (a : Array Int) (aw w : Nat) : Expr→Option Result
  | .literal v=> if Binary.span w v then some ⟨v,w+1⟩ else none
  | .input i=>do
    let r←readWord a aw w i
    if Binary.span w r.value then some ⟨r.value,r.addressReads+r.payloadBits⟩ else none
  | .bin o x y=>do
    let u←x.run a aw w
    let v←y.run a aw w
    let t←o.run w u.value v.value
    pure ⟨t.value,u.fee+v.fee+t.fee⟩

theorem read_sound (a : Array Int) (aw w i : Nat) (r : ReadResult)
    (h : readWord a aw w i=some r) : r.value=(a[i]?).getD 0 ∧ r.addressReads=aw ∧ r.payloadBits=w+1 := by
  by_cases hi : i<2^aw
  · rw [read_word_exact a aw w i hi] at h
    cases h
    exact ⟨rfl,rfl,rfl⟩
  · rw [read_word_reject a aw w i (by omega)] at h
    contradiction

theorem expr_run_sound (a : Array Int) (aw w : Nat) (e : Expr) (r : Result)
    (h : e.run a aw w=some r) : r.value=e.eval a ∧ Binary.span w r.value := by
  induction e generalizing r with
  | literal v=>
    simp only [Expr.run] at h
    split at h
    next hv => cases h; exact ⟨rfl,hv⟩
    next => contradiction
  | input i=>
    cases eq : readWord a aw w i with
    | none=>simp [Expr.run,eq] at h
    | some v=>
      simp only [Expr.run,eq] at h
      change (if Binary.span w v.value then some ⟨v.value,v.addressReads+v.payloadBits⟩ else none)=some r at h
      split at h
      next hv => cases h; exact ⟨(read_sound a aw w i v eq).1,hv⟩
      next=>contradiction
  | bin o x y ix iy=>
    cases hx : x.run a aw w with
    | none=>simp [Expr.run,hx] at h
    | some u=>
      cases hy : y.run a aw w with
      | none=>simp [Expr.run,hx,hy] at h
      | some v=>
        cases ht : o.run w u.value v.value with
        | none=>simp [Expr.run,hx,hy,ht] at h
        | some t=>
          simp [Expr.run,hx,hy,ht] at h
          subst r
          obtain ⟨he,hs,_⟩:=op_run_exact w o u.value v.value t ht
          exact ⟨by simp only [Expr.eval];rw [← (ix _ hx).1,← (iy _ hy).1,he],hs⟩

def dot : List Int→List Int→Expr
  | x::xs,y::ys=>.bin .add (.bin .mul (.literal x) (.literal y)) (dot xs ys)
  | _,_=>.literal 0

def sum : List Int→Expr
  | []=>.literal 0
  | x::xs=>.bin .add (.literal x) (sum xs)

def hinges (x : Int) : Cell18.Knots→Expr
  | []=>.literal 0
  | (k,v)::rest=>.bin .add
    (.bin .mul (.literal v) (.bin .relu (.bin .sub (.literal x) (.literal k)) (.literal 0)))
    (hinges x rest)

def rawMag : List Int→Expr
  | _::d::_=>.bin .absolute (.literal d) (.literal 0)
  | [u]=>.bin .absolute (.literal u) (.literal 0)
  | []=>.literal 0

def gate (o : MultiOp19) (p : List Int) : Expr :=
  match o with
  | .inputSlot i=>.input i
  | .constVal v=>.literal v
  | .affineDot s b ws=>.bin .nearest (.literal (effScale19 s)) (.bin .add (.literal b) (dot ws p))
  | .elemMul s=>match p with
    | x::y::_=>.bin .nearest (.literal (effScale19 s)) (.bin .mul (.literal x) (.literal y))
    | [x]=>.bin .nearest (.literal (effScale19 s)) (.literal x)
    | []=>.literal 0
  | .layerNorm s f γ β=>.bin .add (.literal β)
      (.bin .nearest (.bin .mul (.bin .maximum (rawMag p) (.literal (effScale19 f))) (.literal (effScale19 s)))
        (.bin .mul (.literal γ) (.literal ((p[0]?).getD 0))))
  | .pwlUnary s b ks=>.bin .nearest (.literal (effScale19 s))
    (.bin .add (.literal b) (hinges ((p[0]?).getD 0) ks))
  | .residualAdd=>sum p

theorem dot_exact (a : Array Int) (xs ys : List Int) : (dot xs ys).eval a=dotInt xs ys := by
  induction xs generalizing ys with
  | nil=>rfl
  | cons x xs ih=>cases ys <;> simp [dot,Expr.eval,Op.eval,ih]

theorem sum_exact (a : Array Int) (xs : List Int) : (sum xs).eval a=listSumInt xs := by
  induction xs with
  | nil=>rfl
  | cons x xs ih=>simp [sum,Expr.eval,Op.eval,listSumInt,ih]

theorem hinges_exact (a : Array Int) (x : Int) (ks : Cell18.Knots) :
    (hinges x ks).eval a=Cell18.pieces x ks := by
  induction ks with
  | nil=>rfl
  | cons p rest ih=>rcases p with ⟨k,v⟩; simp [hinges,Expr.eval,Op.eval,Cell18.pieces,ih]

theorem raw_mag_exact (a : Array Int) (p : List Int) :
    (rawMag p).eval a=layerNormRawMag19 p := by
  cases p with
  | nil=>rfl
  | cons x xs=>cases xs <;> rfl

theorem gate_exact (a : Array Int) (o : MultiOp19) (p : List Int) :
    (gate o p).eval a=evalMultiOpArray19 a o p := by
  rw [evalMultiOpArray19_eq_toList]
  cases o with
  | inputSlot i=>simp [gate,Expr.eval,evalMultiOp19]
  | constVal v=>rfl
  | affineDot s b ws=>simp [gate,Expr.eval,Op.eval,evalMultiOp19,dot_exact]
  | elemMul s=>cases p with
    | nil=>rfl
    | cons x xs=>cases xs <;> rfl
  | layerNorm s f γ β=>simp [gate,Expr.eval,Op.eval,evalMultiOp19,layerNormDenom19,raw_mag_exact]
  | pwlUnary s b ks=>simp [gate,Expr.eval,Op.eval,evalMultiOp19,evalPWL19,hinges_exact]
  | residualAdd=>exact sum_exact a p

theorem gate_bits_exact (a : Array Int) (aw w : Nat) (o : MultiOp19) (p : List Int)
    (r : Result) (h : (gate o p).run a aw w=some r) :
    r.value=evalMultiOpArray19 a o p ∧ Binary.span w r.value := by
  obtain ⟨he,hs⟩:=expr_run_sound a aw w _ r h
  exact ⟨he.trans (gate_exact a o p),hs⟩

end Composite500
