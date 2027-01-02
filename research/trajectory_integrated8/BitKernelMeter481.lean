import PrefixMeter481
import GroupE19
namespace BitKernelMeter481
open Spine19 GroupE19 PrefixMeter481

def fired (es : List Event) : Bool := es.any fun e => e.stage == .operator

def nodeBill (wb bw fan rc : Nat) (n : MultiNode19) (es : List Event) : CostVec19 :=
 if fired es then dagNodeArrayCost19 wb bw fan rc n else CostVec19.zero

private theorem zero_le (a : CostVec19) : leCostVec19 CostVec19.zero a := by
 unfold leCostVec19 CostVec19.zero; simp

private theorem zero_add (a : CostVec19) : CostVec19.add CostVec19.zero a=a := by cases a;simp [CostVec19.zero,CostVec19.add]

def kernelLoop (wb bw fan rc : Nat) (inputs : Array Int) : MultiDAG19→Array Int→Option (Array Int)×CostVec19
 | [],acc=>(some acc,CostVec19.zero)
 | n::ns,acc=>
    let r:=PrefixMeter481.step inputs acc n
    let b:=nodeBill wb bw fan rc n r.2
    match r.1 with
    | none=>(none,b)
    | some a=>
      let next:=kernelLoop wb bw fan rc inputs ns a
      (next.1,CostVec19.add b next.2)

def kernelRun (wb bw fan rc : Nat) (inputs : Array Int) (g : MultiDAG19) : Option (Array Int)×CostVec19 :=
 let a:=guard inputs.size 0 g
 if a.1 then kernelLoop wb bw fan rc inputs g #[] else (none,CostVec19.zero)

theorem fired_checked (inputs acc : Array Int) (node : MultiNode19) (h : fired (PrefixMeter481.step inputs acc node).2=true) :
 ∃ ps, gatherParentsArrayChecked19 acc node.parents=some ps ∧ checkDomainBoxes19 node.domainBox ps=true := by
 unfold PrefixMeter481.step at h
 by_cases e:node.jacobian.length=node.parents.length
 · simp only [e,if_true] at h
   cases g:gatherParentsArrayChecked19 acc node.parents with
   | none=>simp [g,fired] at h
   | some ps=>
     by_cases c:(boxes node.domainBox ps).1=true
     · exact ⟨ps,rfl,(boxes_same _ _).symm ▸ c⟩
     · simp [g,c,fired] at h
 · simp [e,fired] at h

theorem kernelLoop_same (wb bw fan rc : Nat) (inputs : Array Int) (g : MultiDAG19) (a : Array Int) :
 (kernelLoop wb bw fan rc inputs g a).1=evalMultiLoopArrayChecked19 inputs g a := by
 induction g generalizing a with
 | nil=>rfl
 | cons n ns ih=>simp only [kernelLoop,evalMultiLoopArrayChecked19,step_same];cases e:evalMultiStepArrayChecked19 inputs a n <;> simp [ih]

theorem kernelRun_same (wb bw fan rc : Nat) (inputs : Array Int) (g : MultiDAG19) :
 (kernelRun wb bw fan rc inputs g).1=evalMultiArrayChecked19 g inputs := by
 unfold kernelRun evalMultiArrayChecked19 WellFormedDAG19
 simp only [guard_same];split <;> simp [kernelLoop_same]

theorem nodeBill_bound (wb bw fan rc : Nat) (n : MultiNode19) (es : List Event) :
 leCostVec19 (nodeBill wb bw fan rc n es) (dagNodeArrayCost19 wb bw fan rc n) := by
 unfold nodeBill;split
 · exact leCostVec19_refl _
 · exact zero_le _

theorem kernelLoop_bound (wb bw fan rc : Nat) (inputs : Array Int) (g : MultiDAG19) (a : Array Int) :
 leCostVec19 (kernelLoop wb bw fan rc inputs g a).2 (dagNodesCost19 wb bw fan rc g) := by
 induction g generalizing a with
 | nil=>exact leCostVec19_refl _
 | cons n ns ih=>
   unfold kernelLoop dagNodesCost19
   have h:=nodeBill_bound wb bw fan rc n (PrefixMeter481.step inputs a n).2
   cases e:PrefixMeter481.step inputs a n with
   | mk v es=>
     rw [e] at h
     change leCostVec19 (nodeBill wb bw fan rc n es) (dagNodeArrayCost19 wb bw fan rc n) at h
     cases v with
     | none=>
       dsimp only
       have f:=leCostVec19_add h (zero_le (dagNodesCost19 wb bw fan rc ns))
       rw [show CostVec19.add (nodeBill wb bw fan rc n es) CostVec19.zero = nodeBill wb bw fan rc n es by cases nodeBill wb bw fan rc n es;simp [CostVec19.add,CostVec19.zero]] at f
       exact f
     | some b=>exact leCostVec19_add h (ih b)

theorem kernelRun_bound (wb bw fan rc : Nat) (inputs : Array Int) (g : MultiDAG19) :
 leCostVec19 (kernelRun wb bw fan rc inputs g).2 (dagNodesCost19 wb bw fan rc g) := by
 unfold kernelRun;dsimp only;split
 · exact kernelLoop_bound _ _ _ _ _ _ _
 · exact zero_le _

theorem actual_dot_width (wb fan : Nat) (inputs acc : Array Int) (node : MultiNode19)
 (scaleDiv : Nat) (bias : Int) (ws : List Int) (hop : node.op=.affineDot scaleDiv bias ws)
 (fit : nodeWeightsAndBoxesFit19 wb fan node=true) (called : fired (PrefixMeter481.step inputs acc node).2=true) :
 ∃ ps, gatherParentsArrayChecked19 acc node.parents=some ps ∧
  iabs (bias+dotInt ws ps) ≤ ((2^dotWidenedAccBits19 wb fan:Nat):Int) := by
 obtain ⟨ps,g,box⟩:=fired_checked inputs acc node called
 refine ⟨ps,g,?_⟩
 simp only [nodeWeightsAndBoxesFit19,hop,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at fit
 exact affineDotCertifiedAccBitBound19 wb fan bias ws node.domainBox ps fit.2.1.1 fit.2.1.2 fit.2.2 fit.1.1 box

-- A single recursive call yields the actual square-root value, count, and maximum midpoint visited.
structure SqrtTrace where
 val : Nat
 steps : Nat
 maxMid : Nat

def sqrtLoop : Nat→Nat→Nat→Nat→SqrtTrace
 | 0,l,_,_=>⟨l,0,0⟩
 | k+1,l,h,n=>
    let mid := (l+h)/2
    let r:=if mid*mid≤n then sqrtLoop k mid h n else sqrtLoop k l mid n
    ⟨r.val,r.steps+1,max mid r.maxMid⟩

theorem sqrt_value (k l h n : Nat) : (sqrtLoop k l h n).val=bisectSqrtInterval19 k l h n := by
 induction k generalizing l h with
 | zero=>rfl
 | succ k ih=>simp only [sqrtLoop,bisectSqrtInterval19];split <;> simp only [ih]

theorem sqrt_steps (k l h n : Nat) : (sqrtLoop k l h n).steps=k := by
 induction k generalizing l h with
 | zero=>rfl
 | succ k ih=>simp only [sqrtLoop];split <;> simp only [ih]

theorem sqrt_mid_bound (k l h n : Nat) (lh : l≤h) : (sqrtLoop k l h n).maxMid≤h := by
 induction k generalizing l h with
 | zero=>exact Nat.zero_le _
 | succ k ih=>
    simp only [sqrtLoop]
    have lo : l≤(l+h)/2:=by omega
    have hi : (l+h)/2≤h:=by omega
    split
    · exact Nat.max_le.mpr ⟨hi,ih _ _ hi⟩
    · exact Nat.max_le.mpr ⟨hi,Nat.le_trans (ih _ _ lo) hi⟩

theorem sqrt_square_fit (bits n : Nat) :
 (sqrtLoop bits 0 (2^bits) n).maxMid*(sqrtLoop bits 0 (2^bits) n).maxMid≤2^bits*2^bits := by
 have q:=sqrt_mid_bound bits 0 (2^bits) n (Nat.zero_le _)
 exact Nat.mul_le_mul q q

theorem sqrt_matches (bits n : Nat) (bound : n<2^bits*2^bits) :
 (sqrtLoop bits 0 (2^bits) n).val=intSqrt19 n ∧
 (sqrtLoop bits 0 (2^bits) n).steps=bits := by
 rw [sqrt_value,sqrt_steps]
 exact ⟨fastIntSqrt19_eq_intSqrt19 bits n bound,rfl⟩

-- Shared vector normalization executes the common variance and square root exactly once.
structure NormTrace where
 result : List Int
 sumRows : Nat
 varianceRows : Nat
 outputRows : Nat
 root : SqrtTrace

def norm (bits scaleDiv epsFloor : Nat) (gamma beta : Int) (xs : List Int) : NormTrace :=
 let k:=xs.length
 let sx:=listSumInt xs
 let var:=k*(sumSqCenteredShared19 k sx xs).toNat
 let f:=if epsFloor=0 then 1 else epsFloor
 let root:=sqrtLoop bits 0 (2^bits) (var+f*f)
 let den:=(root.val:Int)*effScale19 scaleDiv
 let out:=xs.map fun xi=>beta+Delta.nearest den (gamma*(k:Int)*centerCoord19 k sx xi)
 ⟨out,k,k,k,root⟩

theorem norm_value_same (bits sc eps : Nat) (g b : Int) (xs : List Int) :
 (norm bits sc eps g b xs).result=execSharedLayerNormVec19 bits sc eps g b xs := by
 simp [norm,execSharedLayerNormVec19,sqrt_value,fastIntSqrt19]

theorem norm_counts (bits sc eps : Nat) (g b : Int) (xs : List Int) :
 (norm bits sc eps g b xs).sumRows=xs.length ∧ (norm bits sc eps g b xs).varianceRows=xs.length ∧
 (norm bits sc eps g b xs).outputRows=xs.length ∧ (norm bits sc eps g b xs).root.steps=bits := by simp [norm,sqrt_steps]

theorem norm_actual_width (bw dim sc eps : Nat) (g b : Int) (xs : List Int)
 (hLen : xs.length≤2^dim) (hIn : ∀x∈xs,iabs x≤((2^bw:Nat):Int))
 (hEps : (if eps=0 then 1 else eps)≤2^(bw+2*dim+1)) :
 (norm (layerNormWidenedAccBits19 bw dim) sc eps g b xs).result=fullLayerNormVec19 sc eps g b xs ∧
 (norm (layerNormWidenedAccBits19 bw dim) sc eps g b xs).root.steps=layerNormWidenedAccBits19 bw dim := by
 rw [norm_value_same]
 exact ⟨(execSharedLayerNormVec19_eq_and_bitBound19 bw dim sc eps g b xs hLen hIn hEps).2.2,(norm_counts _ _ _ _ _ _).2.2.2⟩

end BitKernelMeter481
