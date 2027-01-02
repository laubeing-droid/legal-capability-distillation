import StrictStack29
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.List.OfFn

namespace StrictStackInformation
open Spine19 Graph18 Cell18 StrictStack29

def constRule (right : Box) : Rule := ⟨.weight 0,.constant 7,⟨0,1⟩,right,0⟩
def wireRow (k : Nat) (c : Fin 4) : Node Rule :=
  ⟨k+c.val%2,k+c.val/2,constRule ⟨0,1⟩⟩

def wireRows : Nat → List (Fin 4) → Graph
  | _, [] => []
  | k, c::cs => wireRow k c :: wireRows (k+1) cs

def wireGraph {n : Nat} (a : Fin n → Fin 4) : Graph := wireRows 0 (List.ofFn a)

def zeroNode : MultiNode19 :=
  { parents := [], op := .constVal 7, domainBox := [], localDef := 0, jacobian := [], hessian2 := 0 }

theorem row_injective (k : Nat) : Function.Injective (wireRow k) := by
  intro x y h
  have l := congrArg Graph18.Node.lhs h
  have r := congrArg Graph18.Node.rhs h
  change k+x.val%2 = k+y.val%2 at l
  change k+x.val/2 = k+y.val/2 at r
  apply Fin.ext
  omega

theorem wires_injective (k : Nat) : Function.Injective (wireRows k) := by
  intro a
  induction a generalizing k with
  | nil =>
    intro b h
    cases b <;> simp [wireRows] at h ⊢
  | cons a as ih =>
    intro b h
    cases b with
    | nil => simp [wireRows] at h
    | cons b bs =>
      have h' := List.cons.inj h
      have eq := row_injective k h'.1
      have eq' := ih (k+1) h'.2
      simp [eq,eq']

theorem wireGraph_injective {n : Nat} : Function.Injective (@wireGraph n) := by
  intro a b h
  exact List.ofFn_injective (wires_injective 0 h)

theorem wire_readable (k : Nat) (cs : List (Fin 4)) : readable 2 k (wireRows k cs) = true := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    have a : k+c.val%2 < 2+k := by omega
    have b : k+c.val/2 < 2+k := by omega
    simp [wireRows,readable,wireRow,a,b,ih]

theorem wire_norm (m k : Nat) (cs : List (Fin 4)) :
    (embedGraph18Nodes m k (wireRows k cs)).map trim = List.replicate cs.length zeroNode := by
  induction cs generalizing k with
  | nil => rfl
  | cons c cs ih =>
    change trim (embedNode18 m k (wireRow k c)) ::
      (embedGraph18Nodes m (k+1) (wireRows (k+1) cs)).map trim = _
    rw [ih]
    rfl

theorem wire_collision {n : Nat} (a b : Fin n → Fin 4) :
    graph 2 (wireGraph a) = graph 2 (wireGraph b) := by
  simp [graph,wireGraph,embedGraph18WithInputs,List.map_append,wire_norm]

theorem wire_bits_min {n bits : Nat} (encode : Graph → Fin (2^bits))
    (decode : Fin (2^bits) → Graph)
    (h : ∀ a : Fin n → Fin 4, decode (encode (wireGraph a)) = wireGraph a) :
    2*n ≤ bits := by
  have inject : Function.Injective (fun a : Fin n → Fin 4 => encode (wireGraph a)) := by
    intro a b q
    apply wireGraph_injective
    change encode (wireGraph a) = encode (wireGraph b) at q
    exact (h a).symm.trans ((congrArg decode q).trans (h b))
  have bound := Fintype.card_le_of_injective _ inject
  simp at bound
  have e : (4:Nat)^n = 2^(2*n) := by rw [pow_mul]; rfl
  rw [e] at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

def bitVal (b : Bool) : Int := if b then 1 else 0

def boxRow (k : Nat) (b : Bool) : Node Rule :=
  ⟨2*k,2*k,constRule ⟨bitVal b,bitVal b⟩⟩

def boxRows : Nat → List Bool → Graph
  | _, [] => []
  | k,b::bs => boxRow k b :: boxRows (k+1) bs

def boxGraph {n : Nat} (b : Fin n → Bool) : Graph := boxRows 0 (List.ofFn b)

def probe {n : Nat} (b : Fin n → Bool) : List Int := (List.ofFn b).map bitVal

theorem box_norm (m k : Nat) (bs : List Bool) :
    (embedGraph18Nodes m k (boxRows k bs)).map trim = List.replicate bs.length zeroNode := by
  induction bs generalizing k with
  | nil => rfl
  | cons b bs ih =>
    change trim (embedNode18 m k (boxRow k b)) ::
      (embedGraph18Nodes m (k+1) (boxRows (k+1) bs)).map trim = _
    rw [ih]
    rfl

theorem box_collision {n : Nat} (a b : Fin n → Bool) :
    graph n (boxGraph a) = graph n (boxGraph b) := by
  simp [graph,boxGraph,embedGraph18WithInputs,List.map_append,box_norm]

private theorem boxes_append (xs : List Int) (a b : MultiDAG19) (acc : List Int) :
    allStepsInBoxLoop19 xs (a++b) acc =
      (allStepsInBoxLoop19 xs a acc && allStepsInBoxLoop19 xs b (evalMultiLoop19 xs a acc)) := by
  induction a generalizing acc with
  | nil => rfl
  | cons x a ih =>
    simp [allStepsInBoxLoop19,evalMultiLoop19,ih,Bool.and_assoc]

private theorem input_boxes (xs : List Int) (count k : Nat) (acc : List Int) :
    allStepsInBoxLoop19 xs (mkInputNodes19 count k) acc = true := by
  induction count generalizing k acc with
  | zero => rfl
  | succ n ih =>
    simp [mkInputNodes19,allStepsInBoxLoop19,checkDomainBoxes19,ih]

private theorem box_parent (n k : Nat) (h : k < n) :
    embedParents18 n k (2*k) (2*k) = [k,k] := by
  have d : stackOffsetToIdx19 n k (2*k) = some k := by
    unfold stackOffsetToIdx19
    have e : ¬2*k < k := by omega
    have f : 2*k < n+k := by omega
    simp [e,f,show 2*k-k=k by omega]
  simp [embedParents18,d]

private theorem expected_box (x : Int) (b : Bool) :
    checkDomainBoxes19 [⟨0,1⟩,⟨bitVal b,bitVal b⟩] [x,x] = true ↔ x = bitVal b := by
  cases b <;> simp [bitVal,checkDomainBoxes19] <;> omega

private theorem boxLoop (xs : List Int) (k : Nat) (bs : List Bool)
    (len : k+bs.length = xs.length) :
    allStepsInBoxLoop19 xs (embedGraph18Nodes xs.length k (boxRows k bs))
      (xs ++ List.replicate k 7) = true ↔ xs.drop k = bs.map bitVal := by
  induction bs generalizing k with
  | nil =>
    have e : k=xs.length := by simpa using len
    simp [boxRows,embedGraph18Nodes,allStepsInBoxLoop19,e]
  | cons b bs ih =>
    have lt : k < xs.length := by simp at len;omega
    have eq : k+1+bs.length=xs.length := by simp at len;omega
    simp only [boxRows,embedGraph18Nodes,allStepsInBoxLoop19,embedNode18,
      boxRow,constRule,box_parent xs.length k lt,List.map_cons,List.map_nil,
      List.getElem?_append_left lt,List.getElem?_eq_getElem lt,Option.getD_some]
    have st : evalMultiStep19 xs (xs++List.replicate k 7)
        (embedNode18 xs.length k (boxRow k b)) = xs++List.replicate (k+1) 7 := by
      simp only [evalMultiStep19,embedNode18,boxRow,constRule,embedCode18,evalMultiOp19]
      rw [List.append_assoc]
      congr 1
      exact (List.replicate_add k 1 (7:Int)).symm
    simp only [embedNode18,boxRow,constRule,box_parent xs.length k lt] at st
    rw [st, Bool.and_eq_true,expected_box,ih (k+1) eq]
    constructor
    · rintro ⟨h₁,h₂⟩
      exact (List.drop_eq_getElem_cons lt).trans (congrArg₂ List.cons h₁ h₂)
    · intro h
      exact List.cons.inj ((List.drop_eq_getElem_cons lt).symm.trans h)

theorem box_accepts_exact {n : Nat} (a b : Fin n → Bool) :
    AllNodesInDomainBox19 (embedGraph18WithInputs n (boxGraph a)) (probe b) = true ↔ a=b := by
  have len : (probe b).length = n := by simp [probe]
  unfold AllNodesInDomainBox19 embedGraph18WithInputs
  rw [boxes_append]
  have ib : allStepsInBoxLoop19 (probe b) (inputNodes19 n) [] = true := input_boxes _ _ _ _
  rw [ib,Bool.true_and]
  have ev : evalMultiLoop19 (probe b) (inputNodes19 n) [] = probe b := by
    simpa only [len] using (evalMulti19_inputNodes19 (probe b))
  rw [ev,boxGraph]
  have eq := boxLoop (probe b) 0 (List.ofFn a) (by simp [len])
  simp only [len,List.replicate_zero,List.append_nil,List.drop_zero] at eq
  rw [eq]
  unfold probe
  constructor
  · intro h
    apply List.ofFn_injective
    have be : Function.Injective bitVal := by intro a b;cases a <;> cases b <;> simp [bitVal]
    exact (List.map_injective_iff.mpr be h).symm
  · intro h; subst b; rfl

theorem box_bits_min {n bits : Nat} (encode : Graph → Fin (2^bits))
    (same : ∀ a b : Fin n → Bool, encode (boxGraph a) = encode (boxGraph b) →
      ∀ x : List Int, AllNodesInDomainBox19 (embedGraph18WithInputs n (boxGraph a)) x =
        AllNodesInDomainBox19 (embedGraph18WithInputs n (boxGraph b)) x) :
    n ≤ bits := by
  have inject : Function.Injective (fun a : Fin n → Bool => encode (boxGraph a)) := by
    intro a b h
    have x := (box_accepts_exact a a).mpr rfl
    rw [same a b h (probe a)] at x
    exact ((box_accepts_exact b a).mp x).symm
  have bound := Fintype.card_le_of_injective _ inject
  simp at bound
  exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp bound

end StrictStackInformation
