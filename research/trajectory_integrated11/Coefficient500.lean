import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring
import Flow500
namespace Coefficient500
open Spine19 GroupD19 Composite500 BitPrimitives500 Flow500
open scoped BigOperators

/-- A finite local composition of linear gates; coefficients are obtained by
executing the actual composition once on each coordinate basis vector. -/
inductive Lin (m : Nat) where
  | zero
  | port (i : Fin m)
  | add (x y : Lin m)
  | scale (c : Int) (x : Lin m)

def Lin.eval {m : Nat} (v : Fin m→Int) : Lin m→Int
  | .zero=>0
  | .port i=>v i
  | .add x y=>x.eval v+y.eval v
  | .scale c x=>c*x.eval v

def basis {m : Nat} (i : Fin m) (j : Fin m) : Int := if j=i then 1 else 0

def coeff {m : Nat} (e : Lin m) (i : Fin m) : Int := e.eval (basis i)

theorem linear_expand {m : Nat} (e : Lin m) (v : Fin m→Int) :
    e.eval v=∑ i,coeff e i*v i := by
  induction e with
  | zero=>simp [Lin.eval,coeff]
  | port j=>
    simp [Lin.eval,coeff,basis]
  | add x y hx hy=>
    simp only [Lin.eval,coeff] at *
    rw [hx,hy,← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    ring
  | scale c x hx=>
    simp only [Lin.eval,coeff] at *
    rw [hx,Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    ring

def Lin.lower {m : Nat} : Lin m→Expr
  | .zero=>.literal 0
  | .port i=>.input i
  | .add x y=>.bin .add x.lower y.lower
  | .scale c x=>.bin .mul (.literal c) x.lower

def vecArray {m : Nat} (v : Fin m→Int) : Array Int := (List.ofFn v).toArray

theorem vec_read {m : Nat} (v : Fin m→Int) (i : Fin m) :
    ((vecArray v)[i.val]?).getD 0=v i := by
  simp [vecArray,List.getElem?_ofFn,i.isLt]

theorem lower_exact {m : Nat} (e : Lin m) (v : Fin m→Int) :
    e.lower.eval (vecArray v)=e.eval v := by
  induction e with
  | zero=>rfl
  | port i=>exact vec_read v i
  | add x y hx hy=>simp [Lin.lower,Lin.eval,Expr.eval,Op.eval,hx,hy]
  | scale c x hx=>simp [Lin.lower,Lin.eval,Expr.eval,Op.eval,hx]

def extract {m : Nat} (e : Lin m) (aw w : Nat) : List (Fin m)→Option ReadVector
  | []=>some ⟨[],0⟩
  | i::is=>do
    let p←e.lower.run (vecArray (basis i)) aw w
    let q←extract e aw w is
    pure ⟨p.value::q.values,p.fee+q.fee⟩

theorem extract_exact {m : Nat} (e : Lin m) (aw w : Nat) (is : List (Fin m))
    (r : ReadVector) (h : extract e aw w is=some r) :
    r.values=is.map (coeff e) := by
  induction is generalizing r with
  | nil=>simp [extract] at h;subst r;rfl
  | cons i is ih=>
    cases hp : e.lower.run (vecArray (basis i)) aw w with
    | none=>simp [extract,hp] at h
    | some p=>
      cases hq : extract e aw w is with
      | none=>simp [extract,hp,hq] at h
      | some q=>
        simp [extract,hp,hq] at h
        subst r
        simp only [List.map_cons]
        rw [(expr_run_sound _ _ _ _ _ hp).1,lower_exact,ih _ hq]
        rfl

theorem extract_all {m : Nat} (e : Lin m) (aw w : Nat)
    (r : ReadVector) (h : extract e aw w (List.finRange m)=some r) :
    r.values=List.ofFn (coeff e) := by
  rw [extract_exact _ _ _ _ _ h]
  simp [List.finRange,Function.comp_def]

theorem zip_ofFn {m : Nat} (p : Fin m→Nat) (j : Fin m→Int) :
    zipEdges19 (List.ofFn p) (List.ofFn j)=List.ofFn (fun i=>(p i,j i)) := by
  induction m with
  | zero=>rfl
  | succ m ih=>simp only [List.ofFn_succ,zipEdges19]; rw [ih]

theorem edge_sum {m : Nat} (a : Array Int) (p : Fin m→Nat) (j : Fin m→Int) :
    evalEdgeDPArray19 a (List.ofFn (fun i=>(p i,j i)))=∑ i,j i*(a[p i]?).getD 0 := by
  induction m with
  | zero=>simp [evalEdgeDPArray19]
  | succ m ih=>
    rw [List.ofFn_succ,Fin.sum_univ_succ]
    simp only [evalEdgeDPArray19]
    rw [ih]
    cases a[p 0]? <;> rfl

/-- The compiler must actually calculate every coefficient, and check equality
to the old ordered edge table; no discarded or silently merged ports. -/
def verify (n : MultiNode19) (e : Lin n.parents.length) (aw w : Nat) : Option ReadVector := do
  let r←extract e aw w (List.finRange n.parents.length)
  if r.values=n.jacobian then pure r else none

theorem verify_sound (n : MultiNode19) (e : Lin n.parents.length) (aw w : Nat)
    (r : ReadVector) (h : verify n e aw w=some r) :
    n.jacobian=List.ofFn (coeff e) ∧ r.values=n.jacobian := by
  cases hs : extract e aw w (List.finRange n.parents.length) with
  | none=>simp [verify,hs] at h
  | some q=>
    unfold verify at h
    rw [hs] at h
    change (if q.values=n.jacobian then some q else none)=some r at h
    split at h
    next he=>
      cases h
      exact ⟨he.symm.trans (extract_all _ _ _ _ hs),he⟩
    next=>contradiction

theorem checked_composite_edges (n : MultiNode19) (e : Lin n.parents.length)
    (aw w : Nat) (r : ReadVector) (h : verify n e aw w=some r)
    (a : Array Int) :
    evalEdgeDPArray19 a (nodeEdges19 n)=e.eval (fun i=>(a[n.parents[i.val]]?).getD 0) := by
  have he := (verify_sound _ _ _ _ _ h).1
  have hp : n.parents=List.ofFn (fun i : Fin n.parents.length=>n.parents[i.val]) := (List.ofFn_getElem).symm
  unfold nodeEdges19
  rw [he]
  -- The actual parent list is reconstructed in exactly its original order.
  have hz := zip_ofFn (fun i : Fin n.parents.length=>n.parents[i.val]) (coeff e)
  rw [List.ofFn_getElem] at hz
  rw [hz,edge_sum]
  exact (linear_expand e _).symm

/-- Explicit nontrivial nested gate used for calibration: c*(x+y)+d*y;
ordered basis extraction preserves shared second-port contribution. -/
def exampleGate (c d : Int) : Lin 2 :=
  .add (.scale c (.add (.port 0) (.port 1))) (.scale d (.port 1))

theorem example_coeff (c d : Int) :
    coeff (exampleGate c d) 0=c ∧ coeff (exampleGate c d) 1=c+d := by
  simp [coeff,exampleGate,Lin.eval,basis]

theorem example_gate (c d x y : Int) :
    (exampleGate c d).eval (fun i=>if i=0 then x else y)=c*x+(c+d)*y := by
  simp [exampleGate,Lin.eval]
  ring

end Coefficient500
