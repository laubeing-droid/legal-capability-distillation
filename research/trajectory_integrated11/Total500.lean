import Coefficient500
namespace Total500
open Spine19 GroupD19 Composite500 BitPrimitives500 Flow500 Coefficient500

theorem span_box (w : Nat) (x : Int) (h : Binary.span w x) : Binary.box (2^w) x := by
  unfold Binary.span Binary.box at *
  omega

theorem power_pos (w : Nat) : 1≤(2^w:Int) := by have hp : 0 < (2^w:Int) := Int.pow_pos (by omega); omega

/-- Actual nested adder, multiply and divide frame magnitudes, not just final
row magnitudes. All successful wires must fit the selected output width. -/
theorem add_intermediate (w : Nat) (a b : Int) (ha : Binary.span w a) (hb : Binary.span w b) :
    AddRoom (4*(2^w:Int)+4) w a b 0 :=
  add_room _ _ _ _ _ (power_pos w) (span_box _ _ ha) (span_box _ _ hb) (by omega) ha hb

theorem sub_intermediate (w : Nat) (a b : Int) (ha : Binary.span w a) (hb : Binary.span w b) :
    AddRoom (4*(2^w:Int)+4) (w+1) a (-b) 0 := by
  have hs := span_box _ _ hb
  apply add_room _ _ _ _ _ (power_pos w) (span_box _ _ ha)
  · unfold Binary.box at *
    omega
  · omega
  · unfold Binary.span at *
    rw [Int.pow_succ]
    omega
  · unfold Binary.span at *
    rw [Int.pow_succ]
    omega

theorem mul_intermediate (w : Nat) (a b : Int) (ha : Binary.span w a) (hb : Binary.span w b) :
    Binary.timesRoom (2*((2^w:Int)*2^w)) a w b :=
  (multiplication_exact_room _ _ _ _ (power_pos w) (span_box _ _ ha) (span_box _ _ hb) hb).2.2

theorem nearest_intermediate (w : Nat) (a b : Int) (h : Op.domain w .nearest a b) :
    Binary.divRoom (2*(2*2^w)) a (w+1) (b+a/2) :=
  (Binary.peak w a b ⟨(h.2.2 rfl).1,h.1.2⟩ ⟨(h.2.2 rfl).2,h.2.1.2⟩).1

theorem add_fee_exact (w : Nat) (a b : Int) :
    Op.fee w .add a b=Binary.scanFee w (w+1) := by
  simp [Op.fee,(add_scan_exact w a b 0).2]

theorem sub_fee_exact (w : Nat) (a b : Int) :
    Op.fee w .sub a b=Binary.scanFee (w+1) (w+2) := by
  simp [Op.fee,(add_scan_exact (w+1) a (-b) 0).2]

theorem mul_fee_bound (w : Nat) (a b : Int) (h : Op.domain w .mul a b) :
    Op.fee w .mul a b≤Binary.fee w :=
  Binary.mul_fee w a b h.2.1

theorem nearest_fee_bound (w : Nat) (a b : Int) (h : Op.domain w .nearest a b) :
    Op.fee w .nearest a b≤Binary.fee w :=
  Binary.nearest_fee w a b ⟨(h.2.2 rfl).1,h.1.2⟩ ⟨(h.2.2 rfl).2,h.2.1.2⟩

/-- Explicitly stated width condition per actual intermediate, rather
than assuming final integer width suffices or expanding a failed job. -/
def ExprFits (a : Array Int) (aw w : Nat) : Expr→Prop
  | .literal v=>Binary.span w v
  | .input i=>i<2^aw ∧ Binary.span w ((a[i]?).getD 0)
  | .bin o x y=>ExprFits a aw w x∧ExprFits a aw w y∧
    o.domain w (x.eval a) (y.eval a)∧Binary.span w (o.eval (x.eval a) (y.eval a))

theorem expr_accept (a : Array Int) (aw w : Nat) (e : Expr) (h : ExprFits a aw w e) :
    ∃ r, e.run a aw w=some r ∧ r.value=e.eval a := by
  induction e with
  | literal v=>exact ⟨⟨v,w+1⟩,by simp [Expr.run,show Binary.span w v from h],rfl⟩
  | input i=>
    obtain ⟨hi,hv⟩ := h
    exact ⟨⟨(a[i]?).getD 0,aw+(w+1)⟩,by simp [Expr.run,read_word_exact a aw w i hi,hv],rfl⟩
  | bin o x y ihx ihy=>
    obtain ⟨hx,hy,hd,hs⟩:=h
    obtain ⟨u,hu,hue⟩:=ihx hx
    obtain ⟨v,hv,hve⟩:=ihy hy
    have hp := op_run_accept w o (x.eval a) (y.eval a) hd hs
    refine ⟨⟨o.eval (x.eval a) (y.eval a),u.fee+v.fee+o.fee w (x.eval a) (y.eval a)⟩,?_,rfl⟩
    simp [Expr.run,hu,hv,hue,hve,hp]

structure Recipe where
  node : MultiNode19
  internal : Lin node.parents.length

/-- Every chosen coefficient execution also pays basis-vector construction,
copy-out and comparison against the old ordered integer coefficient list.
This is a structural bit-visit accounting model; allocator/IO not implicit. -/
def verifyFee (r : Recipe) (aw w : Nat) : Option Nat :=
  if 0<w ∧ r.node.parents.length≤2^aw then do
    let p←verify r.node r.internal aw w
    let m:=r.node.parents.length
    pure (p.fee+m*m*(aw+w+1)+m*(2*(w+1)+aw)+aw+w+1)
  else none

theorem verify_fee_sound (r : Recipe) (aw w f : Nat) (h : verifyFee r aw w=some f) :
    ∃ q, verify r.node r.internal aw w=some q ∧
      r.node.jacobian=List.ofFn (coeff r.internal) ∧
      f=q.fee+r.node.parents.length*r.node.parents.length*(aw+w+1)+
        r.node.parents.length*(2*(w+1)+aw)+aw+w+1 := by
  unfold verifyFee at h
  split at h
  next hs=>
    cases hq : verify r.node r.internal aw w with
    | none=>simp [hq] at h
    | some q=>
      simp [hq] at h
      subst f
      exact ⟨q,rfl,(verify_sound _ _ _ _ _ hq).1,by simp only [Nat.add_assoc]⟩
  next=>contradiction

def allCoefficients (aw w : Nat) : List Recipe→Option Nat
  | []=>some 0
  | r::rs=>do
    let f←verifyFee r aw w
    let fs←allCoefficients aw w rs
    pure (f+fs)

theorem coefficients_sound (aw w : Nat) (rs : List Recipe) (f : Nat)
    (h : allCoefficients aw w rs=some f) :
    ∀ r∈rs, r.node.jacobian=List.ofFn (coeff r.internal) := by
  induction rs generalizing f with
  | nil=>simp
  | cons r rs ih=>
    cases hf : verifyFee r aw w with
    | none=>simp [allCoefficients,hf] at h
    | some p=>
      cases ht : allCoefficients aw w rs with
      | none=>simp [allCoefficients,hf,ht] at h
      | some q=>
        intro x hx
        rcases List.mem_cons.mp hx with e|e
        · subst x
          obtain ⟨_,_,he,_⟩:=verify_fee_sound r aw w p hf
          exact he
        · exact ih q ht x e

structure BatchResult where
  primalTable : Array Int
  sensitivity : List (Array Int)
  gateFee : Nat
  coefficientFee : Nat
  propagationFee : Nat

def BatchResult.total (r : BatchResult) : Nat := r.gateFee+r.coefficientFee+r.propagationFee

/-- One actual primal computation, one checked local expansion of every node,
then actual bit-priced sensitivity rows for each requested source. -/
def batch (rs : List Recipe) (input : Array Int) (aw w : Nat) (sources : List Nat) :
    Option BatchResult := do
  let g:=rs.map (·.node)
  let p←primal input aw w g #[]
  let c←allCoefficients aw w rs
  let s←allRows g aw w sources
  pure ⟨p.table,s.tables,p.fee,c,s.fee⟩

theorem batch_sound (rs : List Recipe) (input : Array Int) (aw w : Nat) (sources : List Nat)
    (r : BatchResult) (h : batch rs input aw w sources=some r) :
    r.primalTable=evalMultiArray19 (rs.map (·.node)) input ∧
    r.sensitivity=(MultiSource500.allRows (rs.map (·.node)) sources).map (·.table) ∧
    (∀ q∈rs,q.node.jacobian=List.ofFn (coeff q.internal)) ∧
    ∃ p c s, primal input aw w (rs.map (·.node)) #[]=some p ∧
      allCoefficients aw w rs=some c ∧ allRows (rs.map (·.node)) aw w sources=some s ∧
      r.total=p.fee+c+s.fee := by
  cases hp : primal input aw w (rs.map (·.node)) #[] with
  | none=>simp [batch,hp] at h
  | some p=>
    cases hc : allCoefficients aw w rs with
    | none=>simp [batch,hp,hc] at h
    | some c=>
      cases hs : allRows (rs.map (·.node)) aw w sources with
      | none=>simp [batch,hp,hc,hs] at h
      | some s=>
        simp [batch,hp,hc,hs] at h
        subst r
        exact ⟨primal_exact _ _ _ _ _ _ hp,all_rows_exact _ _ _ _ _ hs,
          coefficients_sound _ _ _ _ hc,p,c,s,rfl,rfl,rfl,rfl⟩

end Total500
