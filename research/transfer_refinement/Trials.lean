import Frozen

namespace Trials
open Evolution Fast Cover
variable {X Z I O K R J : Type} [DecidableEq I]

-- w magnitude bits plus sign, with one further bit for differences.
def fits (w : Nat) (v : Int) := -(2^(w) : Int) ≤ v ∧ v < (2^(w) : Int)
def width (l : List (Wiring.Port I)) (a : Trial X I) :=
  ∀ row, row ∈ rows l a → fits a.width row.origin ∧
    ∀ e, e ∈ row.tests → fits a.width e.2

omit [DecidableEq I] in
theorem encoded (l : List (Wiring.Port I)) (a : Trial X I) (h : width l a)
    (op : Program.Op I) (mem : op ∈ Recover.compileGraph (rows l a)) :
    ∀ side, fits a.width (op.bias side) ∧
      ∀ edge, edge ∈ op.fan → fits (a.width+1) (edge.weight side) := by
  obtain ⟨row,inside,rfl⟩ := List.mem_map.mp mem
  obtain ⟨b,m⟩ := h row inside
  intro side
  refine ⟨b,?_⟩
  intro edge seen
  change edge ∈ row.tests.map (fun e => Program.Edge.mk e.1 (fun _ => e.2-row.origin)) at seen
  obtain ⟨e,he,rfl⟩ := List.mem_map.mp seen
  have w := m e he
  change fits (a.width+1) (e.2-row.origin)
  unfold fits at *
  rw [Int.pow_succ]
  omega

variable (p : Subject X Z I O K) (r : R → Trial X I) (w : Policy X) (audit : Audit R J)

def offline (t : Trial X I) := 1 + t.fixed + fitCost (skeleton p) t

def priced (a : Trial X I) := a.width ≤ a.probeFee ∧ 1 ≤ a.bitFee

omit [DecidableEq I] in
theorem payload (l : List (Wiring.Port I)) (a : Trial X I) (h : priced a) :
    (a.width+1)*Recover.bill (rows l a) + (a.width+2)*Recover.work (rows l a)
      ≤ fitCost l a := by
  obtain ⟨low,high⟩ := h
  have two := Nat.mul_le_mul_right (a.width+1) (show 2 ≤ 1+a.bitFee by omega)
  unfold fitCost
  exact Nat.add_le_add (Nat.mul_le_mul_right _ (by omega))
    (Nat.mul_le_mul_right _ (by omega))

def ticket (k : R) := width (skeleton p) (r k) ∧
  priced (r k) ∧ ∃ j, Screen p (r k) w j

/- The extended log charges every attempt, including a rejection that
    leaves the accepted version unchanged. Operational replay costs are
    booked separately from this design-time audit. -/
inductive Log : R → Nat → Nat → Nat → R → Prop where
  | initial {k} : ticket p r w k → Log k 0 0 (offline p (r k)) k
  | rejected {i m n paid k} : Log i m n paid k →
      (t : Trial X I) → width (skeleton p) t → priced t →
      Log i m (n+1) (paid+offline p t) k
  | interrupted {i m n paid k} : Log i m n paid k →
      (consumed : Nat) → Log i m (n+1) (paid+1+consumed) k
  | approved {i m n paid k u} : Log i m n paid k →
      ticket p r w u →
      (∀ j, audit.high u j ≤ audit.low k j) →
      audit.high u audit.primary < audit.low k audit.primary →
      Log i (m+1) (n+1) (paid+offline p (r u)) u

theorem simplify {i m n paid k} (log : Log p r w audit i m n paid k) :
    Chain (original p) (versions p r) w audit i m k ∧
      width (skeleton p) (r k) ∧ priced (r k) ∧ m ≤ n ∧ n ≤ paid := by
  induction log with
  | initial ok =>
    obtain ⟨shape,price,j,h⟩ := ok
    exact ⟨.beginAt (admission p r _ w j h),shape,price,by omega,by omega⟩
  | rejected _ t _ _ ih =>
    obtain ⟨chain,shape,price,left,right⟩ := ih
    unfold offline
    exact ⟨chain,shape,price,by omega,by omega⟩
  | interrupted _ cost ih =>
    obtain ⟨chain,shape,price,left,right⟩ := ih
    exact ⟨chain,shape,price,by omega,by omega⟩
  | approved _ ok kept strict ih =>
    obtain ⟨chain,_,_,left,right⟩ := ih
    obtain ⟨shape,price,j,h⟩ := ok
    unfold offline
    exact ⟨.accept chain (admission p r _ w j h) kept strict, shape,price,by omega,by omega⟩

end Trials
