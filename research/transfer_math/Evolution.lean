import Interfaces

namespace Evolution
open Flow Interfaces EndToEnd Program SystemProof LegalAnonymizer.Spec.DistillationBound
variable {X Z I O K R J : Type} [DecidableEq I]

/- A release cannot change probes, truth, obligations, powers or dynamics.
   It can change layout, bit depth and dataflow configuration. -/
structure Revision (X I : Type) where
  bits : Nat
  layout : Nat → List (Op I)
  config : (X → Prop) → Instance I
  setup : Nat
  overhead : Nat

def install (p : Job X Z I O K) (r : Revision X I) : Job X Z I O K :=
  { p with fit := { p.fit with bits := r.bits, decode := r.layout },
           config := fun s => { r.config s with
             protect := fun i => (p.config s).protect i ∨ (r.config s).protect i
             permit := (p.config s).permit ∧ (r.config s).permit },
           setup := r.setup, overhead := r.overhead }

variable (p : Job X Z I O K) (versions : R → Revision X I)
theorem inherited (r : Revision X I) (s : X → Prop) (f : funds (install p r) s) :
    let u := net (install p r) s
    (gate u 1 → (p.config s).permit) ∧
    ∀ i, (p.config s).protect i → result u i = cached u i := by
  exact ⟨fun h => h.2.2.1.1.1,
    fun i hi => (joint _ f).protectedHead i (Or.inl hi)⟩

omit [DecidableEq I] in
theorem sameDomain (r : Revision X I) (s : X → Prop) :
    Reach (install p r) s ↔ Reach p s := by
  constructor
  · intro h
    induction h with
    | start live => exact .start live
    | advance _ law live ih => exact .advance ih law live
  · intro h
    induction h with
    | start live => exact .start live
    | advance _ law live ih => exact .advance ih law live

def liftGrammar (r : Revision X I) (g : Grammar p) : Grammar (install p r) :=
  ⟨g.size,g.encode,g.decode,g.generate,
    fun s hs => g.bounded s ((sameDomain p r s).mp hs),
    fun s hs => g.inverse s ((sameDomain p r s).mp hs)⟩

structure Audit (R J : Type) where
  actual : R → J → Nat
  low : R → J → Nat
  high : R → J → Nat
  primary : J
  external : ∀ r j, low r j ≤ actual r j ∧ actual r j ≤ high r j

/-- Even a discharged original requirement retains its proof obligation. -/
def conserved (u : Task X K) :=
  ∀ x a o y, p.rights x a → p.transfer x a o y →
    ∀ k, u.required x k → u.required y k

theorem keepOriginal {u : Task X K} (noDrop : conserved p u)
    {n : Nat} {s d : X → Prop} {x z : X} {t : History I O X}
    (run : Path p n s x t d z) (log : checks p s x t) :
    ∀ k, u.required x k → u.required z k := by
  induction run with
  | stop _ => exact fun _ h => h
  | send _ step _ ih =>
    rw [checks] at log
    intro k needed
    exact ih log.2.2.2.2.2 k (noDrop _ _ _ _ log.2.1 step k needed)

structure Policy (X : Type) where
  rank : (X → Prop) → Nat
  cap : Nat
  err : Int
  fuel : Nat
  limit : Nat
  bits : Nat

variable (w : Policy X)
structure Eligible (r : R) : Prop where
  bits : (versions r).bits ≤ w.bits
  limit : (versions r).setup + allowance (install p (versions r)) w.cap w.fuel ≤ w.limit
  bounds : Limits (install p (versions r)) w.cap w.err
  progress : Local (install p (versions r)) w.rank

variable (e : Audit R J)

inductive Chain : R → Nat → R → Prop where
  | beginAt {r} : Eligible p versions w r → Chain r 0 r
  | accept {r m b c} : Chain r m b → Eligible p versions w c →
      (∀ j, e.high c j ≤ e.low b j) →
      e.high c e.primary < e.low b e.primary → Chain r (m+1) c

theorem descent {r m c} (chain : Chain p versions w e r m c) :
    Eligible p versions w c ∧ (∀ j, e.actual c j ≤ e.actual r j) ∧
      e.actual c e.primary + m ≤ e.actual r e.primary := by
  induction chain with
  | beginAt ok => exact ⟨ok,fun _ => Nat.le_refl _,by omega⟩
  | @accept m b c _ ok protectedLoss strict ih =>
    refine ⟨ok,?_,?_⟩
    · intro j
      exact Nat.le_trans (e.external c j).2
        (Nat.le_trans (protectedLoss j) (Nat.le_trans (e.external b j).1 (ih.2.1 j)))
    · have prev := ih.2.2
      have a := (e.external b e.primary).1
      have h := (e.external c e.primary).2
      omega

/-- A single theorem even after an arbitrary number of accepted proposals.
    Apply to each prefix to cover every installed intermediate version. -/
theorem lifecycle (g : Grammar p) (h : sensor p) {u : Task X K}
    (v : Verifier p u) (noDrop : conserved p u) (depth : w.rank p.start ≤ w.fuel)
    {r m c} (chain : Chain p versions w e r m c) (x : X) (hx : p.start x) :
    let q := install p (versions c)
    e.actual c e.primary + m ≤ e.actual r e.primary ∧
    (∀ j, e.actual c j ≤ e.actual r j) ∧
    (versions c).bits ≤ w.bits ∧
    Delivery q u w.cap w.err w.fuel x ∧
    ∀ t d z, Path q w.fuel p.start x t d z →
      ready q d ∧ met u z ∧ (∀ k, u.required x k → u.holds z k) ∧
      q.setup + charge q p.start x t ≤ w.limit := by
  let q := install p (versions c)
  obtain ⟨ok,safe,lowerBound⟩ := descent p versions w e chain
  have sense : sensor q := fun s hs => h s ((sameDomain p (versions c) s).mp hs)
  have verifyQ : Verifier q u := ⟨v.anchor,v.cover,v.sound⟩
  have noDropQ : conserved q u := noDrop
  have report := deliver q (liftGrammar p (versions c) g) sense verifyQ ok.bounds w.fuel x hx
  refine ⟨lowerBound,safe,ok.bits,report,?_⟩
  intro t d z run
  have facts := report.execution.every t d z run
  have done := facts.1.success w.rank (progress q sense ok.progress) depth
  have endGoal := (report.business t d z run).1 done
  have original := keepOriginal q noDropQ run facts.1.log
  exact ⟨done,endGoal,fun k needed => endGoal.2 k (original k needed),
    Nat.le_trans facts.2.1 ok.limit⟩

end Evolution
