import Fast

namespace Cover
open Fast Flow Evolution EndToEnd Interfaces SystemProof Program
open LegalAnonymizer.Spec.DistillationBound
variable {I X O K Z : Type} [DecidableEq I]

def toll (f : Compiler.Fit Z I) (z : Z) (i : I) (j : Nat) :=
  2 * (f.cost i).d z ((f.probes i).site j) + ((f.probes i).hi j - (f.probes i).lo j)

/-- A small reconstruction error alone cannot replace the old robust
    radius. Pay for transport to a measured site and back. -/
theorem convert (f : Compiler.Fit Z I) (z : Z) (i : I) (j : Nat)
    (measured : Inverse.seen (f.probes i) j) (r : Int)
    (fit : iabs (f.teacher z i - f.mid z i) ≤ r) :
    f.error z i ≤ r + toll f z i j := by
  apply (Compiler.riskBound f f.code z i _).mpr
  intro a ha
  let y := (f.probes i).site j
  have lo := ha.1 y z
  have hi := ha.1 z y
  have ta := ha.2 j measured
  have tl := (f.sound i).1 y z
  have th := (f.sound i).1 z y
  have tb := (f.sound i).2 j measured
  dsimp only at tl th tb
  rw [(f.cost i).sym y z] at lo tl
  have m := (iabs_le_iff _ _).mp fit
  change iabs (a z - f.mid z i) ≤ _
  apply (iabs_le_iff _ _).mpr
  unfold toll
  unfold y at *
  omega

variable (p : Subject X Z I O K) (a : Trial X I)

def centerBank (s : X → Prop) := seed (p.d.center (p.base.encode s))
def reference (s : X → Prop) := seedAt p (p.base.encode s)
def bridgeCost (s : X → Prop) (i : I) (j : Nat) :=
  recurrence p a (centerBank p s) (a.inputRadius s) i +
  toll (job p a).fit (p.base.encode s) i j

noncomputable def upper (s : X → Prop) (i : I) (j : Nat) :=
  p.base.blur s i + bridgeCost p a s i j + deviation (net (job p a) s) i

structure Survey (j : (X → Prop) → I → Nat) : Prop where
  ports : instruments p a
  residual : ∀ s, Reach (job p a) s → openFor (job p a) s →
    remainder a.eta (witnesses p a) (reference p s)
  inputs : ∀ s, Reach (job p a) s → openFor (job p a) s →
    Near (reference p s) (centerBank p s) (a.inputRadius s)
  site : ∀ s, Reach (job p a) s → openFor (job p a) s →
    ∀ i, (obs (job p a)).legal s i → Inverse.seen ((job p a).fit.probes i) (j s i)

theorem radii {j : (X → Prop) → I → Nat} (survey : Survey p a j)
    (s : X → Prop) (reach : Reach (job p a) s) (active : openFor (job p a) s)
    (i : I) (law : (obs (job p a)).legal s i) :
    radiusAt (job p a) s i ≤ upper p a s i (j s i) := by
  have h := wiringBound p a survey.ports (p.base.encode s) (centerBank p s)
    (a.inputRadius s) (survey.residual s reach active) (survey.inputs s reach active) true i
  have k := convert (job p a).fit (p.base.encode s) i (j s i) (survey.site s reach active i law)
    (recurrence p a (centerBank p s) (a.inputRadius s) i) h
  exact Int.add_le_add (Int.add_le_add (Int.le_refl _) k) (Int.le_refl _)

/-- Only a priori bills, site checks, witnesses and observations. No
    prediction of which action will be sent, or of a future receipt. -/
structure Screen (w : Policy X) (j : (X → Prop) → I → Nat) : Prop where
  survey : Survey p a j
  pay : a.fixed + fitCost (skeleton p) a + allowance (job p a) w.cap w.fuel ≤ w.limit
  nn : 0 ≤ w.err
  fundsAll : ∀ s, Reach (job p a) s → envelope (net (job p a) s) ≤ w.cap
  prec : ∀ s, Reach (job p a) s → openFor (job p a) s →
    ∀ i, (obs (job p a)).legal s i → upper p a s i (j s i) ≤ w.err
  positive : ∀ s, Reach (job p a) s → ¬ ready (job p a) s → 0 < w.rank s
  afford : ∀ s, Reach (job p a) s → ¬ ready (job p a) s → funds (job p a) s
  option : ∀ s, Reach (job p a) s → ¬ ready (job p a) s → ∃ i, (obs (job p a)).legal s i
  margin : ∀ s, Reach (job p a) s → ¬ ready (job p a) s →
    ∀ i, (obs (job p a)).legal s i → ∀ o, (obs (job p a)).possible s i o →
    w.rank s ≤ w.rank (Flow.next (job p a) s i o) →
    ∃ k, (obs (job p a)).legal s k ∧
      w.err + w.err < lo (job p a) s k - hi (job p a) s i

variable {R : Type}
def versions (r : R → Trial X I) (k : R) := revision (skeleton p) (r k)

theorem admission (r : R → Trial X I) (k : R) (w : Policy X) (j : (X → Prop) → I → Nat)
    (ok : Screen p (r k) w j) : Eligible (original p) (versions p r) w k := by
  have acc (s : X → Prop) (rs : Reach (job p (r k)) s) (op : openFor (job p (r k)) s)
      (i : I) (law : (obs (job p (r k))).legal s i) :
      radiusAt (job p (r k)) s i ≤ w.err :=
    Int.le_trans (radii p _ ok.survey s rs op i law) (ok.prec s rs op i law)
  refine ⟨Nat.zero_le _,ok.pay,⟨ok.nn,ok.fundsAll,acc⟩,
    ⟨ok.positive,ok.afford,ok.option,?_⟩⟩
  intro s rs unresolved i law o live stop
  obtain ⟨k',legal,sep⟩ := ok.margin s rs unresolved i law o live stop
  have step := acc s rs ⟨unresolved,ok.afford s rs unresolved⟩
  exact ⟨k',legal,Int.lt_of_le_of_lt (Int.add_le_add (step k' legal) (step i law)) sep⟩

end Cover
