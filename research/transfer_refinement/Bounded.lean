import Trials
import Kernel

namespace Bounded
open Fast Flow SystemProof EndToEnd Evolution Interfaces Total

variable {X Z I O K J R H : Type} [DecidableEq I] [DecidableEq O]

/-- One artifact per accepted revision. The same sealed program has to
    satisfy both the original business theorem and the mixed-source bound.
    Offline attempts (including rejections) are charged in addition. -/
theorem refinement
    (p : Subject X Z I O K) (schema : Kernel.Schema I J) (A : Int)
    (operators : Frozen.Ground p (Kernel.family p.cfg.front schema) A)
    (f : Format X Z I O K) (b : Release.Budget) (w : Policy X)
    (r : R → Trial X I) (audit : Audit R H) (fields : R → Assets.Manifest)
    (files : ∀ k, Release.Admission f b w (fields k) (job p (r k)))
    (grammar : Grammar (original p)) (sense : sensor (original p))
    {u : Interfaces.Task X K} (v : Verifier (original p) u)
    (noDrop : conserved (original p) u) (depth : w.rank p.base.start ≤ w.fuel)
    {i m n paid k} (log : Trials.Log p r w audit i m n paid k)
    (life : Nat) (prepaid : paid + b.total ≤ life) (x : X) (hx : p.base.start x) :
    let q := job p (r k)
    let a := r k
    let obsRows := rows (skeleton p) a
    audit.actual k audit.primary + m ≤ audit.actual i audit.primary ∧
    (∀ j, audit.actual k j ≤ audit.actual i j) ∧
    m ≤ n ∧ n ≤ paid ∧
    q.fit.code = 0 ∧ q.fit.ops = Recover.compileGraph obsRows ∧
    Recover.bill obsRows = Recover.work obsRows + obsRows.length ∧
    (∀ op, op ∈ q.fit.ops → ∀ side, Trials.fits a.width (op.bias side) ∧
      ∀ edge, edge ∈ op.fan → Trials.fits (a.width+1) (edge.weight side)) ∧
    Realization f (fields k) q u w x ∧
    (∀ s, funds q s →
      (gate (net q s) 1 → (p.base.config s).permit) ∧
      ∀ j, (p.base.config s).protect j → result (net q s) j = cached (net q s) j) ∧
    (∀ s, Reach q s → funds q s → ∀ y, s y → ∀ j,
      LegalAnonymizer.Spec.DistillationBound.iabs
        (Mixed.reference p (Frozen.signals p (Kernel.family p.cfg.front schema)) y j - score q s j) ≤ A + radiusAt q s j) ∧
    ∀ t y z, (t,y,z) ∈ tree f (fields k) q w.fuel x →
      paid + (b.reader + Meter.spent f (fields k) q x t) ≤ life ∧
      ∀ rival, allowedRival q rival →
        Mixed.regret p (Frozen.signals p (Kernel.family p.cfg.front schema)) a rival q.start x t ≤
          (w.fuel : Int) * ((w.err+w.err)+(A+A)) := by
  have link := Frozen.alignment p (Kernel.family p.cfg.front schema) operators
  obtain ⟨chain,width,used,attempts⟩ := Trials.simplify p r w audit log
  obtain ⟨descent,kept,_,cert,protect,total⟩ :=
    Release.endToEnd f b w p.base (src p) (design p.d) (Cover.versions p r)
      audit fields files grammar sense v noDrop depth chain x hx
  have inputs : Inputs (job p (r k)) := by
    apply inputsOf _ (liftGrammar (original p) (revision (skeleton p) (r k)) grammar)
    exact fun s hs => sense s ((sameDomain (original p) (revision (skeleton p) (r k)) s).mp hs)
  obtain ⟨zero,ops,_⟩ := oneFile p (r k)
  refine ⟨descent,kept,used,attempts,zero,ops,Recover.invoice _,
    Trials.encoded _ _ width,cert,protect,?_,?_⟩
  · intro s hs fund y hy j
    exact Mixed.point p _ link (r k) inputs hs fund y hy j
  · intro t y z mem
    obtain ⟨_,_,_,report,_⟩ := cert.actual t y z mem
    exact ⟨Nat.le_trans (Nat.add_le_add_left (total t y z mem) paid) prepaid,
      Mixed.trajectory p _ link (r k) report⟩

end Bounded
