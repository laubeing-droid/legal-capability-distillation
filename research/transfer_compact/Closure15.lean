import Couple
import Cursor
import Veto
import Dispatch

namespace Closure15
open Clocked Bridge Fast Walk Flow EndToEnd Evolution Interfaces Total SystemProof
open LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {Y K J R H : Type} [DecidableEq J]

/- Everything below refers to a single image, posterior, source graph,
   calibration axis and paid revision. A query-only implementation gets
   materialized endpoint models, the visible coordinate and legal list.
   Its caller does not receive the port reader of the other branch. -/
theorem joint
    (d : Rig f J) (a : Slice f) (A B : Int)
    (p : Bind.Case f Y K) (init : Input f) (law : OriginLaw p.base init)
    (frontOK : Check d) (sealedOps : Seal.Checks (Bind.bindCase p init) d.net A)
    (fmt : Total.Format (State f Y) (Input f) (Reg f) Int K)
    (b : Release.Budget) (w : Policy (State f Y))
    (r : R → Trial (State f Y) (Reg f)) (audit : Audit R H) (fields : R → Assets.Manifest)
    (files : ∀ k, Release.Admission fmt b w (fields k) (machine p init (r k)))
    (grammar : Grammar (original (Bind.bindCase p init)))
    {u : Interfaces.Task (State f Y) K} (v : Verifier (original (Bind.bindCase p init)) u)
    (noDrop : conserved (original (Bind.bindCase p init)) u) (depth : w.rank p.base.start ≤ w.fuel)
    {i m n paid k} (log : Trials.Log (Bind.bindCase p init)
       (fun j => Bind.install p init (r j)) w audit i m n paid k)
    (domain : Couple.Domain d a (machine p init (r k)) B)
    (gap : Shadow.Margin (machine p init (r k)) a.c (Couple.index a (machine p init (r k)))
      (a.c.noise+B+A+w.err))
    (life : Nat) (prepaid : paid + b.total + Couple.room d a w.fuel ≤ life)
    (x : State f Y) (hx : p.base.start x) :
    let q := machine p init (r k)
    let c := Bind.install p init (r k)
    let obs := rows (skeleton (Bind.bindCase p init)) c
    let index := Couple.index a q
    audit.actual k audit.primary + m ≤ audit.actual i audit.primary ∧
    (∀ j, audit.actual k j ≤ audit.actual i j) ∧ m ≤ n ∧ n ≤ paid ∧
    q.fit.code = 0 ∧ q.fit.ops = Recover.compileGraph obs ∧
    (c.width+1)*Recover.bill obs+(c.width+2)*Recover.work obs ≤
      fitCost (skeleton (Bind.bindCase p init)) c ∧
    Surface.calls a.c < a.c.n+1 ∧
    Surface.calls a.c ≤ 2*(a.c.width*(a.c.width+1))+a.c.heads.length*(a.c.width+1) ∧
    Requests.Verified d a B ∧
    (∀ j, (j,Surface.extract a.c j) ∈ Surface.book a.c) ∧
    (∀ (z : Input f) ns s, Origin.load f z.val ns = some s →
      ns = f.code ∧ s = memory z) ∧
    (∀ (z : Input f) (j : Reg f), ∃ t, (memory z)[j.val]? = some (t,front z j) ∧
      t.version = f.version ∧ t.site+j.val+1 = f.code.length) ∧
    (∀ z j, q.fit.teacher z j =
      Mixed.eval false (expr d z j)) ∧
    Realization fmt (fields k) q u w x ∧
    (∀ s, funds q s →
      (gate (net q s) 1 → (p.base.config s).permit) ∧
      ∀ j, (p.base.config s).protect j → result (net q s) j = cached (net q s) j) ∧
    (∀ s, Reach q s → Dispatch.run (Dispatch.image a) a.c.heads (index s) (Flow.menu q s) =
      some (select q s) ∧ (Flow.menu q s).length ≤ a.c.heads.length) ∧
    (∀ s, Reach q s → Shadow.choose q a.c index s = select q s ∧
      ∀ y, s y →
        (net q s).old = Bind.coarse (front y.1) ∧
        (net q s).proposed = front y.1 ∧ (net q s).center = front y.1 ∧
        ∀ j, Result d B y.1 j ∧
        (funds q s → iabs (Bridge.score d y.1 j - Flow.score q s j) ≤
          B + (A + radiusAt q s j))) ∧
    (∀ t post z, (∃ l, (t,l,z) ∈ tree fmt (fields k) q w.fuel x ∧ Finite.view l = post) ↔
       Shadow.Route q a.c index w.fuel q.start x t post z) ∧
    ∀ t l z, (t,l,z) ∈ tree fmt (fields k) q w.fuel x →
      paid + (b.reader + Meter.spent fmt (fields k) q x t) +
        (Surface.cost a.c + Walk.spent d a x.1 t) ≤ life ∧
      ∀ rival, allowedRival q rival →
        expense d p init (r k) rival q.start x t ≤
          (w.fuel:Int)*((w.err+w.err)+(A+A)+(B+B)) := by
  let q := machine p init (r k)
  obtain ⟨descent,kept,attempts,price,zero,ops,_,_,minCost,tied,_,cert,protect,point,whole⟩ :=
    Bounded.refinement (Bind.bindCase p init) d.net A frontOK.env sealedOps
      fmt b w (fun j => Bind.install p init (r j)) audit fields files grammar
      (Bind.sensor p init law) v noDrop depth log (paid + b.total) (Nat.le_refl _) x hx
  have rowsOK := Couple.records d a frontOK domain
  have ch := (Trials.simplify _ _ _ _ log).1
  have limits : Limits q w.cap w.err := (Evolution.descent _ _ _ _ ch).1.bounds
  have near := Couple.transfer d a p init (r k) law domain rowsOK limits point
  have selected := Shadow.stable q a.c (Couple.index a q) _ near gap
  have cost := queryCap a domain.sparse
  refine ⟨descent,kept,attempts,price,zero,ops,minCost,cost.1,cost.2,
    Requests.confirm d a frontOK domain.docket,
    Surface.published a.c _ domain.surface,Veto.determined,Cursor.registered,?_,cert,protect,?_,?_,
    Shadow.treeRoutes q a.c (Couple.index a q) _ near gap cert hx,?_⟩
  · intro z j
    refine (tied z j).trans ?_
    have g := Seal.compile (Bind.bindCase p init) d.net sealedOps
    exact (Frozen.lower (front z) _ (d.net.plans j) (g.cacheAndGrid z j) (g.nodes z j)).symm
  · intro s hs
    refine ⟨?_,domain.menus s hs⟩
    exact (Dispatch.fromReads d a (Requests.confirm d a frontOK domain.docket) domain.surface
      (Couple.index a q s) (Flow.menu q s)).trans (congrArg some (selected s hs))
  · intro s hs
    refine ⟨selected s hs,?_⟩
    intro y hy
    obtain ⟨old,new,center⟩ := Bind.stages p init law (r k) s hs y hy
    refine ⟨old,new,center,?_⟩
    intro j
    have record := rowsOK s hs y hy j
    exact ⟨record,fun funded => distillation_pointwise_triangle _ _ _ _ _
      record.2.1 (point s hs funded y hy j)⟩
  · intro t l z mem
    have rep := (cert.actual t l z mem).2.2.2.1
    have base := whole t l z mem
    have run := Couple.life d a p init (r k) rowsOK hx rep
    refine ⟨Nat.le_trans (Nat.add_le_add base.1 (run (fun _ _ j => j)).1) prepaid,?_⟩
    intro rival allowed
    rw [Int.mul_add]
    exact Int.le_trans (run rival).2
      (Int.add_le_add (base.2 rival allowed) (Int.le_refl _))

end Closure15
