import Saving
import Balance
import Replay
import Closure15
import Blind

namespace Closure16
open Clocked Bridge Fast Walk Flow EndToEnd Evolution Interfaces Total SystemProof
open LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {Y K J R H : Type} [DecidableEq J]

-- Same legal, release, audit and numerical program as Closure15.
-- A certificate on the joined operational domain replaces the full axis.
set_option maxHeartbeats 850000 in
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
    (chart : Window.Chart f) (qs : Tickets.Points f) (ed : Cut.Plan f)
    (reg : Panel.Registry f Y) (auth : Scope.Authority f)
    (licensed : Scope.Licensed a chart qs ed reg auth)
    (host : Panel.Host d a chart (machine p init (r k)) reg)
    (F : Int) (ok : Attach.check d a chart qs ed init B (a.c.noise+F+A+w.err) F = true)
    (fan : Nat) (branch : ∀ y j,
      ((data fmt (fields k) (machine p init (r k))).env y j).length ≤ fan)
    (failures : List Tariff.Bill) (life : Nat)
    (prepaid : paid + b.total + Invoice.reserve d a chart qs ed w.fuel +
      Attach.extra d a chart qs reg init B (a.c.noise+F+A+w.err) F A w.fuel fan
        (data fmt (fields k) (machine p init (r k))).initial.length failures ≤ life)
    (x : State f Y) (hx : p.base.start x) :
    let q := machine p init (r k)
    let c := Bind.install p init (r k)
    let obs := rows (skeleton (Bind.bindCase p init)) c
    let index := Panel.index a chart q
    let backend := data fmt (fields k) q
    let E := a.c.noise+F+A+w.err
    let models := (Tickets.frozen a).c
    let suite := Cut.spec d a chart ed
    audit.actual k audit.primary + m ≤ audit.actual i audit.primary ∧
    (∀ j, audit.actual k j ≤ audit.actual i j) ∧ m ≤ n ∧ n ≤ paid ∧
    q.fit.code = 0 ∧ q.fit.ops = Recover.compileGraph obs ∧
    (c.width+1)*Recover.bill obs+(c.width+2)*Recover.work obs ≤
      fitCost (skeleton (Bind.bindCase p init)) c ∧
    Surface.calls models < a.c.n+1 ∧
    Surface.calls models + chart.rows.length*a.c.heads.length ≤ Price.probes a chart.rows ∧
    Replay.accept a chart (Replay.measure d a chart) = true ∧
    Tickets.Actual d a B qs ∧ (∀ j z, (j,z) ∈ qs → z = a.axis j) ∧
    (∀ i t, Cut.score a t i = Panel.value a t i ∧
       (Capacity16.build 0 (Cut.model a i).origin (Cut.model a i).sent).length ≤ a.c.fuel) ∧
    (Prune.spliceOK suite = true → ∀ t, (∀ j ∈ t, j ∈ Prune.selected suite) →
       Prune.good suite t = true → ∀ j ∈ Prune.selected suite, j ∈ t) ∧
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
    (∀ s, Reach q s → Shadow.choose q models index s = select q s ∧
      ∀ y, s y →
        Panel.Hit d a chart reg F E y ∧ Cut.Reduced d a chart ed y.1 F ∧
        Attach.guarded reg.bound (reg.current y) (reg.live y) (Dispatch.image a)
          (index s) (Flow.menu q s) = some (select q s) ∧
        (net q s).old = Bind.coarse (front y.1) ∧
        (net q s).proposed = front y.1 ∧ (net q s).center = front y.1 ∧
        ∀ j, Result d F y.1 j ∧
        (funds q s → iabs (Bridge.score d y.1 j - Flow.score q s j) ≤
          F + (A + radiusAt q s j))) ∧
    (∀ t post z, (∃ l, (t,l,z) ∈ tree fmt (fields k) q w.fuel x ∧ Finite.view l = post) ↔
       Shadow.Route q models index w.fuel q.start x t post z) ∧
    (∀ (old : Slice f) (G : Int), Couple.Domain d old q G →
      Shadow.Margin q old.c (Couple.index old q) (old.c.noise+G+A+w.err) →
      ∀ t post z, Shadow.Route q old.c (Couple.index old q) w.fuel q.start x t post z ↔
        Shadow.Route q models index w.fuel q.start x t post z) ∧
    (tree fmt (fields k) q w.fuel x).length ≤ (max fan 1)^w.fuel ∧
    Price.visits (Finite.machine backend) backend.env w.fuel backend.initial x ≤ Price.nodes fan w.fuel ∧
    (∀ size, Balance.Data d a chart qs ed reg init B E F A w.fuel fan backend.initial.length
       failures paid b.total size →
       paid + b.total + Invoice.reserve d a chart qs ed w.fuel +
       Attach.extra d a chart qs reg init B E F A w.fuel fan backend.initial.length failures ≤ size^79) ∧
    ∀ t l z, (t,l,z) ∈ tree fmt (fields k) q w.fuel x →
      l.length ≤ backend.initial.length * fan^t.length ∧
      paid + (b.reader + Meter.spent fmt (fields k) q x t) +
        Invoice.route d a chart qs ed w.fuel t.length +
        Attach.extra d a chart qs reg init B E F A w.fuel fan backend.initial.length failures ≤ life ∧
      ∀ rival, allowedRival q rival →
        expense d p init (r k) rival q.start x t ≤
          (w.fuel:Int)*((w.err+w.err)+(A+A)+(F+F)) := by
  let q := machine p init (r k)
  obtain ⟨descent,kept,attempts,price,zero,ops,_,_,minCost,tied,_,cert,protect,point,whole⟩ :=
    Bounded.refinement (Bind.bindCase p init) d.net A frontOK.env sealedOps
      fmt b w (fun j => Bind.install p init (r j)) audit fields files grammar
      (Bind.sensor p init law) v noDrop depth log (paid + b.total) (Nat.le_refl _) x hx
  simp only [Attach.check,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨pinned,verified⟩,tight⟩,cutOK⟩ := ok
  have alignment := Align.liftBound d a chart qs init verified frontOK host
    (show OriginLaw q init from ⟨law.first,law.receipt⟩) tight
  have ev : Evidence d q F := fun s rs y hy j => ((alignment s rs y hy).result j).1
  have enc : ∀ s, Reach q s → ∀ y, s y → q.encode s = y.1 :=
    fun s rs y hy => Clocked.unique q (z := init) ⟨law.first,law.receipt⟩ s rs y hy
  have ch := (Trials.simplify _ _ _ _ log).1
  have limits : Limits q w.cap w.err := (Evolution.descent _ _ _ _ ch).1.bounds
  have near := Align.close d a chart alignment enc limits point
  have externalLog := Replay.compare d a chart qs init ed B _ verified
  simp only [Panel.verify,Bool.and_eq_true] at verified
  have ticket := verified.1.2
  have valid := ticket
  simp only [Tickets.check,Bool.and_eq_true] at valid
  have hd := valid.1.1.2
  have gap := Align.separate d a chart alignment hd enc
  have selected := Shadow.stable q (Tickets.frozen a).c (Panel.index a chart q) _ near gap
  have size := valid.1.1.1
  simp only [Tickets.bounds,decide_eq_true_eq] at size
  have cost := queryCap (Tickets.frozen a) ⟨size.1,size.2.1,size.2.2.1,
    size.2.2.2.1,size.2.2.2.2.1⟩
  obtain ⟨perm,back⟩ := Scope.bound a chart qs ed licensed pinned
  let backend := data fmt (fields k) q
  have paths := Price.forest (Finite.machine backend) backend.env fan branch w.fuel backend.initial x
  refine ⟨descent,kept,attempts,price,zero,ops,minCost,cost.1,
    Price.requests a chart.rows (Requests.recall a),
    externalLog hd cutOK,
    Tickets.audited d a B frontOK ticket perm,back,
    Cut.realized d a chart ed cutOK hd,?_,Veto.determined,Cursor.registered,?_,cert,protect,?_,?_,
    Shadow.treeRoutes q (Tickets.frozen a).c (Panel.index a chart q) _ near gap cert hx,
    ?_,paths.1,paths.2,
    fun _ items => Balance.total d a chart qs ed reg init B _ F A w.fuel fan
      backend.initial.length failures paid b.total items,?_⟩
  · simp only [Cut.test,Bool.and_eq_true] at cutOK
    exact Prune.minimal _ cutOK.1.2
  · intro z j
    refine (tied z j).trans ?_
    have g := Seal.compile (Bind.bindCase p init) d.net sealedOps
    exact (Frozen.lower (front z) _ (d.net.plans j) (g.cacheAndGrid z j) (g.nodes z j)).symm
  · intro s hs
    refine ⟨?_,Panel.offered d a chart q reg host s⟩
    exact (Tickets.dispatch a hd (Panel.index a chart q s) (Flow.menu q s)).trans
      (congrArg some (selected s hs))
  · intro s hs
    refine ⟨selected s hs,?_⟩
    intro y hy
    obtain ⟨old,new,center⟩ := Bind.stages p init law (r k) s hs y hy
    have hit := alignment s hs y hy
    have run := Attach.choice d a chart ed reg _ _ cutOK hd hit
      (Panel.index a chart q s) (Flow.menu q s)
    refine ⟨hit,Cut.transfer d a chart ed cutOK hd hit,run.trans (congrArg some (selected s hs)),
      old,new,center,?_⟩
    intro j
    have record := ev s hs y hy j
    exact ⟨record,fun funded => distillation_pointwise_triangle _ _ _ _ _
      record.2.1 (point s hs funded y hy j)⟩
  · intro old G domain margin t post z
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, _, prior,_⟩ :=
      Closure15.joint d old A G p init law frontOK sealedOps fmt b w r audit fields
        files grammar v noDrop depth log domain margin (paid+b.total+Couple.room d old w.fuel)
        (Nat.le_refl _) x hx
    exact (prior t post z).symm.trans
      (Shadow.treeRoutes q (Tickets.frozen a).c (Panel.index a chart q) _ near gap cert hx t post z)
  · intro t l z mem
    have rep := (cert.actual t l z mem).2.2.2.1
    have base := whole t l z mem
    have digits := Posterior.terminal backend fan branch w.fuel backend.initial x t l z mem
    have fees := Invoice.within d a chart qs ed w.fuel rep.length
    refine ⟨digits,Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add base.1 fees) _) prepaid,?_⟩
    intro rival allowed
    rw [Int.mul_add]
    exact Int.le_trans (Invoice.regret d a w.fuel p init (r k) ev hx rep rival)
      (Int.add_le_add (base.2 rival allowed) (Int.le_refl _))

end Closure16
