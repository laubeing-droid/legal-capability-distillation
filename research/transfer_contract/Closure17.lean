import Recheck17

namespace Closure17
open Clocked Bridge Fast Walk Flow EndToEnd Evolution Interfaces Total SystemProof
open LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {Y K J R H : Type} [DecidableEq J]

set_option maxHeartbeats 3100000 in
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
    (book : Meaning.Book f) (textOK : Meaning.check d a chart book = true)
    (registry : Schema17.Register) (registerOK : Schema17.check chart book registry = true)
    (row : Kernel17.Row f) (limit : Kernel17.Limit)
    (attention : Kernel17.check d chart row F limit = true)
    (pool : List Capacity16.Pair) (price : Nat)
    (fit : Fitting.audit d a chart row.target pool price = true)
    (x : State f Y) (hx : p.base.start x) :
    let q := machine p init (r k)
    let c := Bind.install p init (r k)
    let obs := rows (skeleton (Bind.bindCase p init)) c
    let index := Panel.index a chart q
    let backend := data fmt (fields k) q
    let E := a.c.noise+F+A+w.err
    let models := (Tickets.frozen a).c
    let suite := Cut.spec d a chart ed
    Issue17.Accounted d chart row F limit ∧
    Costs17.Covered backend fan w.fuel backend.initial x ∧
    ((Charge17.certifyBank row a E chart.rows).1 = Swap17.check a row chart E ∧
      (Charge17.certifyBank row a E chart.rows).2 ≤ Charge17.calibration chart row) ∧
    Charge17.Funded d chart row backend fan w.fuel x life ∧
    (∀ (board : Guard17.Board (State f Y) (Reg f)) edit receipt,
      Signed.safe backend q w u x { board with fixed := reg.bound } edit receipt) ∧
    (Swap17.check a row chart E = true →
      ∀ (board : Guard17.Board (State f Y) (Reg f)) edit receipt,
      Recheck17.Valid a chart row reg backend { board with fixed := reg.bound }
        edit receipt w.fuel x) ∧
    (∀ pair ∈ Swap17.reduced a row, pair.1 ≠ row.target) ∧
    (∀ s, Reach q s → ∀ y, s y →
       Schema17.Valid chart book registry y.1 ∧
       (Swap17.check a row chart E = true →
         Swap17.select row reg.bound (reg.current y) (reg.live y)
           (Swap17.reduced a row) (index s) (Flow.menu q s) = some (Flow.select q s))) ∧
    Regression.Archive backend q w u x ∧
    (Journeys.collect backend w.fuel backend.initial x).length ≤
      (max 1 (backend.registers.length * fan))^w.fuel ∧
    (∀ t l z, (t,l,z) ∈ Journeys.collect backend w.fuel backend.initial x →
      Agreement.chain d a chart book row limit F q q.start x t ∧
      rerun q q.start (publicLog t) = Finite.view l) ∧
    (∀ s, Reach q s → ∀ y, s y →
       Agreement.Claim d a chart book row limit F y.1 ∧
       (funds q s → iabs (Kernel17.out row (Bridge.score d y.1) - Flow.score q s row.target) ≤
         limit.error + (F + (A + radiusAt q s row.target)))) ∧
    Fitting.Best d a chart row.target pool price ∧
    (∀ j, Fitting.sse (Fitting.data d a chart j) (fun t => Cut.score a t j) ≤
      (chart.rows.length:Int)*(a.c.noise*a.c.noise)) ∧
    (∀ (reader : Bandwidth.Reader) (store : Origin.Packet → Nat → Bool) (j : Reg f)
        (size : Nat) (pts : Fin size → Input f),
       (∀ u, pts u ∈ chart.rows) →
       (∀ u v, u ≠ v → a.c.noise + a.c.noise <
         iabs (Bridge.score d (pts u) j - Bridge.score d (pts v) j)) →
       Bandwidth.check chart a reader store j = true → size ≤ 2^reader.bits) ∧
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
  let backend := data fmt (fields k) q
  have prior := Closure16.joint d a A B p init law frontOK sealedOps fmt b w r audit fields
    files grammar v noDrop depth log chart qs ed reg auth licensed host F ok fan branch
    failures life prepaid x hx
  have history : Regression.Archive backend q w u x := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,_,cert,_⟩ := prior
    exact Regression.preserve q fmt (fields k) w u x (files k).bytes cert
      ⟨v.anchor,v.cover,v.sound⟩ noDrop hx
  have initial : x ∈ backend.initial := by
    change Finite.view backend.initial x
    rw [(Total.connect fmt (fields k) q (files k).bytes).initial]
    exact hx
  have counted := Costs17.charge backend fan branch w.fuel backend.initial x
  refine ⟨Issue17.certificate d chart row F limit attention, counted,
    Charge17.calibrate chart row a _,Charge17.pay d chart row backend fan w.fuel x life counted,
    (fun _ _ _ => Signed.certify backend q w u x _ _ _ history),
    (fun _ _ _ _ => Recheck17.revalidate a chart row reg backend _ _ _ q w u x initial history),
    Swap17.absent a row,
    ?_,history,Journeys.count backend fan branch w.fuel backend.initial x,?_,?_,
    Fitting.certify d a chart row.target pool price fit,?_,?_,prior⟩
  all_goals
    obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,same,_,_,_,_,cert,_,_,align,_⟩ := prior
  · intro s rs y hy
    have hit := ((align s rs).2 y hy).1
    refine ⟨Schema17.liftRows d a chart book registry hit registerOK,?_⟩
    intro checked
    simp only [Attach.check,Bool.and_eq_true,Panel.verify,Tickets.check] at ok
    have hd : Tickets.full a = true := ok.1.1.2.1.2.1.1.2
    have repl := Swap17.same a row hd (fun i j => (same i j).1) hit checked (Flow.menu q s)
    have eq : q.encode s = y.1 := Clocked.unique q (z := init) ⟨law.first,law.receipt⟩ s rs y hy
    have choice := (align s rs).1
    change Shadow.chooseAt (Surface.extract (Tickets.frozen a).c) (Panel.index a chart q s)
      (Flow.menu q s) = Flow.select q s at choice
    unfold Panel.index at choice ⊢
    rw [eq] at choice ⊢
    exact repl.trans (congrArg some choice)
  · intro t l z m
    have link := Total.connect fmt (fields k) q (files k).bytes
    have path := Journeys.sound backend q link w.fuel backend.initial x t l z m
    rw [show Finite.view backend.initial = q.start from link.initial] at path
    exact Agreement.along d a chart book row limit F q
      (fun s rs y hy => Agreement.joined d a chart book row limit F textOK attention
        ((align s rs).2 y hy).1 (fun i j => (same i j).1)) path (.start ⟨x,hx⟩) hx
  · intro s rs y hy
    obtain ⟨hit,_,_,_,_,_,point⟩ := (align s rs).2 y hy
    have claim := Agreement.joined d a chart book row limit F textOK attention hit (fun i j => (same i j).1)
    exact ⟨claim,fun h => Kernel17.point d row F limit claim.kernel ((point row.target).2 h)⟩
  · simp only [Attach.check,Bool.and_eq_true] at ok
    exact Fitting.observed d a chart qs init B _ ed ok.1.1.2 ok.2
  · simp only [Attach.check,Bool.and_eq_true] at ok
    intro reader store j size pts mem gap run
    exact Bandwidth.floorFromRows chart a reader store j d qs init B _ ok.1.1.2 pts mem gap run

end Closure17
