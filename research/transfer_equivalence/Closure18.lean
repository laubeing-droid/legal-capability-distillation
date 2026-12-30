import Delivery18
import Prune18

namespace Closure18
open Clocked Bridge Fast Walk Flow EndToEnd Evolution Interfaces Total SystemProof
open LegalAnonymizer.Spec.DistillationBound
variable {f : Origin.Image} {Y K J R H V : Type} [DecidableEq J]

def feed (lift : Int → V) (z : Origin.Packet) := (Heads18.raw z).map lift

theorem framed (sem : Cell18.Sem V) (lift : Int → V)
    (grid : ∀ i, sem.project (lift i) = i) (z : Origin.Packet) :
    Choice18.Inputs sem (feed lift) 0 z := by
  refine ⟨by simp [feed],?_⟩
  intro i p hit
  simp only [Heads18.seed,List.getElem?_map] at hit
  cases pos : (Heads18.raw z)[i]? with
  | none => simp [pos] at hit
  | some v =>
    simp only [pos,Option.map_some,Option.some.injEq] at hit
    subst p
    exact ⟨lift v,by simp [feed,pos],by simp [Cell18.close,grid,iabs]⟩

theorem whole (k : Nat) (z : Origin.Packet) (bound : z.seen.length ≤ k) :
    Window.trim k z = z := by
  simp [Window.trim,List.take_of_length_le bound]

set_option maxHeartbeats 4800000 in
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
    (sem : Cell18.Sem V) (lift : Int → V) (grid : ∀ i, sem.project (lift i) = i)
    (scale cut : Nat) (spec : Extract18.Net) (extra : List Nat)
    (x : State f Y) (hx : p.base.start x) :
    let q := machine p init (r k)
    let c := Bind.install p init (r k)
    let obs := rows (skeleton (Bind.bindCase p init)) c
    let index := Panel.index a chart q
    let backend := data fmt (fields k) q
    let E := a.c.noise+F+A+w.err
    let models := (Tickets.frozen a).c
    let suite := Cut.spec d a chart ed
    let initialGraph := Extract18.compile sem lift scale spec
    let g := Prune18.prune cut initialGraph
    (Graph18.source g = Extract18.original spec ∧
      ((Graph18.lower g).map (fun node => Extract18.count node.op)).sum ≤
        (spec.map (fun node => Extract18.calls node.op)).sum ∧
      (Pack18.pack f extra g).program.length +
        Slice18.freed (fun _ => 1) (Slice18.mark (Pack18.roots f extra)
          (Zero18.shrink (Graph18.lower g))).2 = g.length ∧
      (Pack18.gate f extra g = true →
        (∀ s, Reach q s → ∀ y, s y → y.1.val.seen.length ≤ chart.k) →
        (∀ s, Reach q s → ∀ y, s y → Window.trim chart.k y.1.val = y.1.val) ∧
        Delivery18.Options chart reg backend q u x w.fuel sem (feed lift) g extra ∧
        (Cover18.Evidence sem initialGraph → Heads18.checks g 0 a chart E = true →
          Delivery18.Transfer a chart reg backend q u x w.fuel sem (feed lift) g extra 0 E))) ∧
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

  let initialGraph := Extract18.compile sem lift scale spec
  let g := Prune18.prune cut initialGraph
  have pruned := Prune18.same cut initialGraph
  have prior := Closure17.joint d a A B p init law frontOK sealedOps fmt b w r audit fields
    files grammar v noDrop depth log chart qs ed reg auth licensed host F ok fan branch
    failures life prepaid book textOK registry registerOK row limit attention pool price fit x hx
  refine ⟨⟨pruned.1.trans (Extract18.projection sem lift scale spec),
    Nat.le_trans (Nat.le_of_eq pruned.2.1) (Extract18.capacity sem lift scale spec),
    Pack18.lengthBound extra g f,?_⟩,prior⟩
  intro roots full
  have link := Total.connect fmt (fields k) q (files k).bytes
  have start : x ∈ backend.initial := by
    change Finite.view backend.initial x
    rw [link.initial]
    exact hx
  refine ⟨fun s rs y hy => whole _ _ (full s rs y hy),
    Delivery18.alternative chart reg backend q u x w.fuel sem (feed lift) g extra
      link ⟨v.anchor,v.cover,v.sound⟩ noDrop start,?_⟩
  intro evidence heads
  obtain ⟨_,_,_,_,_,_,_,_,archive,_,_,_,_,_,_,rest⟩ := prior
  obtain ⟨_,_,_,_,_,_,_,_,_,_,_,_,same,_,_,_,_,cert,_,_,align,_⟩ := rest
  have fresh : Routes18.Enabled reg q := by
    intro s rs y hy
    have h := ((align s rs).2 y hy).1
    exact Panel.fresh.mpr ⟨h.stable,h.live⟩
  have live : ∃ t l z, (t,l,z) ∈ Repair.traces backend (Repair.old backend)
      w.fuel backend.initial x := by
    obtain ⟨t,l,z,path⟩ := cert.live
    refine ⟨t,l,z,?_⟩
    rw [Repair.baseline]
    exact path
  apply Delivery18.carry a chart reg backend q u x sem (feed lift) g extra w link hx
    fresh archive live roots
  simp only [Attach.check,Bool.and_eq_true,Panel.verify,Tickets.check] at ok
  have hd : Tickets.full a = true := ok.1.1.2.1.2.1.1.2
  exact Choice18.pair a chart sem (feed lift) g 0 q reg (d := d) (F := F)
    (Prune18.valid sem cut initialGraph (Cover18.derive sem initialGraph evidence)) (fun z _ => framed sem lift grid z.val) hd heads
    (fun i j => (same i j).1)
    (fun s rs => ⟨(align s rs).1,fun y hy => ((align s rs).2 y hy).1⟩)
    (fun s rs y hy => Clocked.unique q (z := init) ⟨law.first,law.receipt⟩ s rs y hy)

end Closure18
