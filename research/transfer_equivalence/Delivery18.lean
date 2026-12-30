import Protected18
import Pack18
import Rescue18

namespace Delivery18
open Cell18 Graph18 Clocked Bridge Flow EndToEnd Evolution Interfaces Choice18 Routes18
open Meter18 Compare18
variable {f : Origin.Image} {X Y K : Type}

-- Static work per generated action. Charge the materialized gather, too.
def ports (p : Pack18.Package) (s : Schedule) (b : Plan) : Plan :=
  let bits := Tariff.listBits Tariff.natBits p.ports
  let bank := p.ports.length * word s
  { b with graph := b.graph + bits + 2*bank
           assets := b.assets + bits
           execute := ⟨.cache,s.calls,bits+2*bank⟩ :: b.execute
           runPeak := b.runPeak + bank }

def small (p : Pack18.Package) (s : Schedule) (b : Plan) :=
  Meter18.attach s (compiled s) p.program (ports p s b)

variable (a : Slice f) (c : Window.Chart f) (reg : Panel.Registry f Y)
variable (d : Backend f Y K) (q : Clocked.Task f Y K) (u : Interfaces.Task (State f Y) K)
variable (x : State f Y) (fuel : Nat)
variable (m : Sem X) (sens : Origin.Packet → List X) (g : Graph) (extra : List Nat)

def Forms (t : History (Reg f) Int (State f Y)) :=
  ∀ (s : Schedule) (base alt : Plan) (rates : Compare18.Band) (n num den ram fast : Nat),
  let h := { s with calls := t.length }
  let old := sourcePlan g h base
  let new := small (Pack18.pack f extra g) h alt
  release q x t old new rates n num den ram fast = true ↔
    (((0 < n ∧ 0 < den ∧ den ≤ num) ∧ (resident old ≤ ram ∧ old.fastPeak ≤ fast)) ∧
      (resident new ≤ ram ∧ new.fastPeak ≤ fast)) ∧
    ∀ r, InBand rates r → num * cost r (batch q x t new n) < den * cost r (batch q x t old n)

def Finished (π : Repair.Controller (State f Y) (Reg f)) :=
  ∀ t l z, (t,l,z) ∈ Repair.traces d π fuel d.initial x →
    Journeys.Done q fuel q.start x t (Finite.view l) z ∧ met u z ∧
      (∀ j, u.required x j → u.holds z j) ∧
      t.length ≤ fuel ∧ Regression.fees q x t ≤ t.length*q.ceiling

def Options :=
  let π := choose c reg d (Pack18.exec (Pack18.pack f extra g))
  let τ := choose c reg d (teacher m sens g)
  ∀ auth, Rescue18.Guarantee d π τ auth fuel ∧
    (Rescue18.classify d π τ auth fuel = .independent → Finished d q u x fuel π) ∧
    (Rescue18.classify d π τ auth fuel = .assisted → Finished d q u x fuel τ)

theorem alternative (link : Finite.Link d q) (v : Verifier q u) (keep : conserved q u)
    (hx : x ∈ d.initial) : Options c reg d q u x fuel m sens g extra := by
  let π := choose c reg d (Pack18.exec (Pack18.pack f extra g))
  let τ := choose c reg d (teacher m sens g)
  intro auth
  have h := Rescue18.authority d π τ auth fuel
  exact ⟨h,fun ok => Rescue18.terminalGoal d π fuel (h.autonomous ok) q link u v keep x hx,
    fun ok => Rescue18.terminalGoal d τ fuel (h.backed ok) q link u v keep x hx⟩

def Ledger (z : Origin.Packet) :=
  let p := Pack18.pack f extra g
  let xs := Heads18.raw z
  ∃ ys us zs, play (lower g) xs = some us ∧ Pack18.Keeps extra g f xs us ∧
    (∀ s b, Recorded m.atom (source g) (sens z) ys s (Meter18.original s) b (sourcePlan g s b)) ∧
    (∀ s b, Recorded (fun op v w => run v w op) p.program xs zs s (compiled s)
      (ports p s b) (small p s b))

def Transfer (r : Nat) (E : Int) :=
  let π := choose c reg d (Pack18.exec (Pack18.pack f extra g))
  let τ := choose c reg d (teacher m sens g)
  let ts := Repair.traces d π fuel d.initial x
  Choice18.Paired a c m sens g r q E ∧
    (∀ s, Reach q s → ∀ y, s y → Protected18.Snapshot m sens g extra f (Window.trim c.k y.1.val) r) ∧
    (∀ s, Reach q s → ∀ y, s y → Ledger (f := f) m sens g extra (Window.trim c.k y.1.val)) ∧
    ts = Repair.traces d τ fuel d.initial x ∧ ts = Repair.traces d (Repair.old d) fuel d.initial x ∧
    (∃ t l z, (t,l,z) ∈ ts) ∧
    (∀ t l z, (t,l,z) ∈ ts → Forms q x g extra t ∧
      ∃ post, (t,post,z) ∈ Journeys.collect d fuel d.initial x ∧ Finite.view post = Finite.view l ∧
        met u z ∧ (∀ j, u.required x j → u.holds z j))

theorem carry (w : Policy (State f Y)) (link : Finite.Link d q) (hx : q.start x)
    (fresh : Enabled reg q) (old : Regression.Archive d q w u x)
    (live : ∃ t l z, (t,l,z) ∈ Repair.traces d (Repair.old d) w.fuel d.initial x)
    (safe : Pack18.gate f extra g = true)
    {r : Nat} {E : Int} (pair : Choice18.Paired a c m sens g r q E) :
    Transfer a c reg d q u x w.fuel m sens g extra r E := by
  have start : Reach q (Finite.view d.initial) := by rw [link.initial]; exact .start ⟨x,hx⟩
  have mem : Finite.view d.initial x := by rw [link.initial]; exact hx
  have sm := Routes18.replay c reg d q link fresh _ (Pack18.accept extra g c q safe pair.2.1)
    w.fuel d.initial x start mem
  have lg := Routes18.replay c reg d q link fresh _ pair.1 w.fuel d.initial x start mem
  refine ⟨pair,Protected18.snapshot m sens g extra a c q safe pair,?_,sm.trans lg.symm,sm,?_,?_⟩
  · intro s rs y hy
    obtain ⟨_,ys,us,_,go,src,_⟩ := pair.2.2 _ rs _ hy
    have stays := Pack18.preserve extra g f _ _ safe go
    obtain ⟨zs,run,_⟩ := stays
    exact ⟨ys,us,zs,go,Pack18.preserve extra g f _ _ safe go,
      fun _ _ => recorded _ _ _ _ _ _ _ src,fun _ _ => recorded _ _ _ _ _ _ _ run⟩
  · rw [sm]; exact live
  · intro t l z h
    rw [sm] at h
    obtain ⟨post,trace,eq⟩ := old.original _ _ _ h
    obtain ⟨_,goal,protectedHeads,_⟩ := old.verified _ _ _ trace
    exact ⟨fun _ _ _ _ _ _ _ _ _ => inspected _ _ _ _ _ _ _ _ _ _ _,
      post,trace,eq,goal,protectedHeads⟩

end Delivery18
