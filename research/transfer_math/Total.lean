import Finite
import Teacher
import Assets

namespace Total
open Flow SystemProof EndToEnd Evolution Interfaces Interpreter
variable {X Z I O K M R J : Type} [DecidableEq I] [DecidableEq O]

def source (job : Job X Z I O K) (s : Teacher.Source Z I M) (d : Teacher.Design Z I) :=
  { job with fit := Teacher.fit s d }

/-- Both readers are frozen across the family. The runnable backend
    must be built from exactly the bytes charged to the artifact. -/
structure Format (X Z I O K : Type) where
  vm : Assets.VM X Z I O K
  backend : Assets.Fields → Finite.Data X I O K
  shared : Assets.Manifest

variable (f : Format X Z I O K) (delta : Assets.Manifest)
variable (q : Job X Z I O K)

def bits := Assets.pack (Assets.fields f.shared ++ Assets.image q delta)
def load := Assets.unpack (bits f delta q).length (bits f delta q)
def data := f.backend (load f delta q)

structure Certified : Prop where
  readBack : f.vm (Assets.fields f.shared ++ Assets.image q delta) = Assets.erase q
  link : Finite.Link (data f delta q) (f.vm (load f delta q))

omit [DecidableEq O] in
theorem unpackImage : load f delta q = Assets.fields f.shared ++ Assets.image q delta := by
  let u := Assets.fields f.shared ++ Assets.image q delta
  have h := Assets.wireSize u
  change Assets.unpack (Assets.pack u).length (Assets.pack u) = u
  simpa using Assets.restore u [] (Assets.pack u).length (by omega)

omit [DecidableEq O] in
theorem connect (l : Certified f delta q) : Finite.Link (data f delta q) q := by
  have h := l.link
  rw [unpackImage f delta q,l.readBack] at h
  exact ⟨h.initial,h.full,h.plan,h.options,h.allow,h.protect,h.right,h.obligations,
    h.test,h.price,h.maximum,h.moves⟩

def tree (n : Nat) (x : X) :=
  let a := data f delta q
  walk (Finite.machine a) a.env n a.initial x

theorem semantics (l : Certified f delta q) (n : Nat) (x : X) (t : History I O X)
    (d : X → Prop) (z : X) :
    (∃ m, (t,m,z) ∈ tree f delta q n x ∧ Finite.view m = d) ↔
      Path q n q.start x t d z :=
  exactPaths _ q _ (Finite.implements _ q (connect f delta q l))
    (connect f delta q l).moves n x t d z

structure Realization (u : Task X K) (w : Policy X) (x : X) : Prop where
  spec : Delivery q u w.cap w.err w.fuel x
  live : ∃ t m z, (t,m,z) ∈ tree f delta q w.fuel x
  exactTree : ∀ t d z, (∃ m, (t,m,z) ∈ tree f delta q w.fuel x ∧ Finite.view m = d) ↔
    Path q w.fuel q.start x t d z
  actual : ∀ t m z, (t,m,z) ∈ tree f delta q w.fuel x →
    Finite.valid (data f delta q) m = true ∧
    met u z ∧ (∀ k, u.required x k → u.holds z k) ∧
    Report q w.cap w.err w.fuel q.start x t (Finite.view m) z ∧
    3*(bits f delta q).length + (q.setup + charge q q.start x t) ≤
      3*(bits f delta q).length + w.limit

/-- One closed statement, from the source expression and a complete sealed
    artifact to every terminal of the executable after audited revisions. -/
theorem integrated (base : Job X Z I O K) (s : Teacher.Source Z I M) (d : Teacher.Design Z I)
    (versions : R → Revision X I) (w : Policy X) (e : Audit R J)
    (g : Grammar (source base s d)) (h : sensor (source base s d))
    {u : Task X K} (v : Verifier (source base s d) u) (noDrop : conserved (source base s d) u)
    (depth : w.rank base.start ≤ w.fuel) {r m c}
    (chain : Chain (source base s d) versions w e r m c)
    (cert : Certified f delta (install (source base s d) (versions c)))
    (x : X) (hx : base.start x) :
    let j := install (source base s d) (versions c)
    e.actual c e.primary + m ≤ e.actual r e.primary ∧
    (∀ k, e.actual c k ≤ e.actual r k) ∧ (versions c).bits ≤ w.bits ∧
    (∀ y i, j.fit.teacher y i = Teacher.eval true (s.front y) (s.head i)) ∧
    Realization f delta j u w x := by
  let j := install (source base s d) (versions c)
  obtain ⟨dec,protectedLoss,capacity,run,success⟩ :=
    lifecycle (source base s d) versions w e g h v noDrop depth chain x hx
  have iffPaths := semantics f delta j cert w.fuel x
  refine ⟨dec,protectedLoss,capacity,fun _ _ => rfl,run,?_,iffPaths,?_⟩
  · obtain ⟨t,d',z,path⟩ := run.execution.existsRun
    obtain ⟨a,mem,_⟩ := (iffPaths t d' z).mpr path
    exact ⟨t,a,z,mem⟩
  · intro t a z mem
    have path := (iffPaths t (Finite.view a) z).mp ⟨a,mem,rfl⟩
    obtain ⟨done,business,origin,cost⟩ := success t (Finite.view a) z path
    exact ⟨(Finite.verdict _ j (connect f delta j cert) a).mpr done,
      business,origin,(run.execution.every t _ z path).1,Nat.add_le_add_left cost _⟩

end Total
