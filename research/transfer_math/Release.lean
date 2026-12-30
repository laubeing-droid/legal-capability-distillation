import Meter

namespace Release
open Interfaces Evolution Flow EndToEnd Total SystemProof
variable {X Z I O K M R J : Type} [DecidableEq I] [DecidableEq O]

/-- Frozen before selection. The reader and its resource allowance
    are fixed once, separately from common payloads and revision fields. -/
structure Budget where
  reader : Nat
  common : Nat
  extra : Nat
  total : Nat

variable (f : Format X Z I O K) (b : Budget) (w : Policy X)

def bound := b.reader + 3*(2*(b.common + w.bits + b.extra) + 31) + w.limit

structure Admission (delta : Assets.Manifest) (q : Job X Z I O K) : Prop where
  bytes : Certified f delta q
  shared : Assets.payload (Assets.fields f.shared) ≤ b.common
  payload : Assets.payload (Assets.fields delta) ≤ b.extra
  total : bound b w ≤ b.total

theorem cap {delta : Assets.Manifest} {q : Job X Z I O K}
    (a : Admission f b w delta q) (code : q.fit.bits ≤ w.bits)
    {u : Interfaces.Task X K} {x : X} (cert : Realization f delta q u w x)
    {t m z} (member : (t,m,z) ∈ tree f delta q w.fuel x) :
    b.reader + Meter.spent f delta q x t ≤ b.total := by
  have h := Meter.within f delta q a.bytes cert t m z member
  have size := Meter.wire f delta q
  have extra := a.payload
  have common := a.shared
  have total := a.total
  unfold bound at total
  omega

/-- Apply to any prefix of the same evidence-checked revision chain. -/
theorem endToEnd (base : Job X Z I O K) (s : Teacher.Source Z I M) (d : Teacher.Design Z I)
    (versions : R → Revision X I) (e : Audit R J) (fields : R → Assets.Manifest)
    (admission : ∀ k, Admission f b w (fields k) (install (source base s d) (versions k)))
    (g : Grammar (source base s d)) (h : sensor (source base s d))
    {u : Interfaces.Task X K} (v : Verifier (source base s d) u)
    (noDrop : conserved (source base s d) u) (depth : w.rank base.start ≤ w.fuel)
    {r m c} (chain : Chain (source base s d) versions w e r m c)
    (x : X) (hx : base.start x) :
    let q := install (source base s d) (versions c)
    e.actual c e.primary + m ≤ e.actual r e.primary ∧
    (∀ k, e.actual c k ≤ e.actual r k) ∧
    (∀ y i, q.fit.teacher y i = Teacher.eval true (s.front y) (s.head i)) ∧
    Realization f (fields c) q u w x ∧
    (∀ a, funds q a →
      (gate (net q a) 1 → (base.config a).permit) ∧
      ∀ i, (base.config a).protect i → result (net q a) i = cached (net q a) i) ∧
    ∀ t y z, (t,y,z) ∈ tree f (fields c) q w.fuel x →
      b.reader + Meter.spent f (fields c) q x t ≤ b.total := by
  obtain ⟨dec,safe,file,same,run⟩ :=
    integrated f (fields c) base s d versions w e g h v noDrop depth chain
      (admission c).bytes x hx
  exact ⟨dec,safe,same,run,inherited (source base s d) (versions c),
    fun _ _ _ mem => cap f b w (admission c) file run mem⟩

end Release
