import Total

namespace Meter
open Flow Finite Interpreter EndToEnd SystemProof Contracts Total
variable {X Z I O K : Type} [DecidableEq I] [DecidableEq O]

def charged (r : Instance I) (retry : Bool) :=
  if retry then Serial (before r) (extra r (used r.ops (mask r))) else before r

def trace (f : Finite.Data X I O K) (overhead : Nat) :
    List X → X → History I O X → Nat
  | _, _, [] => overhead
  | s, x, (a,o,y)::t =>
    let r := f.program s
    (overhead + volume r (charged r ((machine f).retry s)) + f.cost x a o y) +
      trace f overhead (Finite.advance f s a o) y t

theorem meter (f : Finite.Data X I O K) (q : Job X Z I O K) (l : Link f q)
    (s : List X) (x : X) (t : History I O X) :
    trace f q.overhead s x t = charge q (Finite.view s) x t := by
  induction t generalizing s x with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨a,o,y⟩ := e
    have eq : charged (f.program s) ((machine f).retry s) = bill (net q (Finite.view s)) := by
      have test : (machine f).retry s = true ↔ gate (f.program s) 1 :=
        (implements f q l).retry s
      by_cases g : gate (f.program s) 1
      · have onPass := test.mpr g
        rw [l.plan] at g
        simp only [charged,onPass,if_true,l.plan,bill,choose,if_pos g]
      · have off : ¬ (machine f).retry s = true := fun a => g (test.mp a)
        rw [l.plan] at g
        simp only [charged,if_neg off,l.plan,bill,choose,if_neg g]
    simp only [trace,EndToEnd.charge,eq,l.price,ih,posterior f q l] <;> rw [l.plan]

variable (f : Format X Z I O K) (delta : Assets.Manifest)
variable (q : Job X Z I O K)

omit [DecidableEq O] in
theorem wire :
    (bits f delta q).length =
      2*(Assets.payload (Assets.fields f.shared) + q.fit.bits +
        Assets.payload (Assets.fields delta)) + 31 := by
  unfold bits
  rw [Assets.wireSize]
  simp only [Assets.image,Assets.fields,List.cons_append,List.nil_append,
    Assets.payload,List.length_cons,List.length_nil,
    (Assets.binary _ _ (Compiler.storage q.fit)).1]
  omega

def spent (x : X) (t : History I O X) :=
  let m := data f delta q
  let v := f.vm (load f delta q)
  3*(bits f delta q).length + (v.setup + trace m v.overhead m.initial x t)

theorem within (l : Certified f delta q) {u : Interfaces.Task X K} {w : Evolution.Policy X}
    {x : X} (cert : Realization f delta q u w x)
    (t : History I O X) (a : List X) (z : X) (member : (t,a,z) ∈ tree f delta q w.fuel x) :
    spent f delta q x t ≤ 3*(bits f delta q).length + w.limit := by
  have con := connect f delta q l
  have vm : f.vm (load f delta q) = Assets.erase q := by
    rw [unpackImage,l.readBack]
  unfold spent
  simp only [vm]
  change 3*(bits f delta q).length + (q.setup + trace (data f delta q) q.overhead
    (data f delta q).initial x t) ≤ _
  rw [meter _ _ con,con.initial]
  exact (cert.actual t a z member).2.2.2.2

end Meter
