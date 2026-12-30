import Interpreter

namespace Finite
open Interpreter Flow SystemProof Program Contracts LegalAnonymizer.Spec.DistillationBound
variable {X Z I O K : Type} [DecidableEq I] [DecidableEq O]

def fitsB (resident : Nat) (lim u : Stage) :=
  decide (u.work ≤ lim.work ∧ u.time ≤ lim.time ∧ resident + u.live ≤ lim.live)

def retryB (r : Instance I) (ids : List I) (permit : Bool) (keep : I → Bool) :=
  (decide (¬ (ids.all fun i => decide (r.old i = r.proposed i)) = true)) &&
  ((permit && ((ids.all fun i =>
      decide (iabs (read (seed r.proposed i) - read (seed r.center i)) ≤ r.width i)) &&
      (ids.all fun i => decide (keep i = true → marks r.ops (mask r) i = false)))) &&
    (decide (upper r + (r.price : Int) < lower r) &&
      fitsB r.resident r.budget (Serial (before r) (extra r (reserve r.ops)))))

omit [DecidableEq O] in
theorem retryOK (r : Instance I) (ids : List I) (permit : Bool) (keep : I → Bool)
    (full : ∀ i, i ∈ ids) (auth : permit = true ↔ r.permit)
    (safe : ∀ i, keep i = true ↔ r.protect i) :
    retryB r ids permit keep = true ↔ gate r 1 := by
  have eq : (∀ i, r.old i = r.proposed i) ↔ r.old = r.proposed :=
    ⟨fun h => funext h,fun h i => congrFun h i⟩
  simp only [retryB,gate,Retry,allowed,inside,Near,fitsB,Fits,Bool.and_eq_true,
    decide_eq_true_eq,List.all_eq_true,full,true_implies,true_and,auth,safe,eq,Ne]

structure Data (X I O K : Type) where
  initial : List X
  registers : List I
  program : List X → Instance I
  propose : List X → List I
  permit : List X → Bool
  keep : List X → I → Bool
  rights : X → I → Bool
  need : X → List K
  check : X → K → Bool
  cost : X → I → O → X → Nat
  maximum : Nat
  env : Env X I O

def view (s : List X) := fun x => x ∈ s

variable (f : Data X I O K)
def advance (s : List X) (a : I) (o : O) := s.flatMap fun x =>
  ((f.env x a).filter (fun pair => decide (pair.1 = o))).map Prod.snd

def valid (s : List X) :=
  s.all (fun x => (f.need x).all (f.check x))

def lawful (s : List X) (a : I) :=
  s.all fun x => (f.rights x a &&
    ((f.env x a).all fun pair => decide (f.cost x a pair.1 pair.2 ≤ f.maximum))) &&
    (! (f.env x a).isEmpty)

def machine : Machine (List X) I O where
  init := f.initial
  continueNow s := (!valid f s) &&
      fitsB (f.program s).resident (f.program s).budget (before (f.program s))
  candidates := f.propose
  legal := lawful f
  plan := f.program
  retry s := retryB (f.program s) f.registers (f.permit s) (f.keep s)
  update := advance f
  verifiedNow := valid f

variable (p : Job X Z I O K)

/-- Local checks on data, without assuming any computed posteriors, final
    actions, legal combinations, stop verdict, replay or terminal goal. -/
structure Link : Prop where
  initial : view f.initial = p.start
  full : ∀ i, i ∈ f.registers
  plan : ∀ s, f.program s = net p (view s)
  options : ∀ s, f.propose s = p.options (view s)
  allow : ∀ s, f.permit s = true ↔ (f.program s).permit
  protect : ∀ s i, f.keep s i = true ↔ (f.program s).protect i
  right : ∀ x a, f.rights x a = true ↔ p.rights x a
  obligations : f.need = p.need
  test : f.check = p.check
  price : f.cost = p.fee
  maximum : f.maximum = p.ceiling
  moves : support p f.env

theorem posterior (h : Link f p) (s : List X) (a : I) (o : O) :
    view (advance f s a o) = Flow.next p (view s) a o := by
  funext y
  apply propext
  constructor
  · intro hy
    obtain ⟨x,hx,mem⟩ := List.mem_flatMap.mp hy
    obtain ⟨⟨q,v⟩,ok,eq⟩ := List.mem_map.mp mem
    obtain ⟨move,same⟩ := List.mem_filter.mp ok
    change v = y at eq
    have e : q = o := of_decide_eq_true same
    subst q
    subst v
    exact ⟨x,hx,(h.moves x a o y).mp move⟩
  · rintro ⟨x,hx,move⟩
    exact List.mem_flatMap.mpr ⟨x,hx,List.mem_map.mpr ⟨(o,y),
      List.mem_filter.mpr ⟨(h.moves x a o y).mpr move, by simp⟩,rfl⟩⟩

omit [DecidableEq O] in
theorem permission (h : Link f p) (s : List X) (a : I) :
    lawful f s a = true ↔ (obs p).legal (view s) a := by
  simp only [lawful,List.all_eq_true,Bool.and_eq_true,h.right,h.price,h.maximum,
    decide_eq_true_eq,Bool.not_eq_true']
  constructor
  · intro all x hx
    obtain ⟨⟨legal,fee⟩,live⟩ := all x hx
    refine ⟨⟨legal,fun o y mv => fee (o,y) ((h.moves _ _ _ _).mpr mv)⟩,?_⟩
    cases e : f.env x a with
    | nil => simp [e] at live
    | cons oy tail =>
      exact ⟨oy.1,oy.2,(h.moves x a _ _).mp (by simp [e])⟩
  · intro all x hx
    obtain ⟨⟨right,fee⟩,o,y,mv⟩ := all x hx
    refine ⟨⟨right,?_⟩,?_⟩
    · rintro ⟨q,z⟩ mem
      exact fee q z ((h.moves _ _ _ _).mp mem)
    · have mem := (h.moves x a o y).mpr mv
      cases e : f.env x a with
      | nil => simp [e] at mem
      | cons => rfl

omit [DecidableEq O] in
theorem verdict (h : Link f p) (s : List X) :
    valid f s = true ↔ ready p (view s) := by
  simp only [valid,h.obligations,h.test,List.all_eq_true]
  exact Iff.rfl

theorem implements (h : Link f p) : Refines (machine f) p view := by
  refine ⟨h.initial,?_,h.options,permission f p h,h.plan,?_,posterior f p h,verdict f p h⟩
  · intro s
    simp only [machine,Bool.and_eq_true,Bool.not_eq_true',Bool.eq_false_iff,Ne,
      verdict f p h,openFor,funds,h.plan,fitsB,Fits,decide_eq_true_eq]
  · intro s
    exact retryOK _ _ _ _ h.full (h.allow s) (h.protect s)

end Finite
