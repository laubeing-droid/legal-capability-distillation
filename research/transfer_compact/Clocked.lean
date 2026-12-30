import Origin
import Bounded

namespace Clocked
open Origin

def agree (t : Nat) (x y : Packet) :=
  x.raw = y.raw ∧ ∀ i, i < t → x.seen[i]? = y.seen[i]?

theorem prefixRead {x y : Packet} {t : Nat} (h : agree t x y)
    (f : Image) (s : Bank) (a : Addr) (r : Nat) (l : r ≤ t)
    (horizon : atTime r a = true) : read f x s a = read f y s a := by
  cases a with
  | material i => simp [Origin.read,h.1]
  | receipt i =>
    simp [atTime] at horizon
    simp [Origin.read,slot,h.2 i (by omega)]
  | present i =>
    simp [atTime] at horizon
    simp [Origin.read,indicator,h.2 i (by omega)]
  | _ => rfl

theorem prefixRun {x y : Packet} {t : Nat} (h : agree t x y)
    (f : Image) (ns : List Node) (d : Nat) (s : Bank)
    (validity : valid f.version d ns = true)
    (early : ∀ n, n ∈ ns → n.tag.tick ≤ t) :
    scan f x ns s = scan f y ns s := by
  induction ns generalizing d s with
  | nil => rfl
  | cons n ns ih =>
    simp only [valid,Bool.and_eq_true] at validity
    have part := validity.1
    simp only [issued,Bool.and_eq_true] at part
    have a := early n (by simp)
    have eq : step f x s n = step f y s n := by
      unfold step
      rw [prefixRead h _ _ _ _ a part.1.2,prefixRead h _ _ _ _ a part.2]
    rw [scan,scan,eq]
    cases e : step f y s n with
    | none => rfl
    | some v => exact ih (d+1) _ validity.2 (fun i hi => early i (by simp [hi]))

theorem blockFuture (n : Node) (v d j : Nat)
    (port : n.left = .receipt j) (later : n.tag.tick ≤ j) :
    issued v d n = false := by
  simp [issued,port,atTime,show ¬ j < n.tag.tick by omega]

theorem blockAnswer (n : Node) (v d : Nat)
    (bad : n.left = .answer ∨ n.left = .table ∨ n.left = .rerun ∨ n.left = .future) :
    issued v d n = false := by
  rcases bad with h|h|h|h <;> simp [issued,h,allowed]

-- A packet can be made by a checked loader. The only runtime field is
-- the raw prefix. There is no user-provided activation bank.
def usable (f : Image) (x : Packet) := (load f x f.code).isSome = true
abbrev Input (f : Image) := {x : Packet // usable f x}
def admitInput (f : Image) (x : Packet) : Option (Input f) :=
  if h : (load f x f.code).isSome = true then some ⟨x,h⟩ else none

variable {f : Image}
def memory (z : Input f) := (load f z.val f.code).get z.property
abbrev Reg (f : Image) := Fin f.code.length

def front (z : Input f) (i : Reg f) : Int :=
  ((memory z)[i.val]?).map Prod.snd |>.getD 0

theorem derived (z : Input f) :
    Trace f z.val f.code [] (memory z) ∧ (memory z).length = f.code.length ∧
    ∀ i : Reg f, ∃ t, (memory z)[i.val]? = some (t,front z i) := by
  have ok : load f z.val f.code = some (memory z) :=
    (Option.some_get (show (load f z.val f.code).isSome = true from z.property)).symm
  obtain ⟨_,_,h,len⟩ := checked ok
  refine ⟨h,len,?_⟩
  intro i
  have b : i.val < (memory z).length := by rw [len]; exact i.isLt
  refine ⟨((memory z)[i.val]'b).1,?_⟩
  simp [front,List.getElem?_eq_getElem b]

-- A receipt appends the action address and the external result to the
-- exact previous record. No receipt is supplied to the arithmetic gate.
def append (z : Packet) (a : Reg f) (o : Int) : Packet :=
  ⟨z.raw,z.seen ++ [(a.val:Int),o]⟩

abbrev State (f : Image) (Y : Type) := Input f × Y
abbrev Task (f : Image) (Y K : Type) := Flow.Job (State f Y) (Input f) (Reg f) Int K
variable {Y K : Type}

structure OriginLaw (p : Task f Y K) (initial : Input f) : Prop where
  first : ∀ x, p.start x → x.1 = initial
  receipt : ∀ x a o y, p.transfer x a o y → y.1.val = append x.1.val a o

theorem synchronized (p : Task f Y K) {z : Input f} (law : OriginLaw p z)
    (s : State f Y → Prop) (rs : Flow.Reach p s) :
    ∀ x, s x → ∀ y, s y → x.1 = y.1 := by
  induction rs with
  | start =>
    intro x a y b
    exact (law.first x a).trans (law.first y b).symm
  | @advance s a o _ _ _ ih =>
    rintro x ⟨u,hu,tx⟩ y ⟨v,hv,ty⟩
    apply Subtype.ext
    rw [law.receipt u a o x tx,law.receipt v a o y ty,ih _ hu _ hv]

-- Abstract posterior selection. All representatives expose identical
-- packets. On the finite backend one reads the first surviving element.
open Classical in
noncomputable def visible (z : Input f) (s : State f Y → Prop) : Input f :=
  if h : ∃ x, s x then (Classical.choose h).1 else z

theorem unique (p : Task f Y K) {z : Input f} (law : OriginLaw p z)
    (s : State f Y → Prop) (rs : Flow.Reach p s) (x : State f Y) (hx : s x) :
    visible z s = x.1 := by
  have h := Flow.inhabited p rs
  rw [visible,dif_pos h]
  exact synchronized p law s rs _ (Classical.choose_spec h) x hx

end Clocked
