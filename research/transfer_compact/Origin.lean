import Gate

namespace Origin

structure Tag where
  version : Nat
  layer : Nat
  head : Nat
  tick : Nat
  site : Nat
  deriving DecidableEq

inductive Addr where
  | material (i : Nat)
  | weight (i : Nat)
  | receipt (i : Nat)
  | present (i : Nat)
  | prior (back : Nat) (expected : Tag)
  | answer | future | table | rerun
  deriving DecidableEq

structure Node where
  tag : Tag
  op : Gate.Op
  left : Addr
  right : Addr
  deriving DecidableEq

structure Packet where
  raw : List Int
  seen : List Int
  deriving DecidableEq

structure Image where
  width : Nat
  version : Nat
  weights : List Int
  code : List Node

abbrev Bank := List (Tag × Int)

def allowed (d : Nat) : Addr → Bool
  | .material _ | .weight _ | .receipt _ | .present _ => true
  | .prior i _ => decide (i < d)
  | _ => false

def atTime (tick : Nat) : Addr → Bool
  | .receipt j | .present j => decide (j < tick)
  | .prior _ t => decide (t.tick ≤ tick)
  | _ => true

def slot (x : Packet) (i : Nat) := (x.seen[i]?).getD 0
def indicator (x : Packet) (i : Nat) : Int := if (x.seen[i]?).isSome then 1 else 0

def issued (v d : Nat) (n : Node) :=
  decide (n.tag.version = v ∧ n.tag.site = d) &&
    allowed d n.left && allowed d n.right && atTime n.tag.tick n.left && atTime n.tag.tick n.right

def valid (v : Nat) (d : Nat) : List Node → Bool
  | [] => true
  | n :: ns => issued v d n &&
      valid v (d+1) ns

def screen (f : Image) (submitted : List Node) : Bool :=
  decide (submitted = f.code) && valid f.version 0 submitted

def read (f : Image) (x : Packet) (s : Bank) : Addr → Option Int
  | .material i => x.raw[i]?
  | .weight i => f.weights[i]?
  | .receipt i => some (slot x i)
  | .present i => some (indicator x i)
  | .prior i tag => do
    let k ← s[i]?
    if k.1 = tag then some k.2 else none
  | _ => none

-- Logical provenance of one read. An in-range address by itself is
-- insufficient. A cached read names its producer, including its version.
inductive From (f : Image) (x : Packet) (s : Bank) : Addr → Int → Prop where
  | material {i v} : x.raw[i]? = some v → From f x s (.material i) v
  | weight {i v} : f.weights[i]? = some v → From f x s (.weight i) v
  | receipt (i) : From f x s (.receipt i) (slot x i)
  | present (i) : From f x s (.present i) (indicator x i)
  | prior {i t v} : s[i]? = some (t,v) → From f x s (.prior i t) v

theorem source {f : Image} {x : Packet} {s : Bank} {a : Addr} {v : Int}
    (h : read f x s a = some v) : From f x s a v := by
  cases a with
  | material _ => exact .material h
  | weight _ => exact .weight h
  | receipt i =>
    have e : slot x i = v := Option.some.inj h
    subst v
    exact .receipt i
  | present i =>
    have e : indicator x i = v := Option.some.inj h
    subst v
    exact .present i
  | prior i t =>
    cases e : s[i]? with
    | none => simp [read,e] at h
    | some p =>
      obtain ⟨j,u⟩ := p
      by_cases ok : j = t
      · subst j
        have a : u = v := by simpa [read,e] using h
        subst u
        exact .prior e
      · simp [read,e,ok] at h
  | _ => contradiction

def step (f : Image) (x : Packet) (s : Bank) (n : Node) : Option Int := do
  let a ← read f x s n.left
  let b ← read f x s n.right
  Gate.applyOp f.width n.op a b

def scan (f : Image) (x : Packet) : List Node → Bank → Option Bank
  | [], s => some s
  | n::ns, s => do
    let a ← step f x s n
    scan f x ns ((n.tag,a)::s)

inductive Trace (f : Image) (x : Packet) : List Node → Bank → Bank → Prop where
  | done (s) : Trace f x [] s s
  | write {n : Node} {ns : List Node} {s t : Bank} {a b : Int} :
    From f x s n.left a → From f x s n.right b →
    Gate.fits f.width a → Gate.fits f.width b → Gate.fits f.width (Gate.plain a b n.op) →
    Trace f x ns ((n.tag,Gate.plain a b n.op)::s) t → Trace f x (n::ns) s t

theorem sound (f : Image) (x : Packet) (ns : List Node) (s t : Bank)
    (ok : scan f x ns s = some t) : Trace f x ns s t := by
  induction ns generalizing s with
  | nil =>
    have eq : s = t := Option.some.inj ok
    subst t
    exact .done s
  | cons n ns ih =>
    cases hl : read f x s n.left with
    | none => simp [scan,step,hl] at ok
    | some a =>
      cases hr : read f x s n.right with
      | none => simp [scan,step,hl,hr] at ok
      | some b =>
        cases he : Gate.applyOp f.width n.op a b with
        | none => simp [scan,step,hl,hr,he] at ok
        | some r =>
          obtain ⟨eq,ha,hb,hv⟩ := Gate.executed he
          subst r
          exact .write (source hl) (source hr) ha hb hv (ih _ (by simpa [scan,step,hl,hr,he] using ok))

theorem extendsBank {f : Image} {x : Packet} {ns : List Node} {s t : Bank}
    (h : Trace f x ns s t) : ∃ l, t = l ++ s ∧ l.length = ns.length := by
  induction h with
  | done => exact ⟨[],rfl,rfl⟩
  | @write n ns s t a b _ _ _ _ _ _ ih =>
    obtain ⟨l,eq,len⟩ := ih
    exact ⟨l ++ [(n.tag,Gate.plain a b n.op)],by simp [eq],by simp [len]⟩

def load (f : Image) (x : Packet) (code : List Node) :=
  if screen f code then scan f x code [] else none

theorem checked {f : Image} {x : Packet} {ns : List Node} {t : Bank}
    (ok : load f x ns = some t) :
    ns = f.code ∧ valid f.version 0 ns = true ∧ Trace f x ns [] t ∧ t.length = ns.length := by
  unfold load at ok
  split at ok
  · rename_i test
    simp [screen] at test
    have h := sound f x ns [] t ok
    obtain ⟨l,eq,len⟩ := extendsBank h
    exact ⟨test.1,test.2,h,by simp [eq,len]⟩
  · contradiction

theorem forbidden (d : Nat) :
    allowed d .answer = false ∧ allowed d .future = false ∧
    allowed d .table = false ∧ allowed d .rerun = false ∧
    allowed d (.prior d ⟨0,0,0,0,0⟩) = false := by simp [allowed]

theorem stale (f : Image) (x : Packet) (s : Bank) (i : Nat) (t u : Tag) (v : Int)
    (seen : s[i]? = some (t,v)) (wrong : t.version ≠ u.version) :
    read f x s (.prior i u) = none := by
  have diff : t ≠ u := fun h => wrong (congrArg Tag.version h)
  simp [read,seen,diff]

def observe (raw log : List Int) (cut : Nat) : Packet := ⟨raw,log.take cut⟩

theorem causal (f : Image) (raw past left right : List Int) :
    load f (observe raw (past ++ left) past.length) f.code =
      load f (observe raw (past ++ right) past.length) f.code := by
  simp [observe]

-- A controlled intervention is separately typed and cannot be submitted
-- to load. Only the chosen node is clamped. Its ancestors are read-only.
def intervene (f : Image) (x : Packet) (before : List Node) (n : Node) (after : List Node)
    (v : Int) : Option Bank := do
  if screen f (before ++ n :: after) then
    let s ← scan f x before []
    let z ← Binary.narrow f.width v
    scan f x after ((n.tag,z)::s)
  else none

theorem cutFrame (f : Image) (x : Packet) (l : List Node) (a : Node) (r : List Node)
    (v : Int) (out : Bank) (ok : intervene f x l a r v = some out) :
    l ++ a::r = f.code ∧ Gate.fits f.width v ∧
    ∃ s tail, Trace f x l [] s ∧ out = tail ++ (a.tag,v)::s ∧ tail.length = r.length := by
  by_cases test : screen f (l ++ a::r) = true
  · cases hs : scan f x l [] with
    | none => simp [intervene,test,hs] at ok
    | some s =>
      cases hv : Binary.narrow f.width v with
      | none => simp [intervene,test,hs,hv] at ok
      | some z =>
        obtain ⟨eq,b⟩ := (Binary.noWrap _ _ _).mp hv
        subst z
        have h : scan f x r ((a.tag,v)::s) = some out := by simpa [intervene,test,hs,hv] using ok
        obtain ⟨tail,ex,len⟩ := extendsBank (sound f x _ _ _ h)
        simp [screen] at test
        exact ⟨test.1,b,s,tail,sound f x _ _ _ hs,ex,len⟩
  · simp [intervene,test] at ok

end Origin
