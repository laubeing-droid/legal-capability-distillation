import Graph18
import Compare18

namespace Meter18
open Cell18 Graph18 Compare18

-- One frozen direct-index layout. Source kernel costs and the library
-- manifest are external inputs. Both lanes share the same slot width.
structure Schedule where
  widthPred : Nat
  inputs : Nat
  calls : Nat
  sourceWork : Atom → Nat
  sourceFetch : Atom → Nat
  sourceLibrary : Nat

def word (s : Schedule) := s.widthPred + 1
def mul (s : Schedule) := word s * word s
def divide (s : Schedule) := 2 * mul s
def term (s : Schedule) := 3 * word s + mul s

-- The literal subtract, rectify, multiply, accumulate sequence.
def hinges (s : Schedule) (x : Int) : Knots → Int × Nat
  | [] => (0,0)
  | (k,w)::l =>
    let z := hinges s x l
    (w * Program.act true (x-k) + z.1,term s + z.2)

theorem terms (s : Schedule) (x : Int) (l : Knots) :
    hinges s x l = (pieces x l,l.length * term s) := by
  induction l with
  | nil => simp [hinges,pieces]
  | cons h l ih =>
    obtain ⟨k,w⟩ := h
    simp only [hinges,pieces,ih,List.length_cons,Nat.succ_mul]
    rw [Nat.add_comm (term s)]

def params : Code → Nat
  | .constant z => Tariff.sint z
  | .product d => Tariff.natBits d
  | .line d b l => Tariff.natBits d + Tariff.sint b +
      Tariff.listBits (fun (kw : Int × Int) => Tariff.sint kw.1 + Tariff.sint kw.2) l
  | _ => 0

def arithmetic (s : Schedule) : Code → Nat
  | .product _ => word s + mul s + divide s
  | .line _ _ l => l.length * term s + 2 * word s + divide s
  | _ => word s

structure Prices (A : Type) where
  command : A → Nat
  operations : A → Nat
  libraryRead : A → Nat
  library : Nat

def original (s : Schedule) : Prices Atom where
  command := fun op => match op with
    | .weight i => 5 + Tariff.natBits i
    | _ => 5
  operations := s.sourceWork
  libraryRead := s.sourceFetch
  library := s.sourceLibrary

def compiled (s : Schedule) : Prices Code :=
  ⟨fun c => 3 + params c,arithmetic s,fun _ => 0,0⟩

variable {A V : Type}

def bits (p : Prices A) (n : Node A) :=
  Tariff.natBits n.lhs + Tariff.natBits n.rhs + p.command n.op

def asset (p : Prices A) (l : List (Node A)) :=
  p.library + Tariff.listBits (bits p) l

-- Addresses are decoded, checked and translated before allocating a slot.
def cycle (s : Schedule) (p : Prices A) (n : Node A) :=
  bits p n + 4 * word s + p.operations n.op

def work (s : Schedule) (p : Prices A) (l : List (Node A)) :=
  (l.map (cycle s p)).sum

-- Two slot reads and one append, plus the instruction stream and table reads.
def traffic (s : Schedule) (p : Prices A) (l : List (Node A)) :=
  Tariff.natBits l.length +
    (l.map fun n => bits p n + 3 * word s + p.libraryRead n.op).sum

def attach (s : Schedule) (p : Prices A) (l : List (Node A)) (b : Plan) : Plan :=
  { b with
    graph := b.graph + work s p l
    assets := b.assets + asset p l
    execute := ⟨.cache,s.calls,traffic s p l⟩ :: b.execute
    runPeak := b.runPeak + (s.inputs + l.length) * word s }

def sourcePlan (g : Graph) (s : Schedule) (p : Plan) :=
  attach s (original s) (source g) p

def lowerPlan (g : Graph) (s : Schedule) (p : Plan) :=
  attach s (compiled s) (lower g) p

-- A visit log records a bad address as an attempted instruction too.
def observe (f : A → V → V → V) :
    List (Node A) → List V → Option (List V) × List (Node A)
  | [],src => (some src,[])
  | n::l,src =>
    match src[n.lhs]?,src[n.rhs]? with
    | some a,some b =>
      let z := observe f l (f n.op a b :: src)
      (z.1,n::z.2)
    | _,_ => (none,[n])

theorem visits (f : A → V → V → V) (l : List (Node A)) (src : List V) :
    (observe f l src).1 = eval f l src ∧
    (∃ rest, (observe f l src).2 ++ rest = l) ∧
    (∀ dst, eval f l src = some dst →
      (observe f l src).2 = l ∧ dst.length = l.length + src.length) := by
  induction l generalizing src with
  | nil =>
    refine ⟨rfl,⟨[],rfl⟩,?_⟩
    intro dst h
    have eq : src = dst := Option.some.inj h
    subst dst
    exact ⟨rfl,by simp⟩
  | cons n l ih =>
    cases left : src[n.lhs]? with
    | none =>
      refine ⟨?_,⟨l,?_⟩,?_⟩
      · simp [observe,eval,left]
      · simp [observe,left]
      · simp [eval,left]
    | some a =>
      cases right : src[n.rhs]? with
      | none =>
        refine ⟨?_,⟨l,?_⟩,?_⟩
        · simp [observe,eval,left,right]
        · simp [observe,left,right]
        · simp [eval,left,right]
      | some b =>
        obtain ⟨eq,⟨rest,rst⟩,done⟩ := ih (f n.op a b :: src)
        simp only [observe,eval,left,right]
        refine ⟨eq,⟨rest,?_⟩,?_⟩
        · rw [List.cons_append,rst]
        · intro dst h
          obtain ⟨same,len⟩ := done dst h
          refine ⟨congrArg (List.cons n) same,?_⟩
          simp only [List.length_cons] at len ⊢
          omega

def Recorded (f : A → V → V → V) (l : List (Node A)) (src dst : List V)
    (s : Schedule) (p : Prices A) (b out : Plan) : Prop :=
  let seen := (observe f l src).2
  (observe f l src).1 = some dst ∧ seen = l ∧
  out.graph = b.graph + work s p seen ∧
  out.assets = b.assets + asset p seen ∧
  out.execute = ⟨.cache,s.calls,traffic s p seen⟩ :: b.execute ∧
  (s.inputs = src.length → out.runPeak = b.runPeak + dst.length * word s)

theorem recorded (f : A → V → V → V) (l : List (Node A)) (src dst : List V)
    (s : Schedule) (p : Prices A) (b : Plan) (go : eval f l src = some dst) :
    Recorded f l src dst s p b (attach s p l b) := by
  obtain ⟨same,_,done⟩ := visits f l src
  obtain ⟨seen,len⟩ := done dst go
  refine ⟨same.trans go,seen,?_,?_,?_,?_⟩
  · simp only [attach,seen]
  · simp only [attach,seen]
  · simp only [attach,seen]
  · intro h
    simp only [attach,len,h,Nat.add_comm src.length l.length]

def Paired {X : Type} (m : Sem X) (g : Graph) (xs : List X) (bands out : List Cell18.Band)
    (s : Schedule) (base alt : Plan) : Prop :=
  Recorded (fun op x y => run x y op) (lower g) (bands.map Cell18.Band.center)
    (out.map Cell18.Band.center) s (compiled s) alt (lowerPlan g s alt) ∧
  ∃ dst, encloses m dst out ∧
    Recorded m.atom (source g) xs dst s (original s) base (sourcePlan g s base)

theorem paired {X : Type} (m : Sem X) (g : Graph) (xs : List X) (bands out : List Cell18.Band)
    (s : Schedule) (base alt : Plan) (valid : Valid m g)
    (initial : encloses m xs bands) (go : audit g bands = some out) :
    Paired m g xs bands out s base alt := by
  obtain ⟨runOK,_,dst,sourceOK,close⟩ := refineGraph m g valid xs bands out initial go
  exact ⟨recorded _ _ _ _ _ _ _ runOK,dst,close,recorded _ _ _ _ _ _ _ sourceOK⟩

end Meter18
