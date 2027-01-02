import TypedSharedGraph
import GraphPaths

namespace GraphGeneration
open TypedSharedGraph

structure Atom (D : Nat→Type) where
  input : List Nat
  output : Nat
  op : Values D input→Datum D output

structure Literal (D : Nat→Type) where
  tag : Nat
  value : Datum D tag

structure Library (D : Nat→Type) where
  atoms : List (Atom D)
  literals : List (Literal D)

inductive Code where
  | source (id : Nat)
  | literal (id : Nat)
  | operation (id : Nat) (parents : List Nat)
  deriving DecidableEq, Repr

structure Description where
  body : List Code
  exits : List Nat
  deriving DecidableEq, Repr

variable {D : Nat→Type} {S Z O : List Nat}

def decodeNode (lib : Library D) (S : List Nat) :
    Code→Option ((t : Nat) × RawNode D S t)
  | .source i => do
    let t ← S[i]?
    pure ⟨t,.source i⟩
  | .literal i => do
    let v ← lib.literals[i]?
    pure ⟨v.tag,.literal v.value⟩
  | .operation i ps => do
    let a ← lib.atoms[i]?
    pure ⟨a.output,.operation (I:=a.input) ps a.op⟩

def decodePlan (lib : Library D) (S : List Nat) : (Γ : List Nat)→List Code→
    Option ((Δ : List Nat) × RawPlan D S Γ Δ)
  | Γ,[] => some ⟨Γ,.done⟩
  | Γ,c::cs => do
    let x ← decodeNode lib S c
    let y ← decodePlan lib S (x.1::Γ) cs
    pure ⟨y.1,.step x.2 y.2⟩

/-- Independent representability by stable library identifiers in the
declared topology. This relation is not an assumption of a successful
candidate search; it is a code-by-code relation to the actual raw plan. -/
inductive Coded (lib : Library D) (S : List Nat) :
    {Γ Δ : List Nat}→ List Code→RawPlan D S Γ Δ→Prop
  | done {Γ} : Coded lib S [] (.done : RawPlan D S Γ Γ)
  | step {Γ Δ t} {c cs} {r : RawNode D S t} {p : RawPlan D S (t::Γ) Δ}
      : decodeNode lib S c=some ⟨t,r⟩ → Coded lib S cs p → Coded lib S (c::cs) (.step r p)

theorem decode_coded (lib : Library D) (S : List Nat)
    (cs : List Code) (p : RawPlan D S Γ Δ) (h : Coded lib S cs p) :
    decodePlan lib S Γ cs=some ⟨Δ,p⟩ := by
  induction h with
  | done => rfl
  | step hn hp ih => simp [decodePlan,hn,ih]

/-- Source/literal depth 0, operation depth one more than its deepest
ordered parent. Since row references are oldest-first, levels are appended.
Bad references cannot pass resolvePlan (so getD does not legalize one). -/
def nextLevel (ls : List Nat) : Code→Nat
  | .source _ => 0
  | .literal _ => 0
  | .operation _ ps => 1+(ps.map (fun i=>ls[i]?.getD 0)).foldl max 0

def levels (ls : List Nat) : List Code→List Nat
  | []=>ls
  | c::cs=>levels (ls++[nextLevel ls c]) cs

theorem levels_length (ls : List Nat) (cs : List Code) :
    (levels ls cs).length=ls.length+cs.length := by
  induction cs generalizing ls with
  | nil => simp [levels]
  | cons c cs ih => simp [levels,ih]; omega

def boundedDepth (Z : List Nat) (limit : Nat) (cs : List Code) : Bool :=
  (levels (List.replicate Z.length 0) cs).all (fun k=>decide (k≤limit))

theorem depth_exact (Z : List Nat) (limit : Nat) (cs : List Code) :
    boundedDepth Z limit cs=true ↔ ∀ k∈levels (List.replicate Z.length 0) cs,k≤limit := by
  simp [boundedDepth,List.all_eq_true]

/-- Complete finite alphabet: every source/literal and every library atom's
actual arity, using a supplied address bound. Type/earlier-row legality
is independently checked later; no single-hole split is used. -/
def alphabet (lib : Library D) (S : List Nat) (addressBound : Nat) : List Code :=
  (List.range S.length).map Code.source ++
  (List.range lib.literals.length).map Code.literal ++
  (List.range lib.atoms.length).flatMap (fun a =>
    match lib.atoms[a]? with
    | none => []
    | some atom => (GraphPaths.words (List.range addressBound) atom.input.length).map (Code.operation a))

def CodeBound (lib : Library D) (S : List Nat) (addressBound : Nat) : Code→Prop
  | .source i => i<S.length
  | .literal i => i<lib.literals.length
  | .operation i ps => ∃ a,lib.atoms[i]?=some a ∧ ps.length=a.input.length ∧ ∀ p∈ps,p<addressBound

theorem alphabet_source (lib : Library D) (S : List Nat) (addressBound i : Nat) (h : i<S.length) :
    Code.source i∈alphabet lib S addressBound := by
  unfold alphabet
  exact List.mem_append_left _ (List.mem_append_left _ (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩))

theorem alphabet_literal (lib : Library D) (S : List Nat) (addressBound i : Nat) (h : i<lib.literals.length) :
    Code.literal i∈alphabet lib S addressBound := by
  unfold alphabet
  exact List.mem_append_left _ (List.mem_append_right _ (List.mem_map.mpr ⟨i,List.mem_range.mpr h,rfl⟩))

theorem alphabet_operation (lib : Library D) (S : List Nat) (addressBound i : Nat)
    (ps : List Nat) (a : Atom D)
    (hi : lib.atoms[i]?=some a) (hl : ps.length=a.input.length)
    (hp : ∀ p∈ps,p<addressBound) :
    Code.operation i ps∈alphabet lib S addressBound := by
  unfold alphabet
  apply List.mem_append_right
  apply List.mem_flatMap.mpr
  refine ⟨i,List.mem_range.mpr (List.getElem?_eq_some_iff.mp hi).1,?_⟩
  rw [hi]
  apply List.mem_map.mpr
  exact ⟨ps,(GraphPaths.words_exact _ _ _).mpr ⟨hl,fun _ hm=>List.mem_range.mpr (hp _ hm)⟩,rfl⟩

theorem bounded_code_member (lib : Library D) (S : List Nat) (addressBound : Nat) (c : Code)
    (h : CodeBound lib S addressBound c) : c∈alphabet lib S addressBound := by
  cases c with
  | source i => exact alphabet_source lib S addressBound i h
  | literal i => exact alphabet_literal lib S addressBound i h
  | operation i ps =>
    obtain ⟨a,h1,h2,h3⟩ := h
    exact alphabet_operation lib S addressBound i ps a h1 h2 h3

def bodies (lib : Library D) (S Z : List Nat) (maxRows : Nat) : List (List Code) :=
  (List.range (maxRows+1)).flatMap (GraphPaths.words (alphabet lib S (Z.length+maxRows)))

theorem body_exact (lib : Library D) (S Z : List Nat) (maxRows : Nat) (cs : List Code) :
    cs∈bodies lib S Z maxRows ↔ cs.length≤maxRows ∧
      cs⊆alphabet lib S (Z.length+maxRows) := by
  simp only [bodies,List.mem_flatMap,List.mem_range,GraphPaths.words_exact]
  constructor
  · rintro ⟨k,hk,he,hs⟩;exact ⟨by omega,hs⟩
  · rintro ⟨hl,hs⟩;exact ⟨cs.length,by omega,rfl,hs⟩

def descriptions (lib : Library D) (S Z O : List Nat) (maxRows : Nat) : List Description :=
  (bodies lib S Z maxRows).flatMap (fun cs=>
    (GraphPaths.words (List.range (Z.length+maxRows)) O.length).map (fun ex=>⟨cs,ex⟩))

theorem descriptions_exact (lib : Library D) (S Z O : List Nat) (maxRows : Nat) (d : Description) :
    d∈descriptions lib S Z O maxRows ↔ d.body.length≤maxRows ∧
      d.body⊆alphabet lib S (Z.length+maxRows) ∧ d.exits.length=O.length ∧
      ∀ i∈d.exits,i<Z.length+maxRows := by
  cases d with
  | mk body exits =>
    simp only [descriptions,List.mem_flatMap,List.mem_map,Description.mk.injEq,body_exact,GraphPaths.words_exact]
    constructor
    · rintro ⟨cs,hc,ex,he,rfl,rfl⟩
      exact ⟨hc.1,hc.2,he.1,fun i hi=>List.mem_range.mp (he.2 hi)⟩
    · rintro ⟨hl,hs,he,hb⟩
      exact ⟨body,⟨hl,hs⟩,exits,⟨he,fun _ hm=>List.mem_range.mpr (hb _ hm)⟩,rfl,rfl⟩

def compileDescription (lib : Library D) (S Z O : List Nat) (limit : Nat) (d : Description) :
    Option (Graph D S Z O) := do
  if boundedDepth Z limit d.body then
    let p ← decodePlan lib S Z d.body
    let op ← resolvePlan p.2
    let ex ← resolveInputs p.1 O d.exits
    pure ⟨p.1,op,ex⟩
  else none

theorem compile_coded_graph (lib : Library D) (S Z O : List Nat) (limit : Nat)
    (d : Description) (p : RawPlan D S Z Δ) (op : Plan D S Z Δ)
    (ex : H (fun t=>Ref t Δ) O) (hd : boundedDepth Z limit d.body=true)
    (hp : Coded lib S d.body p) (hr : resolvePlan p=some op)
    (he : resolveInputs Δ O d.exits=some ex) :
    compileDescription lib S Z O limit d=some ⟨Δ,op,ex⟩ := by
  rw [compileDescription,if_pos hd]
  simp [decode_coded lib S _ p hp,hr,he]

def generate (lib : Library D) (S Z O : List Nat) (maxRows limit : Nat) :
    List (Description×Graph D S Z O) :=
  (descriptions lib S Z O maxRows).filterMap
    (fun d=>(compileDescription lib S Z O limit d).map (fun g=>(d,g)))

theorem generated_exact (lib : Library D) (S Z O : List Nat) (maxRows limit : Nat) (d : Description)
    (g : Graph D S Z O) :
    (d,g)∈generate lib S Z O maxRows limit ↔
    d∈descriptions lib S Z O maxRows ∧ compileDescription lib S Z O limit d=some g := by
  unfold generate
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x,hx,he⟩
    cases hh : compileDescription lib S Z O limit x with
    | none => simp [hh] at he
    | some y => simp [hh] at he; obtain ⟨rfl,rfl⟩ := he; exact ⟨hx,hh⟩
  · rintro ⟨hd,hg⟩
    exact ⟨d,hd,by simp [hg]⟩

/-- Complete for any bounded, library-representable raw DAG with successful
topology/type resolution and every required output/audit address. All
outputs use the same shared row table, not independent branch choices. -/
theorem all_legal_graphs_generated (lib : Library D) (S Z O : List Nat) (maxRows limit : Nat)
    (d : Description) (p : RawPlan D S Z Δ) (op : Plan D S Z Δ)
    (ex : H (fun t=>Ref t Δ) O)
    (hsize : d.body.length≤maxRows)
    (hcodes : ∀ c∈d.body,CodeBound lib S (Z.length+maxRows) c)
    (hexlen : d.exits.length=O.length) (hex : ∀ i∈d.exits,i<Z.length+maxRows)
    (hd : boundedDepth Z limit d.body=true) (hp : Coded lib S d.body p)
    (hr : resolvePlan p=some op) (he : resolveInputs Δ O d.exits=some ex) :
    (d,⟨Δ,op,ex⟩)∈generate lib S Z O maxRows limit := by
  apply (generated_exact lib S Z O maxRows limit d _).mpr
  exact ⟨(descriptions_exact lib S Z O maxRows d).mpr
      ⟨hsize,fun c hc=>bounded_code_member lib S _ c (hcodes c hc),hexlen,hex⟩,
    compile_coded_graph lib S Z O limit d p op ex hd hp hr he⟩

/-- The complete bounded search uses existing common-route test for
the entire graph and all recorded exits; no per-branch independent route. -/
def inverse (eqD : ∀ t,DecidableEq (D t)) (lib : Library D) (S Z O : List Nat)
    (maxRows limit : Nat) (ss : List (Sample D S Z O)) :
    List (Description×Graph D S Z O) :=
  (generate lib S Z O maxRows limit).filter (fun x=>survives eqD x.2 ss)

theorem inverse_exact (eqD : ∀ t,DecidableEq (D t)) (lib : Library D) (S Z O : List Nat)
    (maxRows limit : Nat) (ss : List (Sample D S Z O)) (d : Description) (g : Graph D S Z O) :
    (d,g)∈inverse eqD lib S Z O maxRows limit ss ↔
      (d,g)∈generate lib S Z O maxRows limit ∧
      ∀ s∈ss,∃ a : Assignment D S,
      Allowed s.allowed a∧s.anchor a=true∧actualOutputs g s.input a=s.expected := by
  simp [inverse,List.mem_filter,survives_exact]

end GraphGeneration
