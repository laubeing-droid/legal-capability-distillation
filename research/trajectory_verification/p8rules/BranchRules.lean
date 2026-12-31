import ChainPages

namespace BranchRules
open ChainPages (Query Page View)

inductive Literal where
  | input (i : Nat)
  | returned (id : Nat) (q : Query) (a : Nat)
  | missing (id : Nat) (q : Query) (a : Nat)
  deriving DecidableEq

structure World where
  given : Nat → Bool
  service : Query → View
  record : Nat → List Page

def evidence (w : World) : Literal → Bool
  | .input i => w.given i
  | .returned id q a =>
    (ChainPages.read q (w.service q) (w.record id)).any fun ys => decide (a ∈ ys)
  | .missing id q a => ChainPages.absent q (w.service q) a (w.record id)

-- A positive data dependency names a port produced before the current row.
-- Negative tests are explicit certificates, never the complement of a failed read.
structure Row where
  needs : List Nat
  tests : List Literal
  port : Nat
  deriving DecidableEq

abbrev Signal := Literal → Bool
abbrev State := Nat → Bool

def put (b : Signal) (s : State) (r : Row) : State := fun i =>
  if i = r.port then s i || (r.tests.all b && r.needs.all s) else s i

def run (b : Signal) : List Row → State → State
  | [], s => s
  | r::rs, s => run b rs (put b s r)

def empty : State := fun _ => false

-- Backward relevance is relative to this list, not to routes absent from it.
def slice : List Row → List Nat → List Row × List Nat
  | [], goals => ([],goals)
  | r::rs, goals =>
    let p := slice rs goals
    if r.port ∈ p.2 then (r::p.1,r.needs ++ p.2) else p

def agrees (ks : List Nat) (s t : State) := ∀ i ∈ ks, s i = t i

theorem backward (b : Signal) (rs : List Row) (goals : List Nat) (s t : State)
    (same : agrees (slice rs goals).2 s t) :
    agrees goals (run b rs s) (run b (slice rs goals).1 t) := by
  induction rs generalizing s t with
  | nil => exact same
  | cons r rs ih =>
    by_cases k : r.port ∈ (slice rs goals).2
    · simp only [slice,if_pos k,run] at same ⊢
      apply ih
      have e : r.needs.all s = r.needs.all t := by
        apply Bool.eq_iff_iff.mpr
        simp only [List.all_eq_true]
        apply forall_congr'
        intro i
        apply forall_congr'
        intro hi
        rw [same i (List.mem_append_left _ hi)]
      intro i hi
      simp only [put,e,same i (List.mem_append_right _ hi)]
    · simp only [slice,if_neg k,run] at same ⊢
      apply ih
      intro i hi
      have u : i ≠ r.port := by rintro rfl; exact k hi
      simp only [put,if_neg u,same i hi]

-- Disjunctive guards. A template supplied independently can mention any branch.
abbrev Clause := List Literal
abbrev Guards := List Clause
abbrev Store := Nat → Guards

def holds (b : Signal) (gs : Guards) := gs.any (fun g => g.all b)
def meet (xs ys : Guards) := xs.flatMap (fun a => ys.map (a ++ ·))

theorem conjunction (b : Signal) (xs ys : Guards) :
    holds b (meet xs ys) = (holds b xs && holds b ys) := by
  apply Bool.eq_iff_iff.mpr
  simp only [holds,meet,List.any_eq_true,List.mem_flatMap,List.mem_map,
    Bool.and_eq_true]
  constructor
  · rintro ⟨_,⟨a,ha,u,hu,rfl⟩,ok⟩
    rw [List.all_append,Bool.and_eq_true] at ok
    exact ⟨⟨a,ha,ok.1⟩,⟨u,hu,ok.2⟩⟩
  · rintro ⟨⟨a,ha,x⟩,⟨u,hu,y⟩⟩
    exact ⟨_,⟨a,ha,u,hu,rfl⟩,by simp [x,y]⟩

def requireAll (g : Store) : List Nat → Guards
  | [] => [[]]
  | i::is => meet (g i) (requireAll g is)

private theorem allParents (b : Signal) (g : Store) (ns : List Nat) :
    holds b (requireAll g ns) = ns.all (fun i => holds b (g i)) := by
  induction ns with
  | nil => rfl
  | cons i ns ih => rw [requireAll,conjunction,ih,List.all_cons]

def extend (g : Store) (r : Row) : Store := fun i =>
  if i = r.port then g i ++ meet [r.tests] (requireAll g r.needs) else g i

def compile : List Row → Store → Store
  | [], g => g
  | r::rs, g => compile rs (extend g r)

def seed : Store := fun _ => []

theorem forward (b : Signal) (rs : List Row) (g : Store) (i : Nat) :
    holds b (compile rs g i) = run b rs (fun k => holds b (g k)) i := by
  induction rs generalizing g with
  | nil => rfl
  | cons r rs ih =>
    have eq : (fun k => holds b (extend g r k)) = put b (fun k => holds b (g k)) r := by
      funext j
      unfold extend put
      split
      · rw [show ∀ (x y : Guards), holds b (x ++ y) = (holds b x || holds b y)
            from fun x y => List.any_append,conjunction,allParents]
        simp [holds]
      · rfl
    rw [compile,ih,eq,run]

-- A conservative syntactic check for correlated signals. It is exact over
-- unrestricted valuations, proved using each clause's characteristic valuation.
def entails (xs ys : Guards) :=
  xs.all fun x => ys.any fun y => y.all fun a => decide (a ∈ x)

theorem inclusion (xs ys : Guards) :
    entails xs ys = true ↔ ∀ b, holds b xs = true → holds b ys = true := by
  simp only [entails,holds,List.all_eq_true,List.any_eq_true,decide_eq_true_eq]
  constructor
  · rintro h b ⟨x,hx,yes⟩
    obtain ⟨y,hy,sub⟩ := h x hx
    exact ⟨y,hy,fun a ha => yes a (sub a ha)⟩
  · intro h x hx
    have e := h (fun a => decide (a ∈ x)) ⟨x,hx,fun a ha => decide_eq_true ha⟩
    simpa only [decide_eq_true_eq] using e

def check (impl spec : Guards) := entails impl spec && entails spec impl

theorem exactCheck (xs ys : Guards) :
    check xs ys = true ↔ ∀ b, holds b xs = holds b ys := by
  rw [check,Bool.and_eq_true,inclusion,inclusion]
  constructor
  · exact fun h b => Bool.eq_iff_iff.mpr ⟨h.1 b,h.2 b⟩
  · exact fun h => ⟨fun b e => (h b).symm.trans e,fun b e => (h b).trans e⟩

def audit (rs : List Row) (goals : List Nat) (spec : Store) :=
  let g := compile (slice rs goals).1 seed
  goals.all fun i => check (g i) (spec i)

theorem allBranches (rs : List Row) (goals : List Nat) (spec : Store) :
    audit rs goals spec = true ↔
      ∀ i ∈ goals, ∀ b, run b rs empty i = holds b (spec i) := by
  simp only [audit,List.all_eq_true,exactCheck]
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  apply forall_congr'
  intro b
  have eq : (fun k => holds b (seed k)) = empty := by
    funext k
    rfl
  rw [forward,eq,← backward b rs goals empty empty (fun _ _ => rfl) i hi]

theorem verified (rs : List Row) (goals : List Nat) (spec : Store)
    (ok : audit rs goals spec = true) (w : World) (i : Nat) (hi : i ∈ goals) :
    run (evidence w) (slice rs goals).1 empty i =
      holds (evidence w) (spec i) := by
  rw [← backward (evidence w) rs goals empty empty
          (fun _ _ => rfl) i hi]
  exact (allBranches _ _ _).mp ok i hi _


open ChainPages (sample view transcript)

def proofAt (i : Nat) : Literal := .missing i sample 9
def hit : Literal := .returned 0 sample 7
def first : Row := ⟨[],[hit],1⟩
def pass (i : Nat) : Row := ⟨[1],[proofAt i],2⟩
def alternate : Row := ⟨[],[.input 6],2⟩
def route := [first,pass 0]
def template := route ++ [alternate]
def policy : Store := fun i =>
  if i = 2 then [[hit,proofAt 0],[.input 6]] else []
def exampleView (ok : Bool) (ps : List ChainPages.Page) : World :=
  ⟨fun i => ok && decide (i = 6),fun _ => view,fun _ => ps⟩

theorem omitted :
    let seen := evidence (exampleView false transcript)
    let unseen := evidence (exampleView true [])
    run seen route empty 2 = true ∧ run seen template empty 2 = true ∧
    run unseen (slice route [2]).1 empty 2 = false ∧ run unseen template empty 2 = true ∧
    audit route [2] policy = false ∧ audit template [2] policy = true ∧
    run (evidence (exampleView false (transcript.take 1))) template empty 2 = false := by
  decide +kernel

theorem redundant (w : World) (a b : Nat) (eq : w.record a = w.record b) :
    (slice [first,pass a,pass b] [2]).1.length = 3 ∧
    (slice [first,pass a] [2]).1.length = 2 ∧
    run (evidence w) [first,pass a,pass b] empty =
      run (evidence w) [first,pass a] empty := by
  refine ⟨rfl,rfl,?_⟩
  funext i
  by_cases h : i = 2
  · subst i
    simp [run,put,pass,proofAt,evidence,eq]
  · simp [run,put,pass,h]

-- Distinct authority requirements cannot be contracted by matching payloads.
theorem bothRequired :
    let dual : Row := ⟨[1],[proofAt 0,proofAt 1],2⟩
    let one : World := {exampleView false transcript with
      record := fun i => if i = 0 then transcript else []}
    run (evidence (exampleView false transcript)) [first,dual] empty 2 = true ∧
    run (evidence one) [first,dual] empty 2 = false ∧
    run (evidence one) route empty 2 = true ∧
    check [[hit,proofAt 0]] [[hit,proofAt 0,proofAt 1]] = false := by
  decide +kernel

-- Only a conditional ratio of input volumes. Common work strictly destroys it.
theorem inputRatio (k other : Nat) (positive : 0 < other) :
    5*(358*k) = 358*(5*k) ∧ 5*(358*k+other) < 358*(5*k+other) := by
  omega

end BranchRules
