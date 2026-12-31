import Triangle18
import Balance12

namespace Factor21
open Triangle18

-- One list of alternatives per component, one shared next layer.
-- No cross-component state is implicit in this representation.
abbrev Chain := List (List Colour)

def accept : Chain → Word → Bool
  | [], [] => true
  | node::rest, c::cs => decide (c ∈ node) && accept rest cs
  | _, _ => false

def product : Chain → List Word
  | [] => [[]]
  | node::rest =>
    let suffixes := product rest
    node.flatMap fun c => suffixes.map (c :: ·)

theorem language (d : Chain) (w : Word) : accept d w = true ↔ w ∈ product d := by
  induction d generalizing w with
  | nil => cases w <;> simp [accept,product]
  | cons node rest ih => cases w <;> simp [product,accept,List.mem_flatMap,ih]

def graph (n : Nat) := List.replicate n [Colour.red,.green,.blue]

theorem small (n : Nat) : (graph n).length = n ∧
    ((graph n).map List.length).sum = 3*n ∧
    ∀ w, accept (graph n) w = true ↔ w.length = n := by
  induction n with
  | zero => refine ⟨rfl,rfl,?_⟩; intro w; cases w <;> simp [graph,accept]
  | succ n ih =>
    have e : graph (n+1) = [Colour.red,.green,.blue]::graph n := List.replicate_succ
    rw [e]
    refine ⟨by simp [ih.1],by simp [ih.2.1]; omega,?_⟩
    intro w
    cases w with
    | nil => simp [accept]
    | cons a xs => cases a <;> simp [accept,ih.2.2]

theorem represents (n : Nat) (s : Vertex → Prop) :
    maximal n s ↔ ∃ w, accept (graph n) w = true ∧ ∀ v, pick w v ↔ s v := by
  simp only [solutions,generated,(small n).2.2]

-- An additional equality constraint links two far apart halves.
-- A complete deterministic cut must distinguish each possible first half.
theorem cutWidth {Q : Type} [DecidableEq Q] (n : Nat)
    (front : Word → Q) (back : Q → Word → Bool) (states : List Q)
    (stored : ∀ u, u.length = n → front u ∈ states)
    (ok : ∀ u v, u.length = n → v.length = n → (back (front u) v = true ↔ u = v)) :
    3^n ≤ states.length := by
  let decode := fun q (x : Vertex) => ∃ v : Word, v.length = n ∧ back q v = true ∧ pick v x
  have full : complete n decode states := by
    intro s hs
    obtain ⟨w,hw,p⟩ := encode n s hs
    refine ⟨front w,stored w hw,?_⟩
    intro x
    rw [← p]
    constructor
    · intro m
      exact ⟨w,hw,(ok w w hw hw).mpr rfl,m⟩
    · rintro ⟨v,hv,q,m⟩
      exact (ok w v hw hv).mp q ▸ m
  exact (outputLower n decode states full (fun _ => 0) 0 (fun _ _ => Nat.le_refl _)).1

-- For the very same constraint, an interleaved order compares
-- one pair at a time. The continuation has no word-length register.
def adjacent : Word → Word → Bool
  | [],[] => true
  | a::u,b::v => decide (a=b) && adjacent u v
  | _,_ => false

theorem paired (u v : Word) : adjacent u v = true ↔ u = v := by
  induction u generalizing v with
  | nil => cases v <;> simp [adjacent]
  | cons a u ih => cases v <;> simp [adjacent,ih]

open Balance12
structure Demand where
  label : Nat
  amount : Nat

def reserve (f : Nat → Nat) (d : Demand) : Slice :=
  ⟨d.amount,d.amount,[f d.label]⟩

def asked (f : Nat → Nat) (i : Nat) (ds : List Demand) :=
  (ds.map fun d => if i = f d.label then d.amount else 0).sum

-- An exact formula for the singleton pool specialization, with enough
-- global liquidity. The priority order may still change individual awards.
private theorem remaining (f : Nat → Nat) (ds : List Demand) (b : Budget)
    (enough : (ds.map Demand.amount).sum ≤ b.left) (i : Nat) :
    (settle b (ds.map (reserve f))).budget.room i = b.room i - asked f i ds := by
  induction ds generalizing b with
  | nil => simp [asked,settle]
  | cons d ds ih =>
    simp only [List.map_cons,List.sum_cons] at enough
    have debit : draw b (reserve f d) = min (b.room (f d.label)) d.amount := by
      simp only [draw,reserve,limit,meet]; omega
    have left : (ds.map Demand.amount).sum ≤ (nextBudget b (reserve f d)).left := by
      simp only [nextBudget,debit]; omega
    rw [List.map_cons,settle]
    simp only [ih _ left]
    simp only [nextBudget,debit]
    by_cases e : i = f d.label
    · subst i; simp [reserve,asked]; omega
    · simp [reserve,asked,e]

theorem singlePool (f : Nat → Nat) (ds : List Demand) (b : Budget)
    (enough : (ds.map Demand.amount).sum ≤ b.left) (i : Nat) :
    used i (settle b (ds.map (reserve f))).allocated = min (b.room i) (asked f i ds) := by
  have h := (allLimits b (ds.map (reserve f))).2.1 i
  rw [remaining f ds b enough] at h
  omega

theorem names :
    let d : List Demand := [⟨1,60⟩,⟨2,60⟩,⟨2,60⟩]
    let b : Budget := ⟨180,fun _ => 100⟩
    collected b (d.map (reserve id)) = 160 ∧
    collected b (d.map (reserve (fun _ => 1))) = 100 ∧
    used 1 (settle b (d.map (reserve id))).allocated = 60 ∧
    used 2 (settle b (d.map (reserve id))).allocated = 100 ∧
    used 1 (settle ⟨30,b.room⟩ (d.map (reserve (fun _ => 1)))).allocated = 30 := by
  decide +kernel

end Factor21
