import EndToEnd
import Gain

namespace Interfaces
open Flow EndToEnd Dynamics
variable {X Z I O K : Type} [DecidableEq I]
variable (p : Job X Z I O K)

structure Grammar where
  size : (X → Prop) → Nat
  encode : (X → Prop) → I → Nat
  decode : (X → Prop) → Nat → I
  generate : ∀ s, p.options s = (List.range (size s)).map (decode s)
  bounded : ∀ s, Reach p s → ∀ a, (obs p).legal s a → encode s a < size s
  inverse : ∀ s, Reach p s → ∀ a, (obs p).legal s a → decode s (encode s a) = a

def sensor := ∀ s, Reach p s → ∀ x, s x → ∀ i,
  (p.fit.cost i).d (p.raw x) (p.encode s) ≤ p.blur s i

omit [DecidableEq I] in
theorem inputsOf (g : Grammar p) (h : sensor p) : Inputs p := by
  refine ⟨h,?_⟩
  intro s hs a legal
  rw [g.generate]
  exact List.mem_map.mpr ⟨g.encode s a, List.mem_range.mpr (g.bounded s hs a legal),
    g.inverse s hs a legal⟩

structure Task (X K : Type) where
  root : K
  required : X → K → Prop
  holds : X → K → Prop

def met (u : Task X K) (z : X) :=
  u.holds z u.root ∧ ∀ k, u.required z k → u.holds z k

structure Verifier (u : Task X K) : Prop where
  anchor : ∀ z, u.root ∈ p.need z
  cover : ∀ z k, u.required z k → k ∈ p.need z
  sound : ∀ z k, k ∈ p.need z → p.check z k = true → u.holds z k

omit [DecidableEq I] in
theorem verify {u : Task X K} (v : Verifier p u) {z : X} (facts : verified p z) : met u z :=
  ⟨v.sound z u.root (v.anchor z) (facts _ (v.anchor z)),
   fun k hk => v.sound z k (v.cover z k hk) (facts k (v.cover z k hk))⟩

-- An arbitrary externally chosen sequence, stopping exactly at its first
-- verified posterior. This comparison never substitutes the greedy policy.
def branches (admitAction : (X → Prop) → I → Prop) : (X → Prop) → List (I × O) → Prop
  | s, [] => ready p s
  | s, (a,o)::t => openFor p s ∧ admitAction s a ∧ (obs p).possible s a o ∧
      branches admitAction (next p s a o) t

theorem allBranches (h : Inputs p) (s : X → Prop) (hs : Reach p s) (log : List (I × O)) :
    branches p (obs p).legal s log ↔ branches p (fun d i => i ∈ menu p d) s log := by
  induction log generalizing s with
  | nil => rfl
  | cons e t ih =>
    obtain ⟨a,o⟩ := e
    simp only [branches]
    constructor
    · rintro ⟨f,legal,live,after⟩
      exact ⟨f,(offered p s a).mpr ⟨f,h.complete _ hs _ legal,legal⟩,live,
        (ih _ (.advance hs legal live)).mp after⟩
    · rintro ⟨f,mem,live,after⟩
      have legal := ((offered p s a).mp mem).2.2
      exact ⟨f,legal,live,(ih _ (.advance hs legal live)).mpr after⟩

def lo (s : X → Prop) (i : I) :=
  Inverse.lower (p.fit.probes i) (p.fit.cost i) (p.encode s) - p.blur s i
def hi (s : X → Prop) (i : I) :=
  Inverse.upper (p.fit.probes i) (p.fit.cost i) (p.encode s) + p.blur s i

omit [DecidableEq I] in
theorem interval (h : sensor p) {s : X → Prop} (hs : Reach p s) {x : X} (hx : s x)
    (i : I) : lo p s i ≤ teacher p x i ∧ teacher p x i ≤ hi p s i := by
  obtain ⟨l,r⟩ := Inverse.sandwich _ _ _ (p.fit.sound i) (p.encode s)
  have a := (p.fit.sound i).1 (p.raw x) (p.encode s)
  have b := (p.fit.sound i).1 (p.encode s) (p.raw x)
  rw [(p.fit.cost i).sym] at b
  dsimp only at a b l r
  have e := h s hs x hx i
  unfold lo hi teacher
  omega

/-- Can be checked using probes and the current observation, without
    evaluating the teacher, predicting the next receipt or choosing a path. -/
structure Local (rank : (X → Prop) → Nat) : Prop where
  positive : ∀ s, Reach p s → ¬ ready p s → 0 < rank s
  afford : ∀ s, Reach p s → ¬ ready p s → funds p s
  option : ∀ s, Reach p s → ¬ ready p s → ∃ a, (obs p).legal s a
  gap : ∀ s, Reach p s → ¬ ready p s → ∀ a, (obs p).legal s a →
    ∀ o, (obs p).possible s a o → rank s ≤ rank (next p s a o) →
    ∃ i, (obs p).legal s i ∧
      radiusAt p s i + radiusAt p s a < lo p s i - hi p s a

theorem progress (h : sensor p) {rank : (X → Prop) → Nat}
    (c : Local p rank) : Drift p rank := by
  refine ⟨c.positive,c.afford,c.option,?_⟩
  intro s hs un a legal o live nd
  obtain ⟨i,ok,split⟩ := c.gap s hs un a legal o live nd
  obtain ⟨x,hx⟩ := Flow.inhabited p hs
  have l := (interval p h hs hx i).1
  have r := (interval p h hs hx a).2
  exact ⟨x,hx,i,ok,by omega⟩

structure Delivery (u : Task X K) (cap : Nat) (err : Int) (n : Nat) (x : X) : Prop where
  execution : Pipeline p cap err n x
  alternatives : ∀ log, branches p (obs p).legal p.start log ↔
    branches p (fun d i => i ∈ menu p d) p.start log
  business : ∀ t d z, Path p n p.start x t d z →
    (ready p d → met u z) ∧ (∀ rank, Local p rank → rank p.start ≤ n → met u z)

theorem deliver (g : Grammar p) (h : sensor p) {u : Task X K} (v : Verifier p u)
    {cap : Nat} {err : Int} (l : Limits p cap err)
    (n : Nat) (x : X) (hx : p.start x) : Delivery p u cap err n x := by
  have law := inputsOf p g h
  have main := pipeline p law l n x hx
  refine ⟨main,allBranches p law _ (.start ⟨x,hx⟩),?_⟩
  intro t d z run
  have facts := main.every t d z run
  exact ⟨fun ok => verify p v (ok z facts.1.actual),
    fun rank k size => verify p v (facts.2.2.2.2 rank (progress p h k) size)⟩

end Interfaces
