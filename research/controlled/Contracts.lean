import Controlled

/- An input includes evidence version and accessible side channels.
   Scores are scaled integers. Bounds have common units per quantity. -/
namespace Contracts
variable {X Y Z W : Type}

/-- A bounded query reconstructed from a log must have small diameter on
    each reachable fibre. Different heads may have different allowances. -/
theorem logDiameter (valid : X → Prop) (record : X → Y)
    (q : X → Int) (readout : Y → Int) (e : Int)
    (bound : ∀ x, valid x →
      q x - e ≤ readout (record x) ∧ readout (record x) ≤ q x + e)
    (x y : X) (hx : valid x) (hy : valid y) (same : record x = record y) :
    q x - q y ≤ 2*e ∧ q y - q x ≤ 2*e := by
  have a := bound x hx
  have b := bound y hy
  rw [same] at a
  omega

/-- Sound clean nodes may be reused. Dirty nodes must be evaluated on new
    parents. No claim for invalidated, undemanded nodes. -/
theorem localEqualsFull (old inc fresh : Nat → X)
    (need clean : Nat → Prop) (parent : Nat → Nat → Prop)
    (closed : ∀ i j, need i → parent j i → j < i ∧ need j)
    (sound : ∀ i, clean i → old i = fresh i)
    (reuse : ∀ i, need i → clean i → inc i = old i)
    (execute : ∀ i, need i → ¬ clean i →
      (∀ j, parent j i → inc j = fresh j) → inc i = fresh i)
    (i : Nat) (hi : need i) : inc i = fresh i := by
  refine Controlled.frame inc fresh need parent closed ?_ i hi
  intro k hk parents
  by_cases c : clean k
  · exact (reuse k hk c).trans (sound k c)
  · exact execute k hk c parents

/-- A positive sum alone is insufficient. Bound any overstatement of the
    margin for every legal rival. Provenance is an external obligation. -/
theorem certifiedChoice (legal : X → Prop) (score : X → Int) (chosen : X)
    (terms : X → List Int) (radius : X → Int)
    (ok : legal chosen)
    (replay : ∀ p, legal p → p ≠ chosen →
      (terms p).sum - (score chosen - score p) ≤ radius p)
    (dominates : ∀ p, legal p → p ≠ chosen → radius p < (terms p).sum) :
    legal chosen ∧ ∀ p, legal p → p ≠ chosen → score p < score chosen := by
  refine ⟨ok, ?_⟩
  intro p hp hn
  have r := replay p hp hn
  have g := dominates p hp hn
  omega

/-- Two-pass error propagation plus a strict winner test, for one fixed
    legal comparison. The cache perturbation is an independent input bound. -/
theorem retryStable (e0 e1 e2 a b c d cache eta1 eta2 : Nat)
    (p : e1 ≤ a * e0 + eta1)
    (q : e2 ≤ b * e1 + c * cache + eta2)
    (k : cache ≤ d)
    (s t s' t' : Int) (winner : s - s' ≤ (e2 : Int))
    (rival : t' - t ≤ (e2 : Int))
    (gap : 2 * (↑(b * (a * e0 + eta1) + c * d + eta2) : Int) < s - t) :
    t' < s' := by
  have h := Controlled.twoPass e0 e1 e2 a b c d cache eta1 eta2 p q k
  omega

/-- Two adjacent cuts. x indexes a feasible history. The only new input at
    the middle transition is event x. Side channels belong in the keys.
    A default second code covers unreachable keys. -/
theorem compatibleCuts (first : X → Y) (event : X → W) (second : X → Z)
    (fallback : Z) (R : Type) (allowed : X → R → Prop) :
    (∃ step : Y → W → Z, ∃ readout : Z → R, ∀ x,
      step (first x) (event x) = second x ∧ allowed x (readout (second x))) ↔
    ((∀ x y, first x = first y → event x = event y → second x = second y) ∧
      (∀ z, ∃ r, ∀ x, second x = z → allowed x r)) := by
  constructor
  · rintro ⟨step, readout, ok⟩
    constructor
    · intro x y h k
      exact (ok x).1.symm.trans (by rw [h, k]; exact (ok y).1)
    · intro z
      refine ⟨readout z, ?_⟩
      intro x h
      rw [← h]
      exact (ok x).2
  · rintro ⟨consistent, common⟩
    classical
    have target : ∀ y w, ∃ z, ∀ x, first x = y → event x = w → z = second x := by
      intro y w
      by_cases h : ∃ x, first x = y ∧ event x = w
      · obtain ⟨x, hx, ex⟩ := h
        exact ⟨second x, fun t ht et => consistent x t (hx.trans ht.symm) (ex.trans et.symm)⟩
      · exact ⟨fallback, fun t ht et => False.elim (h ⟨t, ht, et⟩)⟩
    exact ⟨fun y w => Classical.choose (target y w), fun z => Classical.choose (common z),
      fun x => ⟨Classical.choose_spec (target (first x) (event x)) x rfl rfl,
        Classical.choose_spec (common (second x)) x rfl⟩⟩

structure Spec (A B : Type) where
  pre : A → Prop
  post : A → B → Prop

def Implements (s : Spec X Y) (f : X → Y) : Prop :=
  ∀ x, s.pre x → s.post x (f x)

def Refines (newSpec oldSpec : Spec X Y) : Prop :=
  ∀ x, oldSpec.pre x →
    newSpec.pre x ∧ ∀ y, newSpec.post x y → oldSpec.post x y

/-- Executable replacements, with a bridge valid for all old intermediate
    results. Failure and refusal must be explicit typed outputs. -/
theorem replacePair (a a' : Spec X Y) (b b' : Spec Y Z)
    (f : X → Y) (g : Y → Z)
    (fa : Implements a' f) (gb : Implements b' g)
    (ra : Refines a' a) (rb : Refines b' b)
    (bridge : ∀ x y, a.pre x → a.post x y → b.pre y)
    (x : X) (hx : a.pre x) :
    a.post x (f x) ∧ b.pre (f x) ∧ b.post (f x) (g (f x)) := by
  have first := (ra x hx).2 (f x) (fa x (ra x hx).1)
  have ready := bridge x (f x) hx first
  have ref := rb (f x) ready
  exact ⟨first, ready, ref.2 _ (gb (f x) ref.1)⟩

/-- A protected reader factors through its declared projection. The new
    reader must still implement that function on the new reachable state. -/
theorem protectedRead (project : X → Y) (readout : Y → Z) (old new : X → Z)
    (x x' : X) (same : project x = project x')
    (before : old x = readout (project x))
    (after : new x' = readout (project x')) : old x = new x' := by
  rw [before, after, same]

/-- Cost after one or two serial stages. Each stage includes its own share
    of checking and scheduling. Live bytes exclude one persistent allocation
    and include the actual cache overlap. Work and time are additive here.
    Quality, source permissions and the storage bound are separate gates. -/
structure Stage where
  work : Nat
  time : Nat
  live : Nat

def Fits (resident : Nat) (lim x : Stage) : Prop :=
  x.work ≤ lim.work ∧ x.time ≤ lim.time ∧ resident + x.live ≤ lim.live

def Serial (x y : Stage) : Stage :=
  ⟨x.work + y.work, x.time + y.time, max x.live y.live⟩

/-- A retry is available only after pass one. Capacity is reserved for
    an upper envelope, not estimated separately on different schedules. -/
def Retry (pass resident : Nat) (pending permit : Prop)
    (lim first upper : Stage) (lowerLoss upperLoss cost : Int) : Prop :=
  pass = 1 ∧ pending ∧ permit ∧ upperLoss + cost < lowerLoss ∧
    Fits resident lim (Serial first upper)

theorem fundedRetry (pass resident : Nat) (pending permit : Prop)
    (lim first upper actual : Stage) (lowerLoss upperLoss cost r1 r2 : Int)
    (gate : Retry pass resident pending permit lim first upper lowerLoss upperLoss cost)
    (hw : actual.work ≤ upper.work) (ht : actual.time ≤ upper.time)
    (hm : actual.live ≤ upper.live) (p : lowerLoss ≤ r1) (q : r2 ≤ upperLoss) :
    Fits resident lim (Serial first actual) ∧ r2 + cost < r1 ∧
    ¬ Retry (pass+1) resident pending permit lim first upper lowerLoss upperLoss cost := by
  obtain ⟨hpass, _, _, gain, bounds⟩ := gate
  refine ⟨?_, Controlled.positiveGain r1 r2 lowerLoss upperLoss cost p q gain, ?_⟩
  · obtain ⟨w, t, m⟩ := bounds
    change first.work + upper.work ≤ lim.work at w
    change first.time + upper.time ≤ lim.time at t
    change resident + max first.live upper.live ≤ lim.live at m
    refine ⟨Nat.le_trans (Nat.add_le_add_left hw first.work) w,
      Nat.le_trans (Nat.add_le_add_left ht first.time) t, ?_⟩
    have mono : max first.live actual.live ≤ max first.live upper.live :=
      by omega
    exact Nat.le_trans (Nat.add_le_add_left mono resident) m
  · intro again
    have eq := again.1
    omega

end Contracts
