import Std

/- Independent of the owner's libraries. Unavailable operations have an explicit
   observed error. Transitions are deterministic conditional on their event. -/
namespace Controlled
variable {X U Y Z : Type}

def Future (obs : X → Y) (step : X → U → X) : Nat → X → X → Prop
  | 0, x, y => obs x = obs y
  | h+1, x, y => obs x = obs y ∧ ∀ u, Future obs step h (step x u) (step y u)

/-- A common readout and state transition cannot undo a code collision. -/
theorem necessary (obs : X → Y) (step : X → U → X) (code : X → Z)
    (readout : Z → Y) (advance : Z → U → Z)
    (read_ok : ∀ x, obs x = readout (code x))
    (step_ok : ∀ x u, code (step x u) = advance (code x) u)
    (h : Nat) (x y : X) (eq : code x = code y) :
    Future obs step h x y := by
  induction h generalizing x y with
  | zero =>
      change obs x = obs y
      rw [read_ok x, read_ok y, eq]
  | succ h ih =>
      change obs x = obs y ∧ ∀ u, Future obs step h (step x u) (step y u)
      constructor
      · rw [read_ok x, read_ok y, eq]
      · intro u
        apply ih
        rw [step_ok x u, step_ok y u, eq]

/-- Only on the reachable image. A state at horizon h+1 need only determine
    successor coordinates for h. This does not give an inexpensive encoder. -/
theorem descends (obs : X → Y) (step : X → U → X) (code : Nat → X → Z)
    (exactCode : ∀ h x y, code h x = code h y ↔ Future obs step h x y)
    (h : Nat) :
    ∃ run : {z : Z // ∃ x, code (h+1) x = z} → Y × (U → Z),
      ∀ x, run ⟨code (h+1) x, x, rfl⟩ = (obs x, fun u => code h (step x u)) := by
  classical
  refine ⟨fun z => (obs (Classical.choose z.property),
    fun u => code h (step (Classical.choose z.property) u)), ?_⟩
  intro x
  let e : ∃ y, code (h+1) y = code (h+1) x := ⟨x, rfl⟩
  have f : obs (Classical.choose e) = obs x ∧
      ∀ u, Future obs step h (step (Classical.choose e) u) (step x u) :=
    (exactCode (h+1) (Classical.choose e) x).mp (Classical.choose_spec e)
  apply Prod.ext
  · exact f.1
  · exact funext (fun u => (exactCode h _ _).mpr (f.2 u))

/-- A common legal response must exist for the entire code class at each
    decoder condition. A response may itself be a nonanticipating policy.
    The right side also gives a default on unused code/side pairs. -/
theorem commonResponse {I S R : Type} (encode : I → Z)
    (allowed : I → S → R → Prop) (domain : I → S → Prop) :
    (∃ decode : Z → S → R, ∀ i s, domain i s → allowed i s (decode (encode i) s)) ↔
    (∀ z s, ∃ r, ∀ i, encode i = z → domain i s → allowed i s r) := by
  constructor
  · rintro ⟨decode, ok⟩ z s
    refine ⟨decode z s, ?_⟩
    intro i eq hi
    rw [← eq]
    exact ok i s hi
  · intro h
    refine ⟨fun z s => Classical.choose (h z s), ?_⟩
    intro i s hi
    exact Classical.choose_spec (h (encode i) s) i rfl hi

/-- Derive the frame from primitive obligations on an unrolled DAG.
    Parent sets must include every possible switch and cache dependency. -/
theorem frame {V : Type} (before after : Nat → V)
    (safe : Nat → Prop) (parent : Nat → Nat → Prop)
    (closed : ∀ i j, safe i → parent j i → j < i ∧ safe j)
    (localEq : ∀ i, safe i →
      (∀ j, parent j i → before j = after j) → before i = after i)
    (i : Nat) (hi : safe i) : before i = after i := by
  revert hi
  refine Nat.strongRecOn (motive := fun k => safe k → before k = after k) i ?_
  intro k ih hk
  apply localEq k hk
  intro j hj
  have hp := closed k j hk hj
  exact ih j hp.1 hp.2

/-- Nonnegative integer enclosures in compatible units, including old cache. -/
theorem twoPass (e0 e1 e2 a b c d cache eta1 eta2 : Nat)
    (p : e1 ≤ a * e0 + eta1)
    (q : e2 ≤ b * e1 + c * cache + eta2)
    (k : cache ≤ d) :
    e2 ≤ b * (a * e0 + eta1) + c * d + eta2 := by
  have hp := Nat.mul_le_mul_left b p
  have hk := Nat.mul_le_mul_left c k
  omega

/-- Intervals must be simultaneously valid for this decision stratum. -/
theorem positiveGain (first second lower upper cost : Int)
    (p : lower ≤ first) (q : second ≤ upper) (gate : upper + cost < lower) :
    second + cost < first := by
  omega

def relu (v : Int) : Int := if v < 0 then 0 else v

theorem signedPass (v : Int) : relu v - relu (-v) = v := by
  unfold relu
  split <;> split <;> omega

def heads (a b : Int) := (a + 2 * relu (a-b), b - relu (a-b))

/-- Exact hinge recovered from the two affine pieces in Section 4. -/
theorem hinge (a b : Int) :
    heads a b = if a ≤ b then (a,b) else (3*a - 2*b, 2*b - a) := by
  unfold heads
  by_cases h : a ≤ b
  · have hz : relu (a-b) = 0 := by
      unfold relu
      split <;> omega
    rw [if_pos h, hz]
    apply Prod.ext
    · change a + 2 * 0 = a
      omega
    · change b - 0 = b
      omega
  · have hp : relu (a-b) = a-b := by
      unfold relu
      split <;> omega
    rw [if_neg h, hp]
    apply Prod.ext
    · change a + 2 * (a-b) = 3*a - 2*b
      omega
    · change b - (a-b) = 2*b - a
      omega

theorem recoverHeads (a b : Int) :
    relu ((heads a b).1 - (heads a b).2) = 4 * relu (a-b) := by
  rw [hinge]
  by_cases h : a ≤ b
  · rw [if_pos h]
    change relu (a-b) = 4 * relu (a-b)
    have hz : relu (a-b) = 0 := by
      unfold relu
      split <;> omega
    rw [hz]
    omega
  · rw [if_neg h]
    change relu ((3*a - 2*b) - (2*b - a)) = 4 * relu (a-b)
    unfold relu
    split <;> split <;> omega

def sampleStep (s : Int × Int) (_u : Unit) : Int × Int := (s.1 + relu s.2, 0)

theorem delayed :
    Future Prod.fst sampleStep 0 (0, 0) (0, 1) ∧
    ¬ Future Prod.fst sampleStep 1 (0, 0) (0, 1) := by
  constructor
  · rfl
  · intro f
    change (0 : Int) = 0 ∧ (∀ u, Future Prod.fst sampleStep 0 (sampleStep (0, 0) u) (sampleStep (0, 1) u)) at f
    have bad : (0 : Int) = 1 := f.2 ()
    exact (by decide : (0 : Int) ≠ 1) bad

end Controlled
