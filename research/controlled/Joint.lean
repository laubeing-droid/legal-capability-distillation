import Contracts
import Reach

/- A single mathematical implementation of METHOD §4.
   No labels, future receipts, or oracle scores enter its internal gate. -/
namespace Joint
open Controlled Contracts

structure X where
  a : Int
  b : Int
  c : Int
  deriving DecidableEq

def inside (x : X) : Prop :=
  -8 ≤ x.a ∧ x.a ≤ 8 ∧ -8 ≤ x.b ∧ x.b ≤ 8 ∧ -8 ≤ x.c ∧ x.c ≤ 8

structure Tape where
  u : Int
  v : Int
  h : Int
  c : Int
  deriving DecidableEq

def encode (x : X) : Tape :=
  let z := heads x.a x.b
  ⟨z.1, z.2, relu (x.a - x.b), x.c⟩

def unpack (s : Tape) : X := ⟨s.u - 2*s.h, s.v + s.h, s.c⟩

def ready (s : Tape) := inside (unpack s) ∧ s.h = relu (s.u - s.v - 3*s.h)

def old (s : Tape) : Int × Int := (s.u, s.v)
def fresh (x : X) := heads (x.a + x.c) x.b
def delta (s : Tape) := relu (s.u - s.v - 3*s.h + s.c) - s.h
def incremental (s : Tape) : Int × Int :=
  let dh := delta s
  (s.u + s.c + 2*dh, s.v - dh)

def evaluate (s : Tape) := if s.c = 0 then old s else incremental s
def gap (z : Int × Int) := z.1 - z.2
def protect (z : Int × Int) := 4*z.2 + relu (gap z)

def terms (s : Tape) : List Int :=
  if s.c = 0 then [s.u, -s.v] else [s.u, -s.v, s.c, 3*delta s]

theorem interfaceFacts (x : X) (hx : inside x) :
    unpack (encode x) = x ∧ ready (encode x) := by
  have back : unpack (encode x) = x := by
    cases x
    simp [unpack, encode, heads] <;> omega
  refine ⟨back, ?_⟩
  unfold ready
  rw [back]
  refine ⟨hx, ?_⟩
  have arg : (encode x).u - (encode x).v - 3*(encode x).h = x.a - x.b := by
    simp only [encode, heads]
    omega
  rw [arg]
  rfl

theorem updateExact (s : Tape) (ok : ready s) :
    evaluate s = fresh (unpack s) := by
  have arg : (unpack s).a + s.c - (unpack s).b = s.u - s.v - 3*s.h + s.c := by
    simp only [unpack]
    omega
  change evaluate s = heads ((unpack s).a + s.c) (unpack s).b
  unfold heads
  rw [arg]
  unfold evaluate
  split
  · rename_i zero
    simp only [zero, Int.add_zero, ← ok.2]
    apply Prod.ext <;> simp only [old, unpack] <;> omega
  · apply Prod.ext <;> simp only [incremental, delta, unpack] <;> omega

theorem account (s : Tape) : (terms s).sum = gap (evaluate s) := by
  by_cases h : s.c = 0
  · simp [terms, evaluate, h, gap, old] <;> omega
  · simp [terms, evaluate, h, gap, incremental] <;> omega

theorem invariant (a b : Int) : protect (heads a b) = 4*b := by
  unfold protect gap
  rw [recoverHeads]
  simp only [heads]
  omega

/-- The readouts themselves, even without the internal activation log,
    force the original inputs. This is specific to these functions. -/
theorem readBoth (a b d e : Int) (h : heads a b = heads d e) : a = d ∧ b = e := by
  have t := recoverHeads a b
  rw [h, recoverHeads] at t
  have h1 := congrArg Prod.fst h
  have h2 := congrArg Prod.snd h
  simp only [heads] at h1 h2
  omega

def ask (x : X) := (heads x.a x.b, fresh x)

theorem allQueries (x y : X) (eq : ask x = ask y) : x = y := by
  obtain ⟨ha,hb⟩ := readBoth x.a x.b y.a y.b (congrArg Prod.fst eq)
  have hc := (readBoth (x.a+x.c) x.b (y.a+y.c) y.b (congrArg Prod.snd eq)).1
  have cd : x.c = y.c := by omega
  cases x
  cases y
  simp only [X.mk.injEq]
  exact ⟨ha, hb, cd⟩

/-- The same candidate domain has 17^3 distinguishable histories.
    The suffix must receive all information for both queries via code. -/
def sample (i : Fin 4913) : X :=
  ⟨(i.val % 17 : Nat) - (8 : Int), ((i.val / 17) % 17 : Nat) - (8 : Int),
   (i.val / 289 : Nat) - (8 : Int)⟩

theorem bitRequirement (b : Nat) (code : X → Fin (2^b))
    (readout : Fin (2^b) → (Int × Int) × (Int × Int))
    (fits : ∀ x, inside x → readout (code x) = ask x) : 13 ≤ b := by
  have valid : ∀ i, inside (sample i) := by
    intro i
    simp only [inside, sample]
    omega
  have inj : ∀ i j, code (sample i) = code (sample j) → i = j := by
    intro i j h
    have eq := allQueries (sample i) (sample j)
      ((fits _ (valid i)).symm.trans ((congrArg readout h).trans (fits _ (valid j))))
    simp only [sample, X.mk.injEq] at eq
    apply Fin.ext
    omega
  have count := Reach.count (fun i => code (sample i)) inj
  by_cases low : b ≤ 12
  · have le := Nat.pow_le_pow_right (by decide : 0 < 2) low
    have exactPower : 2^12 = (4096 : Nat) := by decide
    omega
  · omega

/-- One shared perturbation, two heads. The hidden error is not an
    independent copy per branch. Inputs, activation and outputs may all drift. -/
def bounded (d r : Int) := -r ≤ d ∧ d ≤ r

def disturbed (x : X) (da db dc dh du dv : Int) : Int × Int :=
  let a := x.a + da + (x.c + dc)
  let b := x.b + db
  let h := relu (a - b) + dh
  (a + 2*h + du, b - h + dv)

theorem commonBudget (x : X) (da db dc dh du dv A B C H U V : Int)
    (ha : bounded da A) (hb : bounded db B) (hc : bounded dc C)
    (hh : bounded dh H) (hu : bounded du U) (hv : bounded dv V) :
    let E := A + B + C + H
    let y := disturbed x da db dc dh du dv
    bounded (y.1 - (fresh x).1) (A+C+2*E+U) ∧
    bounded (y.2 - (fresh x).2) (B+E+V) ∧
    bounded (gap y - gap (fresh x)) (A+B+C+3*E+U+V) := by
  unfold bounded at ha hb hc hh hu hv
  simp only [bounded, disturbed, fresh, gap, heads, relu]
  split <;> split <;> omega

def decideGap (g : Int) : Option Bool :=
  if g > 4 then some true else if g < -4 then some false else none

/-- At the fixed shared budget |da|≤1, all other errors zero. -/
def Robust (x : X) (s : Tape) : Prop :=
  ∀ da : Int, bounded da 1 →
    let shifted := disturbed x da 0 0 0 0 0
    (decideGap (terms s).sum = some true → shifted.2 < shifted.1) ∧
    (decideGap (terms s).sum = some false → shifted.1 < shifted.2)

theorem stable (x : X) (s : Tape) (exactRun : evaluate s = fresh x) : Robust x s := by
  intro da ha
  have z : bounded 0 0 := by unfold bounded; omega
  have h := (commonBudget x da 0 0 0 0 0 1 0 0 0 0 0 ha z z z z z).2.2
  rw [account, exactRun]
  simp only [bounded, gap] at h
  by_cases pos : gap (fresh x) > 4
  · simp only [decideGap, if_pos pos]
    unfold gap at pos
    simp <;> omega
  · by_cases neg : gap (fresh x) < -4
    · simp only [decideGap, if_neg pos, if_pos neg]
      unfold gap at neg
      simp <;> omega
    · simp [decideGap, pos, neg]

open LegalAnonymizer.Spec.DistillationBound

/-- Joint certificate for any family of affine readers of one shared scalar.
    Cancel the shared part before bounding the adverse margin change. -/
theorem sharedWinner {I : Type} (legal : I → Prop) (base w err radius : I → Int)
    (h dh e : Int) (picked : I) (ok : legal picked)
    (localBounds : ∀ i, legal i → iabs (err i) ≤ radius i)
    (sharedBound : iabs dh ≤ e)
    (strict : ∀ i, legal i → i ≠ picked →
      radius picked + radius i + iabs (w picked - w i) * e <
        (base picked + w picked * h) - (base i + w i * h)) :
    ∀ i, legal i → i ≠ picked →
      base i + err i + w i * (h + dh) <
        base picked + err picked + w picked * (h + dh) := by
  intro i hi ne
  have a := (iabs_le_iff _ _).mp (localBounds picked ok)
  have b := (iabs_le_iff _ _).mp (localBounds i hi)
  have gapBound := strict i hi ne
  have raw : iabs ((w picked - w i) * dh) ≤ iabs (w picked - w i) * e := by
    rw [iabs_mul]
    exact Int.mul_le_mul_of_nonneg_left sharedBound (iabs_nonneg _)
  have drift := (iabs_le_iff _ _).mp raw
  rw [Int.sub_mul] at drift
  rw [Int.mul_add, Int.mul_add]
  omega

end Joint
