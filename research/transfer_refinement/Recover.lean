import Program

/- The input to the extractor is just a finite list of readings at
   authorized local ports. A Device is a witness for the proof, never
   an input to compileGraph. Edges read the pre-write register bank. -/
namespace Recover
open Program LegalAnonymizer.Spec.DistillationBound
variable {I : Type}

structure Row (I : Type) where
  dest : I
  rect : Bool
  origin : Int
  tests : List (I × Int)

def decode (r : Row I) : Op I :=
  ⟨r.dest, r.tests.map (fun e => ⟨e.1,fun _ => e.2 - r.origin⟩),
    fun _ => r.origin,r.rect⟩

def compileGraph (p : List (Row I)) := p.map decode

def work : List (Row I) → Nat
  | [] => 0
  | r :: p => r.tests.length + work p

def bill : List (Row I) → Nat
  | [] => 0
  | r :: p => (r.tests.length + 1) + bill p

theorem invoice (p : List (Row I)) : bill p = work p + p.length := by
  induction p with
  | nil => rfl
  | cons r p ih =>
    rw [bill,work,List.length_cons,ih]
    omega

theorem count (p : List (Row I)) :
    (compileGraph p).length = p.length ∧
    ((compileGraph p).map (fun a => a.fan.length)).sum = work p := by
  constructor
  · simp [compileGraph]
  · induction p with
    | nil => rfl
    | cons r p ih =>
      simp only [compileGraph,List.map_cons,List.sum_cons,decode,List.length_map,work] at *
      rw [ih]

structure Device (I : Type) where
  samples : Row I
  bias : Int
  coeff : I → Int
  residual : Bank I → Int

def observed (p : List (Device I)) := p.map Device.samples

def wired (coeff : I → Int) (tests : List (I × Int)) : List (Edge I) :=
  tests.map (fun e => ⟨e.1,fun _ => coeff e.1⟩)

def actual (d : Device I) (x : Bank I) : Op I :=
  ⟨d.samples.dest,wired d.coeff d.samples.tests,
    fun _ => d.bias + d.residual x,d.samples.rect⟩

def Calibrated (d : Device I) (eps : Int) :=
  iabs (d.bias - d.samples.origin) ≤ eps ∧
  ∀ e, e ∈ d.samples.tests → iabs (d.bias + d.coeff e.1 - e.2) ≤ eps

theorem identified (b u z t eps : Int)
    (base : iabs (b-z) ≤ eps) (pulse : iabs (b+u-t) ≤ eps) :
    iabs (u - (t-z)) ≤ 2*eps := by
  have h := (iabs_le_iff _ _).mp base
  have k := (iabs_le_iff _ _).mp pulse
  apply (iabs_le_iff _ _).mpr
  omega

theorem pin (d : Device I) (h : Calibrated d 0) :
    d.bias = d.samples.origin ∧
    ∀ e, e ∈ d.samples.tests → d.coeff e.1 = e.2 - d.samples.origin := by
  have k := (iabs_le_iff _ _).mp h.1
  refine ⟨by omega,?_⟩
  intro e he
  have m := (iabs_le_iff _ _).mp (h.2 e he)
  omega

theorem activePort (u z eps : Int)
    (probe : iabs (act true u - z) ≤ eps) (gap : eps < z) :
    iabs (u-z) ≤ eps := by
  have h := (iabs_le_iff _ _).mp probe
  simp only [act,if_true,Controlled.relu] at h
  apply (iabs_le_iff _ _).mpr
  split at h <;> omega

-- Computed from readings, a nonnegative measurement allowance and the
-- current inferred bank. No witness coefficient occurs here.
def fanBound (eps : Int) (y : Bank I) (b : I → Int) (z : Int) : List (I × Int) → Int
  | [] => 0
  | e :: es =>
    (iabs (e.2-z) + 2*eps) * b e.1 + 2*eps * iabs (Program.read (y e.1)) +
      fanBound eps y b z es

private theorem edge (w v x y r eps : Int)
    (gap : iabs (w-v) ≤ 2*eps) (near : iabs (x-y) ≤ r) :
    iabs (w*x-v*y) ≤ (iabs v + 2*eps)*r + 2*eps*iabs y := by
  have tri := (iabs_le_iff _ _).mp gap
  have absV := (iabs_le_iff _ _).mp (Int.le_refl (iabs v))
  have absW : iabs w ≤ iabs v + 2*eps := by
    apply (iabs_le_iff _ _).mpr
    omega
  exact Int.le_trans (productError w v x y r near)
    (Int.add_le_add (Int.mul_le_mul_of_nonneg_right absW (Int.le_trans (iabs_nonneg _) near))
      (Int.mul_le_mul_of_nonneg_right gap (iabs_nonneg _)))

private theorem edges (eps z bias : Int) (x y : Bank I) (b : I → Int)
    (u : I → Int) (tests : List (I × Int)) (base : iabs (bias-z) ≤ eps)
    (pulse : ∀ e, e ∈ tests → iabs (bias + u e.1 - e.2) ≤ eps)
    (near : Near x y b) (side : Bool) :
    iabs ((terms true x (wired u tests)).sum -
      (terms side y (tests.map (fun e => ⟨e.1,fun _ => e.2-z⟩))).sum)
        ≤ fanBound eps y b z tests := by
  induction tests with
  | nil => simp [terms,wired,fanBound,iabs]
  | cons e es ih =>
    have head := edge _ _ _ _ _ _ (identified _ _ _ _ _ base (pulse e (by simp))) (near e.1)
    have tail := ih (fun i hi => pulse i (by simp [hi]))
    simp only [terms,wired,List.map_cons,List.sum_cons,fanBound]
    exact Int.le_trans (sumError _ _ _ _) (Int.add_le_add head tail)

theorem localBound (d : Device I) (eps eta : Int) (x y : Bank I) (b : I → Int)
    (cal : Calibrated d eps) (rest : iabs (d.residual x) ≤ eta)
    (near : Near x y b) (side : Bool) :
    iabs (Program.read (record true x (actual d x)) - Program.read (record side y (decode d.samples))) ≤
      eps + eta + fanBound eps y b d.samples.origin d.samples.tests := by
  have linear := edges eps d.samples.origin d.bias x y b d.coeff d.samples.tests
    cal.1 cal.2 near side
  have offset : iabs (d.bias + d.residual x - d.samples.origin) ≤ eps + eta := by
    have h := (iabs_le_iff _ _).mp cal.1
    have g := (iabs_le_iff _ _).mp rest
    apply (iabs_le_iff _ _).mpr
    omega
  simp only [Program.read,record,actual,decode,List.sum_cons]
  exact Int.le_trans (nonexpansive _ _ _)
    (Int.le_trans (sumError _ _ _ _) (Int.add_le_add offset linear))

variable [DecidableEq I]

def truth : List (Device I) → Bank I → Bank I
  | [], x => x
  | d :: p, x => truth p (step true x (actual d x))

def Valid : List (Device I) → Int → Int → Bank I → Prop
  | [], _, _, _ => True
  | d :: p, eps, eta, x =>
      (d.samples.tests.map Prod.fst).Nodup ∧
      Calibrated d eps ∧ iabs (d.residual x) ≤ eta ∧
      Valid p eps eta (step true x (actual d x))

def radii : List (Row I) → Int → Int → Bank I → (I → Int) → I → Int
  | [], _, _, _, b => b
  | r :: p, eps, eta, y, b =>
      radii p eps eta (step true y (decode r)) (put b r.dest
        (eps + eta + fanBound eps y b r.origin r.tests))

private theorem sameSide (r : Row I) (y : Bank I) (side : Bool) :
    step true y (decode r) = step side y (decode r) := by
  have eq (es : List (I × Int)) :
      terms true y (es.map (fun e => ⟨e.1,fun _ => e.2-r.origin⟩)) =
      terms side y (es.map (fun e => ⟨e.1,fun _ => e.2-r.origin⟩)) := by
    induction es with
    | nil => rfl
    | cons e es ih => simp only [List.map_cons,terms,ih]
  simp only [step,record,decode,eq]

theorem recovered (p : List (Device I)) (eps eta : Int) (x y : Bank I)
    (b : I → Int) (valid : Valid p eps eta x) (input : Near x y b) (side : Bool) :
    Near (truth p x) (run side (compileGraph (observed p)) y)
      (radii (observed p) eps eta y b) := by
  induction p generalizing x y b with
  | nil => exact input
  | cons d p ih =>
    rw [Valid] at valid
    simp only [truth,compileGraph,observed,List.map_cons,run,radii]
    rw [sameSide d.samples y side]
    apply ih _ _ _ valid.2.2.2
    intro i
    by_cases h : i = d.samples.dest
    · subst i
      simp only [step,actual,decode,put,if_true]
      exact localBound d eps eta x y b valid.2.1 valid.2.2.1 input side
    · simp only [step,actual,decode,put,if_neg h]
      exact input i

-- Proof that these are actual port readings. Each row has one combined
-- coefficient per distinct input register. Repeated readers across rows
-- are unrestricted.
def pulse (j : I) := seed (fun i => if i = j then 1 else 0)

theorem impulse (es : List (I × Int)) (u : I → Int) (j : I)
    (unique : (es.map Prod.fst).Nodup) :
    (terms true (pulse j) (wired u es)).sum =
      if j ∈ es.map Prod.fst then u j else 0 := by
  induction es with
  | nil => simp [terms,wired]
  | cons e es ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    have later := ih unique.2
    unfold wired at later
    by_cases h : e.1 = j
    · have miss : j ∉ es.map Prod.fst := h ▸ unique.1
      simp only [terms,wired,List.map_cons,List.sum_cons,later]
      simp [miss,pulse,seed,Program.read,act,h]
    · have dif : j ≠ e.1 := Ne.symm h
      simp only [terms,wired,List.map_cons,List.sum_cons,later]
      by_cases present : j ∈ es.map Prod.fst
      · have yes : j ∈ e.1 :: es.map Prod.fst := List.mem_cons.mpr (.inr present)
        rw [if_pos present,if_pos yes]
        simp [pulse,seed,Program.read,act,h]
      · have no : j ∉ e.1 :: es.map Prod.fst :=
          fun k => present ((List.mem_cons.mp k).resolve_left dif)
        rw [if_neg present,if_neg no]
        simp [pulse,seed,Program.read,act,h]

def pre (d : Device I) (x : Bank I) :=
  d.bias + d.residual x + (terms true x (wired d.coeff d.samples.tests)).sum

theorem calibrate (d : Device I) (delta eta : Int)
    (unique : (d.samples.tests.map Prod.fst).Nodup)
    (origin : iabs (pre d (seed (fun _ => 0)) - d.samples.origin) ≤ delta)
    (r0 : iabs (d.residual (seed (fun _ => 0))) ≤ eta)
    (events : ∀ e, e ∈ d.samples.tests →
      iabs (pre d (pulse e.1) - e.2) ≤ delta ∧ iabs (d.residual (pulse e.1)) ≤ eta) :
    Calibrated d (delta+eta) := by
  have sumZero (es : List (I × Int)) :
      (terms true (seed (fun _ => 0)) (wired d.coeff es)).sum = 0 := by
    induction es with
    | nil => rfl
    | cons e es ih =>
      unfold wired at ih
      simp only [terms,wired,List.map_cons,List.sum_cons,ih]
      simp [seed,Program.read,act]
  constructor
  · unfold pre at origin
    rw [sumZero] at origin
    have a := (iabs_le_iff _ _).mp origin
    have b := (iabs_le_iff _ _).mp r0
    apply (iabs_le_iff _ _).mpr
    omega
  · intro e he
    have mem : e.1 ∈ d.samples.tests.map Prod.fst := List.mem_map.mpr ⟨e,he,rfl⟩
    obtain ⟨test,rest⟩ := events e he
    unfold pre at test
    rw [impulse _ _ _ unique,if_pos mem] at test
    have a := (iabs_le_iff _ _).mp test
    have b := (iabs_le_iff _ _).mp rest
    apply (iabs_le_iff _ _).mpr
    omega

end Recover
