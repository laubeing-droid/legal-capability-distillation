import Panel

namespace Meaning
open Clocked Bridge LegalAnonymizer.Spec.DistillationBound

-- A token stream is interpreted against one version of one dictionary.
def decode (dict : List (List Int)) : List Nat → Option (List Int)
  | [] => some []
  | i::is =>
    match dict[i]?, decode dict is with
    | some (a::as), some rest => some ((a::as) ++ rest)
    | _, _ => none

theorem injectiveOn (dict : List (List Int)) (pack : List Int → List Nat)
    {u v : List Int} (a : decode dict (pack u) = some u)
    (b : decode dict (pack v) = some v) (h : pack u = pack v) : u = v := by
  rw [h,b] at a
  exact (Option.some.inj a).symm

-- A relation carries endpoints in a fixed source schema. Missing and zero
-- have separate representations. A column cannot name a future packet.
inductive Role where
  | subject | time | procedure | evidence | relation (left right : Nat)
  deriving DecidableEq

inductive Place where
  | raw (i : Nat) | observed (i : Nat)
  deriving DecidableEq

abbrev Schema := List (Role × Place)
abbrev Record := List (Role × Place × Option Int)

def project (k : Nat) (s : Schema) (x : Origin.Packet) : Record :=
  let z := Window.trim k x
  s.map fun h => (h.1,h.2,match h.2 with
    | .raw i => z.raw[i]?
    | .observed i => z.seen[i]?)

private theorem twice (k : Nat) (l : List Int) : (l.take k).take k = l.take k := by
  induction k generalizing l with
  | zero => simp
  | succ k ih =>
    cases l with
    | nil => simp
    | cons i r => simp [ih]

theorem visible (k : Nat) (s : Schema) (x : Origin.Packet) :
    project k s (Window.trim k x) = project k s x := by
  have h : Window.trim k (Window.trim k x) = Window.trim k x :=
    congrArg (Origin.Packet.mk x.raw) (twice k x.seen)
  unfold project
  rw [h]

variable {X : Type}
def thin (tag : X → Record) : List X → List X
  | [] => []
  | x::xs =>
    let l := thin tag xs
    if tag x ∈ l.map tag then l else x::l

theorem origin (tag : X → Record) (xs : List X) (x : X)
    (m : x ∈ thin tag xs) : x ∈ xs := by
  induction xs with
  | nil => simp [thin] at m
  | cons y l ih =>
    simp only [thin] at m
    split at m
    · exact List.mem_cons_of_mem _ (ih m)
    · rcases List.mem_cons.mp m with rfl | h
      · simp
      · exact List.mem_cons_of_mem _ (ih h)

theorem cover (tag : X → Record) (xs : List X) (x : X) (m : x ∈ xs) :
    tag x ∈ (thin tag xs).map tag := by
  induction xs with
  | nil => simp at m
  | cons y l ih =>
    rcases List.mem_cons.mp m with rfl | h
    · simp only [thin]
      split
      · assumption
      · simp
    · simp only [thin]
      split
      · exact ih h
      · exact List.mem_cons_of_mem _ (ih h)

theorem once (tag : X → Record) (xs : List X) :
    ((thin tag xs).map tag).Nodup := by
  induction xs with
  | nil => simp [thin]
  | cons y l ih =>
    simp only [thin]
    split
    · exact ih
    · rename_i h
      exact List.nodup_cons.mpr ⟨h,ih⟩

-- Independent reference labels have no path into key selection or scoring.
structure Book (f : Origin.Image) where
  dict : List (List Int)
  pack : List Int → List Nat
  fields : Schema
  retain : Schema
  audit : Record → Reg f → Option Int
  bias : Int

variable {f : Origin.Image} {J Y : Type} (d : Rig f J) (a : Slice f)
variable (c : Window.Chart f) (b : Book f)

def state (x : Input f) := project c.k b.fields x.val
def key (x : Input f) := project c.k b.retain x.val
def selected := thin (key c b) c.rows

def row (x : Input f) :=
  decide (decode b.dict (b.pack x.val.raw) = some x.val.raw) &&
    (selected c b).all fun y =>
      decide (key c b y ≠ key c b x) ||
       (decide (state c b y = state c b x) &&
        a.c.heads.all fun i => decide (front y i = front x i))

def judge (x : Input f) (i : Reg f) : Bool :=
  match b.audit (state c b x) i with
  | none => false
  | some u => decide (iabs (score d x i - u) ≤ b.bias)

def check :=
  Tickets.full a && c.rows.all (row a c b) &&
    (selected c b).all fun y => a.c.heads.all (judge d c b y)

structure Guarantee (x : Input f) : Prop where
  raw : decode b.dict (b.pack x.val.raw) = some x.val.raw
  sample : ∃ y ∈ selected c b, y ∈ c.rows ∧ key c b y = key c b x ∧
    state c b y = state c b x ∧ front y = front x
  errors : ∀ i, ∃ u, b.audit (state c b x) i = some u ∧
    iabs (score d x i - u) ≤ b.bias ∧
    iabs (Panel.value a (Panel.coordinate a c.k x) i - u) ≤ a.c.noise + b.bias

theorem transfer [DecidableEq J] {g : Panel.Registry f Y} {F E : Int} {x : State f Y}
    (hit : Panel.Hit d a c g F E x) (ok : check d a c b = true) :
    Guarantee d a c b x.1 := by
  simp only [check,Bool.and_eq_true,List.all_eq_true] at ok
  obtain ⟨z,m,eq,frontEq,_⟩ := hit.witness
  have hz := ok.1.2 z m
  simp only [row,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at hz
  have raw := congrArg Origin.Packet.raw eq
  change z.val.raw = x.1.val.raw at raw
  obtain ⟨y,ym,ky⟩ := List.mem_map.mp (cover (key c b) c.rows z m)
  have pair := hz.2 y ym
  simp only [Bool.or_eq_true,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at pair
  have both := pair.resolve_left (fun h => h ky)
  have v : front y = front x.1 := by
    apply Eq.trans _ frontEq
    funext i
    exact both.2 i (Tickets.allHeads a ok.1.1 i)
  have s : state c b y = state c b x.1 := by
    rw [both.1]
    unfold state
    rw [eq,visible]
  have k : key c b y = key c b x.1 := by
    rw [ky]
    unfold key
    rw [eq,visible]
  refine ⟨?_,⟨y,ym,origin _ _ _ ym,k,s,v⟩,?_⟩
  · rw [← raw]
    exact hz.1
  · intro i
    have test := ok.2 y ym i (Tickets.allHeads a ok.1.1 i)
    unfold judge at test
    rw [s] at test
    cases l : b.audit (state c b x.1) i with
    | none => rw [l] at test; contradiction
    | some u =>
      rw [l] at test
      have h : iabs (score d x.1 i - u) ≤ b.bias := by
        have e : score d y i = score d x.1 i := by unfold score expr; rw [v]
        rw [← e]
        exact of_decide_eq_true test
      exact ⟨u,rfl,h,distillation_pointwise_triangle _ _ _ _ _ (hit.result i).2 h⟩

-- Within a coarse evidence class, each item is its fine posterior numerator.
-- Repetition represents integer mass. No logarithm is approximated.
def brier (s q : Int) (xs : List Int) :=
  Rate.total xs (fun p => expBernScaled s p
    (fun y => (q - if y then s else 0) * (q - if y then s else 0)))

private theorem diff (s p q r : Int) :
    brier s q [p] - brier s r [p] =
      s*((q-r)*(q-r)) + 2*s*(q-r)*(r-p) := by
  have h := brier_excess_identity_scaled s p q
  have u := brier_excess_identity_scaled s p r
  have e : s*((q-p)*(q-p)) - s*((r-p)*(r-p)) =
      s*((q-r)*(q-r)) + 2*s*(q-r)*(r-p) := by grind
  simp only [brier,Rate.total,Int.add_zero]
  omega

theorem center (s q r : Int) (xs : List Int) :
    brier s q xs - brier s r xs =
      (xs.length:Int) * (s*((q-r)*(q-r))) +
        2*s*(q-r)*Rate.total xs (fun p => r-p) := by
  induction xs with
  | nil => simp [brier,Rate.total]
  | cons x l ih =>
    have h := diff s x q r
    have cast : ((l.length + 1 : Nat) : Int) = (l.length:Int) + 1 := by omega
    simp only [brier,Rate.total,Int.add_zero,List.length_cons,cast,Int.add_mul,
      Int.one_mul,Int.mul_add] at h ih ⊢
    omega

theorem coarsening (s q r : Int) (xs : List Int) (hs : 0 ≤ s)
    (mean : Rate.total xs (fun p => r-p) = 0) :
    brier s r xs ≤ brier s q xs ∧
    brier s r xs - Rate.total xs (fun p => brier s p [p]) =
      s * Rate.total xs (fun p => (r-p)*(r-p)) := by
  constructor
  · have h := center s q r xs
    rw [mean,Int.mul_zero,Int.add_zero] at h
    have sq : 0 ≤ (q-r)*(q-r) := by
      by_cases pos : 0 ≤ q-r
      · exact Int.mul_nonneg pos pos
      · rw [← Int.neg_mul_neg (q-r) (q-r)]
        exact Int.mul_nonneg (by omega) (by omega)
    have bound := Int.mul_nonneg (show 0 ≤ (xs.length:Int) by omega) (Int.mul_nonneg hs sq)
    omega
  · clear mean
    induction xs with
    | nil => simp [brier,Rate.total]
    | cons p l ih =>
      have h := brier_excess_identity_scaled s p r
      simp only [brier,Rate.total,Int.add_zero,Int.mul_add] at ih ⊢
      omega

-- A missing group can conceal arbitrary reference error.
theorem missing (tested : List Record) (out : Record) (gone : out ∉ tested)
    (e : Int) (pos : 0 ≤ e) :
    ∃ alt : Record → Int, (∀ t ∈ tested, alt t = 0) ∧
      ∀ v : Int, iabs (v-0) ≤ e → ¬ iabs (v - alt out) ≤ e := by
  refine ⟨fun k => if k = out then 2*e+1 else 0,?_,?_⟩
  · intro t m
    simp [show t ≠ out from fun h => gone (h ▸ m)]
  · intro v u w
    simp only [↓reduceIte] at w
    rw [iabs_sub_comm] at u
    have t := distillation_pointwise_triangle _ _ _ _ _ u w
    unfold iabs at t
    split at t <;> omega

-- A projection preserves the student's logit, not the teacher's target.
def dot2 (w x : Int × Int) := w.1*x.1 + w.2*x.2
def first (x : Int × Int) : Int × Int := (x.1,0)

theorem projectionGap (k : Int) (nz : k ≠ 0) :
    let x : Int × Int := (1,1)
    let w : Int × Int := (0,k)
    (∀ a : Int, dot2 (a,0) x = dot2 (a,0) (first x)) ∧
    dot2 (first w) x ≠ dot2 w x ∧
    (∀ a : Int, dot2 (a,0) x = dot2 w x ↔ a = k) := by
  simp [dot2,first,Ne.symm nz]

-- A checked reader of the selected rows. Lookup does not use the audit label.
def locate (tag : X → Record) (r : Record) : List X → Option X
  | [] => none
  | x::l => if tag x = r then some x else locate tag r l

private theorem lookup (tag : X → Record) (r : Record) (l : List X)
    (ok : (l.map tag).Nodup) (x : X) (m : x ∈ l) (e : tag x = r) :
    locate tag r l = some x := by
  induction l with
  | nil => simp at m
  | cons y l ih =>
    have h := List.nodup_cons.mp (show (tag y :: l.map tag).Nodup from ok)
    rcases List.mem_cons.mp m with eq | mem
    · subst y
      rw [locate,if_pos e]
    · have no : tag y ≠ r := fun k => h.1 (List.mem_map.mpr ⟨x,mem,e.trans k.symm⟩)
      rw [locate,if_neg no]
      exact ih h.2 mem

def recover (r : Record) :=
  (locate (key c b) r (selected c b)).map (fun y => (state c b y,front y))

theorem restored {x : Input f} (g : Guarantee d a c b x) :
    recover c b (key c b x) = some (state c b x,front x) := by
  obtain ⟨y,mem,_,k,s,v⟩ := g.sample
  unfold recover selected
  rw [lookup _ _ _ (once _ _) y mem k]
  change some (state c b y,front y) = some (state c b x,front x)
  rw [s,v]

theorem sufficient {x y : Input f} (gx : Guarantee d a c b x) (gy : Guarantee d a c b y)
    (e : key c b x = key c b y) : state c b x = state c b y ∧ front x = front y := by
  have h := restored d a c b gx
  rw [e,restored d a c b gy] at h
  exact Prod.mk.inj (Option.some.inj h).symm

end Meaning
