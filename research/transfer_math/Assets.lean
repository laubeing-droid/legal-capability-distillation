import Interfaces

namespace Assets
open Flow Interfaces EndToEnd

abbrev Bits := List Bool
abbrev Fields := List Bits

-- A field is a sequence of (true, bit) followed by false.
def quoteBits : Bits → Bits
  | [] => [false]
  | b::bs => true :: b :: quoteBits bs

def takeField : Bits → Bits × Bits
  | true::b::bs =>
    let q := takeField bs
    (b::q.1, q.2)
  | false::bs => ([],bs)
  | _ => ([],[])

theorem splitField (bs tail : Bits) :
    takeField (quoteBits bs ++ tail) = (bs,tail) := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [quoteBits,List.cons_append,takeField,ih]

def pack : Fields → Bits
  | [] => [false]
  | b::bs => true :: (quoteBits b ++ pack bs)

def unpack : Nat → Bits → Fields
  | n+1, true::bs =>
    let q := takeField bs
    q.1 :: unpack n q.2
  | _, _ => []

def payload : Fields → Nat
  | [] => 0
  | b::bs => b.length + payload bs

private theorem quoteSize (bs : Bits) : (quoteBits bs).length = 2*bs.length+1 := by
  induction bs with
  | nil => rfl
  | cons b bs ih => simp only [quoteBits,List.length_cons]; omega

theorem wireSize (fs : Fields) :
    (pack fs).length = 2 * payload fs + 2 * fs.length + 1 := by
  induction fs with
  | nil => rfl
  | cons b bs ih =>
    simp only [pack,List.length_cons,List.length_append,quoteSize,payload]
    omega

theorem restore (fs : Fields) (tail : Bits) (fuel : Nat) (enough : fs.length ≤ fuel) :
    unpack fuel (pack fs ++ tail) = fs := by
  induction fs generalizing fuel with
  | nil => cases fuel <;> rfl
  | cons b bs ih =>
    cases fuel with
    | zero => simp at enough
    | succ n =>
      simp only [List.length_cons] at enough
      simp only [pack,List.cons_append,List.append_assoc,unpack,splitField]
      exact congrArg (fun rest => b :: rest) (ih n (by omega))

def pad (n : Nat) (fs : Fields) := pack fs ++ List.replicate (n - (pack fs).length) false

theorem width (n : Nat) (fs : Fields) (h : (pack fs).length ≤ n) :
    (pad n fs).length = n ∧ unpack n (pad n fs) = fs := by
  have bound := wireSize fs
  constructor
  · simp only [pad,List.length_append,List.length_replicate]
    omega
  · exact restore _ _ _ (by omega)

def digits : Nat → Nat → Bits
  | 0, _ => []
  | n+1, k => decide (k%2 = 1) :: digits n (k/2)

def value : Bits → Nat
  | [] => 0
  | b::bs => (if b then 1 else 0) + 2 * value bs

theorem binary (n k : Nat) (h : k < 2^n) :
    (digits n k).length = n ∧ value (digits n k) = k := by
  induction n generalizing k with
  | zero => simp [digits,value]; simp at h; omega
  | succ n ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨sz,back⟩ := ih (k/2) (by omega)
    simp only [digits,List.length_cons,value,sz,back,decide_eq_true_eq]
    constructor
    · trivial
    · split <;> omega

def words : Nat → List Bits
  | 0 => [[]]
  | n+1 => (words n).map (fun w => false::w) ++ (words n).map (fun w => true::w)

theorem count (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [words,List.length_append,List.length_map,ih,Nat.pow_succ]
    omega

theorem listed (bs : Bits) : bs ∈ words bs.length := by
  induction bs with
  | nil => simp [words]
  | cons b bs ih =>
    simp only [words,List.mem_append]
    cases b with
    | false => exact .inl (List.mem_map.mpr ⟨_,ih,rfl⟩)
    | true => exact .inr (List.mem_map.mpr ⟨_,ih,rfl⟩)

variable {T X Z I O K : Type}

/-- The source teacher is a mathematical witness. The loader only has to
    reconstruct the observable job, using the canonical lower witness. -/
def erase (p : Job X Z I O K) : Job X Z I O K :=
  { p with fit := { p.fit with
    teacher := fun z i => Inverse.lower (p.fit.probes i) (p.fit.cost i) z
    sound := fun i => (Inverse.extremal _ _
      ((Inverse.realizable _ _).mp ⟨_,p.fit.sound i⟩)).1 } }

structure Manifest where
  format : Bits
  decoder : Bits
  tables : Bits
  sensors : Bits
  probes : Bits
  controller : Bits
  extra : Bits

def fields (f : Manifest) : Fields :=
  [f.format,f.decoder,f.tables,f.sensors,f.probes,f.controller,f.extra]

variable [DecidableEq I]

def image (p : Job X Z I O K) (f : Manifest) :=
  digits p.fit.bits p.fit.code :: fields f

theorem imageSize (p : Job X Z I O K) (f : Manifest) :
    (pack (image p f)).length =
      2 * (p.fit.bits + payload (fields f)) + 17 ∧
    value (digits p.fit.bits p.fit.code) = p.fit.code := by
  obtain ⟨len,back⟩ := binary _ _ (Compiler.storage p.fit)
  refine ⟨?_,back⟩
  rw [wireSize]
  have sz : (fields f).length = 7 := rfl
  simp only [image,payload,List.length_cons,sz,len] <;> omega

/-- There is no teacher index, private callback, or length input to the
    fixed interpreter. For incremental cost the first stream is frozen.
    For full cost it too is carried inside the variable stream. -/
abbrev VM (X Z I O K : Type) := Fields → Job X Z I O K

def load (vm : VM X Z I O K) (common w : Bits) :=
  vm (unpack common.length common ++ unpack w.length w)

omit [DecidableEq I] in
theorem fixedReader (vm : VM X Z I O K) (common body : Fields) :
    load vm (pack common) (pack body) = vm (common ++ body) := by
  have round (f : Fields) : unpack (pack f).length (pack f) = f := by
    have sz := wireSize f
    simpa using restore f [] (pack f).length (by omega)
  simp only [load,round]

theorem delivered (vm : VM X Z I O K) (base delta : Manifest) (p : Job X Z I O K)
    (readBack : vm (fields base ++ image p delta) = erase p)
    (g : Grammar p) (sense : sensor p) {u : Task X K} (v : Verifier p u)
    {cap : Nat} {err : Int} (budget : Limits p cap err)
    (n : Nat) (x : X) (hx : p.start x) :
    let b := pack (fields base)
    let f := pack (image p delta)
    let q := load vm b f
    Delivery p u cap err n x ∧
    (∀ s, score q s = score p s ∧ select q s = select p s) ∧
    (∀ t d z, Path p n p.start x t d z →
       3*(b.length+f.length) + (p.setup + charge p p.start x t) ≤
       3*(b.length+f.length) + (p.setup + allowance p cap n)) := by
  have run := deliver p g sense v budget n x hx
  refine ⟨run,?_,?_⟩
  · intro s
    have eq := (fixedReader vm (fields base) (image p delta)).trans readBack
    rw [eq]
    exact ⟨rfl,rfl⟩
  · intro t d z trace
    exact Nat.add_le_add_left (run.execution.every t d z trace).2.1 _


/- For an entire family under one fixed reader. "fixed" may be empty,
    in which case the proof charges every field including shared data. -/
omit [DecidableEq I] in
theorem familyFloor (vm : VM X Z I O K) (fixed : Fields)
    (teachers : List T) (jobs : T → Job X Z I O K) (body : T → Fields)
    (bits minimum : Nat) (length : ∀ t, (pack (body t)).length ≤ bits)
    (readBack : ∀ t, vm (fixed ++ body t) = erase (jobs t))
    (loss : T → Job X Z I O K → Int) (price : T → Int) (cap budget : Int)
    (single : ∀ w, w ∈ words bits →
      Rate.total teachers (fun t => Rate.saving (price t)
        (loss t (vm (fixed ++ unpack bits w)))) ≤ cap)
    (nn : 0 ≤ cap)
    (fit : Rate.total teachers (fun t => loss t (erase (jobs t))) ≤ budget)
    (barrier : ∀ j : Nat, j < minimum →
      budget + (↑(2^j : Nat) : Int) * cap < Rate.total teachers price) :
    minimum ≤ bits := by
  let cost := fun t w => loss t (vm (fixed ++ unpack bits w))
  let assign := fun t => pad bits (body t)
  have inside (t : T) : assign t ∈ words bits := by
    have mem := listed (pad bits (body t))
    rw [(width bits _ (length t)).1] at mem
    exact mem
  have eq : (fun t => cost t (assign t)) = (fun t => loss t (erase (jobs t))) := by
    funext t
    dsimp only [cost,assign]
    rw [(width bits _ (length t)).2,readBack]
  rw [← eq] at fit
  exact Rate.parameterFloor teachers (words bits) cost price cap budget assign bits minimum
    (fun t _ => inside t) single (Nat.le_of_eq (count bits)) nn fit barrier

/- If the reader can depend on the teacher, an empty message suffices
    for any family. A fixed reader on that message is necessarily constant. -/
omit [DecidableEq I] in
theorem leakage {Y : Type} (f : T → Y) (i j : T) (different : f i ≠ f j) :
    (∃ d : T → Bits → Y, ∀ t, d t [] = f t) ∧
    ¬ (∃ d : Bits → Y, ∀ t, d [] = f t) := by
  refine ⟨⟨fun t _ => f t,fun _ => rfl⟩,?_⟩
  rintro ⟨d,h⟩
  exact different ((h i).symm.trans (h j))

open LegalAnonymizer.Spec.DistillationBound

/-- A separated response at one common observed state rules out identical
    deployed streams, including any hidden compiler parameters. -/
theorem separate (vm : VM X Z I O K) (base dp dq : Manifest)
    (p q : Job X Z I O K)
    (rp : vm (fields base ++ image p dp) = erase p)
    (rq : vm (fields base ++ image q dq) = erase q)
    (hp : Inputs p) (hq : Inputs q) (s : X → Prop) (sp : Reach p s) (sq : Reach q s)
    (fp : funds p s) (fq : funds q s) (x y : X) (hx : s x) (hy : s y) (i : I)
    (gap : radiusAt p s i + radiusAt q s i < iabs (teacher p x i - teacher q y i)) :
    pack (image p dp) ≠ pack (image q dq) := by
  intro same
  have eq := congrArg (fun w => score (load vm (pack (fields base)) w) s i) same
  change score (load vm (pack (fields base)) (pack (image p dp))) s i =
    score (load vm (pack (fields base)) (pack (image q dq))) s i at eq
  rw [fixedReader,fixedReader,rp,rq] at eq
  change score p s i = score q s i at eq
  have a := calibrated p hp sp fp x hx i
  have b := calibrated q hq sq fq y hy i
  rw [eq] at a
  rw [iabs_sub_comm] at b
  have c := distillation_pointwise_triangle _ _ _ _ _ a b
  omega

end Assets
