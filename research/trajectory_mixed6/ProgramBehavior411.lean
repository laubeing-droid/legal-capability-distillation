import Std
namespace ProgramBehavior411

inductive Ty where | integer | bit | unit
deriving DecidableEq

abbrev Val : Ty → Type
  | .integer => Int
  | .bit => Bool
  | .unit => Unit

instance (t : Ty) : DecidableEq (Val t) := by cases t <;> infer_instance

inductive Failure where | missingInput (k : Nat) | missingState (k : Nat) | denied (a : Nat) | explicit (code : Nat)
deriving DecidableEq

instance {ν : Type} [DecidableEq ν] : DecidableEq (Except Failure ν) :=
  fun x y =>
    match x,y with
    | .ok a,.ok b =>
      if h : a=b then isTrue (congrArg Except.ok h)
      else isFalse (fun h' => h (Except.ok.inj h'))
    | .error a,.error b =>
      if h : a=b then isTrue (congrArg Except.error h)
      else isFalse (fun h' => h (Except.error.inj h'))
    | .ok _,.error _ => isFalse (by intro h; cases h)
    | .error _,.ok _ => isFalse (by intro h; cases h)

structure Effect where
  action : Nat
  value : Int
  sourceVersion : Nat
deriving DecidableEq

abbrev Store := List (Nat × Int)

structure Env where
  input : Store
  permit : List Nat
  sourceVersion : Nat
deriving DecidableEq

def get (s : Store) (k : Nat) : Option Int :=
  (s.find? fun z => z.1 == k).map Prod.snd

inductive Op : Ty → Ty → Ty → Type where
  | add : Op .integer .integer .integer
  | sub : Op .integer .integer .integer
  | mul : Op .integer .integer .integer
  | min : Op .integer .integer .integer
  | max : Op .integer .integer .integer
  | lt : Op .integer .integer .bit

def applyOp : Op a b t → Val a → Val b → Val t
  | .add,x,y => x+y
  | .sub,x,y => x-y
  | .mul,x,y => x*y
  | .min,x,y => min x y
  | .max,x,y => max x y
  | .lt,x,y => decide (x<y)

inductive Program : Ty → Type where
  | num (n : Int) : Program .integer
  | bool (b : Bool) : Program .bit
  | input (k : Nat) : Program .integer
  | reg (k : Nat) : Program .integer
  | bin (op : Op a b t) (left : Program a) (right : Program b) : Program t
  | store (k : Nat) (v : Program .integer) : Program .unit
  | emit (action : Nat) (v : Program .integer) : Program .unit
  | seq (a : Program .unit) (b : Program t) : Program t
  | branch (test : Program .bit) (yes no : Program t) : Program t
  | fail (f : Failure) : Program t

structure Run (t : Ty) where
  result : Except Failure (Val t)
  state : Store
  effects : List Effect

structure Obs (t : Ty) where
  result : Except Failure (Val t)
  effects : List Effect
deriving DecidableEq

def ok (s : Store) (v : Val t) : Run t := ⟨.ok v,s,[]⟩
def bad (s : Store) (f : Failure) : Run t := ⟨.error f,s,[]⟩

def bind (r : Run a) (f : Val a → Store → Run b) : Run b :=
  match r.result with
  | .error e => ⟨.error e,r.state,r.effects⟩
  | .ok v =>
    let z := f v r.state
    ⟨z.result,z.state,r.effects++z.effects⟩

-- Finite typed syntax; every evaluation structurally terminates. External
-- actions produce receipts in the model only, not in the real world.
def eval (env : Env) : Program t → Store → Run t
  | .num n,s => ok s n
  | .bool b,s => ok s b
  | .input k,s => match get env.input k with
    | some x => ok s x
    | none => bad s (.missingInput k)
  | .reg k,s => match get s k with
    | some x => ok s x
    | none => bad s (.missingState k)
  | .bin o a b,s =>
    bind (eval env a s) fun x s1 =>
      bind (eval env b s1) fun y s2 => ok s2 (applyOp o x y)
  | .store k v,s => bind (eval env v s) fun x s1 => ok ((k,x)::s1) ()
  | .emit a v,s =>
    bind (eval env v s) fun x s1 =>
      if a ∈ env.permit then ⟨.ok (),s1,[⟨a,x,env.sourceVersion⟩]⟩ else bad s1 (.denied a)
  | .seq a b,s => bind (eval env a s) fun _ s1 => eval env b s1
  | .branch test yes no,s =>
    bind (eval env test s) fun b s1 => if b then eval env yes s1 else eval env no s1
  | .fail f,s => bad s f

def observe (r : Run t) : Obs t := ⟨r.result,r.effects⟩

-- Typed executable contexts have one hole, including effects and conditions.
inductive Ctx : Ty → Ty → Type where
  | hole : Ctx a a
  | binLeft (op : Op l r t) (inner : Ctx a l) (right : Program r) : Ctx a t
  | binRight (op : Op l r t) (left : Program l) (inner : Ctx a r) : Ctx a t
  | storeVal (k : Nat) (inner : Ctx a .integer) : Ctx a .unit
  | emitVal (k : Nat) (inner : Ctx a .integer) : Ctx a .unit
  | seqHead (inner : Ctx a .unit) (tail : Program t) : Ctx a t
  | seqTail (head : Program .unit) (inner : Ctx a t) : Ctx a t
  | branchTest (inner : Ctx a .bit) (yes no : Program t) : Ctx a t
  | branchYes (test : Program .bit) (inner : Ctx a t) (no : Program t) : Ctx a t
  | branchNo (test : Program .bit) (yes : Program t) (inner : Ctx a t) : Ctx a t

def plug : Ctx a b → Program a → Program b
  | .hole,p => p
  | .binLeft o c r,p => .bin o (plug c p) r
  | .binRight o l c,p => .bin o l (plug c p)
  | .storeVal k c,p => .store k (plug c p)
  | .emitVal k c,p => .emit k (plug c p)
  | .seqHead c q,p => .seq (plug c p) q
  | .seqTail q c,p => .seq q (plug c p)
  | .branchTest c y n,p => .branch (plug c p) y n
  | .branchYes t c n,p => .branch t (plug c p) n
  | .branchNo t y c,p => .branch t y (plug c p)

def compose : Ctx b c → Ctx a b → Ctx a c
  | .hole,inner => inner
  | .binLeft o c r,inner => .binLeft o (compose c inner) r
  | .binRight o l c,inner => .binRight o l (compose c inner)
  | .storeVal k c,inner => .storeVal k (compose c inner)
  | .emitVal k c,inner => .emitVal k (compose c inner)
  | .seqHead c q,inner => .seqHead (compose c inner) q
  | .seqTail q c,inner => .seqTail q (compose c inner)
  | .branchTest c y n,inner => .branchTest (compose c inner) y n
  | .branchYes t c n,inner => .branchYes t (compose c inner) n
  | .branchNo t y c,inner => .branchNo t y (compose c inner)

theorem compose_actual (outer : Ctx b c) (inner : Ctx a b) (p : Program a) :
    plug (compose outer inner) p = plug outer (plug inner p) := by
  induction outer <;> simp_all [compose,plug]

structure Situation where
  env : Env
  state : Store

-- Finite frozen circumstances. Permission is explicit over contexts;
-- closure required for substituting under another permitted context.
structure Domain where
  situations : List Situation
  allowed : {a b : Ty} → Ctx a b → Prop
  closed : ∀ {a b c : Ty} (outer : Ctx b c) (inner : Ctx a b),
    allowed outer → allowed inner → allowed (compose outer inner)

def equivalent (d : Domain) (p q : Program a) : Prop :=
  ∀ (b : Ty) (c : Ctx a b), d.allowed c →
    ∀ s ∈ d.situations, observe (eval s.env (plug c p) s.state) =
      observe (eval s.env (plug c q) s.state)

def setoid (d : Domain) (a : Ty) : Setoid (Program a) where
  r := equivalent d
  iseqv := ⟨fun _ _ _ _ _ _ => rfl,
    fun h b c hc s hs => (h b c hc s hs).symm,
    fun h k b c hc s hs => (h b c hc s hs).trans (k b c hc s hs)⟩

theorem quotient_exact (d : Domain) (p q : Program a) :
    Quotient.mk (setoid d a) p = Quotient.mk (setoid d a) q ↔ equivalent d p q :=
  ⟨fun h => Quotient.exact h,fun h => @Quotient.sound (Program a) (setoid d a) p q h⟩

theorem contextual_congruence (d : Domain) (p q : Program a) (c : Ctx a b)
    (hpq : equivalent d p q) (allowed : d.allowed c) :
    equivalent d (plug c p) (plug c q) := by
  intro ty outer ho s hs
  have eq := hpq ty (compose outer c) (d.closed outer c ho allowed) s hs
  simpa [compose_actual] using eq

structure Test (a : Ty) where
  output : Ty
  context : Ctx a output
  situation : Situation
  actual : Obs output

def predicts (p : Program a) (t : Test a) : Bool :=
  decide (observe (eval t.situation.env (plug t.context p) t.situation.state) = t.actual)

def versions (ps : List (Program a)) (ts : List (Test a)) : List (Program a) :=
  ps.filter fun p => ts.all (predicts p)

theorem survivors_exact (ps : List (Program a)) (ts : List (Test a)) (p : Program a) :
    p ∈ versions ps ts ↔ p ∈ ps ∧
      ∀ t ∈ ts, observe (eval t.situation.env (plug t.context p) t.situation.state) = t.actual := by
  simp [versions,List.mem_filter,List.all_eq_true,predicts]

def classes (d : Domain) (ps : List (Program a)) (ts : List (Test a)) :
    List (Quotient (setoid d a)) :=
  (versions ps ts).map (Quotient.mk (setoid d a))

theorem correct_class_iff_singleton (d : Domain) (ps : List (Program a)) (ts : List (Test a))
    (truth : Program a) (inClass : truth ∈ ps)
    (faithful : ∀ t ∈ ts, observe (eval t.situation.env (plug t.context truth) t.situation.state) = t.actual) :
    let q := Quotient.mk (setoid d a) truth
    (∀ p ∈ versions ps ts, equivalent d p truth) ↔
      q ∈ classes d ps ts ∧ ∀ z ∈ classes d ps ts, z=q := by
  have ht := (survivors_exact ps ts truth).mpr ⟨inClass,faithful⟩
  constructor
  · intro all
    constructor
    · exact List.mem_map.mpr ⟨truth,ht,rfl⟩
    · intro z hz
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hz
      exact (quotient_exact d p truth).mpr (all p hp)
  · intro h p hp
    exact (quotient_exact d p truth).mp (h.2 _ (List.mem_map.mpr ⟨p,hp,rfl⟩))

theorem missing_truth_or_bad_observation (ps : List (Program a)) (ts : List (Test a))
    (truth : Program a) (h : versions ps ts = []) :
    truth ∉ ps ∨ ∃ t ∈ ts, observe (eval t.situation.env (plug t.context truth) t.situation.state) ≠ t.actual := by
  by_cases hp : truth ∈ ps
  · right
    apply Classical.byContradiction
    intro hn
    have faithful : ∀ t ∈ ts, observe (eval t.situation.env (plug t.context truth) t.situation.state) = t.actual := by
      intro t ht; apply Classical.byContradiction; intro e; exact hn ⟨t,ht,e⟩
    have m := (survivors_exact ps ts truth).mpr ⟨hp,faithful⟩
    rw [h] at m
    exact List.not_mem_nil m
  · exact Or.inl hp

def env0 : Env := ⟨[(0,100),(1,100)],[],1⟩
def env1 : Env := ⟨[(0,100),(1,40)],[],1⟩
def zeroProg : Program .integer := .num 0
def remainProg : Program .integer := .bin .max (.num 0) (.bin .sub (.input 0) (.input 1))
def dueTests : List (Test .integer) := [⟨.integer,.hole,⟨env0,[]⟩,⟨.ok 0,[]⟩⟩]
def normalDomain : Domain := ⟨[⟨env0,[]⟩,⟨env1,[]⟩],fun _ => True,fun _ _ _ _ => trivial⟩

theorem static_success_underdetermines :
    zeroProg ∈ versions [zeroProg,remainProg] dueTests ∧
    remainProg ∈ versions [zeroProg,remainProg] dueTests ∧
    ¬ equivalent normalDomain zeroProg remainProg := by
  constructor
  · apply (survivors_exact _ _ _).mpr; exact ⟨by simp,by intro t h; simp [dueTests] at h; subst t; rfl⟩
  constructor
  · apply (survivors_exact _ _ _).mpr; exact ⟨by simp,by intro t h; simp [dueTests] at h; subst t; rfl⟩
  · intro h
    have e := h .integer .hole trivial ⟨env1,[]⟩ (by simp [normalDomain])
    have bad : observe (eval env1 zeroProg []) ≠ observe (eval env1 remainProg []) := by decide
    exact bad e

theorem direct_observation_not_contextual :
    let a : Program .unit := .store 1 (.num 3)
    let b : Program .unit := .store 1 (.num 4)
    observe (eval env0 a []) = observe (eval env0 b []) ∧
    observe (eval env0 (plug (.seqHead .hole (.reg 1)) a) []) ≠
      observe (eval env0 (plug (.seqHead .hole (.reg 1)) b) []) := by decide

theorem denial_is_observable :
    observe (eval env0 (.emit 7 (.num 4)) []) = ⟨.error (.denied 7),[]⟩ ∧
    observe (eval {env0 with permit := [7]} (.emit 7 (.num 4)) []) =
      ⟨.ok (),[⟨7,4,1⟩]⟩ := by decide

-- Explicitly finite coefficient grammar; cap arithmetic only. Eligibility
-- for the double-deposit remedy is an external independent legal condition.
def linear (a b : Int) : Program .integer :=
  .bin .add (.bin .mul (.num a) (.input 0)) (.bin .mul (.num b) (.input 1))

def capTruth : Program .integer := .bin .mul (.num 2) (.bin .min (.input 0) (.num 20))
def caseEnv (d : Int) : Env := ⟨[(0,d),(1,100)],[],1⟩

theorem two_observations_identify_linear (a b : Int)
    (h1 : 10*a+100*b=20) (h2 : 20*a+100*b=40) : a=2 ∧ b=0 := by omega

def coefficients : List Int := [-2,-1,0,1,2,3]
def linearGrammar : List (Program .integer) :=
  coefficients.flatMap fun a => coefficients.map (linear a)

def linearTests : List (Test .integer) :=
  [⟨.integer,.hole,⟨caseEnv 10,[]⟩,⟨.ok 20,[]⟩⟩,
   ⟨.integer,.hole,⟨caseEnv 20,[]⟩,⟨.ok 40,[]⟩⟩]

def observedAt (p : Program .integer) (d : Int) : Obs .integer :=
  observe (eval (caseEnv d) p [])

theorem singleton_grammar_mismatch :
    let vs := versions linearGrammar linearTests
    vs.length = 1 ∧ vs.map (fun p => observedAt p 30) = [⟨.ok 60,[]⟩] ∧
    observedAt capTruth 30 = ⟨.ok 40,[]⟩ := by decide
end ProgramBehavior411
