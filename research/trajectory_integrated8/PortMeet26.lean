import Std

namespace PortMeet26

-- A concrete instance is finite. A step may have many inputs and outputs.
structure Port where
  area : Nat
  rev : Nat
  unitId : Nat
  role : Nat
  payer : Nat
  payee : Nat
  grade : Nat
  epoch : Nat
  receipt : Nat
  deriving DecidableEq

structure Token where
  tag : Port
  origin : Nat
  units : Nat
  deriving DecidableEq

abbrev State := List Token
structure Link where
  actual : Token
  need : Port
  deriving DecidableEq

structure Move where
  label : Nat
  inputs : List Link
  outputs : State
  spare : State
  deriving DecidableEq

structure Scope where
  area : Nat
  rev : Nat
  roles : List (Nat × Nat)

def fits (c : Scope) (a b : Port) : Bool :=
  decide (a.area = c.area ∧ b.area = c.area ∧ a.rev = c.rev ∧ b.rev = c.rev ∧
    a.unitId = b.unitId ∧ (a.role,b.role) ∈ c.roles ∧ a.payer = b.payer ∧
    a.payee = b.payee ∧ b.grade ≤ a.grade ∧ a.epoch = b.epoch ∧ b.receipt ≤ a.receipt)

def used (e : Move) : State := e.inputs.map Link.actual
def src (e : Move) : State := used e ++ e.spare
def dst (e : Move) : State := e.outputs ++ e.spare

-- Check amounts separately for every source, including newly seen ones.
def amount (k : Nat) : State → Nat
  | [] => 0
  | x::xs => (if x.origin = k then x.units else 0) + amount k xs

theorem appendAmount (k : Nat) (a b : State) :
    amount k (a ++ b) = amount k a + amount k b := by
  induction a with
  | nil => simp [amount]
  | cons x xs ih => simp only [List.cons_append,amount,ih,Nat.add_assoc]

theorem absent (k : Nat) (xs : State) (h : k ∉ xs.map Token.origin) :
    amount k xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.map_cons,List.mem_cons,not_or] at h
    simp [amount,Ne.symm h.1,ih h.2]

def equalLoads (a b : State) : Bool :=
  (a.map Token.origin ++ b.map Token.origin).all fun k =>
    decide (amount k a = amount k b)

theorem loads (a b : State) :
    equalLoads a b = true ↔ ∀ k, amount k a = amount k b := by
  simp only [equalLoads,List.all_eq_true,decide_eq_true_eq,List.mem_append]
  constructor
  · intro h k
    by_cases p : k ∈ a.map Token.origin
    · exact h k (.inl p)
    by_cases q : k ∈ b.map Token.origin
    · exact h k (.inr q)
    exact (absent k a p).trans (absent k b q).symm
  · exact fun h k _ => h k

def legal (c : Scope) (e : Move) : Bool :=
  ((e.inputs.all (fun i => fits c i.actual.tag i.need)) &&
  (e.outputs.all (fun t => decide (t.tag.area = c.area ∧ t.tag.rev = c.rev) &&
    e.inputs.all (fun i => decide (t.tag.grade ≤ i.actual.tag.grade))))) &&
  equalLoads (used e) e.outputs

theorem balance (c : Scope) (e : Move) (h : legal c e = true) (k : Nat) :
    amount k (src e) = amount k (dst e) := by
  simp only [legal,Bool.and_eq_true] at h
  rw [src,dst,appendAmount,appendAmount,(loads _ _).mp h.2 k]

abbrev Plan := List Move
abbrev Half := State × Plan

-- Independent semantics: a left-to-right trace, not a pair of search results.
def Runs (c : Scope) (lib : Plan) (s : State) : Plan → State → Prop
  | [], t => s = t
  | e::w, t => e ∈ lib ∧ legal c e = true ∧ src e = s ∧ Runs c lib (dst e) w t

theorem conserved (c : Scope) (lib w : Plan) (s t : State)
    (h : Runs c lib s w t) (k : Nat) : amount k s = amount k t := by
  induction w generalizing s with
  | nil => rw [show s = t from h]
  | cons e w ih =>
    rw [Runs] at h
    rw [← h.2.2.1,balance c e h.2.1,ih (dst e) h.2.2.2]

theorem joinRuns (c : Scope) (lib p q : Plan) (s t : State) :
    Runs c lib s (p ++ q) t ↔ ∃ m, Runs c lib s p m ∧ Runs c lib m q t := by
  induction p generalizing s with
  | nil => simp [Runs]
  | cons e p ih =>
    rw [List.cons_append,Runs,ih]
    constructor
    · rintro ⟨a,b,d,m,h,g⟩
      exact ⟨m,by rw [Runs]; exact ⟨a,b,d,h⟩,g⟩
    · rintro ⟨m,h,g⟩
      rw [Runs] at h
      exact ⟨h.1,h.2.1,h.2.2.1,m,h.2.2.2,g⟩

def forward (c : Scope) (lib : Plan) : Nat → State → List Half
  | 0,s => [(s,[])]
  | n+1,s =>
    (lib.filter fun e => legal c e && decide (src e = s)).flatMap fun e =>
      (forward c lib n (dst e)).map fun z => (z.1,e::z.2)

def reverseLayer (c : Scope) (lib : Plan) (t : State) : Nat → List Half
  | 0 => [(t,[])]
  | n+1 =>
    (reverseLayer c lib t n).flatMap fun z =>
      (lib.filter fun e => legal c e && decide (dst e = z.1)).map fun e => (src e,e::z.2)

theorem fwd (c : Scope) (lib : Plan) (n : Nat) (s m : State) (w : Plan) :
    (m,w) ∈ forward c lib n s ↔ w.length = n ∧ Runs c lib s w m := by
  induction n generalizing s w with
  | zero => cases w <;> simp [forward,Runs] <;> (constructor <;> intro h <;> exact h.symm)
  | succ n ih =>
    rw [forward]
    constructor
    · intro h
      obtain ⟨e,he,rest⟩ := List.mem_flatMap.mp h
      obtain ⟨⟨v,p⟩,hp,eq⟩ := List.mem_map.mp rest
      change (v,e::p) = (m,w) at eq
      cases eq
      simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at he
      obtain ⟨hl,hr⟩ := (ih (dst e) p).mp hp
      rw [List.length_cons,hl,Runs]
      exact ⟨rfl,he.1,he.2.1,he.2.2,hr⟩
    · rintro ⟨hl,hr⟩
      cases w with
      | nil => contradiction
      | cons e p =>
        rw [Runs] at hr
        refine List.mem_flatMap.mpr ⟨e,List.mem_filter.mpr ⟨hr.1,?_⟩,?_⟩
        · simp [hr.2.1,hr.2.2.1]
        · exact List.mem_map.mpr ⟨(m,p),(ih (dst e) p).mpr
            ⟨Nat.succ.inj hl,hr.2.2.2⟩,rfl⟩

theorem rev (c : Scope) (lib : Plan) (n : Nat) (m t : State) (w : Plan) :
    (m,w) ∈ reverseLayer c lib t n ↔ w.length = n ∧ Runs c lib m w t := by
  induction n generalizing m w with
  | zero => cases w <;> simp [reverseLayer,Runs]
  | succ n ih =>
    rw [reverseLayer]
    constructor
    · intro h
      obtain ⟨⟨v,p⟩,hp,rest⟩ := List.mem_flatMap.mp h
      obtain ⟨e,he,eq⟩ := List.mem_map.mp rest
      change (src e,e::p) = (m,w) at eq
      cases eq
      simp only [List.mem_filter,Bool.and_eq_true,decide_eq_true_eq] at he
      obtain ⟨hl,hr⟩ := (ih v p).mp hp
      have ee : dst e = v := he.2.2
      rw [List.length_cons,hl,Runs,ee]
      exact ⟨rfl,he.1,he.2.1,rfl,hr⟩
    · rintro ⟨hl,hr⟩
      cases w with
      | nil => contradiction
      | cons e p =>
        rw [Runs] at hr
        refine List.mem_flatMap.mpr ⟨(dst e,p),(ih (dst e) p).mpr
          ⟨Nat.succ.inj hl,hr.2.2.2⟩,List.mem_map.mpr ⟨e,?_,?_⟩⟩
        · exact List.mem_filter.mpr ⟨hr.1,by simp [hr.2.1]⟩
        · change (src e,e::p) = (m,e::p)
          rw [hr.2.2.1]

def meet (c : Scope) (lib : Plan) (s t : State) (a b : Nat) : List Plan :=
  let right := reverseLayer c lib t b
  (forward c lib a s).flatMap fun x =>
    (right.filter fun y => decide (x.1 = y.1)).map fun y => x.2 ++ y.2

theorem exactMeet (c : Scope) (lib : Plan) (s t : State) (a b : Nat) (w : Plan) :
    w ∈ meet c lib s t a b ↔ w.length = a+b ∧ Runs c lib s w t := by
  constructor
  · intro h
    obtain ⟨⟨u,p⟩,hp,r⟩ := List.mem_flatMap.mp h
    obtain ⟨⟨v,q⟩,hq,e⟩ := List.mem_map.mp r
    obtain ⟨hv,he⟩ := List.mem_filter.mp hq
    have same : u = v := of_decide_eq_true he
    subst v
    change p ++ q = w at e
    subst w
    obtain ⟨lp,rp⟩ := (fwd c lib a s u p).mp hp
    obtain ⟨lq,rq⟩ := (rev c lib b u t q).mp hv
    exact ⟨by rw [List.length_append,lp,lq],(joinRuns c lib p q s t).mpr ⟨u,rp,rq⟩⟩
  · rintro ⟨hl,hr⟩
    have splitRun : Runs c lib s (w.take a ++ w.drop a) t := by
      rw [List.take_append_drop]
      exact hr
    obtain ⟨u,rp,rq⟩ := (joinRuns c lib _ _ s t).mp splitRun
    have lp : (w.take a).length = a := by rw [List.length_take,hl]; omega
    have lq : (w.drop a).length = b := by rw [List.length_drop,hl]; omega
    unfold meet
    refine List.mem_flatMap.mpr ⟨(u,w.take a),(fwd c lib a s u _).mpr ⟨lp,rp⟩,?_⟩
    refine List.mem_map.mpr ⟨(u,w.drop a),List.mem_filter.mpr
      ⟨(rev c lib b u t _).mpr ⟨lq,rq⟩,by simp⟩,?_⟩
    exact List.take_append_drop a w

def bounded (c : Scope) (lib : Plan) (s t : State) (d : Nat) : List Plan :=
  (List.range (d+1)).flatMap fun k => meet c lib s t (k/2) (k-k/2)

theorem complete (c : Scope) (lib : Plan) (s t : State) (d : Nat) (w : Plan) :
    w ∈ bounded c lib s t d ↔ w.length ≤ d ∧ Runs c lib s w t := by
  unfold bounded
  constructor
  · intro h
    obtain ⟨k,hk,r⟩ := List.mem_flatMap.mp h
    obtain ⟨l,g⟩ := (exactMeet c lib s t (k/2) (k-k/2) w).mp r
    rw [List.mem_range] at hk
    exact ⟨by omega,g⟩
  · rintro ⟨l,g⟩
    exact List.mem_flatMap.mpr ⟨w.length,List.mem_range.mpr (by omega),
      (exactMeet c lib s t _ _ w).mpr ⟨by omega,g⟩⟩

-- A proposal does not supply its own acceptance condition.
def accept (test : Plan → Bool) (xs : List Plan) := xs.filter test

theorem noExtra (c : Scope) (lib : Plan) (s t : State) (d : Nat)
    (test : Plan → Bool) (w : Plan) (l : w.length ≤ d)
    (r : Runs c lib s w t) (h : test w = true) :
    w ∈ accept test (bounded c lib s t d) := by
  exact List.mem_filter.mpr ⟨(complete c lib s t d w).mpr ⟨l,r⟩,h⟩

theorem orderOnly (test : Plan → Bool) (xs ys : List Plan) (h : xs.Perm ys) (w : Plan) :
    w ∈ accept test xs ↔ w ∈ accept test ys := by
  simp only [accept,List.mem_filter,h.mem_iff]

private theorem flatBound {A B : Type} (xs : List A) (f : A → List B) (n : Nat)
    (u : ∀ x, (f x).length ≤ n) : (xs.flatMap f).length ≤ xs.length * n := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul,Nat.add_comm]
    exact Nat.add_le_add ih (u x)

theorem sizeLeft (c : Scope) (lib : Plan) (n : Nat) (s : State) :
    (forward c lib n s).length ≤ lib.length ^ n := by
  induction n generalizing s with
  | zero => simp [forward]
  | succ n ih =>
    rw [forward,Nat.pow_succ,Nat.mul_comm]
    refine Nat.le_trans (flatBound _ _ (lib.length ^ n) ?_) ?_
    · intro e
      rw [List.length_map]
      exact ih (dst e)
    · exact Nat.mul_le_mul_right _ (List.length_filter_le _ _)

theorem sizeRight (c : Scope) (lib : Plan) (n : Nat) (t : State) :
    (reverseLayer c lib t n).length ≤ lib.length ^ n := by
  induction n with
  | zero => simp [reverseLayer]
  | succ n ih =>
    rw [reverseLayer,Nat.pow_succ]
    refine Nat.le_trans (flatBound _ _ lib.length ?_) ?_
    · intro z
      rw [List.length_map]
      exact List.length_filter_le _ _
    · exact Nat.mul_le_mul_right _ ih

theorem comparisons (c : Scope) (lib : Plan) (s t : State) (a b : Nat) :
    (forward c lib a s).length * (reverseLayer c lib t b).length ≤
      lib.length ^ (a+b) := by
  rw [Nat.pow_add]
  exact Nat.mul_le_mul (sizeLeft c lib a s) (sizeRight c lib b t)

-- Same visible quantity, different lineage. Both pieces separately pass.
def demo : Scope := ⟨0,0,[(1,1)]⟩
def sig (r : Nat) : Port := ⟨0,0,0,1,0,1,2,0,r⟩
def coin (k r : Nat) : Token := ⟨sig r,k,1⟩
def stay (k : Nat) : Move := ⟨k,[⟨coin k 1,sig 1⟩],[coin k 1],[]⟩

theorem mismatch :
    legal demo (stay 0) = true ∧ legal demo (stay 1) = true ∧
    (dst (stay 0)).map Token.units = (src (stay 1)).map Token.units ∧
    dst (stay 0) ≠ src (stay 1) ∧
    fits demo (sig 0) (sig 1) = false ∧
    equalLoads [coin 0 1] [coin 0 1,coin 0 1] = false := by decide

theorem impossible (w : Plan) :
    ¬ Runs demo [stay 0,stay 1] [coin 0 1] w [coin 1 1] := by
  intro h
  have z := conserved _ _ _ _ _ h 0
  exact (by decide : amount 0 [coin 0 1] ≠ amount 0 [coin 1 1]) z

end PortMeet26
