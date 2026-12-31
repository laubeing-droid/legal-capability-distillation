import Frontier17

namespace P8Messages

variable {n : Nat} {A B W : Type}

structure Edge (n : Nat) (W : Type) where
  src : Fin n
  dst : Fin n
  label : W

structure Law (A W : Type) where
  send : A → W → A
  mix : A → A → A

-- Reference equation on incoming edges, with a retained self channel.
def gather (a : Law A W) (x : Fin n → A) (v : Fin n) (z : A) :
    List (Edge n W) → A
  | [] => z
  | e::es => gather a x v
      (if e.dst = v then a.mix z (a.send (x e.src) e.label) else z) es

def layer (a : Law A W) (es : List (Edge n W)) (x : Fin n → A) : Nat → Fin n → A
  | 0 => x
  | k+1 => fun v =>
    let y := layer a es x k
    gather a y v (y v) es

-- A local identity for each typed message and reducer suffices on every
-- graph and horizon. The decoder may discard nuisance channels.
structure Preserves (a : Law A W) (b : Law B W) (decode : A → B) : Prop where
  message : ∀ x w, decode (a.send x w) = b.send (decode x) w
  reduce : ∀ x y, decode (a.mix x y) = b.mix (decode x) (decode y)

private theorem gatherMap (a : Law A W) (b : Law B W) (f : A → B) (h : Preserves a b f)
    (x : Fin n → A) (v : Fin n) (z : A) (es : List (Edge n W)) :
    f (gather a x v z es) = gather b (f ∘ x) v (f z) es := by
  induction es generalizing z with
  | nil => rfl
  | cons e es ih =>
    by_cases same : e.dst = v <;> simp [gather,same,ih,h.message,h.reduce]

theorem transport (a : Law A W) (b : Law B W) (f : A → B) (h : Preserves a b f)
    (es : List (Edge n W)) (x : Fin n → A) (k : Nat) :
    f ∘ layer a es x k = layer b es (f ∘ x) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    funext v
    rw [Function.comp_apply,layer,layer,gatherMap a b f h,← ih]
    rfl

-- A stamped cell stores the old value only on a first write this tick.
structure Cell (A : Type) where
  stamp : Nat
  prior : A
  value : A

def old (k : Nat) (z : Cell A) := if z.stamp = k then z.prior else z.value
abbrev Bank (n : Nat) (A : Type) := Vector (Cell A) n

def atV (b : Bank n A) (v : Fin n) := b[v.val]

def update (a : Law A W) (k : Nat) (b : Bank n A) (e : Edge n W) :=
  let dst := atV b e.dst
  let msg := a.send (old k (atV b e.src)) e.label
  b.set e.dst.val ⟨k,old k dst,a.mix dst.value msg⟩

def sweep (a : Law A W) (k : Nat) (b : Bank n A) :
    List (Edge n W) → Bank n A × Nat
  | [] => (b,0)
  | e::es =>
    let q := sweep a k (update a k b e) es
    (q.1,q.2+1)

private theorem write (a : Law A W) (k : Nat) (b : Bank n A) (e : Edge n W) (v : Fin n) :
    let c := atV (update a k b e) v
    old k c = old k (atV b v) ∧
    c.value = (if e.dst = v then
      a.mix (atV b v).value (a.send (old k (atV b e.src)) e.label) else (atV b v).value) ∧
    ((atV b v).stamp ≤ k → c.stamp ≤ k) := by
  by_cases h : e.dst = v
  · subst v
    simp [update,atV,old,Vector.getElem_set_self]
  · have ne : e.dst.val ≠ v.val := fun eq => h (Fin.ext eq)
    simp [update,atV,h,ne]

private theorem pass (a : Law A W) (k : Nat) (b : Bank n A) (es : List (Edge n W))
    (x : Fin n → A) (valid : ∀ v, old k (atV b v) = x v ∧ (atV b v).stamp ≤ k) :
    let z := sweep a k b es
    z.2 = es.length ∧ ∀ v, (atV z.1 v).stamp ≤ k ∧
      (atV z.1 v).value = gather a x v (atV b v).value es := by
  induction es generalizing b with
  | nil => exact ⟨rfl,fun v => ⟨(valid v).2,rfl⟩⟩
  | cons e es ih =>
    have r := ih (update a k b e) (fun v => ⟨(write a k b e v).1.trans (valid v).1,
      (write a k b e v).2.2 (valid v).2⟩)
    refine ⟨congrArg Nat.succ r.1,fun v => ⟨(r.2 v).1,?_⟩⟩
    dsimp only [sweep]
    rw [(r.2 v).2,(write a k b e v).2.1,(valid _).1,gather]

def compute (a : Law A W) (es : List (Edge n W)) (x : Fin n → A) :
    Nat → Bank n A × Nat
  | 0 => (Vector.ofFn (fun v => ⟨0,x v,x v⟩),0)
  | k+1 =>
    let prev := compute a es x k
    let z := sweep a (k+1) prev.1 es
    (z.1,prev.2+z.2)

theorem synchronous (a : Law A W) (es : List (Edge n W)) (x : Fin n → A) (k : Nat) :
    let z := compute a es x k
    z.2 = k * es.length ∧ ∀ v, (atV z.1 v).stamp ≤ k ∧
      (atV z.1 v).value = layer a es x k v := by
  induction k with
  | zero => simp [compute,atV,layer]
  | succ k ih =>
    have now := pass a (k+1) (compute a es x k).1 es (layer a es x k) (by
      intro v
      obtain ⟨bound,val⟩ := ih.2 v
      exact ⟨by rw [old,if_neg (by omega),val],by omega⟩)
    dsimp only [compute]
    refine ⟨by rw [ih.1,now.1,Nat.succ_mul],fun v => ⟨(now.2 v).1,?_⟩⟩
    rw [(now.2 v).2,(ih.2 v).2,layer]

-- Signed min-plus. No path and a zero-valued path remain distinguishable.
abbrev Cost := Option Int

def least : Cost → Cost → Cost
  | none,x => x
  | x,none => x
  | some x,some y => some (min x y)

def tropical : Law Cost Int := ⟨fun x w => x.map (· + w),least⟩

def under (d : Cost) (u : Int) := ∃ z, d = some z ∧ z ≤ u

private theorem lower (a b : Cost) (u : Int) :
    under (least a b) u ↔ under a u ∨ under b u := by
  cases a <;> cases b <;> simp [under,least] <;> omega

private theorem shift (a : Cost) (w u : Int) :
    under (tropical.send a w) u ↔ under a (u-w) := by
  cases a <;> simp [tropical,under] <;> omega

private theorem candidates (es : List (Edge n Int)) (x : Fin n → Cost)
    (v : Fin n) (d : Cost) (u : Int) :
    under (gather tropical x v d es) u ↔ under d u ∨
      ∃ e ∈ es, e.dst = v ∧ under (x e.src) (u-e.label) := by
  induction es generalizing d with
  | nil => simp [gather]
  | cons e es ih =>
    have a : tropical.mix = least := rfl
    by_cases h : e.dst = v <;>
      simp only [gather,h,if_true,if_false,ih,List.mem_cons,a,lower,shift] <;> grind

-- A length budget counts edges. Wait consumes a tick without traversing one.
inductive Walk (es : List (Edge n Int)) (x : Fin n → Cost) : Nat → Fin n → Int → Prop where
  | seed {v c} (a : x v = some c) : Walk es x 0 v c
  | wait {k v c} (a : Walk es x k v c) : Walk es x (k+1) v c
  | hop {k c} (e : Edge n Int) (here : e ∈ es) (a : Walk es x k e.src c) :
      Walk es x (k+1) e.dst (c+e.label)

private theorem bound (es : List (Edge n Int)) (x : Fin n → Cost)
    (k : Nat) (v : Fin n) (u : Int) :
    under (layer tropical es x k v) u ↔ ∃ c, Walk es x k v c ∧ c ≤ u := by
  induction k generalizing v u with
  | zero =>
    constructor
    · rintro ⟨c,h,le⟩
      exact ⟨c,.seed h,le⟩
    · rintro ⟨c,h,le⟩
      cases h with
      | seed z => exact ⟨c,z,le⟩
  | succ k ih =>
    rw [layer,candidates,ih]
    constructor
    · rintro (⟨c,h,le⟩|⟨e,h,rfl,ok⟩)
      · exact ⟨c,.wait h,le⟩
      · obtain ⟨c,y,a⟩ := (ih _ _).mp ok
        exact ⟨_,.hop e h y,by omega⟩
    · rintro ⟨c,h,le⟩
      cases h with
      | wait y => exact .inl ⟨c,y,le⟩
      | hop e a y => exact .inr ⟨e,a,rfl,(ih _ _).mpr ⟨_,y,by omega⟩⟩

-- One transition per directed edge per tick. The threshold specification
-- applies to every decoded state and all thresholds, not a tabulated label.
theorem bellman (a : Law A Int) (f : A → Cost) (h : Preserves a tropical f)
    (es : List (Edge n Int)) (x : Fin n → A) (k : Nat) :
    let z := compute a es x k
    z.2 = k * es.length ∧ ∀ v u, under (f (atV z.1 v).value) u ↔
      ∃ c, Walk es (f ∘ x) k v c ∧ c ≤ u := by
  have b := synchronous a es x k
  refine ⟨b.1,fun v u => ?_⟩
  rw [(b.2 v).2,← Function.comp_apply (f := f),transport a tropical f h,bound]

-- A single negative loop prevents a horizon-free finite optimum.
theorem unbounded (k : Nat) :
    let es : List (Edge 1 Int) := [⟨0,0,-1⟩]
    let x := fun _ : Fin 1 => some (0:Int)
    (atV (compute tropical es x k).1 0).value = some (-(k:Int)) := by
  intro es x
  rw [((synchronous tropical es x k).2 0).2]
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [layer]
    simp [es,gather,tropical,least] at ih ⊢
    rw [ih]
    simp <;> omega

-- Support status travels in a separate channel. A present veto wins
-- over unresolved input, which wins over absence of a blocking path.
inductive Block where
  | clear | openCase | veto
  deriving DecidableEq

def combine : Block → Block → Block
  | .veto,_ | _,.veto => .veto
  | .openCase,_ | _,.openCase => .openCase
  | _,_ => .clear

def barriers : Law Block Int := ⟨fun x _ => x,combine⟩

def pair : Law (Cost × Block) Int :=
  ⟨fun a w => (tropical.send a.1 w,a.2),fun a b => (least a.1 b.1,combine a.2 b.2)⟩

theorem separate (es : List (Edge n Int)) (x : Fin n → Cost × Block) (k : Nat) (v : Fin n) :
    let z := (atV (compute pair es x k).1 v).value
    z.1 = layer tropical es (Prod.fst ∘ x) k v ∧
    z.2 = layer barriers es (Prod.snd ∘ x) k v := by
  dsimp only
  rw [((synchronous pair es x k).2 v).2]
  exact ⟨congrFun (transport pair tropical Prod.fst ⟨fun _ _ => rfl,fun _ _ => rfl⟩ es x k) v,
    congrFun (transport pair barriers Prod.snd ⟨fun _ _ => rfl,fun _ _ => rfl⟩ es x k) v⟩

open Frontier17 (Info Graph Premises World secure truth extendsInfo)

def permit (g : Graph) (p : Premises) (s : Info) (rounds id : Nat) (z : Cost × Block) :=
  z.2 == .clear && z.1.isSome && secure g p s rounds id

theorem protectedGate (g : Graph) (p : Premises) (s : Info) (w : World) (ext : extendsInfo s w)
    (rounds id : Nat) (z : Cost × Block) (ok : permit g p s rounds id z = true) :
    z.2 = .clear ∧ z.1.isSome = true ∧ truth g p w rounds id = true := by
  simp only [permit,Bool.and_eq_true,beq_iff_eq] at ok
  exact ⟨ok.1.1,ok.1.2,Frontier17.sufficient g p s w ext rounds id ok.2⟩

-- Resolving a previously unknown priority can defeat an earlier result.
def priority (high low : Option Bool) := high.or low

theorem horizon :
    let es : List (Edge 3 Int) := [⟨0,1,5⟩,⟨1,2,-8⟩,⟨0,2,0⟩]
    let x := fun i : Fin 3 => if i = 0 then (some (0:Int),Block.veto) else (none,.clear)
    let z := fun k => (atV (compute pair es x k).1 2).value
    z 1 = (some 0,.veto) ∧ z 2 = (some (-3),.veto) ∧
    priority none (some true) = some true ∧ priority (some false) (some true) = some false := by
  decide +kernel

-- Two cuts recover all three values: a confirmed block, or any blocker
-- including pending evidence. The amount never selects the veto witness.
def flag (pending : Bool) : Block → Bool
  | .clear => false
  | .openCase => pending
  | .veto => true

def reached : Law Bool Int := ⟨fun y _ => y,fun a b => a || b⟩

def marked (pending : Bool) (x : Fin n → Cost × Block) (v : Fin n) : Cost :=
  if flag pending (x v).2 then some 0 else none

private theorem existsCost (es : List (Edge n Int)) (y : Fin n → Cost) (k : Nat) (v : Fin n) :
    (layer tropical es y k v).isSome = true ↔ ∃ c, Walk es y k v c := by
  constructor
  · intro h
    obtain ⟨c,e⟩ := Option.isSome_iff_exists.mp h
    obtain ⟨d,p,_⟩ := (bound es y k v c).mp ⟨c,e,Int.le_refl _⟩
    exact ⟨_,p⟩
  · rintro ⟨c,p⟩
    obtain ⟨d,e,_⟩ := (bound es y k v c).mpr ⟨c,p,Int.le_refl _⟩
    exact Option.isSome_iff_exists.mpr ⟨d,e⟩

theorem allBlockers (es : List (Edge n Int)) (x : Fin n → Cost × Block)
    (k : Nat) (v : Fin n) (pending : Bool) :
    flag pending (atV (compute pair es x k).1 v).value.2 = true ↔
      ∃ c, Walk es (marked pending x) k v c := by
  have f : Preserves barriers reached (flag pending) :=
    ⟨fun _ _ => rfl,by intro u y; cases u <;> cases y <;> cases pending <;> rfl⟩
  have h : Preserves tropical reached Option.isSome :=
    ⟨by intro u _; cases u <;> rfl,by intro u y; cases u <;> cases y <;> rfl⟩
  have eq : Option.isSome ∘ marked pending x = flag pending ∘ (Prod.snd ∘ x) := by
    funext i
    simp only [Function.comp_apply,marked]
    cases flag pending (x i).2 <;> rfl
  rw [(separate es x k v).2,← existsCost,← Function.comp_apply (f := flag pending),
    transport barriers reached _ f,← Function.comp_apply (f := Option.isSome),
    transport tropical reached _ h,eq]

theorem releaseIff (g : Graph) (p : Premises) (s : Info) (rounds id : Nat)
    (es : List (Edge n Int)) (x : Fin n → Cost × Block) (k : Nat) (v : Fin n) :
    permit g p s rounds id (atV (compute pair es x k).1 v).value = true ↔
      (¬∃ c, Walk es (marked true x) k v c) ∧
      (∃ c, Walk es (Prod.fst ∘ x) k v c) ∧ secure g p s rounds id = true := by
  rw [permit,← allBlockers,← existsCost,← (separate es x k v).1]
  cases (atV (compute pair es x k).1 v).value.2 <;> simp [flag]

theorem expensiveAttack :
    let es : List (Edge 3 Int) := [⟨0,2,0⟩,⟨1,2,99⟩]
    let x := fun i : Fin 3 =>
      if i = 0 then (some (0:Int),Block.clear)
      else if i = 1 then (some 0,Block.veto) else (none,.clear)
    let out := (atV (compute pair es x 1).1 2).value
    out = (some 0,.veto) ∧
      permit (fun _ => []) (fun _ => []) (fun _ => none) 1 0 out = false := by
  decide +kernel

-- A concrete controlled message cell. Missing distance uses an explicit
-- mask. The two alert bits survive even when the distance is missing.
structure Hidden where
  seen : Bool
  amount : Int
  pending : Bool
  stop : Bool

def tag (u v : Bool) := if v then Block.veto else if u then .openCase else .clear
def decode (a : Hidden) : Cost × Block :=
  (if a.seen then some a.amount else none,tag a.pending a.stop)

def node : Law Hidden Int :=
  ⟨fun x w => {x with amount := x.amount + w},
   fun x y =>
     let amount := if x.seen then
         if y.seen then x.amount - max 0 (x.amount-y.amount) else x.amount
       else y.amount
     ⟨x.seen || y.seen,amount,x.pending || y.pending,x.stop || y.stop⟩⟩

theorem neurons : Preserves node pair decode := by
  constructor
  · intro x w
    cases x with
    | mk s a p q => cases s <;> rfl
  · intro x y
    apply Prod.ext
    · simp only [node,pair,decode]
      cases hx : x.seen <;> cases hy : y.seen <;> simp [least]
      omega
    · simp only [node,pair,decode]
      cases x.pending <;> cases x.stop <;> cases y.pending <;> cases y.stop <;> rfl

theorem network (es : List (Edge n Int)) (x : Fin n → Hidden) (k : Nat) :
    let z := compute node es x k
    z.2 = k * es.length ∧ ∀ v,
      decode (atV z.1 v).value = (atV (compute pair es (decode ∘ x) k).1 v).value := by
  have h := synchronous node es x k
  refine ⟨h.1,fun v => ?_⟩
  rw [(h.2 v).2,((synchronous pair es (decode ∘ x) k).2 v).2]
  exact congrFun (transport node pair decode neurons es x k) v

end P8Messages
