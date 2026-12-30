import Batch

namespace Shared
open Gate Gate.Expr
variable {I J : Type}

-- The two endpoints read one source pin. No lookup table or substitution.
def pin (x : I → Int) (b : Bool) (p : Heads.Pin I) : Expr :=
  let r := lit (x p.addr)
  let d := lit ((p.stride:Int)+1)
  if b then r else bin .mul d (bin .round d r)

theorem port (m : Nat) (x : I → Int) (h : Heads.envelope m x)
    (b : Bool) (p : Heads.Pin I) :
    value (pin x b p) = Teacher.eval true x (Heads.port m b p) := by
  cases b with
  | true => rfl
  | false => exact (Heads.pinValue p m x h).2.symm

def inner (x : I → Int) (b : Bool) (s : J → Int) (k : J → Heads.Pin I) : List J → Expr
  | [] => lit 0
  | j::js => bin .add (bin .mul (lit (s j)) (pin x b (k j))) (inner x b s k js)

theorem innerEq (m : Nat) (x : I → Int) (h : Heads.envelope m x)
    (b : Bool) (s : J → Int) (k : J → Heads.Pin I) (js : List J) :
    value (inner x b s k js) = Delta.dot js s (fun j => Teacher.eval true x (Heads.port m b (k j))) := by
  induction js with
  | nil => rfl
  | cons j js ih => simp only [inner,value,plain,Delta.dot,port m x h,ih]

theorem innerSize (x : I → Int) (b : Bool) (s : J → Int) (k : J → Heads.Pin I) (js : List J) :
    size (inner x b s k js) ≤ 1+js.length*8 := by
  induction js with
  | nil => simp [inner,size]
  | cons j js ih =>
    cases b <;> simp [inner,pin,size] at ih ⊢ <;> omega

variable (g : Heads.Head I J) (c : J) (x : I → Int) (b : Bool)

-- The old dot is a materialized shared register, not a macro.
def row (t : Heads.Token I J) (s : J → Int) (dot : Int) (j : J) : Expr :=
  let k := pin x b (t.key j)
  let B := pin x b t.write
  let A := pin x b t.decay
  let V := pin x b (t.value c)
  let D := bin .mul (bin .mul (lit g.H) (lit g.U)) (lit g.U)
  let u := bin .sub (bin .mul D (lit (s j))) (bin .mul (bin .mul B (lit dot)) k)
  let v := bin .mul (bin .mul (bin .mul (bin .mul (lit g.T) B) (lit g.U)) k) V
  bin .round (bin .mul (lit g.T) D) (bin .add (bin .mul A u) v)

theorem rowSize (t : Heads.Token I J) (s : J → Int) (d : Int) (i : J) :
    size (row g c x b t s d i) ≤ 64 := by
  cases b <;> simp [row,pin,size]

def phase (m : Nat) (t : Heads.Token I J) :=
  Kernel.tick (Heads.tape m g c) x (Heads.event m c t)

theorem rowEq (m : Nat) (h : Heads.envelope m x) (t : Heads.Token I J) (s : J → Int) (j : J) :
    value (row g c x b t s (value (inner x b s t.key g.sites)) j) =
      Delta.update g.sites (phase g c x m t) b s j := by
  rw [innerEq m x h]
  simp only [row,value,plain,port m x h]
  rfl

variable [DecidableEq J]

def tick (w : Nat) (s : Batch.Vec J) (t : Heads.Token I J) : Option (Batch.Vec J × Nat) := do
  let d ← run w (inner x b (Batch.get s) t.key g.sites)
  let v ← Batch.write w (row g c x b t (Batch.get s) d.1) g.sites
  pure (v.1,d.2+v.2)

def tickCap (n : Nat) := 1+72*n

theorem tickEq (m w : Nat) (h : Heads.envelope m x) (t : Heads.Token I J)
    (s : Batch.Vec J) {p : Batch.Vec J × Nat} (ok : tick g c x b w s t = some p) :
    p.1 = Batch.freeze g.sites (Delta.update g.sites (phase g c x m t) b (Batch.get s)) ∧
    p.2 ≤ tickCap g.sites.length := by
  cases hd : run w (inner x b (Batch.get s) t.key g.sites) with
  | none => simp [tick,hd] at ok
  | some d =>
    cases hv : Batch.write w (row g c x b t (Batch.get s) d.1) g.sites with
    | none => simp [tick,hd,hv] at ok
    | some v =>
      have hp : (v.1,d.2+v.2) = p := by simpa [tick,hd,hv] using ok
      subst p
      have eq := (measured _ _ hd).1
      have bound := (Batch.bound _ _ _ hv 64 (rowSize g c x b t _ _)).2
      constructor
      · change v.1 = _
        rw [(Batch.parallel _ _ _ hv).1,eq]
        exact congrArg (Batch.freeze g.sites) (funext (rowEq g c x b m h t _))
      · have a := innerSize x b (Batch.get s) t.key g.sites
        change d.2+v.2 ≤ 1+72*g.sites.length
        rw [eq]
        omega

def steps (w : Nat) : List (Heads.Token I J) → Batch.Vec J → Option (Batch.Vec J × Nat)
  | [], s => some (s,0)
  | t::ts, s => do
    let u ← tick g c x b w s t
    let v ← steps w ts u.1
    pure (v.1,u.2+v.2)

theorem across (m w : Nat) (h : Heads.envelope m x) (all : ∀ j, j ∈ g.sites)
    (ts : List (Heads.Token I J)) (s : Batch.Vec J) {p : Batch.Vec J × Nat}
    (ok : steps g c x b w ts s = some p) :
    Batch.get p.1 = Delta.scan g.sites b (ts.map (phase g c x m)) (Batch.get s) ∧
    p.2 ≤ ts.length*tickCap g.sites.length := by
  induction ts generalizing s p with
  | nil =>
    have hp : (s,0) = p := Option.some.inj ok
    subst p
    exact ⟨rfl,Nat.zero_le _⟩
  | cons t ts ih =>
    cases hu : tick g c x b w s t with
    | none => simp [steps,hu] at ok
    | some u =>
      cases hv : steps g c x b w ts u.1 with
      | none => simp [steps,hu,hv] at ok
      | some v =>
        have hp : (v.1,u.2+v.2) = p := by simpa [steps,hu,hv] using ok
        subst p
        obtain ⟨eq,n⟩ := tickEq g c x b m w h t s hu
        obtain ⟨r,k⟩ := ih u.1 hv
        have a : Batch.get u.1 = Delta.update g.sites (phase g c x m t) b (Batch.get s) := by
          rw [eq]
          exact funext (fun j => Batch.index _ _ _ (all j))
        rw [a] at r
        refine ⟨r,?_⟩
        change u.2+v.2 ≤ _
        rw [List.length_cons,Nat.succ_mul,Nat.add_comm]
        exact Nat.add_le_add k n

def query (s : Batch.Vec J) :=
  bin .round (lit g.den) (bin .add (inner x b (Batch.get s) g.query g.sites) (lit 0))

def execute (w : Nat) : Option (Int × Nat) := do
  let p ← steps g c x b w g.tokens (Batch.freeze g.sites (fun _ => 0))
  let r ← run w (query g x b p.1)
  pure (r.1,p.2+r.2)

def cap (n tokens : Nat) := tokens*tickCap n + (5+n*8)

theorem same (m w : Nat) (h : Heads.envelope m x) (all : ∀ j, j ∈ g.sites)
    {p : Int × Nat} (ok : execute g c x b w = some p) :
    p.1 = Delta.response (Kernel.run (Heads.tape m g c) x) b ∧
    p.2 ≤ cap g.sites.length g.tokens.length := by
  cases hv : steps g c x b w g.tokens (Batch.freeze g.sites (fun _ => 0)) with
  | none => simp [execute,hv] at ok
  | some v =>
    cases hr : run w (query g x b v.1) with
    | none => simp [execute,hv,hr] at ok
    | some r =>
      have hp : (r.1,v.2+r.2) = p := by simpa [execute,hv,hr] using ok
      subst p
      obtain ⟨eq,work⟩ := across g c x b m w h all g.tokens _ hv
      have zero : Batch.get (Batch.freeze g.sites (fun _ => (0:Int))) = (fun _ => 0) :=
        funext (fun j => Batch.index _ _ _ (all j))
      rw [zero] at eq
      have e := (measured _ _ hr).1
      constructor
      · change r.1 = _
        rw [e]
        simp only [query,value,plain,innerEq m x h,eq,Delta.response,Kernel.run,Delta.raw,
          Heads.tape,List.map_map]
        rfl
      · change v.2+r.2 ≤ _
        rw [e]
        have sizeQ := innerSize x b (Batch.get v.1) g.query g.sites
        simp only [query,size,cap]
        omega

end Shared
