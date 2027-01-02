import FrozenArithmetic140
namespace FrozenReuse140
open FrozenArithmetic140

def keys (t : Table) := t.map Prod.fst

def uniqueB : Table → Bool
  | [] => true
  | (k,_)::rest => !(decide (k ∈ keys rest)) && uniqueB rest

theorem unique_iff (t : Table) : uniqueB t = true ↔ (keys t).Nodup := by
  induction t with
  | nil => simp [uniqueB,keys]
  | cons x xs ih => cases x; simp [uniqueB,keys,ih]

theorem lookup_source (t : Table) (k : Nat) (v : Value) (h : lookup t k = some v) :
    (k,v) ∈ t := by
  induction t with
  | nil => simp [lookup] at h
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    by_cases eq : a=k
    · simp [lookup,eq] at h
      simp [eq,h]
    · have tail := ih (by simpa [lookup,eq] using h)
      exact List.mem_cons_of_mem _ tail

theorem unique_member_lookup (t : Table) (k : Nat) (v : Value)
    (hu : (keys t).Nodup) (hm : (k,v) ∈ t) : lookup t k = some v := by
  induction t with
  | nil => simp at hm
  | cons x xs ih =>
    rcases x with ⟨a,b⟩
    simp only [keys,List.map_cons,List.nodup_cons] at hu
    rcases List.mem_cons.mp hm with e | e
    · cases e; simp [lookup]
    · have hn : a ≠ k := by
        intro eq
        subst a
        exact hu.1 (List.mem_map.mpr ⟨(k,v),e,rfl⟩)
      simp [lookup,hn,ih hu.2 e]

def compatB (frozen env : Table) : Bool :=
  frozen.all fun x => decide (lookup env x.1 = some x.2)

theorem compat_iff (frozen env : Table) (hu : (keys frozen).Nodup) :
    compatB frozen env = true ↔ Compatible frozen env := by
  simp only [compatB,List.all_eq_true,decide_eq_true_eq,Compatible]
  constructor
  · intro all k v hk
    exact all (k,v) (lookup_source frozen k v hk)
  · intro all x hx
    exact all x.1 x.2 (unique_member_lookup frozen x.1 x.2 hu hx)

structure Graph where
  id : Nat
  version : Nat
  rows : List Row
deriving DecidableEq

structure Cache where
  original : Graph
  frozen : Table
  residual : List Row

def makeCache (g : Graph) (frozen : Table) : Cache :=
  ⟨g,frozen,specialize frozen g.rows⟩

def gate (c : Cache) (g : Graph) (frozen env : Table) : Bool :=
  decide (c.original.id = g.id) && decide (c.original.version = g.version) &&
    decide (c.original.rows = g.rows) && decide (c.frozen = frozen) &&
    uniqueB frozen && uniqueB env && compatB frozen env

def reuse (c : Cache) (g : Graph) (frozen env : Table) : Option (List Row) :=
  if gate c g frozen env then some c.residual else none

def run (c : Cache) (g : Graph) (frozen env : Table) : List Result :=
  match reuse c g frozen env with
  | some r => eval env r
  | none => eval env g.rows

private theorem graph_ext (a b : Graph) (id : a.id = b.id) (ver : a.version = b.version)
    (rs : a.rows = b.rows) : a = b := by cases a; cases b; simp_all

theorem gate_exact (c : Cache) (g : Graph) (frozen env : Table) :
    gate c g frozen env = true ↔ c.original = g ∧ c.frozen = frozen ∧
      (keys frozen).Nodup ∧ (keys env).Nodup ∧ Compatible frozen env := by
  simp [gate,Bool.and_eq_true,and_assoc,unique_iff]
  constructor
  · rintro ⟨a,b,d,e,f,u,v⟩
    have eq : c.original = g := graph_ext c.original g a b d
    exact ⟨eq,e,f,u,(compat_iff frozen env f).mp v⟩
  · rintro ⟨eq,e,f,u,v⟩
    exact ⟨congrArg Graph.id eq,congrArg Graph.version eq,congrArg Graph.rows eq,e,f,u,(compat_iff frozen env f).mpr v⟩

theorem reuse_correct (c : Cache) (g : Graph) (frozen env : Table) (rs : List Row)
    (cacheInvariant : c.residual = specialize c.frozen c.original.rows)
    (h : reuse c g frozen env = some rs) :
    eval env rs = eval env g.rows ∧ rs = specialize frozen g.rows := by
  unfold reuse at h
  split at h
  · rename_i hg
    obtain ⟨eq,e,_,_,hc⟩ := (gate_exact c g frozen env).mp hg
    simp only [Option.some.injEq] at h
    rw [cacheInvariant,eq,e] at h
    exact ⟨h.symm ▸ all_rows_preserved frozen env g.rows hc,h.symm⟩
  · contradiction

theorem run_same_or_fallback (c : Cache) (g : Graph) (frozen env : Table)
    (cacheInvariant : c.residual = specialize c.frozen c.original.rows) :
    run c g frozen env = eval env g.rows := by
  unfold run
  cases h : reuse c g frozen env
  · rfl
  · rename_i r; exact (reuse_correct c g frozen env r cacheInvariant h).1

theorem generated_cache_sound (original current : Graph) (frozen currentFreeze env : Table) :
    run (makeCache original frozen) current currentFreeze env = eval env current.rows :=
  run_same_or_fallback _ _ _ _ rfl

theorem stale_cache_rejected :
    let g : Graph := ⟨1,2,demo⟩
    reuse (makeCache g freeze) g freeze stale = none ∧
    reuse (makeCache g freeze) {g with version := 3} freeze correct = none ∧
    reuse (makeCache g freeze) {g with rows := [.const 4]} freeze correct = none ∧
    reuse (makeCache g freeze) g (freeze++freeze) correct = none ∧
    run (makeCache g freeze) g freeze stale = eval stale demo := by decide

def lookupCells : Table → Nat → Nat
  | [],_ => 0
  | (k,_)::rest,q => 1+if k=q then 0 else lookupCells rest q

theorem lookupCells_bound (t : Table) (k : Nat) : lookupCells t k ≤ t.length := by
  induction t with
  | nil => simp [lookupCells]
  | cons x xs ih => rcases x with ⟨a,b⟩; by_cases h : a=k <;> simp [lookupCells,h] <;> omega

def memberCells (k : Nat) : List Nat → Nat
  | [] => 0
  | q::qs => 1+if k=q then 0 else memberCells k qs

theorem memberCells_bound (k : Nat) (ks : List Nat) : memberCells k ks ≤ ks.length := by
  induction ks with
  | nil => simp [memberCells]
  | cons q qs ih => by_cases h : k=q <;> simp [memberCells,h] <;> omega

def tri : Nat → Nat
  | 0 => 0
  | n+1 => n+tri n

def uniqueCells : Table → Nat
  | [] => 0
  | (k,_)::rest => memberCells k (keys rest) +
    if k ∈ keys rest then 0 else uniqueCells rest

theorem uniqueCells_bound (t : Table) : uniqueCells t ≤ tri t.length := by
  induction t with
  | nil => simp [uniqueCells,tri]
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    have m := memberCells_bound k (keys xs)
    rw [show (keys xs).length = xs.length by simp [keys]] at m
    by_cases e : k ∈ keys xs <;> simp [uniqueCells,tri,e] <;> omega

def compatCells : Table → Table → Nat
  | [],_ => 0
  | (k,v)::rest,env =>
    lookupCells env k + if lookup env k = some v then compatCells rest env else 0

theorem compatCells_bound (frozen env : Table) :
    compatCells frozen env ≤ frozen.length*env.length := by
  induction frozen with
  | nil => simp [compatCells]
  | cons x xs ih =>
    rcases x with ⟨k,v⟩
    have m := lookupCells_bound env k
    by_cases e : lookup env k=some v <;> simp [compatCells,e,Nat.add_mul] <;> omega

def compareCells [DecidableEq α] : List α → List α → Nat
  | [],_ => 0
  | _,[] => 0
  | x::xs,y::ys => 1+if x=y then compareCells xs ys else 0

theorem compareCells_bound [DecidableEq α] (xs ys : List α) :
    compareCells xs ys ≤ xs.length := by
  induction xs generalizing ys with
  | nil => simp [compareCells]
  | cons x xs ih =>
    cases ys with
    | nil => simp [compareCells]
    | cons y ys =>
      have h := ih ys
      by_cases e : x=y <;> simp [compareCells,e] <;> omega

structure ReuseBill where
  header : Nat
  graphRows : Nat
  frozenRows : Nat
  duplicateChecks : Nat
  environmentCells : Nat
deriving DecidableEq

-- Same short-circuit order as gate, charging explicit list-cell comparisons.
def billReuse (c : Cache) (g : Graph) (frozen env : Table) : ReuseBill :=
  if c.original.id ≠ g.id then ⟨1,0,0,0,0⟩
  else if c.original.version ≠ g.version then ⟨2,0,0,0,0⟩
  else
    let gr := compareCells c.original.rows g.rows
    if c.original.rows ≠ g.rows then ⟨2,gr,0,0,0⟩
    else
      let fr := compareCells c.frozen frozen
      if c.frozen ≠ frozen then ⟨2,gr,fr,0,0⟩
      else
        let du := uniqueCells frozen
        if !uniqueB frozen then ⟨2,gr,fr,du,0⟩
        else
          let de := uniqueCells env
          if !uniqueB env then ⟨2,gr,fr,du+de,0⟩
          else ⟨2,gr,fr,du+de,compatCells frozen env⟩

theorem reuse_bill_bounds (c : Cache) (g : Graph) (frozen env : Table) :
    let b := billReuse c g frozen env
    b.header ≤ 2 ∧ b.graphRows ≤ c.original.rows.length ∧
    b.frozenRows ≤ c.frozen.length ∧
    b.duplicateChecks ≤ tri frozen.length+tri env.length ∧
    b.environmentCells ≤ frozen.length*env.length := by
  have gr := compareCells_bound c.original.rows g.rows
  have fr := compareCells_bound c.frozen frozen
  have du := uniqueCells_bound frozen
  have de := uniqueCells_bound env
  have co := compatCells_bound frozen env
  unfold billReuse
  split <;> first | simp | skip
  split <;> first | simp | skip
  split <;> first | (simp; omega) | skip
  split <;> first | (simp; omega) | skip
  split <;> first | (simp; omega) | skip
  split <;> simp <;> omega

end FrozenReuse140
