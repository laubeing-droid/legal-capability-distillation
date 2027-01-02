import Std

namespace TableFactorLifting

/-! A Boolean DAG is supplied in topological order. There is one identity per
parent node, not per input port. The key of each local table uses distinct
parent identities; ordered ports are reconstructed from that key. -/

structure Row where
  parents : List Nat
  op : List Bool → Bool

def distinct : List Nat → List Nat
  | [] => []
  | p :: ps =>
    if p ∈ distinct ps then distinct ps else p :: distinct ps

theorem distinct_mem (x : Nat) (ps : List Nat) : x ∈ distinct ps ↔ x ∈ ps := by
  induction ps generalizing x with
  | nil => simp [distinct]
  | cons p ps ih =>
    by_cases hp : p ∈ distinct ps
    · rw [distinct, if_pos hp, ih, List.mem_cons]
      constructor
      · exact Or.inr
      · intro h
        rcases h with he | hx
        · subst x
          exact (ih p).mp hp
        · exact hx
    · simp [distinct, hp, ih]

theorem distinct_nodup (ps : List Nat) : (distinct ps).Nodup := by
  induction ps with
  | nil => simp [distinct]
  | cons p ps ih =>
    by_cases hp : p ∈ distinct ps
    · simpa [distinct, hp] using ih
    · simpa [distinct, hp, List.nodup_cons] using ih

/-- Complete finite Boolean enumeration, with a distinct bit per identity. -/
def bits : Nat → List (List Bool)
  | 0 => [[]]
  | n + 1 => (bits n).map (fun vs => true :: vs) ++ (bits n).map (fun vs => false :: vs)

theorem bits_zero : bits 0 = [[]] := rfl

theorem bits_succ (n : Nat) :
    bits (n+1) = (bits n).map (fun vs => true :: vs) ++ (bits n).map (fun vs => false :: vs) := rfl

theorem bits_length (n : Nat) : (bits n).length = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [bits_succ, List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ]
    omega

theorem bits_complete (n : Nat) (vs : List Bool) (hlen : vs.length = n) : vs ∈ bits n := by
  induction n generalizing vs with
  | zero =>
    cases vs with
    | nil => simp [bits]
    | cons b bs => simp at hlen
  | succ n ih =>
    cases vs with
    | nil => simp at hlen
    | cons b bs =>
      have hbs : bs.length = n := by simpa using hlen
      rw [bits_succ, List.mem_append]
      cases b with
      | true => exact Or.inl (List.mem_map.mpr ⟨bs, ih bs hbs, rfl⟩)
      | false => exact Or.inr (List.mem_map.mpr ⟨bs, ih bs hbs, rfl⟩)

theorem bits_sound (n : Nat) (vs : List Bool) (h : vs ∈ bits n) : vs.length = n := by
  induction n generalizing vs with
  | zero =>
    simp [bits] at h
    subst vs
    rfl
  | succ n ih =>
    rw [bits_succ, List.mem_append] at h
    rcases h with h | h
    · obtain ⟨bs, hb, rfl⟩ := List.mem_map.mp h
      simp [ih bs hb]
    · obtain ⟨bs, hb, rfl⟩ := List.mem_map.mp h
      simp [ih bs hb]

theorem bits_cons_nodup (b : Bool) (vs : List (List Bool)) (h : vs.Nodup) :
    (vs.map (fun v => b :: v)).Nodup := by
  induction vs with
  | nil => simp
  | cons v vs ih =>
    rw [List.nodup_cons] at h
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, ih h.2⟩
    intro hm
    obtain ⟨u, hu, heq⟩ := List.mem_map.mp hm
    have he : u = v := (List.cons.inj heq).2
    exact h.1 (he ▸ hu)

theorem bits_nodup (n : Nat) : (bits n).Nodup := by
  induction n with
  | zero => simp [bits]
  | succ n ih =>
    rw [bits_succ, List.nodup_append]
    refine ⟨bits_cons_nodup true _ ih, bits_cons_nodup false _ ih, ?_⟩
    intro a ha b hb
    obtain ⟨va, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨vb, _, rfl⟩ := List.mem_map.mp hb
    intro heq
    cases heq

/-- Decode one fixed identity-keyed bit vector. Missing identities get false;
    the table's domain ensures no actual parent uses the fallback. -/
def decode : List Nat → List Bool → Nat → Bool
  | p :: ps, b :: bs, x => if p = x then b else decode ps bs x
  | _, _, _ => false

def orderedPorts (parents ids : List Nat) (bs : List Bool) : List Bool :=
  parents.map (decode ids bs)

/-- Decoding a canonical bit vector recovers each listed identity's value. -/
theorem decode_mapped (ps : List Nat) (env : Nat → Bool) (x : Nat)
    (hx : x ∈ ps) : decode ps (ps.map env) x = env x := by
  induction ps with
  | nil => simp at hx
  | cons p ps ih =>
    rcases List.mem_cons.mp hx with h | h
    · subst x
      simp [decode]
    · by_cases hp : p = x
      · subst p
        simp [decode]
      · simpa [decode, hp] using ih h

theorem orderedPorts_agree (parents : List Nat) (env : Nat → Bool) :
    orderedPorts parents (distinct parents) ((distinct parents).map env) = parents.map env := by
  unfold orderedPorts
  apply List.map_congr_left
  intro p hp
  exact decode_mapped _ env p ((distinct_mem p parents).mpr hp)

/-- Local allowed table. Each row stores both the unique-parent assignment,
    in its fixed distinct order, and the actual Boolean gate output. -/
def localTable (r : Row) : List (List Bool × Bool) :=
  (bits (distinct r.parents).length).map fun bs =>
    (bs, r.op (orderedPorts r.parents (distinct r.parents) bs))

theorem localTable_length (r : Row) : (localTable r).length = 2 ^ (distinct r.parents).length := by
  rw [localTable, List.length_map, bits_length]

theorem localTable_keys (r : Row) :
    (localTable r).map Prod.fst = bits (distinct r.parents).length := by
  simp [localTable, List.map_map, Function.comp_def]

theorem localTable_unique_keys (r : Row) : ((localTable r).map Prod.fst).Nodup := by
  rw [localTable_keys]
  exact bits_nodup _

theorem localTable_empty (f : List Bool → Bool) :
    localTable ⟨[], f⟩ = [([], f [])] := rfl

theorem localTable_mem_iff (r : Row) (env : Nat → Bool) (w : Bool) :
    ((distinct r.parents).map env, w) ∈ localTable r ↔ w = r.op (r.parents.map env) := by
  have hp := orderedPorts_agree r.parents env
  unfold localTable
  constructor
  · intro h
    obtain ⟨bs, _, heq⟩ := List.mem_map.mp h
    have hfst := congrArg Prod.fst heq
    change bs = (distinct r.parents).map env at hfst
    subst bs
    have hs := congrArg Prod.snd heq
    change r.op (orderedPorts r.parents (distinct r.parents) ((distinct r.parents).map env)) = w at hs
    rw [hp] at hs
    exact hs.symm
  · intro h
    refine List.mem_map.mpr ⟨(distinct r.parents).map env, ?_, ?_⟩
    · apply bits_complete
      simp
    · rw [hp, h]

theorem map_getD_port (ps : List Nat) (env : Nat → Bool) (i : Nat)
    (hi : i < ps.length) : (ps.map env).getD i false = env (ps.getD i 0) := by
  induction ps generalizing i with
  | nil => simp at hi
  | cons p ps ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.map_cons, List.getD_cons_succ]
      apply ih
      simpa using hi

/-- Exact preservation of input port order and identities, not set order. -/
theorem ordered_port (parents ids : List Nat) (vs : List Bool) (i : Nat)
    (hi : i < parents.length) :
    (orderedPorts parents ids vs).getD i false = decode ids vs (parents.getD i 0) := by
  exact map_getD_port parents _ i hi

theorem repeated_ports_equal (parents ids : List Nat) (vs : List Bool)
    (i j : Nat) (hi : i < parents.length) (hj : j < parents.length)
    (h : parents.getD i 0 = parents.getD j 0) :
    (orderedPorts parents ids vs).getD i false = (orderedPorts parents ids vs).getD j false := by
  rw [ordered_port parents ids vs i hi, ordered_port parents ids vs j hj, h]

/-! Given topology, all parent reads of a row are to the pre, regardless
of how the remaining assignment is proposed. -/
def TopologicalFrom : Nat → List Row → Prop
  | _, [] => True
  | i, r :: rs => (∀ p ∈ r.parents, p < i) ∧ TopologicalFrom (i+1) rs

def val (vs : List Bool) (i : Nat) : Bool := vs.getD i false

theorem val_prefix (pre tail : List Bool) (i : Nat) (hi : i < pre.length) :
    val (pre ++ tail) i = val pre i := by
  unfold val
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left hi]

theorem val_at_boundary (pre : List Bool) (b : Bool) (tail : List Bool) :
    val (pre ++ b :: tail) pre.length = b := by
  unfold val
  rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_refl _)]
  simp

theorem past_ports_prefix (r : Row) (pre tail : List Bool)
    (h : ∀ p ∈ r.parents, p < pre.length) :
    r.parents.map (val (pre ++ tail)) = r.parents.map (val pre) := by
  apply List.map_congr_left
  intro p hp
  exact val_prefix pre tail p (h p hp)

def forwardBit (r : Row) (pre : List Bool) : Bool :=
  r.op (r.parents.map (val pre))

/-- Direct topological forward evaluation, appending one node value at a time. -/
def forwardFrom (pre : List Bool) : List Row → List Bool
  | [] => []
  | r :: rs =>
    let b := forwardBit r pre
    b :: forwardFrom (pre ++ [b]) rs

def forward (rows : List Row) : List Bool := forwardFrom [] rows

theorem forwardFrom_length (rows : List Row) (pre : List Bool) :
    (forwardFrom pre rows).length = rows.length := by
  induction rows generalizing pre with
  | nil => rfl
  | cons r rs ih => simp [forwardFrom, ih]

def RowsSatisfiedFrom (env : Nat → Bool) : Nat → List Row → Prop
  | _, [] => True
  | i, r :: rs =>
    (((distinct r.parents).map env, env i) ∈ localTable r) ∧ RowsSatisfiedFrom env (i+1) rs

/-- A complete assignment uses exactly one bit per node; each local table
is tested against the same whole assignment. -/
def Satisfies (rows : List Row) (assignment : List Bool) : Prop :=
  assignment.length = rows.length ∧ RowsSatisfiedFrom (val assignment) 0 rows

/-- Satisfiability of every suffix row is equivalent to direct forward evaluation
given the same earlier pre, with every table evaluated on one full assignment. -/
theorem suffix_iff_forward (rows : List Row) (pre proposed : List Bool)
    (hTopo : TopologicalFrom pre.length rows) (hLen : proposed.length = rows.length) :
    RowsSatisfiedFrom (val (pre ++ proposed)) pre.length rows ↔
      proposed = forwardFrom pre rows := by
  induction rows generalizing pre proposed with
  | nil =>
    cases proposed with
    | nil => simp [RowsSatisfiedFrom, forwardFrom]
    | cons b bs => simp at hLen
  | cons r rs ih =>
    cases proposed with
    | nil => simp at hLen
    | cons b bs =>
      have hParent : ∀ p ∈ r.parents, p < pre.length := hTopo.1
      have hTopTail : TopologicalFrom (pre ++ [b]).length rs := by
        simpa using hTopo.2
      have hLenTail : bs.length = rs.length := by simpa using hLen
      have hTail := ih (pre ++ [b]) bs hTopTail hLenTail
      have hTail' :
          RowsSatisfiedFrom (val (pre ++ b :: bs)) (pre.length+1) rs ↔
            bs = forwardFrom (pre ++ [b]) rs := by
        simpa only [List.length_append, List.length_singleton, List.append_assoc,
          List.singleton_append] using hTail
      change (((distinct r.parents).map (val (pre ++ b :: bs)),
          val (pre ++ b :: bs) pre.length) ∈ localTable r) ∧
          RowsSatisfiedFrom (val (pre ++ b :: bs)) (pre.length+1) rs ↔
          b :: bs = forwardBit r pre :: forwardFrom (pre ++ [forwardBit r pre]) rs
      rw [localTable_mem_iff, val_at_boundary, past_ports_prefix r pre (b :: bs) hParent, hTail']
      change b = forwardBit r pre ∧ bs = forwardFrom (pre ++ [b]) rs ↔
        b :: bs = forwardBit r pre :: forwardFrom (pre ++ [forwardBit r pre]) rs
      rw [List.cons.injEq]
      constructor
      · rintro ⟨hb, hs⟩
        subst b
        exact ⟨rfl, hs⟩
      · rintro ⟨hb, hs⟩
        subst b
        exact ⟨rfl, hs⟩

theorem satisfies_iff_forward (rows : List Row) (assignment : List Bool)
    (hTopo : TopologicalFrom 0 rows) : Satisfies rows assignment ↔ assignment = forward rows := by
  constructor
  · rintro ⟨hlen, hsat⟩
    exact (suffix_iff_forward rows [] assignment hTopo hlen).mp hsat
  · intro h
    subst assignment
    have hlen : (forward rows).length = rows.length := forwardFrom_length rows []
    exact ⟨hlen, (suffix_iff_forward rows [] (forward rows) hTopo hlen).mpr rfl⟩

/-- Concrete repeated-parent example: XOR-like gate fed twice from node 0. -/
def duplicateExample : Row :=
  ⟨[0, 0], fun ps => ps.getD 0 false != ps.getD 1 false⟩

theorem duplicateExample_keys : distinct duplicateExample.parents = [0] := by decide

theorem duplicateExample_table : localTable duplicateExample = [([true], false), ([false], false)] := by decide

theorem illegal_split_ports (vs : List Bool) :
    orderedPorts duplicateExample.parents (distinct duplicateExample.parents) vs ≠ [true, false] := by
  intro h
  have he := repeated_ports_equal duplicateExample.parents (distinct duplicateExample.parents)
    vs 0 1 (by decide) (by decide) (by decide)
  rw [h] at he
  simp at he

theorem independent_ports_wrong :
    duplicateExample.op [true, false] = true ∧
      ∀ bs : List Bool, (bs, true) ∉ localTable duplicateExample := by
  constructor
  · decide
  · intro bs
    rw [duplicateExample_table]
    simp

/-- A two-node DAG includes a function on the empty parent list and verifies
the same duplicate-port behavior end to end. -/
def exampleRows : List Row := [⟨[], fun _ => true⟩, duplicateExample]

theorem example_topology : TopologicalFrom 0 exampleRows := by
  change (∀ p ∈ ([] : List Nat), p < 0) ∧ (∀ p ∈ [0, 0], p < 1) ∧ True
  simp

theorem example_forward : forward exampleRows = [true, false] := by decide

theorem example_unique (vs : List Bool) :
    Satisfies exampleRows vs ↔ vs = [true,false] := by
  rw [satisfies_iff_forward exampleRows vs example_topology, example_forward]

end TableFactorLifting
