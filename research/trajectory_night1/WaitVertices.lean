import Std

namespace WaitVertices

inductive Bypass where
  | allow
  | deny
  | unknown

inductive GuardStatus where
  | satisfied
  | denied
  | undecided

structure State where
  perms : List Nat
  occupied : List Nat
  clock : Nat

structure Guard where
  perms : List Nat
  mutex : List Nat
  earliest : Nat
  bypass : Bypass

structure Edge where
  target : Nat
  guard : Guard

structure Node where
  terminal : Bool
  waitable : Bool
  state : State
  edges : List Edge

structure Graph where
  entry : Nat
  nodes : List Node

def memNat (x : Nat) : List Nat → Bool
  | [] => false
  | y :: ys => if x = y then true else memNat x ys

theorem memNat_true_iff (x : Nat) (xs : List Nat) :
    memNat x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil =>
      simp [memNat]
  | cons y ys ih =>
      by_cases hxy : x = y
      · simp [memNat, hxy]
      · simp [memNat, hxy, ih]

theorem memNat_false_iff (x : Nat) (xs : List Nat) :
    memNat x xs = false ↔ x ∉ xs := by
  constructor
  · intro h hmem
    have ht := (memNat_true_iff x xs).2 hmem
    rw [h] at ht
    cases ht
  · intro hnot
    cases hval : memNat x xs with
    | false => rfl
    | true =>
        exact False.elim (hnot ((memNat_true_iff x xs).1 hval))

def allNat (xs : List Nat) (ys : List Nat) : Bool :=
  match xs with
  | [] => true
  | x :: rest => if memNat x ys then allNat rest ys else false

def noneNat (xs : List Nat) (ys : List Nat) : Bool :=
  match xs with
  | [] => true
  | x :: rest => if memNat x ys then false else noneNat rest ys

def leNat (a b : Nat) : Bool := decide (a ≤ b)

def guardLen (g : Guard) : Nat :=
  g.perms.length + g.mutex.length + 2

def guardLenSum : List Edge → Nat
  | [] => 0
  | e :: rest => guardLen e.guard + guardLenSum rest

def guardBaseOk (s : State) (g : Guard) : Bool :=
  allNat g.perms s.perms && noneNat g.mutex s.occupied && leNat g.earliest s.clock

def guardEval (s : State) (g : Guard) : GuardStatus :=
  match g.bypass with
  | Bypass.allow => GuardStatus.satisfied
  | Bypass.unknown => GuardStatus.undecided
  | Bypass.deny =>
      match guardBaseOk s g with
      | true => GuardStatus.satisfied
      | false => GuardStatus.denied

structure EdgeScan where
  enabled : List Nat
  undecided : Bool
  guardWork : Nat

def scanEdges (s : State) : List Edge → EdgeScan
  | [] => { enabled := [], undecided := false, guardWork := 0 }
  | e :: es =>
      let r := scanEdges s es
      match guardEval s e.guard with
      | GuardStatus.satisfied =>
          { enabled := e.target :: r.enabled,
            undecided := r.undecided,
            guardWork := guardLen e.guard + r.guardWork }
      | GuardStatus.denied =>
          { enabled := r.enabled,
            undecided := r.undecided,
            guardWork := guardLen e.guard + r.guardWork }
      | GuardStatus.undecided =>
          { enabled := r.enabled,
            undecided := true,
            guardWork := guardLen e.guard + r.guardWork }

def emptyScan : EdgeScan :=
  { enabled := [], undecided := false, guardWork := 0 }

def scanForNode (n : Node) : EdgeScan :=
  match n.terminal with
  | true => emptyScan
  | false => scanEdges n.state n.edges

theorem scan_enabled_iff (s : State) (es : List Edge) (t : Nat) :
    t ∈ (scanEdges s es).enabled ↔
      ∃ e, e ∈ es ∧ guardEval s e.guard = GuardStatus.satisfied ∧ t = e.target := by
  induction es with
  | nil => simp [scanEdges]
  | cons e rest ih =>
      cases hval : guardEval s e.guard with
      | satisfied => simp [scanEdges, hval, ih]
      | denied => simp [scanEdges, hval, ih]
      | undecided => simp [scanEdges, hval, ih]

theorem scan_undecided_true_iff (s : State) (es : List Edge) :
    (scanEdges s es).undecided = true ↔
      ∃ e, e ∈ es ∧ guardEval s e.guard = GuardStatus.undecided := by
  induction es with
  | nil => simp [scanEdges]
  | cons e rest ih =>
      cases hval : guardEval s e.guard with
      | satisfied => simp [scanEdges, hval, ih]
      | denied => simp [scanEdges, hval, ih]
      | undecided => simp [scanEdges, hval]

theorem scan_enabled_mem_of_satisfied {s : State} {es : List Edge} {e : Edge}
    (he : e ∈ es) (hev : guardEval s e.guard = GuardStatus.satisfied) :
    e.target ∈ (scanEdges s es).enabled :=
  (scan_enabled_iff s es e.target).2 ⟨e, he, hev, rfl⟩

theorem scan_guardWork_eq (s : State) (es : List Edge) :
    (scanEdges s es).guardWork = guardLenSum es := by
  induction es with
  | nil => rfl
  | cons e rest ih =>
      cases hval : guardEval s e.guard with
      | satisfied => simp [scanEdges, hval, guardLenSum, ih]
      | denied => simp [scanEdges, hval, guardLenSum, ih]
      | undecided => simp [scanEdges, hval, guardLenSum, ih]

def lookupNode (v : Nat) (nodes : List Node) : Option Node :=
  match nodes with
  | [] => none
  | n :: ns => if v = 0 then some n else lookupNode (v - 1) ns

theorem lookup_some_lt_length (v : Nat) (nodes : List Node) (n : Node)
    (h : lookupNode v nodes = some n) : v < nodes.length := by
  induction nodes generalizing v with
  | nil => simp [lookupNode] at h
  | cons a as ih =>
      cases v with
      | zero => simp
      | succ k =>
          simp [lookupNode] at h
          have hk : k < as.length := ih k h
          simp only [List.length_cons]
          omega

theorem lookup_some_of_lt_length (v : Nat) (nodes : List Node)
    (h : v < nodes.length) : ∃ n, lookupNode v nodes = some n := by
  induction v generalizing nodes with
  | zero =>
      cases nodes with
      | nil => simp at h
      | cons a as => exact ⟨a, by simp [lookupNode]⟩
  | succ k ih =>
      cases nodes with
      | nil => simp at h
      | cons a as =>
          have hk : k < as.length := by
            simp only [List.length_cons] at h
            omega
          rcases ih as hk with ⟨n, hn⟩
          refine ⟨n, ?_⟩
          simp [lookupNode, hn]

theorem lookup_some_same {nodes : List Node} {v : Nat} {n m : Node}
    (h1 : lookupNode v nodes = some n) (h2 : lookupNode v nodes = some m) :
    n = m := by
  rw [h1] at h2
  cases h2
  rfl

def nilList : List Nat → Bool
  | [] => true
  | _ :: _ => false

theorem nilList_eq_true_iff (xs : List Nat) :
    nilList xs = true ↔ xs = [] := by
  cases xs with
  | nil => simp [nilList]
  | cons x rest => simp [nilList]

def NoDupNat : List Nat → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ NoDupNat xs

def AllLt (bound : Nat) (xs : List Nat) : Prop :=
  ∀ x, x ∈ xs → x < bound

def removeOne (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if x = y then ys else y :: removeOne x ys

theorem removeOne_mem (x : Nat) :
    ∀ (xs : List Nat) (z : Nat), z ∈ removeOne x xs → z ∈ xs := by
  intro xs
  induction xs with
  | nil =>
      intro z hz
      simp [removeOne] at hz
  | cons y ys ih =>
      intro z hz
      simp only [removeOne] at hz
      by_cases hxy : x = y
      · simp only [if_pos hxy] at hz
        exact List.mem_cons.mpr (Or.inr hz)
      · simp only [if_neg hxy] at hz
        rcases List.mem_cons.mp hz with hzy | hzys
        · exact List.mem_cons.mpr (Or.inl hzy)
        · exact List.mem_cons.mpr (Or.inr (ih z hzys))

theorem removeOne_length_add_one (x : Nat) :
    ∀ (xs : List Nat), x ∈ xs → (removeOne x xs).length + 1 = xs.length := by
  intro xs
  induction xs with
  | nil =>
      intro hx
      simp at hx
  | cons y ys ih =>
      intro hx
      simp only [removeOne]
      by_cases hxy : x = y
      · simp only [if_pos hxy, List.length_cons]
      · simp only [if_neg hxy, List.length_cons]
        have hxys : x ∈ ys := by
          rcases List.mem_cons.mp hx with hxy' | hxys
          · exact False.elim (hxy hxy')
          · exact hxys
        have hih := ih hxys
        omega

theorem removeOne_nodup (x : Nat) :
    ∀ (xs : List Nat), NoDupNat xs → NoDupNat (removeOne x xs) := by
  intro xs
  induction xs with
  | nil => simp [removeOne]
  | cons y ys ih =>
      intro hnd
      have hyNot : y ∉ ys := hnd.1
      have hysNodup : NoDupNat ys := hnd.2
      simp only [removeOne]
      by_cases hxy : x = y
      · simp only [if_pos hxy]
        exact hysNodup
      · simp only [if_neg hxy]
        have hremNodup : NoDupNat (removeOne x ys) := ih hysNodup
        have hyNotRem : y ∉ removeOne x ys := by
          intro hyrem
          exact hyNot (removeOne_mem x ys y hyrem)
        exact ⟨hyNotRem, hremNodup⟩

theorem removeOne_not_mem_self (x : Nat) :
    ∀ (xs : List Nat), NoDupNat xs → x ∉ removeOne x xs := by
  intro xs
  induction xs with
  | nil =>
      intro hnd hx
      simp [removeOne] at hx
  | cons y ys ih =>
      intro hnd hx
      have hyNot : y ∉ ys := hnd.1
      have hysNodup : NoDupNat ys := hnd.2
      simp only [removeOne] at hx
      by_cases hxy : x = y
      · simp only [if_pos hxy] at hx
        apply hyNot
        rw [hxy] at hx
        exact hx
      · simp only [if_neg hxy] at hx
        rcases List.mem_cons.mp hx with hxy' | hxrem
        · exact hxy hxy'
        · exact ih hysNodup hxrem

theorem removeOne_allLt (bound x : Nat) :
    ∀ (xs : List Nat), AllLt bound xs → AllLt bound (removeOne x xs) := by
  intro xs h z hz
  exact h z (removeOne_mem x xs z hz)

theorem allLt_of_succ_not_mem (N : Nat) :
    ∀ (xs : List Nat), AllLt (N + 1) xs → N ∉ xs → AllLt N xs := by
  intro xs hlt hnot z hz
  have hzlt : z < N + 1 := hlt z hz
  have hzne : z ≠ N := by
    intro hzN
    apply hnot
    rw [hzN] at hz
    exact hz
  omega

theorem nodup_length_le_of_allLt :
    ∀ (N : Nat) (xs : List Nat),
      NoDupNat xs → AllLt N xs → xs.length ≤ N := by
  intro N
  induction N with
  | zero =>
      intro xs hnd hlt
      cases xs with
      | nil => simp
      | cons x rest =>
          have hx : x < 0 := hlt x (List.mem_cons.mpr (Or.inl rfl))
          omega
  | succ N ih =>
      intro xs hnd hlt
      by_cases hmem : N ∈ xs
      · have hlen := removeOne_length_add_one N xs hmem
        have hnd' := removeOne_nodup N xs hnd
        have hlt' : AllLt N (removeOne N xs) := by
            intro z hz
            have hzxs : z ∈ xs := removeOne_mem N xs z hz
            have hzlt : z < N + 1 := hlt z hzxs
            have hzN : z ≠ N := by
                intro hzeq
                apply removeOne_not_mem_self N xs hnd
                rw [hzeq] at hz
                exact hz
            omega
        have hle := ih (removeOne N xs) hnd' hlt'
        omega
      · have hltN := allLt_of_succ_not_mem N xs hlt hmem
        have hle := ih xs hnd hltN
        omega

theorem nil_of_length_zero {α : Type} : ∀ (xs : List α), xs.length = 0 → xs = [] := by
  intro xs h
  cases xs with
  | nil => rfl
  | cons a rest => simp at h

structure Cost where
  vertices : Nat
  edges : Nat
  guards : Nat

def zeroCost : Cost :=
  { vertices := 0, edges := 0, guards := 0 }

def missingCost : Cost :=
  { vertices := 1, edges := 0, guards := 0 }

def addCost (a b : Cost) : Cost :=
  { vertices := a.vertices + b.vertices,
    edges := a.edges + b.edges,
    guards := a.guards + b.guards }

theorem addCost_comm (a b : Cost) : addCost a b = addCost b a := by
  cases a
  cases b
  simp [addCost, Nat.add_comm]

def nodeCost (n : Node) : Cost :=
  match n.terminal with
  | true => { vertices := 1, edges := 0, guards := 0 }
  | false => { vertices := 1, edges := n.edges.length, guards := guardLenSum n.edges }

theorem nodeCost_vertices (n : Node) : (nodeCost n).vertices = 1 := by
  cases h : n.terminal with
  | true => simp [nodeCost, h]
  | false => simp [nodeCost, h]

def costOfList (g : Graph) : List Nat → Cost
  | [] => zeroCost
  | v :: vs =>
      match lookupNode v g.nodes with
      | none => addCost missingCost (costOfList g vs)
      | some n => addCost (nodeCost n) (costOfList g vs)

theorem costOfList_cons_some (g : Graph) (v : Nat) (vs : List Nat) (n : Node)
    (h : lookupNode v g.nodes = some n) :
    costOfList g (v :: vs) = addCost (nodeCost n) (costOfList g vs) := by
  simp [costOfList, h]

theorem costOfList_cons_none (g : Graph) (v : Nat) (vs : List Nat)
    (h : lookupNode v g.nodes = none) :
    costOfList g (v :: vs) = addCost missingCost (costOfList g vs) := by
  simp [costOfList, h]

theorem costOfList_vertices (g : Graph) :
    ∀ (xs : List Nat), (costOfList g xs).vertices = xs.length := by
  intro xs
  induction xs with
  | nil => rfl
  | cons v vs ih =>
      cases h : lookupNode v g.nodes with
      | none =>
          rw [costOfList_cons_none g v vs h]
          simp only [addCost, missingCost, ih, List.length_cons]
          omega
      | some n =>
          rw [costOfList_cons_some g v vs n h]
          simp only [addCost, nodeCost_vertices n, ih, List.length_cons]
          omega

def NodeAt (g : Graph) (v : Nat) (n : Node) : Prop :=
  lookupNode v g.nodes = some n

def Step (g : Graph) (u v : Nat) : Prop :=
  ∃ n e, lookupNode u g.nodes = some n ∧ n.terminal = false ∧
    e ∈ n.edges ∧ guardEval n.state e.guard = GuardStatus.satisfied ∧ e.target = v

inductive RevPathFrom (g : Graph) (root : Nat) : Nat → List Nat → Prop
  | here : RevPathFrom g root root [root]
  | extend {u v : Nat} {rest : List Nat} :
      Step g u v → RevPathFrom g root u rest → RevPathFrom g root v (v :: rest)

def Reachable (g : Graph) (v : Nat) : Prop :=
  ∃ p, RevPathFrom g g.entry v p

def HasEnabledOut (g : Graph) (v : Nat) : Prop :=
  ∃ n e, lookupNode v g.nodes = some n ∧ n.terminal = false ∧
    e ∈ n.edges ∧ guardEval n.state e.guard = GuardStatus.satisfied

def HasUndecidedOut (g : Graph) (v : Nat) : Prop :=
  ∃ n e, lookupNode v g.nodes = some n ∧ n.terminal = false ∧
    e ∈ n.edges ∧ guardEval n.state e.guard = GuardStatus.undecided

structure AtStuck (g : Graph) (v : Nat) (n : Node) : Prop where
  reachable : Reachable g v
  nodeAt : NodeAt g v n
  nonterminal : n.terminal = false
  noEnabled : ¬ HasEnabledOut g v

def WaitingAt (g : Graph) (v : Nat) : Prop :=
  ∃ n, AtStuck g v n ∧ n.waitable = true

def PendingAt (g : Graph) (v : Nat) : Prop :=
  ∃ n, AtStuck g v n ∧ n.waitable = false ∧ HasUndecidedOut g v

def DeadAt (g : Graph) (v : Nat) : Prop :=
  ∃ n, AtStuck g v n ∧ n.waitable = false ∧
    ∀ e, e ∈ n.edges → guardEval n.state e.guard = GuardStatus.denied

def StuckVertex (g : Graph) (v : Nat) : Prop :=
  ∃ n, AtStuck g v n

def GuaranteedComplete (g : Graph) (v : Nat) : Prop :=
  Reachable g v ∧ ∃ n, NodeAt g v n ∧ n.terminal = true

def ValidGraph (g : Graph) : Prop :=
  g.entry < g.nodes.length ∧
  ∀ v n, lookupNode v g.nodes = some n →
    ∀ e, e ∈ n.edges → e.target < g.nodes.length

theorem nodeAt_unique {g : Graph} {v : Nat} {n m : Node}
    (h1 : NodeAt g v n) (h2 : NodeAt g v m) : n = m := by
  unfold NodeAt at h1 h2
  exact lookup_some_same h1 h2

theorem reachable_entry (g : Graph) : Reachable g g.entry :=
  ⟨[g.entry], RevPathFrom.here⟩

theorem scanForNode_enabled_step {g : Graph} {v : Nat} {node : Node}
    (hnode : lookupNode v g.nodes = some node) :
    ∀ t, t ∈ (scanForNode node).enabled → Step g v t := by
  intro t ht
  cases hterm : node.terminal with
  | true =>
      have hnil : (scanForNode node).enabled = [] := by simp [scanForNode, hterm, emptyScan]
      rw [hnil] at ht
      cases ht
  | false =>
      have hsc : scanForNode node = scanEdges node.state node.edges := by
          simp [scanForNode, hterm]
      rw [hsc] at ht
      rcases (scan_enabled_iff node.state node.edges t).1 ht with ⟨e, he, hev, htg⟩
      exact ⟨node, e, hnode, hterm, he, hev, htg.symm⟩

theorem scanForNode_enabled_allLt {g : Graph} {v : Nat} {node : Node}
    (hvalid : ValidGraph g) (hnode : lookupNode v g.nodes = some node) :
    ∀ t, t ∈ (scanForNode node).enabled → t < g.nodes.length := by
  intro t ht
  cases hterm : node.terminal with
  | true =>
      have hnil : (scanForNode node).enabled = [] := by simp [scanForNode, hterm, emptyScan]
      rw [hnil] at ht
      cases ht
  | false =>
      have hsc : scanForNode node = scanEdges node.state node.edges := by
          simp [scanForNode, hterm]
      rw [hsc] at ht
      rcases (scan_enabled_iff node.state node.edges t).1 ht with ⟨e, he, _, htg⟩
      rw [htg]
      exact hvalid.2 v node hnode e he

theorem scan_enabled_nil_of_no_hasEnabled {g : Graph} {v : Nat} {n : Node}
    (hlook : lookupNode v g.nodes = some n) (hterm : n.terminal = false)
    (hno : ¬ HasEnabledOut g v) :
    (scanEdges n.state n.edges).enabled = [] := by
  cases h : (scanEdges n.state n.edges).enabled with
  | nil => rfl
  | cons t ts =>
      have ht : t ∈ (scanEdges n.state n.edges).enabled := by
        rw [h]
        exact List.mem_cons.mpr (Or.inl rfl)
      rcases (scan_enabled_iff n.state n.edges t).1 ht with ⟨e, he, hev, _⟩
      exact False.elim (hno ⟨n, e, hlook, hterm, he, hev⟩)

theorem no_hasEnabledOut_of_scan_nil {g : Graph} {v : Nat} {n : Node}
    (hlook : lookupNode v g.nodes = some n)
    (hen : (scanEdges n.state n.edges).enabled = []) :
    ¬ HasEnabledOut g v := by
  intro h
  rcases h with ⟨n', e, hlook', ht', he, hev⟩
  have hn : n' = n := lookup_some_same hlook' hlook
  subst n'
  have hmem := scan_enabled_mem_of_satisfied he hev
  rw [hen] at hmem
  cases hmem

theorem hasUndecidedOut_of_scan_true {g : Graph} {v : Nat} {n : Node}
    (hlook : lookupNode v g.nodes = some n) (hterm : n.terminal = false)
    (hu : (scanEdges n.state n.edges).undecided = true) :
    HasUndecidedOut g v := by
  rcases (scan_undecided_true_iff n.state n.edges).1 hu with ⟨e, he, hev⟩
  exact ⟨n, e, hlook, hterm, he, hev⟩

theorem hasUndecidedOut_iff_scan_true {g : Graph} {v : Nat} {n : Node}
    (hlook : lookupNode v g.nodes = some n) (hterm : n.terminal = false) :
    HasUndecidedOut g v ↔ (scanEdges n.state n.edges).undecided = true := by
  constructor
  · rintro ⟨n', e, hlook', _, he, hev⟩
    have hn : n' = n := lookup_some_same hlook' hlook
    subst n'
    exact (scan_undecided_true_iff n.state n.edges).2 ⟨e, he, hev⟩
  · intro hu
    rcases (scan_undecided_true_iff n.state n.edges).1 hu with ⟨e, he, hev⟩
    exact ⟨n, e, hlook, hterm, he, hev⟩

theorem all_denied_of_scan_empty_false (s : State) (es : List Edge)
    (hen : (scanEdges s es).enabled = [])
    (hu : (scanEdges s es).undecided = false) :
    ∀ e, e ∈ es → guardEval s e.guard = GuardStatus.denied := by
  intro e he
  cases hval : guardEval s e.guard with
  | satisfied =>
      have hmem := scan_enabled_mem_of_satisfied he hval
      rw [hen] at hmem
      cases hmem
  | denied => rfl
  | undecided =>
      have htrue := (scan_undecided_true_iff s es).2 ⟨e, he, hval⟩
      rw [hu] at htrue
      cases htrue

def QueueVertices : List (Nat × List Nat) → List Nat
  | [] => []
  | (v, _) :: rest => v :: QueueVertices rest

theorem mem_queueVertices_iff (x : Nat) (q : List (Nat × List Nat)) :
    x ∈ QueueVertices q ↔ ∃ w, (x, w) ∈ q := by
  induction q with
  | nil => simp [QueueVertices]
  | cons item rest ih =>
      cases item with
      | mk v w =>
          change x ∈ v :: QueueVertices rest ↔ ∃ w', (x, w') ∈ (v, w) :: rest
          simp only [List.mem_cons]
          constructor
          · intro h
            rcases h with hxv | hrest
            · subst x
              refine ⟨w, ?_⟩
              left
              rfl
            · rcases ih.mp hrest with ⟨w', hw'⟩
              refine ⟨w', ?_⟩
              right
              exact hw'
          · rintro ⟨w', heq | hrest⟩
            · cases heq
              exact Or.inl rfl
            · exact Or.inr (ih.mpr ⟨w', hrest⟩)

def enqueueTargets (path : List Nat) (targets : List Nat)
    (queue : List (Nat × List Nat)) (visited : List Nat) :
    List (Nat × List Nat) × List Nat :=
  match targets with
  | [] => (queue, visited)
  | t :: rest =>
      match memNat t visited with
      | true => enqueueTargets path rest queue visited
      | false => enqueueTargets path rest ((t, t :: path) :: queue) (t :: visited)

theorem enqueue_visited_old (path : List Nat) :
    ∀ (targets : List Nat) (queue : List (Nat × List Nat)) (visited : List Nat) (x : Nat),
      x ∈ visited → x ∈ (enqueueTargets path targets queue visited).2 := by
  intro targets
  induction targets with
  | nil =>
      intro queue visited x hx
      simpa [enqueueTargets] using hx
  | cons t ts ih =>
      intro queue visited x hx
      cases hmem : memNat t visited with
      | true =>
          simp only [enqueueTargets, hmem]
          exact ih queue visited x hx
      | false =>
          simp only [enqueueTargets, hmem]
          exact ih ((t, t :: path) :: queue) (t :: visited) x
            (List.mem_cons.mpr (Or.inr hx))

theorem enqueue_queue_old (path : List Nat) :
    ∀ (targets : List Nat) (queue : List (Nat × List Nat)) (visited : List Nat) (item : Nat × List Nat),
      item ∈ queue → item ∈ (enqueueTargets path targets queue visited).1 := by
  intro targets
  induction targets with
  | nil =>
      intro queue visited item hitem
      simpa [enqueueTargets] using hitem
  | cons t ts ih =>
      intro queue visited item hitem
      cases hmem : memNat t visited with
      | true =>
          simp only [enqueueTargets, hmem]
          exact ih queue visited item hitem
      | false =>
          simp only [enqueueTargets, hmem]
          exact ih ((t, t :: path) :: queue) (t :: visited) item
            (List.mem_cons.mpr (Or.inr hitem))

theorem enqueue_targets_visited (path : List Nat) :
    ∀ (targets : List Nat) (queue : List (Nat × List Nat)) (visited : List Nat) (t : Nat),
      t ∈ targets → t ∈ (enqueueTargets path targets queue visited).2 := by
  intro targets
  induction targets with
  | nil =>
      intro queue visited t ht
      simp at ht
  | cons a rest ih =>
      intro queue visited t ht
      cases hmem : memNat a visited with
      | true =>
          rcases List.mem_cons.mp ht with hta | htrest
          · subst t
            simp only [enqueueTargets, hmem]
            exact enqueue_visited_old path rest queue visited a
              ((memNat_true_iff a visited).1 hmem)
          · simp only [enqueueTargets, hmem]
            exact ih queue visited t htrest
      | false =>
          rcases List.mem_cons.mp ht with hta | htrest
          · subst t
            simp only [enqueueTargets, hmem]
            exact enqueue_visited_old path rest ((a, a :: path) :: queue) (a :: visited) a
              (List.mem_cons.mpr (Or.inl rfl))
          · simp only [enqueueTargets, hmem]
            exact ih ((a, a :: path) :: queue) (a :: visited) t htrest

theorem enqueue_target_visited_or_queue (path : List Nat) :
    ∀ (targets : List Nat) (queue : List (Nat × List Nat)) (visited : List Nat) (t : Nat),
      t ∈ targets →
      t ∈ visited ∨ (t, t :: path) ∈ (enqueueTargets path targets queue visited).1 := by
  intro targets
  induction targets with
  | nil =>
      intro queue visited t ht
      simp at ht
  | cons a rest ih =>
      intro queue visited t ht
      cases hmem : memNat a visited with
      | true =>
          rcases List.mem_cons.mp ht with hta | htrest
          · subst t
            simp only [enqueueTargets, hmem]
            exact Or.inl ((memNat_true_iff a visited).1 hmem)
          · simp only [enqueueTargets, hmem]
            exact ih queue visited t htrest
      | false =>
          rcases List.mem_cons.mp ht with hta | htrest
          · subst t
            simp only [enqueueTargets, hmem]
            apply Or.inr
            exact enqueue_queue_old path rest ((a, a :: path) :: queue) (a :: visited)
              (a, a :: path) (List.mem_cons.mpr (Or.inl rfl))
          · simp only [enqueueTargets, hmem]
            rcases ih ((a, a :: path) :: queue) (a :: visited) t htrest with hvis | hitem
            · rcases List.mem_cons.mp hvis with hta' | hold
              · subst t
                apply Or.inr
                exact enqueue_queue_old path rest ((a, a :: path) :: queue) (a :: visited)
                  (a, a :: path) (List.mem_cons.mpr (Or.inl rfl))
              · exact Or.inl hold
            · exact Or.inr hitem

theorem enqueue_visited_old_or_target (path : List Nat) :
    ∀ (targets : List Nat) (queue : List (Nat × List Nat)) (visited : List Nat) (x : Nat),
      x ∈ (enqueueTargets path targets queue visited).2 →
      x ∈ visited ∨ x ∈ targets := by
  intro targets
  induction targets with
  | nil =>
      intro queue visited x hx
      left
      simpa [enqueueTargets] using hx
  | cons a rest ih =>
      intro queue visited x hx
      cases hmem : memNat a visited with
      | true =>
          simp only [enqueueTargets, hmem] at hx
          rcases ih queue visited x hx with hvis | hrest
          · exact Or.inl hvis
          · exact Or.inr (List.mem_cons.mpr (Or.inr hrest))
      | false =>
          simp only [enqueueTargets, hmem] at hx
          rcases ih ((a, a :: path) :: queue) (a :: visited) x hx with hvis | hrest
          · rcases List.mem_cons.mp hvis with hxa | hxold
            · subst x
              exact Or.inr (List.mem_cons.mpr (Or.inl rfl))
            · exact Or.inl hxold
          · exact Or.inr (List.mem_cons.mpr (Or.inr hrest))

theorem enqueue_visited_new_in_queue (path : List Nat)
    (targets : List Nat) (queue : List (Nat × List Nat)) (visited : List Nat) (x : Nat)
    (hx : x ∈ (enqueueTargets path targets queue visited).2)
    (hnot : x ∉ visited) :
    x ∈ QueueVertices (enqueueTargets path targets queue visited).1 := by
  have h1 := (enqueue_visited_old_or_target path targets queue visited x) hx
  rcases h1 with hold | htarget
  · exact False.elim (hnot hold)
  · have h2 := (enqueue_target_visited_or_queue path targets queue visited x) htarget
    rcases h2 with hold | hpair
    · exact False.elim (hnot hold)
    · exact (mem_queueVertices_iff x (enqueueTargets path targets queue visited).1).2
        ⟨x :: path, hpair⟩

theorem enqueue_visited_nodup (path : List Nat)
    (targets : List Nat) (queue : List (Nat × List Nat)) (visited : List Nat)
    (hnd : NoDupNat visited) :
    NoDupNat (enqueueTargets path targets queue visited).2 := by
  induction targets generalizing queue visited with
  | nil => simpa [enqueueTargets] using hnd
  | cons t ts ih =>
      cases hmem : memNat t visited with
      | true =>
          simp only [enqueueTargets, hmem]
          exact ih queue visited hnd
      | false =>
          simp only [enqueueTargets, hmem]
          have hnot : t ∉ visited := (memNat_false_iff t visited).1 hmem
          have hnd' : NoDupNat (t :: visited) := ⟨hnot, hnd⟩
          exact ih ((t, t :: path) :: queue) (t :: visited) hnd'

theorem enqueue_visited_allLt (path : List Nat)
    (targets : List Nat) (queue : List (Nat × List Nat)) (visited : List Nat) (bound : Nat)
    (hvis : AllLt bound visited)
    (ht : ∀ t, t ∈ targets → t < bound) :
    AllLt bound (enqueueTargets path targets queue visited).2 := by
  induction targets generalizing queue visited with
  | nil => simpa [enqueueTargets] using hvis
  | cons a rest ih =>
      cases hmem : memNat a visited with
      | true =>
          simp only [enqueueTargets, hmem]
          apply ih queue visited hvis
          intro t htrest
          exact ht t (List.mem_cons.mpr (Or.inr htrest))
      | false =>
          simp only [enqueueTargets, hmem]
          have ha : a < bound := ht a (List.mem_cons.mpr (Or.inl rfl))
          have hvis' : AllLt bound (a :: visited) := by
              intro x hx
              rcases List.mem_cons.mp hx with hxa | hxold
              · subst x
                exact ha
              · exact hvis x hxold
          apply ih ((a, a :: path) :: queue) (a :: visited) hvis'
          intro t htrest
          exact ht t (List.mem_cons.mpr (Or.inr htrest))

theorem enqueue_queue_nodup (path : List Nat)
    (targets : List Nat) (queue : List (Nat × List Nat)) (visited : List Nat)
    (hqnd : NoDupNat (QueueVertices queue))
    (hvisnd : NoDupNat visited)
    (hsub : ∀ x, x ∈ QueueVertices queue → x ∈ visited) :
    NoDupNat (QueueVertices (enqueueTargets path targets queue visited).1) := by
  induction targets generalizing queue visited with
  | nil => simpa [enqueueTargets] using hqnd
  | cons a rest ih =>
      cases hmem : memNat a visited with
      | true =>
          simp only [enqueueTargets, hmem]
          exact ih queue visited hqnd hvisnd hsub
      | false =>
          simp only [enqueueTargets, hmem]
          have hnot : a ∉ visited := (memNat_false_iff a visited).1 hmem
          have hnotQ : a ∉ QueueVertices queue := by
              intro haQ
              exact hnot (hsub a haQ)
          have hqnd' : NoDupNat (QueueVertices ((a, a :: path) :: queue)) := by
              change NoDupNat (a :: QueueVertices queue)
              exact ⟨hnotQ, hqnd⟩
          have hvisnd' : NoDupNat (a :: visited) := ⟨hnot, hvisnd⟩
          have hsub' : ∀ x, x ∈ QueueVertices ((a, a :: path) :: queue) → x ∈ a :: visited := by
              intro x hx
              change x ∈ a :: QueueVertices queue at hx
              rcases List.mem_cons.mp hx with hxa | hxq
              · subst x
                exact List.mem_cons.mpr (Or.inl rfl)
              · exact List.mem_cons.mpr (Or.inr (hsub x hxq))
          exact ih ((a, a :: path) :: queue) (a :: visited) hqnd' hvisnd' hsub'

theorem enqueue_queue_subset_visited (path : List Nat)
    (targets : List Nat) (queue : List (Nat × List Nat)) (visited : List Nat)
    (hsub : ∀ x, x ∈ QueueVertices queue → x ∈ visited) :
    ∀ x, x ∈ QueueVertices (enqueueTargets path targets queue visited).1 →
      x ∈ (enqueueTargets path targets queue visited).2 := by
  induction targets generalizing queue visited with
  | nil =>
      intro x hx
      simpa [enqueueTargets] using hsub x hx
  | cons a rest ih =>
      intro x hx
      cases hmem : memNat a visited with
      | true =>
          simp only [enqueueTargets, hmem] at hx ⊢
          exact ih queue visited hsub x hx
      | false =>
          simp only [enqueueTargets, hmem] at hx ⊢
          have hsubAdd : ∀ y, y ∈ QueueVertices ((a, a :: path) :: queue) → y ∈ a :: visited := by
              intro y hy
              change y ∈ a :: QueueVertices queue at hy
              rcases List.mem_cons.mp hy with hya | hyq
              · subst y
                exact List.mem_cons.mpr (Or.inl rfl)
              · exact List.mem_cons.mpr (Or.inr (hsub y hyq))
          exact ih ((a, a :: path) :: queue) (a :: visited) hsubAdd x hx

theorem enqueue_balance (path : List Nat) (targets : List Nat)
    (queue : List (Nat × List Nat)) (visited : List Nat) :
    (enqueueTargets path targets queue visited).1.length + visited.length =
    queue.length + (enqueueTargets path targets queue visited).2.length := by
  induction targets generalizing queue visited with
  | nil => simp [enqueueTargets]
  | cons a rest ih =>
      cases hmem : memNat a visited with
      | true =>
          simp only [enqueueTargets, hmem]
          exact ih queue visited
      | false =>
          simp only [enqueueTargets, hmem]
          have h := ih ((a, a :: path) :: queue) (a :: visited)
          simp only [List.length_cons] at h ⊢
          omega

theorem enqueue_queue_length_ge (path : List Nat) (targets : List Nat)
    (queue : List (Nat × List Nat)) (visited : List Nat) :
    queue.length ≤ (enqueueTargets path targets queue visited).1.length := by
  induction targets generalizing queue visited with
  | nil => simp [enqueueTargets]
  | cons a rest ih =>
      cases hmem : memNat a visited with
      | true =>
          simp only [enqueueTargets, hmem]
          exact ih queue visited
      | false =>
          simp only [enqueueTargets, hmem]
          have h := ih ((a, a :: path) :: queue) (a :: visited)
          simp only [List.length_cons] at h
          omega

theorem enqueue_visited_length_ge (path : List Nat) (targets : List Nat)
    (queue : List (Nat × List Nat)) (visited : List Nat) :
    visited.length ≤ (enqueueTargets path targets queue visited).2.length := by
  induction targets generalizing queue visited with
  | nil => simp [enqueueTargets]
  | cons a rest ih =>
      cases hmem : memNat a visited with
      | true =>
          simp only [enqueueTargets, hmem]
          exact ih queue visited
      | false =>
          simp only [enqueueTargets, hmem]
          have h := ih ((a, a :: path) :: queue) (a :: visited)
          simp only [List.length_cons] at h
          omega

theorem enqueue_queue_mem_old_or_not_visited (path : List Nat)
    (targets : List Nat) (queue : List (Nat × List Nat)) (visited : List Nat) (x : Nat)
    (hx : x ∈ QueueVertices (enqueueTargets path targets queue visited).1) :
    x ∈ QueueVertices queue ∨ x ∉ visited := by
  induction targets generalizing queue visited with
  | nil =>
      left
      simpa [enqueueTargets] using hx
  | cons a rest ih =>
      cases hmem : memNat a visited with
      | true =>
          simp only [enqueueTargets, hmem] at hx
          exact ih queue visited hx
      | false =>
          simp only [enqueueTargets, hmem] at hx
          rcases ih ((a, a :: path) :: queue) (a :: visited) hx with hold | hnot
          · change x ∈ a :: QueueVertices queue at hold
            rcases List.mem_cons.mp hold with hxa | hxq
            · subst x
              exact Or.inr ((memNat_false_iff a visited).1 hmem)
            · exact Or.inl hxq
          · exact Or.inr (by
                intro hxold
                apply hnot
                exact List.mem_cons.mpr (Or.inr hxold))

theorem enqueue_queue_witness (g : Graph) (root u : Nat) (path : List Nat) :
    ∀ (targets : List Nat) (queue : List (Nat × List Nat)) (visited : List Nat),
      RevPathFrom g root u path →
      (∀ t, t ∈ targets → Step g u t) →
      (∀ item, item ∈ queue → RevPathFrom g root item.1 item.2) →
      ∀ item, item ∈ (enqueueTargets path targets queue visited).1 →
        RevPathFrom g root item.1 item.2 := by
  intro targets
  induction targets with
  | nil =>
      intro queue visited hpath hstep hq item hitem
      simpa [enqueueTargets] using hq item hitem
  | cons t ts ih =>
      intro queue visited hpath hstep hq item hitem
      cases hmem : memNat t visited with
      | true =>
          simp only [enqueueTargets, hmem] at hitem
          exact ih queue visited hpath
            (fun s hs => hstep s (List.mem_cons.mpr (Or.inr hs)))
            hq item hitem
      | false =>
          simp only [enqueueTargets, hmem] at hitem
          have hpnew : RevPathFrom g root t (t :: path) :=
              RevPathFrom.extend (hstep t (List.mem_cons.mpr (Or.inl rfl))) hpath
          exact ih ((t, t :: path) :: queue) (t :: visited) hpath
            (fun s hs => hstep s (List.mem_cons.mpr (Or.inr hs)))
            (by
              intro it hit
              rcases List.mem_cons.mp hit with heq | hitq
              · cases heq
                exact hpnew
              · exact hq it hitq)
            item hitem

structure Report where
  vertex : Nat
  witness : List Nat

structure Result where
  waiting : List Report
  undecided : List Report
  dead : List Report
  processed : List Nat
  cost : Cost

def initialResult : Result :=
  { waiting := [], undecided := [], dead := [], processed := [], cost := zeroCost }

def addWaiting (acc : Result) (v : Nat) (path : List Nat) : Result :=
  { acc with waiting := { vertex := v, witness := path } :: acc.waiting }

def addUndecided (acc : Result) (v : Nat) (path : List Nat) : Result :=
  { acc with undecided := { vertex := v, witness := path } :: acc.undecided }

def addDead (acc : Result) (v : Nat) (path : List Nat) : Result :=
  { acc with dead := { vertex := v, witness := path } :: acc.dead }

def markProcessed (acc : Result) (v : Nat) (n : Node) : Result :=
  { acc with processed := v :: acc.processed,
             cost := addCost acc.cost (nodeCost n) }

def classifyStuck (acc : Result) (v : Nat) (path : List Nat)
    (n : Node) (sc : EdgeScan) : Result :=
  match n.terminal with
  | true => acc
  | false =>
      match nilList sc.enabled with
      | true =>
          match n.waitable with
          | true => addWaiting acc v path
          | false =>
              match sc.undecided with
              | true => addUndecided acc v path
              | false => addDead acc v path
      | false => acc

def processResult (acc : Result) (v : Nat) (path : List Nat)
    (n : Node) (sc : EdgeScan) : Result :=
  classifyStuck (markProcessed acc v n) v path n sc

def processNode (acc : Result) (v : Nat) (path : List Nat) (n : Node) : Result :=
  processResult acc v path n (scanForNode n)

def runAux (g : Graph) : Nat → List (Nat × List Nat) → List Nat → Result → Result
  | 0, _, _, acc => acc
  | Nat.succ fuel, queue, visited, acc =>
      match queue with
      | [] => acc
      | (v, path) :: rest =>
          match lookupNode v g.nodes with
          | none => runAux g fuel rest visited acc
          | some node =>
              let enq := enqueueTargets path (scanForNode node).enabled rest visited
              runAux g fuel enq.1 enq.2 (processNode acc v path node)

def traverse (g : Graph) : Result :=
  runAux g g.nodes.length [(g.entry, [g.entry])] [g.entry] initialResult

def ReportAt (rs : List Report) (v : Nat) : Prop :=
  ∃ r, r ∈ rs ∧ r.vertex = v

def AnyReportAt (acc : Result) (v : Nat) : Prop :=
  ReportAt acc.waiting v ∨ ReportAt acc.undecided v ∨ ReportAt acc.dead v

theorem reportAt_cons_iff (r : Report) (rs : List Report) (v : Nat) :
    ReportAt (r :: rs) v ↔ r.vertex = v ∨ ReportAt rs v := by
  unfold ReportAt
  constructor
  · rintro ⟨q, hq, hqv⟩
    rcases List.mem_cons.mp hq with hqr | hqs
    · left
      rw [← hqr]
      exact hqv
    · exact Or.inr ⟨q, hqs, hqv⟩
  · intro h
    rcases h with hrv | hrest
    · exact ⟨r, List.mem_cons.mpr (Or.inl rfl), hrv⟩
    · rcases hrest with ⟨q, hq, hqv⟩
      exact ⟨q, List.mem_cons.mpr (Or.inr hq), hqv⟩

theorem reportAt_cons_mono (r : Report) (rs : List Report) (v : Nat)
    (h : ReportAt rs v) : ReportAt (r :: rs) v :=
  (reportAt_cons_iff r rs v).2 (Or.inr h)

theorem reportAt_addWaiting_self (acc : Result) (v : Nat) (path : List Nat) :
    ReportAt (addWaiting acc v path).waiting v := by
  change ReportAt ({ vertex := v, witness := path } :: acc.waiting) v
  unfold ReportAt
  exact ⟨{ vertex := v, witness := path }, List.mem_cons.mpr (Or.inl rfl), rfl⟩

theorem reportAt_addUndecided_self (acc : Result) (v : Nat) (path : List Nat) :
    ReportAt (addUndecided acc v path).undecided v := by
  change ReportAt ({ vertex := v, witness := path } :: acc.undecided) v
  unfold ReportAt
  exact ⟨{ vertex := v, witness := path }, List.mem_cons.mpr (Or.inl rfl), rfl⟩

theorem reportAt_addDead_self (acc : Result) (v : Nat) (path : List Nat) :
    ReportAt (addDead acc v path).dead v := by
  change ReportAt ({ vertex := v, witness := path } :: acc.dead) v
  unfold ReportAt
  exact ⟨{ vertex := v, witness := path }, List.mem_cons.mpr (Or.inl rfl), rfl⟩

structure AccBase (g : Graph) (acc : Result) : Prop where
  soundWaiting : ∀ r, r ∈ acc.waiting →
    RevPathFrom g g.entry r.vertex r.witness ∧ WaitingAt g r.vertex
  soundUndecided : ∀ r, r ∈ acc.undecided →
    RevPathFrom g g.entry r.vertex r.witness ∧ PendingAt g r.vertex
  soundDead : ∀ r, r ∈ acc.dead →
    RevPathFrom g g.entry r.vertex r.witness ∧ DeadAt g r.vertex
  reportSubset : ∀ v, AnyReportAt acc v → v ∈ acc.processed
  processedNodup : NoDupNat acc.processed
  processedReach : ∀ v, v ∈ acc.processed → Reachable g v
  costExact : acc.cost = costOfList g acc.processed

structure GoodAcc (g : Graph) (acc : Result) : Prop where
  base : AccBase g acc
  classified : ∀ v n, v ∈ acc.processed → NodeAt g v n → n.terminal = false →
    ¬ HasEnabledOut g v →
      (n.waitable = true → ReportAt acc.waiting v) ∧
      (n.waitable = false → HasUndecidedOut g v → ReportAt acc.undecided v) ∧
      (n.waitable = false → ¬ HasUndecidedOut g v → ReportAt acc.dead v)

theorem classifyStuck_processed (acc : Result) (v : Nat) (path : List Nat)
    (n : Node) (sc : EdgeScan) :
    (classifyStuck acc v path n sc).processed = acc.processed := by
  cases hterm : n.terminal with
  | true => simp [classifyStuck, hterm]
  | false =>
      cases hnil : nilList sc.enabled with
      | false => simp [classifyStuck, hterm, hnil]
      | true =>
          cases hw : n.waitable with
          | true => simp [classifyStuck, addWaiting, hterm, hnil, hw]
          | false =>
              cases hu : sc.undecided with
              | true => simp [classifyStuck, addUndecided, hterm, hnil, hw, hu]
              | false => simp [classifyStuck, addDead, hterm, hnil, hw, hu]

theorem processResult_processed (acc : Result) (v : Nat) (path : List Nat)
    (n : Node) (sc : EdgeScan) :
    (processResult acc v path n sc).processed = v :: acc.processed := by
  unfold processResult
  rw [classifyStuck_processed]
  rfl

theorem processNode_processed (acc : Result) (v : Nat) (path : List Nat) (n : Node) :
    (processNode acc v path n).processed = v :: acc.processed :=
  processResult_processed acc v path n (scanForNode n)

theorem classifyStuck_mono (acc : Result) (v : Nat) (path : List Nat)
    (n : Node) (sc : EdgeScan) (x : Nat) :
    (ReportAt acc.waiting x → ReportAt (classifyStuck acc v path n sc).waiting x) ∧
    (ReportAt acc.undecided x → ReportAt (classifyStuck acc v path n sc).undecided x) ∧
    (ReportAt acc.dead x → ReportAt (classifyStuck acc v path n sc).dead x) := by
  cases hterm : n.terminal with
  | true =>
      have hres : classifyStuck acc v path n sc = acc := by
          simp [classifyStuck, hterm]
      rw [hres]
      refine ⟨fun h => h, ?_⟩
      exact ⟨fun h => h, fun h => h⟩
  | false =>
      cases hnil : nilList sc.enabled with
      | false =>
          have hres : classifyStuck acc v path n sc = acc := by
              simp [classifyStuck, hterm, hnil]
          rw [hres]
          refine ⟨fun h => h, ?_⟩
          exact ⟨fun h => h, fun h => h⟩
      | true =>
          cases hw : n.waitable with
          | true =>
              have hres : classifyStuck acc v path n sc = addWaiting acc v path := by
                  simp [classifyStuck, hterm, hnil, hw]
              rw [hres]
              constructor
              · intro h
                exact reportAt_cons_mono _ _ _ h
              · constructor
                · intro h; exact h
                · intro h; exact h
          | false =>
              cases hu : sc.undecided with
              | true =>
                  have hres : classifyStuck acc v path n sc = addUndecided acc v path := by
                      simp [classifyStuck, hterm, hnil, hw, hu]
                  rw [hres]
                  constructor
                  · intro h; exact h
                  · constructor
                    · intro h
                      exact reportAt_cons_mono _ _ _ h
                    · intro h; exact h
              | false =>
                  have hres : classifyStuck acc v path n sc = addDead acc v path := by
                      simp [classifyStuck, hterm, hnil, hw, hu]
                  rw [hres]
                  constructor
                  · intro h; exact h
                  · constructor
                    · intro h; exact h
                    · intro h
                      exact reportAt_cons_mono _ _ _ h

theorem processNode_report_mono (acc : Result) (v : Nat) (path : List Nat)
    (n : Node) (x : Nat) :
    (ReportAt acc.waiting x → ReportAt (processNode acc v path n).waiting x) ∧
    (ReportAt acc.undecided x → ReportAt (processNode acc v path n).undecided x) ∧
    (ReportAt acc.dead x → ReportAt (processNode acc v path n).dead x) := by
  have h := classifyStuck_mono (markProcessed acc v n) v path n (scanForNode n) x
  simpa [processNode, processResult, markProcessed] using h

theorem accBase_initial (g : Graph) : AccBase g initialResult := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp [initialResult] at hr
  · intro r hr
    simp [initialResult] at hr
  · intro r hr
    simp [initialResult] at hr
  · intro v hv
    rcases hv with hw | hu | hd
    · rcases hw with ⟨r, hr, _⟩
      simp [initialResult] at hr
    · rcases hu with ⟨r, hr, _⟩
      simp [initialResult] at hr
    · rcases hd with ⟨r, hr, _⟩
      simp [initialResult] at hr
  · change NoDupNat ([] : List Nat)
    trivial
  · intro v hv
    simp [initialResult] at hv
  · rfl

theorem goodAcc_initial (g : Graph) : GoodAcc g initialResult := by
  refine ⟨accBase_initial g, ?_⟩
  intro v n hp
  simp [initialResult] at hp

theorem accBase_markProcessed {g : Graph} {acc : Result} {v : Nat} {n : Node}
    {path : List Nat}
    (hb : AccBase g acc) (hnotproc : v ∉ acc.processed)
    (hlook : lookupNode v g.nodes = some n)
    (hwit : RevPathFrom g g.entry v path) :
    AccBase g (markProcessed acc v n) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact hb.soundWaiting r (by simpa [markProcessed] using hr)
  · intro r hr
    exact hb.soundUndecided r (by simpa [markProcessed] using hr)
  · intro r hr
    exact hb.soundDead r (by simpa [markProcessed] using hr)
  · intro x hx
    have hxproc := hb.reportSubset x (by simpa [markProcessed] using hx)
    change x ∈ v :: acc.processed
    exact List.mem_cons.mpr (Or.inr hxproc)
  · change NoDupNat (v :: acc.processed)
    exact ⟨hnotproc, hb.processedNodup⟩
  · intro x hx
    change x ∈ v :: acc.processed at hx
    rcases List.mem_cons.mp hx with hxv | hxold
    · rw [hxv]
      exact ⟨path, hwit⟩
    · exact hb.processedReach x hxold
  · change addCost acc.cost (nodeCost n) = costOfList g (v :: acc.processed)
    rw [costOfList_cons_some g v acc.processed n hlook]
    rw [← hb.costExact]
    exact addCost_comm acc.cost (nodeCost n)

theorem accBase_addWaiting {g : Graph} {acc : Result} {v : Nat} {path : List Nat}
    (hb : AccBase g acc) (hwait : WaitingAt g v)
    (hwit : RevPathFrom g g.entry v path) (hvproc : v ∈ acc.processed) :
    AccBase g (addWaiting acc v path) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    simp only [addWaiting] at hr
    rcases List.mem_cons.mp hr with heq | htail
    · subst r
      exact ⟨hwit, hwait⟩
    · exact hb.soundWaiting r htail
  · intro r hr
    exact hb.soundUndecided r (by simpa [addWaiting] using hr)
  · intro r hr
    exact hb.soundDead r (by simpa [addWaiting] using hr)
  · intro x hx
    rcases hx with hw | hu | hd
    · have hw' : ReportAt ({ vertex := v, witness := path } :: acc.waiting) x := by
          simpa [addWaiting] using hw
      rcases (reportAt_cons_iff { vertex := v, witness := path } acc.waiting x).1 hw' with hvx | hold
      · rw [← hvx]
        exact hvproc
      · exact hb.reportSubset x (Or.inl hold)
    · have hu' : ReportAt acc.undecided x := by simpa [addWaiting] using hu
      exact hb.reportSubset x (Or.inr (Or.inl hu'))
    · have hd' : ReportAt acc.dead x := by simpa [addWaiting] using hd
      exact hb.reportSubset x (Or.inr (Or.inr hd'))
  · simpa [addWaiting] using hb.processedNodup
  · intro x hx
    exact hb.processedReach x (by simpa [addWaiting] using hx)
  · simpa [addWaiting] using hb.costExact

theorem accBase_addUndecided {g : Graph} {acc : Result} {v : Nat} {path : List Nat}
    (hb : AccBase g acc) (hpending : PendingAt g v)
    (hwit : RevPathFrom g g.entry v path) (hvproc : v ∈ acc.processed) :
    AccBase g (addUndecided acc v path) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact hb.soundWaiting r (by simpa [addUndecided] using hr)
  · intro r hr
    simp only [addUndecided] at hr
    rcases List.mem_cons.mp hr with heq | htail
    · subst r
      exact ⟨hwit, hpending⟩
    · exact hb.soundUndecided r htail
  · intro r hr
    exact hb.soundDead r (by simpa [addUndecided] using hr)
  · intro x hx
    rcases hx with hw | hu | hd
    · have hw' : ReportAt acc.waiting x := by simpa [addUndecided] using hw
      exact hb.reportSubset x (Or.inl hw')
    · have hu' : ReportAt ({ vertex := v, witness := path } :: acc.undecided) x := by
          simpa [addUndecided] using hu
      rcases (reportAt_cons_iff { vertex := v, witness := path } acc.undecided x).1 hu' with hvx | hold
      · rw [← hvx]
        exact hvproc
      · exact hb.reportSubset x (Or.inr (Or.inl hold))
    · have hd' : ReportAt acc.dead x := by simpa [addUndecided] using hd
      exact hb.reportSubset x (Or.inr (Or.inr hd'))
  · simpa [addUndecided] using hb.processedNodup
  · intro x hx
    exact hb.processedReach x (by simpa [addUndecided] using hx)
  · simpa [addUndecided] using hb.costExact

theorem accBase_addDead {g : Graph} {acc : Result} {v : Nat} {path : List Nat}
    (hb : AccBase g acc) (hdead : DeadAt g v)
    (hwit : RevPathFrom g g.entry v path) (hvproc : v ∈ acc.processed) :
    AccBase g (addDead acc v path) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro r hr
    exact hb.soundWaiting r (by simpa [addDead] using hr)
  · intro r hr
    exact hb.soundUndecided r (by simpa [addDead] using hr)
  · intro r hr
    simp only [addDead] at hr
    rcases List.mem_cons.mp hr with heq | htail
    · subst r
      exact ⟨hwit, hdead⟩
    · exact hb.soundDead r htail
  · intro x hx
    rcases hx with hw | hu | hd
    · have hw' : ReportAt acc.waiting x := by simpa [addDead] using hw
      exact hb.reportSubset x (Or.inl hw')
    · have hu' : ReportAt acc.undecided x := by simpa [addDead] using hu
      exact hb.reportSubset x (Or.inr (Or.inl hu'))
    · have hd' : ReportAt ({ vertex := v, witness := path } :: acc.dead) x := by
          simpa [addDead] using hd
      rcases (reportAt_cons_iff { vertex := v, witness := path } acc.dead x).1 hd' with hvx | hold
      · rw [← hvx]
        exact hvproc
      · exact hb.reportSubset x (Or.inr (Or.inr hold))
  · simpa [addDead] using hb.processedNodup
  · intro x hx
    exact hb.processedReach x (by simpa [addDead] using hx)
  · simpa [addDead] using hb.costExact

theorem accBase_process {g : Graph} {acc : Result} {v : Nat} {n : Node}
    {path : List Nat}
    (hb : AccBase g acc) (hnotproc : v ∉ acc.processed)
    (hlook : lookupNode v g.nodes = some n)
    (hwit : RevPathFrom g g.entry v path) :
    AccBase g (processNode acc v path n) := by
  have hb1 : AccBase g (markProcessed acc v n) :=
      accBase_markProcessed hb hnotproc hlook hwit
  have hvproc : v ∈ (markProcessed acc v n).processed := by
      change v ∈ v :: acc.processed
      exact List.mem_cons.mpr (Or.inl rfl)
  cases hterm : n.terminal with
  | true =>
      have hres : processNode acc v path n = markProcessed acc v n := by
          simp [processNode, processResult, classifyStuck, hterm]
      rw [hres]
      exact hb1
  | false =>
      have hsc : scanForNode n = scanEdges n.state n.edges := by
          simp [scanForNode, hterm]
      cases hnil : nilList (scanEdges n.state n.edges).enabled with
      | false =>
          have hres : processNode acc v path n = markProcessed acc v n := by
              simp [processNode, processResult, classifyStuck, hterm, hsc, hnil]
          rw [hres]
          exact hb1
      | true =>
          have hen : (scanEdges n.state n.edges).enabled = [] :=
              (nilList_eq_true_iff _).1 hnil
          have hno : ¬ HasEnabledOut g v :=
              no_hasEnabledOut_of_scan_nil hlook hen
          have hst : AtStuck g v n :=
              { reachable := ⟨path, hwit⟩,
                nodeAt := hlook,
                nonterminal := hterm,
                noEnabled := hno }
          cases hwait : n.waitable with
          | true =>
              have hres : processNode acc v path n =
                  addWaiting (markProcessed acc v n) v path := by
                  simp [processNode, processResult, classifyStuck, hterm, hsc, hnil, hwait]
              rw [hres]
              exact accBase_addWaiting hb1 ⟨n, hst, hwait⟩ hwit hvproc
          | false =>
              cases hUval : (scanEdges n.state n.edges).undecided with
              | true =>
                  have hres : processNode acc v path n =
                      addUndecided (markProcessed acc v n) v path := by
                      simp [processNode, processResult, classifyStuck, hterm, hsc, hnil, hwait, hUval]
                  have hU : HasUndecidedOut g v :=
                      hasUndecidedOut_of_scan_true hlook hterm hUval
                  rw [hres]
                  exact accBase_addUndecided hb1 ⟨n, hst, hwait, hU⟩ hwit hvproc
              | false =>
                  have hres : processNode acc v path n =
                      addDead (markProcessed acc v n) v path := by
                      simp [processNode, processResult, classifyStuck, hterm, hsc, hnil, hwait, hUval]
                  have hall := all_denied_of_scan_empty_false n.state n.edges hen hUval
                  rw [hres]
                  exact accBase_addDead hb1 ⟨n, hst, hwait, hall⟩ hwit hvproc

theorem processNode_new_classified (g : Graph) (acc : Result) (v : Nat)
    (path : List Nat) (n : Node)
    (hlook : lookupNode v g.nodes = some n)
    (hterm : n.terminal = false)
    (hno : ¬ HasEnabledOut g v) :
    (n.waitable = true → ReportAt (processNode acc v path n).waiting v) ∧
    (n.waitable = false → HasUndecidedOut g v →
        ReportAt (processNode acc v path n).undecided v) ∧
    (n.waitable = false → ¬ HasUndecidedOut g v →
        ReportAt (processNode acc v path n).dead v) := by
  have hsc : scanForNode n = scanEdges n.state n.edges := by
      simp [scanForNode, hterm]
  have hen : (scanEdges n.state n.edges).enabled = [] :=
      scan_enabled_nil_of_no_hasEnabled hlook hterm hno
  have hnil : nilList (scanEdges n.state n.edges).enabled = true := by
      simp [nilList, hen]
  have hiff : HasUndecidedOut g v ↔ (scanEdges n.state n.edges).undecided = true :=
      hasUndecidedOut_iff_scan_true hlook hterm
  cases hw : n.waitable with
  | true =>
      have hres : processNode acc v path n =
          addWaiting (markProcessed acc v n) v path := by
          simp [processNode, processResult, classifyStuck, hterm, hsc, hnil, hw]
      refine ⟨?_, ?_, ?_⟩
      · intro _
        rw [hres]
        exact reportAt_addWaiting_self (markProcessed acc v n) v path
      · intro hfalse
        cases hfalse
      · intro hfalse
        cases hfalse
  | false =>
      cases hu : (scanEdges n.state n.edges).undecided with
      | true =>
          have hres : processNode acc v path n =
              addUndecided (markProcessed acc v n) v path := by
              simp [processNode, processResult, classifyStuck, hterm, hsc, hnil, hw, hu]
          refine ⟨?_, ?_, ?_⟩
          · intro htrue
            cases htrue
          · intro _ _
            rw [hres]
            exact reportAt_addUndecided_self (markProcessed acc v n) v path
          · intro _ hnotU
            have hU : HasUndecidedOut g v := hiff.2 hu
            exact False.elim (hnotU hU)
      | false =>
          have hres : processNode acc v path n =
              addDead (markProcessed acc v n) v path := by
              simp [processNode, processResult, classifyStuck, hterm, hsc, hnil, hw, hu]
          refine ⟨?_, ?_, ?_⟩
          · intro htrue
            cases htrue
          · intro _ hU
            have hUtrue : (scanEdges n.state n.edges).undecided = true := hiff.1 hU
            rw [hu] at hUtrue
            cases hUtrue
          · intro _ _
            rw [hres]
            exact reportAt_addDead_self (markProcessed acc v n) v path

theorem goodAcc_process {g : Graph} {acc : Result} {v : Nat} {n : Node} {path : List Nat}
    (hg : GoodAcc g acc) (hnotproc : v ∉ acc.processed)
    (hlook : lookupNode v g.nodes = some n)
    (hwit : RevPathFrom g g.entry v path) :
    GoodAcc g (processNode acc v path n) := by
  refine ⟨accBase_process hg.base hnotproc hlook hwit, ?_⟩
  intro x m hxproc hnode hterm hno
  have hprocEq : (processNode acc v path n).processed = v :: acc.processed :=
      processNode_processed acc v path n
  rw [hprocEq] at hxproc
  rcases List.mem_cons.mp hxproc with hxv | hxold
  · subst x
    have hmn : m = n := by
        unfold NodeAt at hnode
        exact lookup_some_same hnode hlook
    subst m
    exact processNode_new_classified g acc v path n hlook hterm hno
  · have hold := hg.classified x m hxold hnode hterm hno
    have hmono := processNode_report_mono acc v path n x
    refine ⟨?_, ?_, ?_⟩
    · intro hw
      exact hmono.1 (hold.1 hw)
    · intro hf hu
      exact hmono.2.1 (hold.2.1 hf hu)
    · intro hf hnu
      exact hmono.2.2 (hold.2.2 hf hnu)

theorem fuel_after_enqueue {fuel N vLen rLen qLen vNewLen : Nat}
    (hf : fuel + vLen = N + rLen)
    (hbal : qLen + vLen = rLen + vNewLen)
    (hq : rLen ≤ qLen)
    (hv : vLen ≤ vNewLen) :
    fuel + vNewLen = N + qLen := by
  have _ := hq
  have _ := hv
  omega

structure RunInv (g : Graph) (fuel : Nat)
    (queue : List (Nat × List Nat)) (visited : List Nat) (acc : Result) : Prop where
  accGood : GoodAcc g acc
  visitedNodup : NoDupNat visited
  visitedLt : AllLt g.nodes.length visited
  entryVisited : g.entry ∈ visited
  queueNodup : NoDupNat (QueueVertices queue)
  queueSubset : ∀ x, x ∈ QueueVertices queue → x ∈ visited
  processedSubset : ∀ x, x ∈ acc.processed → x ∈ visited
  queueNotProcessed : ∀ x, x ∈ QueueVertices queue → x ∉ acc.processed
  visitedCovered : ∀ x, x ∈ visited → x ∈ acc.processed ∨ x ∈ QueueVertices queue
  queueWitness : ∀ item, item ∈ queue → RevPathFrom g g.entry item.1 item.2
  processedSucc : ∀ u, u ∈ acc.processed → ∀ w, Step g u w → w ∈ visited
  fuelEq : fuel + visited.length = g.nodes.length + queue.length

structure Closed (g : Graph) (acc : Result) : Prop where
  good : GoodAcc g acc
  processedExact : ∀ v, v ∈ acc.processed ↔ Reachable g v

theorem runInv_initial (g : Graph) (hvalid : ValidGraph g) :
    RunInv g g.nodes.length [(g.entry, [g.entry])] [g.entry] initialResult := by
  have hgood : GoodAcc g initialResult := goodAcc_initial g
  have hvisNodup : NoDupNat [g.entry] := by
      change g.entry ∉ [] ∧ NoDupNat []
      exact ⟨by simp, trivial⟩
  have hvisLt : AllLt g.nodes.length [g.entry] := by
      intro x hx
      have hx' : x = g.entry := by simpa using hx
      rw [hx']
      exact hvalid.1
  have hentryVisited : g.entry ∈ [g.entry] :=
      List.mem_cons.mpr (Or.inl rfl)
  have hqueueNodup : NoDupNat (QueueVertices [(g.entry, [g.entry])]) := by
      change NoDupNat (g.entry :: QueueVertices [])
      exact ⟨by simp [QueueVertices], by simp [QueueVertices, NoDupNat]⟩
  have hqueueSubset : ∀ x, x ∈ QueueVertices [(g.entry, [g.entry])] → x ∈ [g.entry] := by
      intro x hx
      have hx' : x = g.entry := by simpa [QueueVertices] using hx
      rw [hx']
      exact List.mem_cons.mpr (Or.inl rfl)
  have hprocessedSubset : ∀ x, x ∈ initialResult.processed → x ∈ [g.entry] := by
      intro x hx
      simp [initialResult] at hx
  have hqueueNotProcessed : ∀ x, x ∈ QueueVertices [(g.entry, [g.entry])] →
      x ∉ initialResult.processed := by
      intro x hx hproc
      simp [initialResult] at hproc
  have hvisitedCovered : ∀ x, x ∈ [g.entry] →
      x ∈ initialResult.processed ∨ x ∈ QueueVertices [(g.entry, [g.entry])] := by
      intro x hx
      right
      have hx' : x = g.entry := by simpa using hx
      rw [hx']
      change g.entry ∈ g.entry :: QueueVertices []
      exact List.mem_cons.mpr (Or.inl rfl)
  have hqueueWitness : ∀ item, item ∈ [(g.entry, [g.entry])] →
      RevPathFrom g g.entry item.1 item.2 := by
      intro item hitem
      cases item with
      | mk v path =>
          have heq : (v, path) = (g.entry, [g.entry]) := by simpa using hitem
          cases heq
          exact RevPathFrom.here
  have hprocessedSucc : ∀ u, u ∈ initialResult.processed →
      ∀ w, Step g u w → w ∈ [g.entry] := by
      intro u hu
      simp [initialResult] at hu
  have hfuel : g.nodes.length + [g.entry].length =
      g.nodes.length + [(g.entry, [g.entry])].length := by
      simp
  exact {
    accGood := hgood,
    visitedNodup := hvisNodup,
    visitedLt := hvisLt,
    entryVisited := hentryVisited,
    queueNodup := hqueueNodup,
    queueSubset := hqueueSubset,
    processedSubset := hprocessedSubset,
    queueNotProcessed := hqueueNotProcessed,
    visitedCovered := hvisitedCovered,
    queueWitness := hqueueWitness,
    processedSucc := hprocessedSucc,
    fuelEq := hfuel
  }

theorem runInv_step {g : Graph} (hvalid : ValidGraph g)
    {fuel v : Nat} {path : List Nat} {rest : List (Nat × List Nat)}
    {visited : List Nat} {acc : Result} {node : Node}
    (hinv : RunInv g (Nat.succ fuel) ((v, path) :: rest) visited acc)
    (hnode : lookupNode v g.nodes = some node) :
    RunInv g fuel
      (enqueueTargets path (scanForNode node).enabled rest visited).1
      (enqueueTargets path (scanForNode node).enabled rest visited).2
      (processNode acc v path node) := by
  let sc : EdgeScan := scanForNode node
  let enq : List (Nat × List Nat) × List Nat :=
      enqueueTargets path sc.enabled rest visited
  change RunInv g fuel enq.1 enq.2 (processNode acc v path node)
  have hvQ : v ∈ QueueVertices ((v, path) :: rest) := by
      change v ∈ v :: QueueVertices rest
      exact List.mem_cons.mpr (Or.inl rfl)
  have hvVisited : v ∈ visited := hinv.queueSubset v hvQ
  have hvNotProc : v ∉ acc.processed := hinv.queueNotProcessed v hvQ
  have hpair : (v, path) ∈ ((v, path) :: rest) :=
      List.mem_cons.mpr (Or.inl rfl)
  have hvWitness : RevPathFrom g g.entry v path := hinv.queueWitness (v, path) hpair
  have hqhead : NoDupNat (v :: QueueVertices rest) := by
      simpa [QueueVertices] using hinv.queueNodup
  have hvNotRest : v ∉ QueueVertices rest := hqhead.1
  have hrestNodup : NoDupNat (QueueVertices rest) := hqhead.2
  have hrestSubset : ∀ x, x ∈ QueueVertices rest → x ∈ visited := by
      intro x hx
      apply hinv.queueSubset x
      change x ∈ v :: QueueVertices rest
      exact List.mem_cons.mpr (Or.inr hx)
  have haccGood : GoodAcc g (processNode acc v path node) :=
      goodAcc_process hinv.accGood hvNotProc hnode hvWitness
  have hvisNodupNew : NoDupNat enq.2 :=
      enqueue_visited_nodup path sc.enabled rest visited hinv.visitedNodup
  have hscanAll : ∀ t, t ∈ sc.enabled → t < g.nodes.length :=
      scanForNode_enabled_allLt hvalid hnode
  have hvisLtNew : AllLt g.nodes.length enq.2 :=
      enqueue_visited_allLt path sc.enabled rest visited g.nodes.length hinv.visitedLt hscanAll
  have hEntryVisitedNew : g.entry ∈ enq.2 :=
      enqueue_visited_old path sc.enabled rest visited g.entry hinv.entryVisited
  have hQueueNodupNew : NoDupNat (QueueVertices enq.1) :=
      enqueue_queue_nodup path sc.enabled rest visited hrestNodup hinv.visitedNodup hrestSubset
  have hQueueSubsetNew : ∀ x, x ∈ QueueVertices enq.1 → x ∈ enq.2 :=
      enqueue_queue_subset_visited path sc.enabled rest visited hrestSubset
  have hprocEq : (processNode acc v path node).processed = v :: acc.processed :=
      processNode_processed acc v path node
  have hProcessedSubsetNew : ∀ x, x ∈ (processNode acc v path node).processed → x ∈ enq.2 := by
      intro x hx
      rw [hprocEq] at hx
      rcases List.mem_cons.mp hx with hxv | hxold
      · subst x
        exact enqueue_visited_old path sc.enabled rest visited v hvVisited
      · exact enqueue_visited_old path sc.enabled rest visited x
          (hinv.processedSubset x hxold)
  have hQueueNotProcNew : ∀ x, x ∈ QueueVertices enq.1 →
      x ∉ (processNode acc v path node).processed := by
      intro x hxQ hxProc
      rw [hprocEq] at hxProc
      have hmem := enqueue_queue_mem_old_or_not_visited path sc.enabled rest visited x hxQ
      rcases hmem with hold | hnotOld
      · have hxOldQ : x ∈ QueueVertices ((v, path) :: rest) := by
            change x ∈ v :: QueueVertices rest
            exact List.mem_cons.mpr (Or.inr hold)
        have hxNotOldProc : x ∉ acc.processed := hinv.queueNotProcessed x hxOldQ
        have hxNotV : x ≠ v := by
            intro hxv
            apply hvNotRest
            rw [hxv] at hold
            exact hold
        rcases List.mem_cons.mp hxProc with hxv | hxoldproc
        · exact hxNotV hxv
        · exact hxNotOldProc hxoldproc
      · have hxNotOldProc : x ∉ acc.processed := by
            intro hp
            exact hnotOld (hinv.processedSubset x hp)
        have hxNotV : x ≠ v := by
            intro hxv
            apply hnotOld
            rw [hxv]
            exact hvVisited
        rcases List.mem_cons.mp hxProc with hxv | hxoldproc
        · exact hxNotV hxv
        · exact hxNotOldProc hxoldproc
  have hVisitedCoveredNew : ∀ x, x ∈ enq.2 →
      x ∈ (processNode acc v path node).processed ∨ x ∈ QueueVertices enq.1 := by
      intro x hxNew
      by_cases hxOldVis : x ∈ visited
      · rcases hinv.visitedCovered x hxOldVis with hxOldProc | hxOldQ
        · left
          rw [hprocEq]
          exact List.mem_cons.mpr (Or.inr hxOldProc)
        · have hxOldHead : x ∈ v :: QueueVertices rest := by
              simpa [QueueVertices] using hxOldQ
          rcases List.mem_cons.mp hxOldHead with hxv | hxRestQ
          · left
            rw [hprocEq]
            rw [hxv]
            exact List.mem_cons.mpr (Or.inl rfl)
          · right
            rcases (mem_queueVertices_iff x rest).mp hxRestQ with ⟨w, hwitem⟩
            have hwNew := enqueue_queue_old path sc.enabled rest visited (x, w) hwitem
            exact (mem_queueVertices_iff x enq.1).mpr ⟨w, hwNew⟩
      · right
        exact enqueue_visited_new_in_queue path sc.enabled rest visited x hxNew hxOldVis
  have hstepEnabled : ∀ t, t ∈ sc.enabled → Step g v t :=
      scanForNode_enabled_step hnode
  have hRestWitness : ∀ item, item ∈ rest →
      RevPathFrom g g.entry item.1 item.2 := by
      intro item hitem
      exact hinv.queueWitness item (List.mem_cons.mpr (Or.inr hitem))
  have hQueueWitnessNew : ∀ item, item ∈ enq.1 →
      RevPathFrom g g.entry item.1 item.2 :=
      enqueue_queue_witness g g.entry v path sc.enabled rest visited
        hvWitness hstepEnabled hRestWitness
  have hProcessedSuccNew : ∀ u, u ∈ (processNode acc v path node).processed →
      ∀ w, Step g u w → w ∈ enq.2 := by
      intro u hu w hstep
      rw [hprocEq] at hu
      rcases List.mem_cons.mp hu with huv | huold
      · subst u
        have hwEnabled : w ∈ sc.enabled := by
            rcases hstep with ⟨n', e, hlook', ht', he', hev', htg'⟩
            have hn' : n' = node := lookup_some_same hlook' hnode
            subst n'
            have hsc : sc = scanEdges node.state node.edges := by
                change scanForNode node = scanEdges node.state node.edges
                simp [scanForNode, ht']
            have hmemt : e.target ∈ (scanEdges node.state node.edges).enabled :=
                scan_enabled_mem_of_satisfied he' hev'
            rw [hsc]
            rw [← htg']
            exact hmemt
        exact enqueue_targets_visited path sc.enabled rest visited w hwEnabled
      · exact enqueue_visited_old path sc.enabled rest visited w
          (hinv.processedSucc u huold w hstep)
  have hbal := enqueue_balance path sc.enabled rest visited
  have hqgrow := enqueue_queue_length_ge path sc.enabled rest visited
  have hvgrow := enqueue_visited_length_ge path sc.enabled rest visited
  have hfold := hinv.fuelEq
  simp only [List.length_cons] at hfold
  have hf2 : fuel + visited.length = g.nodes.length + rest.length := by
      omega
  have hNewFuel : fuel + enq.2.length = g.nodes.length + enq.1.length :=
      fuel_after_enqueue hf2 hbal hqgrow hvgrow
  exact {
    accGood := haccGood,
    visitedNodup := hvisNodupNew,
    visitedLt := hvisLtNew,
    entryVisited := hEntryVisitedNew,
    queueNodup := hQueueNodupNew,
    queueSubset := hQueueSubsetNew,
    processedSubset := hProcessedSubsetNew,
    queueNotProcessed := hQueueNotProcNew,
    visitedCovered := hVisitedCoveredNew,
    queueWitness := hQueueWitnessNew,
    processedSucc := hProcessedSuccNew,
    fuelEq := hNewFuel
  }

theorem closed_of_queue_nil {g : Graph} {fuel : Nat} {visited : List Nat} {acc : Result}
    (hinv : RunInv g fuel [] visited acc) : Closed g acc := by
  have hvisToProc : ∀ x, x ∈ visited → x ∈ acc.processed := by
      intro x hx
      rcases hinv.visitedCovered x hx with hp | hq
      · exact hp
      · simp [QueueVertices] at hq
  have hroot : g.entry ∈ acc.processed := hvisToProc g.entry hinv.entryVisited
  refine ⟨hinv.accGood, ?_⟩
  intro v
  constructor
  · intro hp
    exact hinv.accGood.base.processedReach v hp
  · intro hr
    rcases hr with ⟨p, hp⟩
    induction hp with
    | here => exact hroot
    | extend hstep hprev ih =>
        exact hvisToProc _ (hinv.processedSucc _ ih _ hstep)

theorem runAux_closed (g : Graph) (hvalid : ValidGraph g) :
    ∀ (fuel : Nat) (queue : List (Nat × List Nat)) (visited : List Nat) (acc : Result),
      RunInv g fuel queue visited acc →
      Closed g (runAux g fuel queue visited acc) := by
  intro fuel
  induction fuel with
  | zero =>
      intro queue visited acc hinv
      have hVle : visited.length ≤ g.nodes.length :=
          nodup_length_le_of_allLt g.nodes.length visited hinv.visitedNodup hinv.visitedLt
      have hqlen : queue.length = 0 := by
          have hf := hinv.fuelEq
          omega
      have hqnil : queue = [] := nil_of_length_zero queue hqlen
      have hinv' : RunInv g 0 [] visited acc := by
          simpa [hqnil] using hinv
      have hrun : runAux g 0 [] visited acc = acc := by rfl
      rw [hqnil, hrun]
      exact closed_of_queue_nil hinv'
  | succ f ih =>
      intro queue visited acc hinv
      rcases queue with _ | ⟨⟨v, path⟩, rest⟩
      · have hrun : runAux g (Nat.succ f) [] visited acc = acc := by rfl
        rw [hrun]
        exact closed_of_queue_nil hinv
      · have hvQ : v ∈ QueueVertices ((v, path) :: rest) := by
            change v ∈ v :: QueueVertices rest
            exact List.mem_cons.mpr (Or.inl rfl)
        have hvVisited : v ∈ visited := hinv.queueSubset v hvQ
        have hvLt : v < g.nodes.length := hinv.visitedLt v hvVisited
        rcases lookup_some_of_lt_length v g.nodes hvLt with ⟨node, hnode⟩
        have hrun : runAux g (Nat.succ f) ((v, path) :: rest) visited acc =
            runAux g f
              (enqueueTargets path (scanForNode node).enabled rest visited).1
              (enqueueTargets path (scanForNode node).enabled rest visited).2
              (processNode acc v path node) := by
            simp [runAux, hnode]
        have hstepInv : RunInv g f
            (enqueueTargets path (scanForNode node).enabled rest visited).1
            (enqueueTargets path (scanForNode node).enabled rest visited).2
            (processNode acc v path node) :=
            runInv_step hvalid hinv hnode
        rw [hrun]
        exact ih _ _ _ hstepInv

theorem traversal_closed {g : Graph} (hvalid : ValidGraph g) :
    Closed g (traverse g) := by
  unfold traverse
  exact runAux_closed g hvalid g.nodes.length [(g.entry, [g.entry])] [g.entry]
    initialResult (runInv_initial g hvalid)

theorem waitingAt_not_pendingAt {g : Graph} {v : Nat}
    (hw : WaitingAt g v) (hp : PendingAt g v) : False := by
  rcases hw with ⟨n1, hst1, hwtrue⟩
  rcases hp with ⟨n2, hst2, hwfalse, _⟩
  have hn : n1 = n2 := nodeAt_unique hst1.nodeAt hst2.nodeAt
  subst n2
  rw [hwtrue] at hwfalse
  cases hwfalse

theorem waitingAt_not_dead {g : Graph} {v : Nat}
    (hw : WaitingAt g v) (hd : DeadAt g v) : False := by
  rcases hw with ⟨n1, hst1, hwtrue⟩
  rcases hd with ⟨n2, hst2, hwfalse, _⟩
  have hn : n1 = n2 := nodeAt_unique hst1.nodeAt hst2.nodeAt
  subst n2
  rw [hwtrue] at hwfalse
  cases hwfalse

theorem pendingAt_not_dead {g : Graph} {v : Nat}
    (hp : PendingAt g v) (hd : DeadAt g v) : False := by
  rcases hp with ⟨n1, hst1, _, hU⟩
  rcases hd with ⟨n2, hst2, _, hall⟩
  have hn : n1 = n2 := nodeAt_unique hst1.nodeAt hst2.nodeAt
  subst n2
  rcases hU with ⟨nU, e, hlookU, _, heU, hevU⟩
  have hnU : nU = n1 := lookup_some_same hlookU hst1.nodeAt
  subst nU
  have hden := hall e heU
  rw [hevU] at hden
  cases hden

theorem stuck_trichotomy {g : Graph} {v : Nat} {n : Node} (hst : AtStuck g v n) :
    (n.waitable = true ∧ WaitingAt g v) ∨
    (n.waitable = false ∧ HasUndecidedOut g v ∧ PendingAt g v) ∨
    (n.waitable = false ∧ ¬ HasUndecidedOut g v ∧ DeadAt g v) := by
  cases hw : n.waitable with
  | true =>
      left
      exact ⟨rfl, ⟨n, hst, hw⟩⟩
  | false =>
      by_cases hu : HasUndecidedOut g v
      · right
        left
        exact ⟨rfl, hu, ⟨n, hst, hw, hu⟩⟩
      · right
        right
        have hall : ∀ e, e ∈ n.edges →
            guardEval n.state e.guard = GuardStatus.denied := by
            intro e he
            have hns : guardEval n.state e.guard ≠ GuardStatus.satisfied := by
                intro hs
                apply hst.noEnabled
                exact ⟨n, e, hst.nodeAt, hst.nonterminal, he, hs⟩
            have hnu : guardEval n.state e.guard ≠ GuardStatus.undecided := by
                intro hval
                apply hu
                exact ⟨n, e, hst.nodeAt, hst.nonterminal, he, hval⟩
            cases hval : guardEval n.state e.guard with
            | satisfied => exact False.elim (hns hval)
            | denied => rfl
            | undecided => exact False.elim (hnu hval)
        exact ⟨rfl, hu, ⟨n, hst, hw, hall⟩⟩

theorem terminal_not_stuck {g : Graph} {v : Nat}
    (hterm : ∃ n, NodeAt g v n ∧ n.terminal = true) :
    ¬ StuckVertex g v := by
  intro hs
  rcases hs with ⟨n1, hst⟩
  rcases hterm with ⟨n2, hn2, ht2⟩
  have hn : n1 = n2 := nodeAt_unique hst.nodeAt hn2
  have hfalse : n1.terminal = false := hst.nonterminal
  rw [hn, ht2] at hfalse
  cases hfalse

theorem waitingAt_not_guaranteed {g : Graph} {v : Nat}
    (hw : WaitingAt g v) : ¬ GuaranteedComplete g v := by
  intro hg
  rcases hw with ⟨n1, hst, _⟩
  rcases hg with ⟨_, n2, hn2, ht2⟩
  have hn : n1 = n2 := nodeAt_unique hst.nodeAt hn2
  have hfalse : n1.terminal = false := hst.nonterminal
  rw [hn, ht2] at hfalse
  cases hfalse

theorem traversal_reports_sound {g : Graph} (hvalid : ValidGraph g) :
    (∀ r, r ∈ (traverse g).waiting →
        RevPathFrom g g.entry r.vertex r.witness ∧ WaitingAt g r.vertex) ∧
    (∀ r, r ∈ (traverse g).undecided →
        RevPathFrom g g.entry r.vertex r.witness ∧ PendingAt g r.vertex) ∧
    (∀ r, r ∈ (traverse g).dead →
        RevPathFrom g g.entry r.vertex r.witness ∧ DeadAt g r.vertex) := by
  have hc := traversal_closed hvalid
  exact ⟨hc.good.base.soundWaiting, hc.good.base.soundUndecided, hc.good.base.soundDead⟩

theorem traversal_reports_complete {g : Graph} (hvalid : ValidGraph g) :
    ∀ v, StuckVertex g v →
      (WaitingAt g v ∧ ReportAt (traverse g).waiting v) ∨
      (PendingAt g v ∧ ReportAt (traverse g).undecided v) ∨
      (DeadAt g v ∧ ReportAt (traverse g).dead v) := by
  intro v hv
  have hc := traversal_closed hvalid
  rcases hv with ⟨n, hst⟩
  have hproc : v ∈ (traverse g).processed := (hc.processedExact v).2 hst.reachable
  have hold := hc.good.classified v n hproc hst.nodeAt hst.nonterminal hst.noEnabled
  rcases stuck_trichotomy hst with hwait | hpending | hdead
  · left
    exact ⟨hwait.2, hold.1 hwait.1⟩
  · right
    left
    exact ⟨hpending.2.2, hold.2.1 hpending.1 hpending.2.1⟩
  · right
    right
    exact ⟨hdead.2.2, hold.2.2 hdead.1 hdead.2.1⟩

theorem traversal_reports_exclusive {g : Graph} (hvalid : ValidGraph g) :
    (∀ v, ReportAt (traverse g).waiting v →
        ¬ ReportAt (traverse g).undecided v ∧ ¬ ReportAt (traverse g).dead v) ∧
    (∀ v, ReportAt (traverse g).undecided v →
        ¬ ReportAt (traverse g).waiting v ∧ ¬ ReportAt (traverse g).dead v) ∧
    (∀ v, ReportAt (traverse g).dead v →
        ¬ ReportAt (traverse g).waiting v ∧ ¬ ReportAt (traverse g).undecided v) := by
  have hc := traversal_closed hvalid
  have hW : ∀ v, ReportAt (traverse g).waiting v → WaitingAt g v := by
      intro v hv
      rcases hv with ⟨r, hr, hrv⟩
      have hs := (hc.good.base.soundWaiting r hr).2
      rwa [hrv] at hs
  have hU : ∀ v, ReportAt (traverse g).undecided v → PendingAt g v := by
      intro v hv
      rcases hv with ⟨r, hr, hrv⟩
      have hs := (hc.good.base.soundUndecided r hr).2
      rwa [hrv] at hs
  have hD : ∀ v, ReportAt (traverse g).dead v → DeadAt g v := by
      intro v hv
      rcases hv with ⟨r, hr, hrv⟩
      have hs := (hc.good.base.soundDead r hr).2
      rwa [hrv] at hs
  refine ⟨?_, ?_, ?_⟩
  · intro v hw
    refine ⟨?_, ?_⟩
    · intro hu
      exact waitingAt_not_pendingAt (hW v hw) (hU v hu)
    · intro hd
      exact waitingAt_not_dead (hW v hw) (hD v hd)
  · intro v hu
    refine ⟨?_, ?_⟩
    · intro hw
      exact waitingAt_not_pendingAt (hW v hw) (hU v hu)
    · intro hd
      exact pendingAt_not_dead (hU v hu) (hD v hd)
  · intro v hd
    refine ⟨?_, ?_⟩
    · intro hw
      exact waitingAt_not_dead (hW v hw) (hD v hd)
    · intro hu
      exact pendingAt_not_dead (hU v hu) (hD v hd)

theorem traversal_processed_exact {g : Graph} (hvalid : ValidGraph g) :
    (∀ v, v ∈ (traverse g).processed ↔ Reachable g v) ∧
    NoDupNat (traverse g).processed := by
  have hc := traversal_closed hvalid
  exact ⟨hc.processedExact, hc.good.base.processedNodup⟩

theorem traversal_cost_accounting {g : Graph} (hvalid : ValidGraph g) :
    (traverse g).cost = costOfList g (traverse g).processed ∧
    (traverse g).cost.vertices = (traverse g).processed.length := by
  have hc := traversal_closed hvalid
  constructor
  · exact hc.good.base.costExact
  · rw [hc.good.base.costExact]
    exact costOfList_vertices g (traverse g).processed

def rankCheckEdges (rank : Nat → Nat) (src : Nat) : List Edge → Bool
  | [] => true
  | e :: rest =>
      if rank src < rank e.target then rankCheckEdges rank src rest else false

theorem rankCheckEdges_sound (rank : Nat → Nat) :
    ∀ (es : List Edge) (src : Nat),
      rankCheckEdges rank src es = true →
      ∀ e, e ∈ es → rank src < rank e.target := by
  intro es
  induction es with
  | nil =>
      intro src h e he
      simp at he
  | cons a rest ih =>
      intro src h e he
      simp only [rankCheckEdges] at h
      by_cases hlt : rank src < rank a.target
      · simp only [if_pos hlt] at h
        rcases List.mem_cons.mp he with heq | hrest
        · subst e
          exact hlt
        · exact ih src h e hrest
      · simp only [if_neg hlt] at h
        cases h

def rankCheckNodes (rank : Nat → Nat) : Nat → List Node → Bool
  | _, [] => true
  | i, n :: ns =>
      if rankCheckEdges rank i n.edges then rankCheckNodes rank (i + 1) ns else false

def rankCheckGraph (g : Graph) (rank : Nat → Nat) : Bool :=
  rankCheckNodes rank 0 g.nodes

theorem rankCheckNodes_sound (rank : Nat → Nat) :
    ∀ (i : Nat) (ns : List Node),
      rankCheckNodes rank i ns = true →
      ∀ v n e, lookupNode v ns = some n → e ∈ n.edges →
        rank (i + v) < rank e.target := by
  intro i ns
  induction ns generalizing i with
  | nil =>
      intro h v n e hlook he
      simp [lookupNode] at hlook
  | cons a as ih =>
      intro h v n e hlook he
      simp only [rankCheckNodes] at h
      by_cases hhead : rankCheckEdges rank i a.edges = true
      · simp only [if_pos hhead] at h
        cases v with
        | zero =>
            have hlook0 : lookupNode 0 (a :: as) = some a := by simp [lookupNode]
            rw [hlook0] at hlook
            cases hlook
            have hres := rankCheckEdges_sound rank a.edges i hhead e he
            simpa using hres
        | succ k =>
            have hlook' : lookupNode k as = some n := by
                simpa [lookupNode] using hlook
            have hres := ih (i + 1) h k n e hlook' he
            have hEq : i + (k + 1) = i + 1 + k := by omega
            rwa [hEq]
      · simp only [if_neg hhead] at h
        cases h

theorem rankCheckGraph_sound {g : Graph} {rank : Nat → Nat}
    (h : rankCheckGraph g rank = true) :
    ∀ v n e, lookupNode v g.nodes = some n → e ∈ n.edges →
      rank v < rank e.target := by
  intro v n e hlook he
  have hres := rankCheckNodes_sound rank 0 g.nodes h v n e hlook he
  simpa using hres

def PrecedenceDAG (g : Graph) (rank : Nat → Nat) : Prop :=
  ∀ v n e, lookupNode v g.nodes = some n → e ∈ n.edges →
    rank v < rank e.target

inductive PrecWalk (g : Graph) : Nat → Nat → Prop
  | step {u v : Nat} {n : Node} {e : Edge} :
      lookupNode u g.nodes = some n → e ∈ n.edges → e.target = v →
      PrecWalk g u v
  | trans {u v w : Nat} :
      PrecWalk g u v → PrecWalk g v w → PrecWalk g u w

theorem precWalk_rank_lt {g : Graph} {rank : Nat → Nat}
    (hdag : PrecedenceDAG g rank) :
    ∀ {u v : Nat}, PrecWalk g u v → rank u < rank v := by
  intro u v hwalk
  induction hwalk with
  | step hlook he htarget =>
      have hlt := hdag _ _ _ hlook he
      rwa [htarget] at hlt
  | trans h1 h2 ih1 ih2 =>
      exact Nat.lt_trans ih1 ih2

theorem precedenceDAG_acyclic {g : Graph} {rank : Nat → Nat}
    (hdag : PrecedenceDAG g rank) :
    ∀ u, ¬ PrecWalk g u u := by
  intro u hwalk
  have hlt := precWalk_rank_lt hdag hwalk
  omega

def edgeTargetsLt (bound : Nat) : List Edge → Bool
  | [] => true
  | e :: rest =>
      if e.target < bound then edgeTargetsLt bound rest else false

def nodesTargetsLt (bound : Nat) : List Node → Bool
  | [] => true
  | n :: rest =>
      if edgeTargetsLt bound n.edges then nodesTargetsLt bound rest else false

def validGraphCheck (g : Graph) : Bool :=
  if g.entry < g.nodes.length then
    nodesTargetsLt g.nodes.length g.nodes
  else false

theorem edgeTargetsLt_sound (bound : Nat) :
    ∀ (es : List Edge), edgeTargetsLt bound es = true →
      ∀ e, e ∈ es → e.target < bound := by
  intro es
  induction es with
  | nil =>
      intro h e he
      simp at he
  | cons a rest ih =>
      intro h e he
      simp only [edgeTargetsLt] at h
      by_cases hlt : a.target < bound
      · simp only [if_pos hlt] at h
        rcases List.mem_cons.mp he with heq | hrest
        · subst e
          exact hlt
        · exact ih h e hrest
      · simp only [if_neg hlt] at h
        cases h

theorem nodesTargetsLt_sound (bound : Nat) :
    ∀ (ns : List Node) (v : Nat) (n : Node),
      nodesTargetsLt bound ns = true →
      lookupNode v ns = some n →
      ∀ e, e ∈ n.edges → e.target < bound := by
  intro ns
  induction ns with
  | nil =>
      intro v n h vlook e he
      simp [lookupNode] at vlook
  | cons a as ih =>
      intro v n h vlook e he
      simp only [nodesTargetsLt] at h
      by_cases hhead : edgeTargetsLt bound a.edges = true
      · simp only [if_pos hhead] at h
        cases v with
        | zero =>
            have hv0 : lookupNode 0 (a :: as) = some a := by simp [lookupNode]
            rw [hv0] at vlook
            cases vlook
            exact edgeTargetsLt_sound bound a.edges hhead e he
        | succ k =>
            have hlook' : lookupNode k as = some n := by
                simpa [lookupNode] using vlook
            exact ih k n h hlook' e he
      · simp only [if_neg hhead] at h
        cases h

theorem validGraphCheck_sound {g : Graph} (h : validGraphCheck g = true) :
    ValidGraph g := by
  unfold validGraphCheck at h
  by_cases hentry : g.entry < g.nodes.length
  · simp only [if_pos hentry] at h
    refine ⟨hentry, ?_⟩
    intro v n hlook e he
    exact nodesTargetsLt_sound g.nodes.length g.nodes v n h hlook e he
  · simp only [if_neg hentry] at h
    cases h

def allowGuard : Guard :=
  { perms := [], mutex := [], earliest := 0, bypass := Bypass.allow }

def unknownGuard : Guard :=
  { perms := [], mutex := [], earliest := 0, bypass := Bypass.unknown }

def mutexGuard (rs : List Nat) : Guard :=
  { perms := [], mutex := rs, earliest := 0, bypass := Bypass.deny }

def emptyState : State :=
  { perms := [], occupied := [], clock := 0 }

def heldState : State :=
  { perms := [], occupied := [1, 2], clock := 0 }

def exEdge01 : Edge := { target := 1, guard := allowGuard }
def exEdge02 : Edge := { target := 2, guard := allowGuard }
def exEdge03 : Edge := { target := 3, guard := allowGuard }
def exEdge04 : Edge := { target := 4, guard := allowGuard }
def exEdge05 : Edge := { target := 5, guard := allowGuard }
def exEdge13 : Edge := { target := 3, guard := unknownGuard }
def exEdge23 : Edge := { target := 3, guard := mutexGuard [2] }
def exEdge43 : Edge := { target := 3, guard := unknownGuard }
def exEdge53 : Edge := { target := 3, guard := mutexGuard [1] }

def exRoot : Node :=
  { terminal := false, waitable := false, state := emptyState,
    edges := [exEdge01, exEdge02, exEdge03, exEdge04, exEdge05] }

def exWait : Node :=
  { terminal := false, waitable := true, state := emptyState,
    edges := [exEdge13] }

def exHoldA : Node :=
  { terminal := false, waitable := false, state := heldState,
    edges := [exEdge23] }

def exDone : Node :=
  { terminal := true, waitable := false, state := emptyState,
    edges := [] }

def exPending : Node :=
  { terminal := false, waitable := false, state := emptyState,
    edges := [exEdge43] }

def exHoldB : Node :=
  { terminal := false, waitable := false, state := heldState,
    edges := [exEdge53] }

def exampleGraph : Graph :=
  { entry := 0,
    nodes := [exRoot, exWait, exHoldA, exDone, exPending, exHoldB] }

def exampleRank : Nat → Nat
  | 0 => 0
  | 3 => 2
  | _ => 1

theorem lookup_ex_0 : lookupNode 0 exampleGraph.nodes = some exRoot := by
  simp [exampleGraph, lookupNode]

theorem lookup_ex_1 : lookupNode 1 exampleGraph.nodes = some exWait := by
  simp [exampleGraph, lookupNode]

theorem lookup_ex_2 : lookupNode 2 exampleGraph.nodes = some exHoldA := by
  simp [exampleGraph, lookupNode]

theorem lookup_ex_3 : lookupNode 3 exampleGraph.nodes = some exDone := by
  simp [exampleGraph, lookupNode]

theorem lookup_ex_4 : lookupNode 4 exampleGraph.nodes = some exPending := by
  simp [exampleGraph, lookupNode]

theorem lookup_ex_5 : lookupNode 5 exampleGraph.nodes = some exHoldB := by
  simp [exampleGraph, lookupNode]

theorem eval_allowGuard (s : State) :
    guardEval s allowGuard = GuardStatus.satisfied := rfl

theorem eval_unknownGuard (s : State) :
    guardEval s unknownGuard = GuardStatus.undecided := rfl

theorem eval_exEdge13 :
    guardEval exWait.state exEdge13.guard = GuardStatus.undecided := rfl

theorem eval_exEdge23 :
    guardEval exHoldA.state exEdge23.guard = GuardStatus.denied := rfl

theorem eval_exEdge43 :
    guardEval exPending.state exEdge43.guard = GuardStatus.undecided := rfl

theorem eval_exEdge53 :
    guardEval exHoldB.state exEdge53.guard = GuardStatus.denied := rfl

theorem step_root_edge (e : Edge) (he : e ∈ exRoot.edges)
    (hev : guardEval exRoot.state e.guard = GuardStatus.satisfied) :
    Step exampleGraph 0 e.target := by
  refine ⟨exRoot, e, ?_, ?_, he, hev, rfl⟩
  · exact lookup_ex_0
  · rfl

theorem reachable_ex_1 : Reachable exampleGraph 1 := by
  refine ⟨[1, 0], ?_⟩
  apply RevPathFrom.extend
  · exact step_root_edge exEdge01 (by simp [exRoot]) (eval_allowGuard _)
  · exact RevPathFrom.here

theorem reachable_ex_2 : Reachable exampleGraph 2 := by
  refine ⟨[2, 0], ?_⟩
  apply RevPathFrom.extend
  · exact step_root_edge exEdge02 (by simp [exRoot]) (eval_allowGuard _)
  · exact RevPathFrom.here

theorem reachable_ex_3 : Reachable exampleGraph 3 := by
  refine ⟨[3, 0], ?_⟩
  apply RevPathFrom.extend
  · exact step_root_edge exEdge03 (by simp [exRoot]) (eval_allowGuard _)
  · exact RevPathFrom.here

theorem reachable_ex_4 : Reachable exampleGraph 4 := by
  refine ⟨[4, 0], ?_⟩
  apply RevPathFrom.extend
  · exact step_root_edge exEdge04 (by simp [exRoot]) (eval_allowGuard _)
  · exact RevPathFrom.here

theorem reachable_ex_5 : Reachable exampleGraph 5 := by
  refine ⟨[5, 0], ?_⟩
  apply RevPathFrom.extend
  · exact step_root_edge exEdge05 (by simp [exRoot]) (eval_allowGuard _)
  · exact RevPathFrom.here

theorem not_hasEnabledOut_of_no_satisfied {g : Graph} {v : Nat} {n : Node}
    (hlook : lookupNode v g.nodes = some n)
    (hnone : ∀ e, e ∈ n.edges → guardEval n.state e.guard ≠ GuardStatus.satisfied) :
    ¬ HasEnabledOut g v := by
  intro h
  rcases h with ⟨n', e, hlook', _, he, hev⟩
  have hn : n' = n := lookup_some_same hlook' hlook
  subst n'
  exact (hnone e he) hev

theorem hno_ex_1 : ¬ HasEnabledOut exampleGraph 1 := by
  apply not_hasEnabledOut_of_no_satisfied lookup_ex_1
  intro e he
  have he' : e = exEdge13 := by simpa [exWait] using he
  subst e
  rw [eval_exEdge13]
  intro h
  cases h

theorem hno_ex_2 : ¬ HasEnabledOut exampleGraph 2 := by
  apply not_hasEnabledOut_of_no_satisfied lookup_ex_2
  intro e he
  have he' : e = exEdge23 := by simpa [exHoldA] using he
  subst e
  rw [eval_exEdge23]
  intro h
  cases h

theorem hno_ex_4 : ¬ HasEnabledOut exampleGraph 4 := by
  apply not_hasEnabledOut_of_no_satisfied lookup_ex_4
  intro e he
  have he' : e = exEdge43 := by simpa [exPending] using he
  subst e
  rw [eval_exEdge43]
  intro h
  cases h

theorem hno_ex_5 : ¬ HasEnabledOut exampleGraph 5 := by
  apply not_hasEnabledOut_of_no_satisfied lookup_ex_5
  intro e he
  have he' : e = exEdge53 := by simpa [exHoldB] using he
  subst e
  rw [eval_exEdge53]
  intro h
  cases h

theorem hasUndecided_ex_1 : HasUndecidedOut exampleGraph 1 := by
  refine ⟨exWait, exEdge13, lookup_ex_1, rfl, ?_, eval_exEdge13⟩
  simp [exWait]

theorem hasUndecided_ex_4 : HasUndecidedOut exampleGraph 4 := by
  refine ⟨exPending, exEdge43, lookup_ex_4, rfl, ?_, eval_exEdge43⟩
  simp [exPending]

theorem allDenied_ex_2 :
    ∀ e, e ∈ exHoldA.edges →
      guardEval exHoldA.state e.guard = GuardStatus.denied := by
  intro e he
  have he' : e = exEdge23 := by simpa [exHoldA] using he
  subst e
  exact eval_exEdge23

theorem allDenied_ex_5 :
    ∀ e, e ∈ exHoldB.edges →
      guardEval exHoldB.state e.guard = GuardStatus.denied := by
  intro e he
  have he' : e = exEdge53 := by simpa [exHoldB] using he
  subst e
  exact eval_exEdge53

theorem example_stuck_1 : AtStuck exampleGraph 1 exWait :=
  { reachable := reachable_ex_1,
    nodeAt := lookup_ex_1,
    nonterminal := rfl,
    noEnabled := hno_ex_1 }

theorem example_stuck_2 : AtStuck exampleGraph 2 exHoldA :=
  { reachable := reachable_ex_2,
    nodeAt := lookup_ex_2,
    nonterminal := rfl,
    noEnabled := hno_ex_2 }

theorem example_stuck_4 : AtStuck exampleGraph 4 exPending :=
  { reachable := reachable_ex_4,
    nodeAt := lookup_ex_4,
    nonterminal := rfl,
    noEnabled := hno_ex_4 }

theorem example_stuck_5 : AtStuck exampleGraph 5 exHoldB :=
  { reachable := reachable_ex_5,
    nodeAt := lookup_ex_5,
    nonterminal := rfl,
    noEnabled := hno_ex_5 }

theorem example_waiting_node : WaitingAt exampleGraph 1 :=
  ⟨exWait, example_stuck_1, rfl⟩

theorem example_pending_node : PendingAt exampleGraph 4 :=
  ⟨exPending, example_stuck_4, rfl, hasUndecided_ex_4⟩

theorem example_deadlock_A : DeadAt exampleGraph 2 :=
  ⟨exHoldA, example_stuck_2, rfl, allDenied_ex_2⟩

theorem example_deadlock_B : DeadAt exampleGraph 5 :=
  ⟨exHoldB, example_stuck_5, rfl, allDenied_ex_5⟩

theorem example_guaranteed_completion : GuaranteedComplete exampleGraph 3 :=
  ⟨reachable_ex_3, exDone, lookup_ex_3, rfl⟩

theorem example_precedence_dag :
    PrecedenceDAG exampleGraph exampleRank := by
  unfold PrecedenceDAG
  apply rankCheckGraph_sound
  decide

theorem example_precedence_acyclic :
    ∀ u, ¬ PrecWalk exampleGraph u u :=
  precedenceDAG_acyclic example_precedence_dag

theorem example_validGraph : ValidGraph exampleGraph :=
  validGraphCheck_sound (by decide)

theorem example_waiting_report :
    ReportAt (traverse exampleGraph).waiting 1 := by
  have hc := traversal_closed example_validGraph
  have hproc : 1 ∈ (traverse exampleGraph).processed :=
      (hc.processedExact 1).2 reachable_ex_1
  have hold := hc.good.classified 1 exWait hproc lookup_ex_1 rfl hno_ex_1
  exact hold.1 rfl

theorem example_pending_report :
    ReportAt (traverse exampleGraph).undecided 4 := by
  have hc := traversal_closed example_validGraph
  have hproc : 4 ∈ (traverse exampleGraph).processed :=
      (hc.processedExact 4).2 reachable_ex_4
  have hold := hc.good.classified 4 exPending hproc lookup_ex_4 rfl hno_ex_4
  exact hold.2.1 rfl hasUndecided_ex_4

theorem noUndecided_ex_2 : ¬ HasUndecidedOut exampleGraph 2 := by
  intro h
  have hscan : (scanEdges exHoldA.state exHoldA.edges).undecided = false := rfl
  have hiff := hasUndecidedOut_iff_scan_true lookup_ex_2 rfl
  have htrue : (scanEdges exHoldA.state exHoldA.edges).undecided = true := hiff.1 h
  rw [hscan] at htrue
  cases htrue

theorem noUndecided_ex_5 : ¬ HasUndecidedOut exampleGraph 5 := by
  intro h
  have hscan : (scanEdges exHoldB.state exHoldB.edges).undecided = false := rfl
  have hiff := hasUndecidedOut_iff_scan_true lookup_ex_5 rfl
  have htrue : (scanEdges exHoldB.state exHoldB.edges).undecided = true := hiff.1 h
  rw [hscan] at htrue
  cases htrue

theorem example_dead_report_2 :
    ReportAt (traverse exampleGraph).dead 2 := by
  have hc := traversal_closed example_validGraph
  have hproc : 2 ∈ (traverse exampleGraph).processed :=
      (hc.processedExact 2).2 reachable_ex_2
  have hold := hc.good.classified 2 exHoldA hproc lookup_ex_2 rfl hno_ex_2
  exact hold.2.2 rfl noUndecided_ex_2

theorem example_dead_report_5 :
    ReportAt (traverse exampleGraph).dead 5 := by
  have hc := traversal_closed example_validGraph
  have hproc : 5 ∈ (traverse exampleGraph).processed :=
      (hc.processedExact 5).2 reachable_ex_5
  have hold := hc.good.classified 5 exHoldB hproc lookup_ex_5 rfl hno_ex_5
  exact hold.2.2 rfl noUndecided_ex_5

theorem example_waiting_priority :
    WaitingAt exampleGraph 1 ∧ HasUndecidedOut exampleGraph 1 ∧
    ReportAt (traverse exampleGraph).waiting 1 ∧
    ¬ ReportAt (traverse exampleGraph).undecided 1 := by
  have hex := (traversal_reports_exclusive example_validGraph).1 1 example_waiting_report
  exact ⟨example_waiting_node, hasUndecided_ex_1, example_waiting_report, hex.1⟩

theorem example_waiting_vs_guaranteed :
    WaitingAt exampleGraph 1 ∧
    GuaranteedComplete exampleGraph 3 ∧
    ¬ WaitingAt exampleGraph 3 ∧
    ¬ StuckVertex exampleGraph 3 ∧
    ¬ GuaranteedComplete exampleGraph 1 := by
  have hnot : ¬ StuckVertex exampleGraph 3 :=
      terminal_not_stuck ⟨exDone, lookup_ex_3, rfl⟩
  have hw3 : ¬ WaitingAt exampleGraph 3 := by
      intro hw
      rcases hw with ⟨n, hst, _⟩
      exact hnot ⟨n, hst⟩
  have hg1 : ¬ GuaranteedComplete exampleGraph 1 :=
      waitingAt_not_guaranteed example_waiting_node
  exact ⟨example_waiting_node, example_guaranteed_completion, hw3, hnot, hg1⟩

theorem example_circular_deadlock :
    DeadAt exampleGraph 2 ∧ DeadAt exampleGraph 5 ∧
    ¬ WaitingAt exampleGraph 2 ∧ ¬ WaitingAt exampleGraph 5 := by
  refine ⟨example_deadlock_A, example_deadlock_B, ?_, ?_⟩
  · intro hw
    exact waitingAt_not_dead hw example_deadlock_A
  · intro hw
    exact waitingAt_not_dead hw example_deadlock_B

theorem example_precedence_but_blocked :
    (∀ u, ¬ PrecWalk exampleGraph u u) ∧
    DeadAt exampleGraph 2 ∧ DeadAt exampleGraph 5 :=
  ⟨example_precedence_acyclic, example_deadlock_A, example_deadlock_B⟩

theorem traversal_correct {g : Graph} (hvalid : ValidGraph g) :
    (∀ r, r ∈ (traverse g).waiting →
        RevPathFrom g g.entry r.vertex r.witness ∧ WaitingAt g r.vertex) ∧
    (∀ r, r ∈ (traverse g).undecided →
        RevPathFrom g g.entry r.vertex r.witness ∧ PendingAt g r.vertex) ∧
    (∀ r, r ∈ (traverse g).dead →
        RevPathFrom g g.entry r.vertex r.witness ∧ DeadAt g r.vertex) ∧
    (∀ v, StuckVertex g v →
        (WaitingAt g v ∧ ReportAt (traverse g).waiting v) ∨
        (PendingAt g v ∧ ReportAt (traverse g).undecided v) ∨
        (DeadAt g v ∧ ReportAt (traverse g).dead v)) ∧
    (traverse g).cost = costOfList g (traverse g).processed := by
  have hs := traversal_reports_sound hvalid
  have hc := traversal_reports_complete hvalid
  have hcost := traversal_cost_accounting hvalid
  exact ⟨hs.1, hs.2.1, hs.2.2, hc, hcost.1⟩

end WaitVertices
