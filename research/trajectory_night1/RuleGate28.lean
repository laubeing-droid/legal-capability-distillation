import SignedQueue26

namespace RuleGate28

open SignedQueue26

-- An empty strict rule is a fact. Blockers never count as support.
inductive Kind where
  | strict | normal | blocker
  deriving DecidableEq

structure Book (p r : Nat) where
  opp : Fin p → Fin p
  head : Fin r → Fin p
  kind : Fin r → Kind
  pre : Fin r → List (Fin p)
  above : Fin r → Fin r → Bool

variable {p r : Nat}

def Ordered (b : Book p r) : Prop :=
  (∀ q, b.opp (b.opp q) = q ∧ b.opp q ≠ q) ∧ (∀ i, b.above i i = false) ∧
  ∀ i j k, b.above i j = true → b.above j k = true → b.above i k = true

def rules (b : Book p r) (q : Fin p) :=
  (List.finRange r).filter (fun i => b.head i == q)
def stricts (b : Book p r) (q : Fin p) :=
  (rules b q).filter (fun i => decide (b.kind i = Kind.strict))
def support (b : Book p r) (q : Fin p) :=
  (rules b q).filter (fun i => decide (b.kind i ≠ Kind.blocker))
def stronger (b : Book p r) (i : Fin r) :=
  (support b (b.opp (b.head i))).filter (fun j => b.above j i)

-- The sign means proof or constructive rejection, not literal complementation.
inductive Node (p r : Nat) where
  | hard (q : Fin p) | soft (q : Fin p) | backed (q : Fin p) | pass (q : Fin p)
  | strictBody (i : Fin r) | body (i : Fin r) | shield (i : Fin r)
  deriving DecidableEq

abbrev Pin (p r : Nat) := Node p r × Bool

-- Source inference clauses. Each opponent may have a different superior.
def Infer (b : Book p r) (S : Pin p r → Prop) : Pin p r → Prop
  | (.hard q,true) => ∃ i ∈ stricts b q, S (.strictBody i,true)
  | (.hard q,false) => ∀ i ∈ stricts b q, S (.strictBody i,false)
  | (.soft q,true) => S (.hard q,true) ∨ S (.pass q,true)
  | (.soft q,false) => S (.hard q,false) ∧ S (.pass q,false)
  | (.backed q,true) => ∃ i ∈ support b q, S (.body i,true)
  | (.backed q,false) => ∀ i ∈ support b q, S (.body i,false)
  | (.pass q,true) => S (.backed q,true) ∧ S (.hard (b.opp q),false) ∧
      ∀ i ∈ rules b (b.opp q), S (.shield i,true)
  | (.pass q,false) => S (.backed q,false) ∨ S (.hard (b.opp q),true) ∨
      ∃ i ∈ rules b (b.opp q), S (.shield i,false)
  | (.strictBody i,true) => ∀ q ∈ b.pre i, S (.hard q,true)
  | (.strictBody i,false) => ∃ q ∈ b.pre i, S (.hard q,false)
  | (.body i,true) => ∀ q ∈ b.pre i, S (.soft q,true)
  | (.body i,false) => ∃ q ∈ b.pre i, S (.soft q,false)
  | (.shield i,true) => S (.body i,false) ∨ ∃ j ∈ stronger b i, S (.body j,true)
  | (.shield i,false) => S (.body i,true) ∧ ∀ j ∈ stronger b i, S (.body j,false)

-- All premises must have earlier proof trees, even in a cycle.
inductive Proof (b : Book p r) : Pin p r → Prop where
  | infer (z : Pin p r) (used : Pin p r → Prop) (step : Infer b used z)
      (prior : ∀ t, used t → Proof b t) : Proof b z

-- Positive rows, then structural dualization. True means conjunction.
def base (b : Book p r) : Node p r → Bool × List (Pin p r)
  | .hard q => (false,(stricts b q).map fun i => (.strictBody i,true))
  | .soft q => (false,[(.hard q,true),(.pass q,true)])
  | .backed q => (false,(support b q).map fun i => (.body i,true))
  | .pass q => (true,(.backed q,true) :: (.hard (b.opp q),false) ::
      (rules b (b.opp q)).map fun i => (.shield i,true))
  | .strictBody i => (true,(b.pre i).map fun q => (.hard q,true))
  | .body i => (true,(b.pre i).map fun q => (.soft q,true))
  | .shield i => (false,(.body i,false) :: (stronger b i).map fun j => (.body j,true))

def flip (z : Pin p r) : Pin p r := (z.1,!z.2)

def row (b : Book p r) (z : Pin p r) :=
  let a := base b z.1
  if z.2 then a else (!a.1,a.2.map flip)

def Fires (b : Book p r) (S : Pin p r → Prop) (z : Pin p r) :=
  if (row b z).1 then ∀ t ∈ (row b z).2, S t else ∃ t ∈ (row b z).2, S t

private theorem someMap {α β : Type} {xs : List α} {f : α → β} {P : β → Prop} :
    (∃ y ∈ xs.map f, P y) ↔ ∃ x ∈ xs, P (f x) := by
  constructor
  · rintro ⟨y,hy,t⟩
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    exact ⟨x,hx,t⟩
  · rintro ⟨x,hx,t⟩
    exact ⟨f x,List.mem_map.mpr ⟨x,hx,rfl⟩,t⟩

theorem translate (b : Book p r) (S : Pin p r → Prop) (z : Pin p r) :
    Infer b S z ↔ Fires b S z := by
  rcases z with ⟨u,d⟩
  cases u <;> cases d <;>
    simp only [Infer,Fires,row,base,Bool.false_eq_true,if_false,if_true,Bool.not_true,
      Bool.not_false,List.map_cons,List.map_map,List.forall_mem_cons,List.exists_mem_cons,
      List.forall_mem_map,someMap,Function.comp_def,flip] <;> simp <;> grind

theorem weaken (b : Book p r) (S T : Pin p r → Prop)
    (h : ∀ t, S t → T t) (z : Pin p r) : Fires b S z → Fires b T z := by
  unfold Fires
  split
  · exact fun k i hi => h i (k i hi)
  · rintro ⟨i,hi,ok⟩
    exact ⟨i,hi,h i ok⟩

-- Number every tag. Lookup uses the first matching position.
def nodes (p r : Nat) : List (Node p r) :=
  (List.finRange p).map .hard ++ (List.finRange p).map .soft ++
  (List.finRange p).map .backed ++ (List.finRange p).map .pass ++
  (List.finRange r).map .strictBody ++ (List.finRange r).map .body ++
  (List.finRange r).map .shield

def pins (p r : Nat) :=
  (nodes p r).map (fun u => (u,true)) ++ (nodes p r).map (fun u => (u,false))

theorem size (p r : Nat) : (pins p r).length = 8*p + 6*r := by
  simp [pins,nodes]
  omega

theorem listed (z : Pin p r) : z ∈ pins p r := by
  rcases z with ⟨u,d⟩
  have h : u ∈ nodes p r := by cases u <;> simp [nodes]
  cases d <;> simp [pins,h]

abbrev Addr (p r : Nat) := Fin (pins p r).length

def addr (z : Pin p r) : Addr p r :=
  ⟨(pins p r).findIdx (fun t => decide (t = z)),
    List.findIdx_lt_length_of_exists (p := fun t => decide (t = z)) ⟨z,listed z,by simp⟩⟩

def readPin (i : Addr p r) : Pin p r := (pins p r)[i.val]

theorem back (z : Pin p r) : readPin (addr z) = z :=
  of_decide_eq_true (List.findIdx_getElem (xs := pins p r)
    (p := fun t => decide (t = z)) (w := (addr z).isLt))

-- Transpose the input lists without dropping repeated premises.
variable {n : Nat}

def outs (ins : Fin n → List (Fin n)) (i : Fin n) :=
  (List.finRange n).flatMap fun j => List.replicate ((ins j).count i) j

theorem incidence (ins : Fin n → List (Fin n)) (i j : Fin n) :
    (outs ins i).count j = (ins j).count i := by
  have aux (xs : List (Fin n)) :
      (xs.flatMap (fun k => List.replicate ((ins k).count i) k)).count j =
        xs.count j * (ins j).count i := by
    induction xs with
    | nil => simp
    | cons k xs ih =>
      rw [List.flatMap_cons,List.count_append,ih,List.count_replicate,List.count_cons]
      by_cases h : k = j
      · subst k
        simp [Nat.add_mul,Nat.add_comm]
      · simp [h]
  have nd : (List.finRange n).Nodup := by
    simp [List.Nodup,List.pairwise_iff_getElem]
    grind
  unfold outs
  rw [aux,nd.count,if_pos (List.mem_finRange j),Nat.one_mul]

theorem score (x : State n) (ys : List (Fin n)) :
    sum (fun i => if x i = 0 then ys.count i else 0) (List.finRange n) =
      (ys.filter (fun i => decide (x i = 0))).length := by
  induction ys with
  | nil =>
    unfold sum
    induction List.finRange n with
    | nil => rfl
    | cons i xs ih => rw [List.map_cons,List.sum_cons,ih] <;> simp
  | cons j ys ih =>
    have aux (xs : List (Fin n)) :
        sum (fun i => if x i = 0 then (j :: ys).count i else 0) xs =
        sum (fun i => if x i = 0 then ys.count i else 0) xs +
          if x j = 0 then xs.count j else 0 := by
      induction xs with
      | nil => simp [sum]
      | cons i xs step =>
        simp only [sum,List.map_cons,List.sum_cons] at step ⊢
        by_cases e : i = j
        · subst i
          rw [List.count_cons_self,List.count_cons_self]
          by_cases t : x j = 0 <;> simp only [t,if_true,if_false] at step ⊢ <;> omega
        · rw [List.count_cons_of_ne (Ne.symm e),List.count_cons_of_ne e]
          omega
    have nd : (List.finRange n).Nodup := by
      simp [List.Nodup,List.pairwise_iff_getElem]
      grind
    rw [aux,ih,nd.count,if_pos (List.mem_finRange j)]
    by_cases t : x j = 0 <;> simp [t]

def inputs (b : Book p r) (j : Addr p r) :=
  (row b (readPin j)).2.map addr

def graph (b : Book p r) : Net (pins p r).length where
  need j := if (row b (readPin j)).1 then (inputs b j).length else 1
  fan := outs (inputs b)

def seen (x : State (pins p r).length) (z : Pin p r) := x (addr z) = 0

theorem criterion (x : State n) (xs : List (Fin n)) (d : Bool) :
    (if d then xs.length else 1) ≤ (xs.filter (fun i => decide (x i = 0))).length ↔
      if d then ∀ i ∈ xs, x i = 0 else ∃ i ∈ xs, x i = 0 := by
  cases d with
  | false =>
    change 0 < _ ↔ ∃ i ∈ xs, x i = 0
    rw [List.length_pos_iff_exists_mem]
    simp
  | true =>
    have le := List.length_filter_le (fun i => decide (x i = 0)) xs
    have eq : xs.length ≤ (xs.filter (fun i => decide (x i = 0))).length ↔
        (xs.filter (fun i => decide (x i = 0))).length = xs.length :=
      ⟨fun e => Nat.le_antisymm le e,fun e => Nat.le_of_eq e.symm⟩
    change xs.length ≤ (xs.filter (fun i => decide (x i = 0))).length ↔ ∀ i ∈ xs, x i = 0
    rw [eq,List.length_filter_eq_length_iff]
    simp

theorem port (b : Book p r) (x : State (pins p r).length) (j : Addr p r) :
    (graph b).need j ≤ votes (graph b) x j ↔ Fires b (seen x) (readPin j) := by
  have count : votes (graph b) x j =
      ((inputs b j).filter (fun i => decide (x i = 0))).length := by
    unfold votes paid
    simp only [graph,incidence]
    exact score x (inputs b j)
  rw [count]
  change (if (row b (readPin j)).1 then (inputs b j).length else 1) ≤ _ ↔ _
  rw [criterion]
  simp only [inputs,List.forall_mem_map,someMap,Fires,seen]

def live (b : Book p r) := seen (p := p) (r := r) (solve (graph b))

theorem liveStep (b : Book p r) (z : Pin p r) : live b z ↔ Fires b (live b) z := by
  unfold live
  change solve (graph b) (addr z) = 0 ↔ _
  rw [fixed,port,back]

theorem leastLive (b : Book p r) (S : Pin p r → Prop)
    (h : ∀ z, Fires b S z → S z) (z : Pin p r) (hz : live b z) : S z := by
  classical
  let x : State (pins p r).length := fun j => if S (readPin j) then 0 else 1
  have cl : Closed (graph b) x := by
    intro j hj
    have eq : seen (p := p) (r := r) x = S := by
      funext t
      by_cases u : S t <;> simp [seen,x,back,u]
    rw [port,eq] at hj
    exact if_pos (h _ hj)
  have ok := least (graph b) x cl (addr z) hz
  by_cases u : S z
  · exact u
  · simp [x,back,u] at ok

theorem equivalent (b : Book p r) (z : Pin p r) : live b z ↔ Proof b z := by
  constructor
  · refine leastLive b (Proof b) ?_ z
    intro t h
    exact Proof.infer t (Proof b) ((translate b _ t).mpr h) (fun _ k => k)
  · intro h
    induction h with
    | infer t used step _ ih =>
      exact (liveStep b t).mpr (weaken b used (live b) ih t ((translate b _ t).mp step))

theorem proofStep (b : Book p r) (z : Pin p r) : Proof b z ↔ Infer b (Proof b) z := by
  have eq : live b = Proof b := funext fun t => propext (equivalent b t)
  have h := liveStep b z
  rw [eq] at h
  exact h.trans (translate b _ z).symm

theorem opposite (b : Book p r) (z : Pin p r) :
    row b (flip z) = (!(row b z).1,(row b z).2.map flip) := by
  rcases z with ⟨u,d⟩
  cases d <;> simp [row,flip,Function.comp_def]

theorem exclusive (b : Book p r) (z : Pin p r) (h : Proof b z) : ¬ Proof b (flip z) := by
  induction h with
  | infer t used step _ ih =>
    intro bad
    have h := (translate b used t).mp step
    have g := (translate b _ _).mp ((proofStep b _).mp bad)
    unfold Fires at h g
    rw [opposite] at g
    cases m : (row b t).1 <;> simp only [m,Bool.false_eq_true,if_false,if_true,
      Bool.not_true,Bool.not_false,List.forall_mem_map,someMap] at h g
    · obtain ⟨i,hi,hx⟩ := h
      exact ih i hx (g i hi)
    · obtain ⟨i,hi,hx⟩ := g
      exact ih i (h i hi) hx

theorem counter (b : Book p r) (h : Ordered b) (q : Fin p) (i j : Fin r)
    (attack : b.head i = b.opp q) :
    j ∈ stronger b i ↔ b.head j = q ∧ b.kind j ≠ Kind.blocker ∧ b.above j i = true := by
  simp [stronger,support,rules,attack,(h.1 q).1,and_assoc,and_comm,and_left_comm]

-- A default for q and a blocker against q requiring q. Neither sign follows.
def loopBook : Book 2 2 where
  opp q := if q = 0 then 1 else 0
  head i := i
  kind i := if i = 0 then .normal else .blocker
  pre i := if i = 0 then [] else [0]
  above _ _ := false

theorem loopOrdered : Ordered loopBook := by
  refine ⟨?_,fun _ => rfl,?_⟩
  · intro q
    have e : q = 0 ∨ q = 1 := by omega
    rcases e with rfl | rfl <;> decide
  · intro i j k
    simp [loopBook]

def allowed : Pin 2 2 → Prop
  | (.hard _,d) => d = false
  | (.body i,d) => i = 0 ∧ d = true
  | (.soft q,_) | (.pass q,_) => q ≠ 0
  | (.backed q,d) => q ≠ 0 ∨ d = true
  | (.shield i,_) => i = 0
  | (.strictBody _,_) => True

theorem loopClosed (z : Pin 2 2) : Infer loopBook allowed z → allowed z := by
  have a : stricts loopBook 0 = [] := by decide
  have b : stricts loopBook 1 = [] := by decide
  have c : loopBook.pre 0 = [] := by decide
  have d : loopBook.pre 1 = [0] := by decide
  have e : loopBook.opp 0 = 1 := by decide
  have f : rules loopBook 1 = [1] := by decide
  have g : stronger loopBook 1 = [] := by decide
  have h : support loopBook 0 = [0] := by decide
  rcases z with ⟨u,s⟩
  have split2 (i : Fin 2) : i = 0 ∨ i = 1 := by omega
  cases u <;> rename_i i <;> rcases split2 i with rfl | rfl <;> cases s <;>
    simp [Infer,allowed,a,b,c,d,e,f,g,h]

theorem unknown (s : Bool) : ¬ live loopBook (.soft 0,s) := by
  intro k
  have cl (t) (f : Fires loopBook allowed t) :=
    loopClosed t ((translate loopBook allowed t).mpr f)
  exact leastLive loopBook allowed cl (.soft 0,s) k rfl

end RuleGate28
