import Std

namespace SignedQueue26

-- Each signed conclusion owns a separate counter. Zero means confirmed.
structure Net (n : Nat) where
  need : Fin n → Nat
  fan : Fin n → List (Fin n)

variable {n : Nat}
abbrev State (n : Nat) := Fin n → Nat

def sum (f : Fin n → Nat) (xs : List (Fin n)) := (xs.map f).sum

private theorem compareSum (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i)
    (xs : List (Fin n)) : sum f xs ≤ sum g xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons i xs ih =>
    simp only [sum,List.map_cons,List.sum_cons] at ih ⊢
    exact Nat.add_le_add (h i) ih

private theorem plusOne (f g : Fin n → Nat) (i : Fin n) (c : Nat)
    (h : ∀ j, g j = f j + if j = i then c else 0) (xs : List (Fin n)) :
    sum g xs = sum f xs + xs.count i * c := by
  induction xs with
  | nil => simp [sum]
  | cons j xs ih =>
    simp only [sum,List.map_cons,List.sum_cons] at ih ⊢
    by_cases e : j = i
    · subst j
      rw [List.count_cons_self,Nat.add_mul,Nat.one_mul,h,if_pos rfl]
      omega
    · rw [List.count_cons_of_ne e,h,if_neg e]
      omega

private theorem once (i : Fin n) : (List.finRange n).count i = 1 := by
  have h : (List.finRange n).Nodup := by
    simp [List.Nodup,List.pairwise_iff_getElem]
    grind
  rw [h.count,if_pos (List.mem_finRange i)]

def lower (r : State n) (i j : Fin n) := if j = i then r j - 1 else r j

def burst (g : Net n) (r : State n) (i : Fin n) :=
  if r i = 1 then g.fan i else []

-- Fees may count the whole fan or just messages addressed to one gate.
def paid (g : Net n) (r : State n) (fee : List (Fin n) → Nat) :=
  sum (fun j => if r j = 0 then fee (g.fan j) else 0) (List.finRange n)

theorem emit (g : Net n) (r : State n) (i : Fin n) (fee : List (Fin n) → Nat)
    (zero : fee [] = 0) :
    paid g (lower r i) fee = paid g r fee + fee (burst g r i) := by
  have h (j : Fin n) :
      (if lower r i j = 0 then fee (g.fan j) else 0) =
      (if r j = 0 then fee (g.fan j) else 0) + if j = i then fee (burst g r i) else 0 := by
    by_cases e : j = i
    · subst j
      cases u : r i with
      | zero => simp [lower,burst,u,zero]
      | succ k =>
        cases k with
        | zero => simp [lower,burst,u]
        | succ t => simp [lower,burst,u,zero]
    · simp [lower,e]
  unfold paid
  rw [plusOne _ _ i _ h,once,Nat.one_mul]

def votes (g : Net n) (r : State n) (j : Fin n) :=
  paid g r (fun xs => xs.count j)

def Closed (g : Net n) (x : State n) :=
  ∀ j, g.need j ≤ votes g x j → x j = 0

def Below (r x : State n) := ∀ j, r j = 0 → x j = 0

theorem monotone (g : Net n) (r x : State n) (h : Below r x) (i : Fin n) :
    votes g r i ≤ votes g x i := by
  unfold votes paid
  apply compareSum
  intro j
  by_cases e : r j = 0
  · simp [e,h j e]
  · simp [e]

-- The pending list includes a single start message per gate.
def Good (g : Net n) (r : State n) (q : List (Fin n)) :=
  (∀ j, r j = g.need j + q.count j - votes g r j) ∧
  (∀ x, Closed g x → Below r x)

theorem start (g : Net n) : Good g (fun i => g.need i + 1) (List.finRange n) := by
  constructor
  · intro j
    have e : votes g (fun i => g.need i + 1) j = 0 := by
      unfold votes paid sum
      induction List.finRange n with
      | nil => rfl
      | cons i xs ih => rw [List.map_cons,List.sum_cons,ih] <;> simp
    rw [once,e,Nat.sub_zero]
  · intro x _ j h
    exact False.elim (Nat.succ_ne_zero _ h)

theorem advance (g : Net n) (r : State n) (i : Fin n) (q : List (Fin n))
    (ok : Good g r (i::q)) : Good g (lower r i) (burst g r i ++ q) := by
  constructor
  · intro j
    have e := ok.1 j
    have v : votes g (lower r i) j = votes g r j + (burst g r i).count j :=
      emit g r i (fun xs => xs.count j) rfl
    rw [List.count_append,v]
    by_cases t : j = i
    · subst j
      rw [List.count_cons_self] at e
      rw [lower,if_pos rfl]
      omega
    · rw [List.count_cons_of_ne (Ne.symm t)] at e
      rw [lower,if_neg t]
      omega
  · intro x closed j hj
    by_cases t : j = i
    · subst j
      rw [lower,if_pos rfl] at hj
      have e := ok.1 i
      rw [List.count_cons_self] at e
      have enough : g.need i ≤ votes g r i := by omega
      exact closed i (Nat.le_trans enough (monotone g r x (ok.2 x closed) i))
    · rw [lower,if_neg t] at hj
      exact ok.2 x closed j hj

def edges (g : Net n) := sum (fun j => (g.fan j).length) (List.finRange n)

def run (g : Net n) : Nat → State n → List (Fin n) → State n × Nat
  | 0,r,_ => (r,0)
  | _+1,r,[] => (r,0)
  | fuel+1,r,i::q =>
    let t := run g fuel (lower r i) (burst g r i ++ q)
    (t.1,t.2+1)

theorem finish (g : Net n) (fuel : Nat) (r : State n) (q : List (Fin n))
    (ok : Good g r q) (budget : q.length + edges g ≤ fuel + paid g r List.length) :
    Good g (run g fuel r q).1 [] ∧
    (run g fuel r q).2 + paid g r List.length =
      q.length + paid g (run g fuel r q).1 List.length ∧
    (run g fuel r q).2 ≤ fuel := by
  induction fuel generalizing r q with
  | zero =>
    have cap : paid g r List.length ≤ edges g := by
      unfold paid edges
      apply compareSum
      intro j
      split <;> simp
    have nil : q = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst q
    exact ⟨ok,rfl,Nat.le_refl _⟩
  | succ k ih =>
    cases q with
    | nil => exact ⟨ok,rfl,Nat.zero_le _⟩
    | cons i qs =>
      have e := emit g r i List.length rfl
      have b : (burst g r i ++ qs).length + edges g ≤ k + paid g (lower r i) List.length := by
        rw [List.length_append,e]
        rw [List.length_cons] at budget
        omega
      obtain ⟨a,u,v⟩ := ih _ _ (advance g r i qs ok) b
      rw [List.length_append,e] at u
      simp only [run,List.length_cons]
      exact ⟨a,by omega,by omega⟩

def eval (g : Net n) :=
  run g (n + edges g) (fun i => g.need i + 1) (List.finRange n)

def solve (g : Net n) := (eval g).1

theorem result (g : Net n) :
    Good g (solve g) [] ∧ (eval g).2 = n + paid g (solve g) List.length ∧
    (eval g).2 ≤ n + edges g := by
  have e : paid g (fun i => g.need i + 1) List.length = 0 := by
    unfold paid sum
    induction List.finRange n with
    | nil => rfl
    | cons i xs ih => rw [List.map_cons,List.sum_cons,ih] <;> simp
  have t := finish g (n + edges g) _ _ (start g) (by simp [e])
  rw [List.length_finRange,e,Nat.add_zero] at t
  exact t

theorem fixed (g : Net n) (i : Fin n) :
    solve g i = 0 ↔ g.need i ≤ votes g (solve g) i := by
  have h := (result g).1.1 i
  rw [List.count_nil] at h
  omega

theorem least (g : Net n) (x : State n) (h : Closed g x) : Below (solve g) x :=
  (result g).1.2 x h

-- Dual thresholds pair evidence for a conclusion and for its denial.
def degree (g : Net n) (i : Fin n) :=
  sum (fun j => (g.fan j).count i) (List.finRange n)

def dual (d : Fin n → Fin n) (x : State n) : State n :=
  fun i => if x (d i) = 0 then 1 else 0

private theorem reorder (f : Fin n → Nat) (xs ys : List (Fin n)) (p : xs.Perm ys) :
    sum f xs = sum f ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih =>
    simp only [sum,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
  | swap => simp only [sum,List.map_cons,List.sum_cons]; omega
  | trans _ _ a b => exact a.trans b

structure Paired (g : Net n) (d : Fin n → Fin n) : Prop where
  twice : ∀ i, d (d i) = i
  distinct : ∀ i, d i ≠ i
  perm : ((List.finRange n).map d).Perm (List.finRange n)
  mirror : ∀ i j, (g.fan (d j)).count (d i) = (g.fan j).count i
  threshold : ∀ i, g.need i + g.need (d i) = degree g i + 1

theorem splitVotes (g : Net n) (d : Fin n → Fin n) (p : Paired g d)
    (x : State n) (i : Fin n) :
    votes g (dual d x) i + votes g x (d i) = degree g i := by
  let f := fun j => if x j = 0 then (g.fan j).count (d i) else 0
  have aux (xs : List (Fin n)) :
      sum (fun j => if dual d x j = 0 then (g.fan j).count i else 0) xs +
        sum f (xs.map d) = sum (fun j => (g.fan j).count i) xs := by
    induction xs with
    | nil => rfl
    | cons j xs ih =>
      have head : (if dual d x j = 0 then (g.fan j).count i else 0) + f (d j) =
          (g.fan j).count i := by
        by_cases e : x (d j) = 0 <;> simp [f,dual,p.mirror,e]
      simp only [sum,List.map_cons,List.sum_cons] at ih ⊢
      omega
  have h := aux (List.finRange n)
  rw [reorder f _ _ p.perm] at h
  exact h

theorem consistent (g : Net n) (d : Fin n → Fin n) (p : Paired g d)
    (i : Fin n) (h : solve g i = 0) : solve g (d i) ≠ 0 := by
  have cl : Closed g (dual d (solve g)) := by
    intro j m
    unfold dual
    split
    · rename_i a
      have b := (fixed g (d j)).mp a
      have c := splitVotes g d p (solve g) j
      have e := p.threshold j
      omega
    · rfl
  have k := least g _ cl i h
  intro bad
  simp [dual,bad] at k

-- Changes inside a cycle cannot be handled by keeping old positive labels.
-- A saved target has identical thresholds and incoming multiplicities.
def Fence (a b : Net n) (keep : Fin n → Bool) :=
  ∀ i, keep i = true → a.need i = b.need i ∧ ∀ j,
    (a.fan j).count i = (b.fan j).count i ∧ ((a.fan j).count i = 0 ∨ keep j = true)

theorem boundary (a b : Net n) (keep : Fin n → Bool) (h : Fence a b keep) :
    ∀ i, keep i = true → solve a i = 0 → solve b i = 0 := by
  let x : State n := fun j => if keep j then solve b j else 0
  have cl : Closed a x := by
    intro i m
    by_cases k : keep i = true
    · obtain ⟨e,u⟩ := h i k
      have eq : votes a x i = votes b (solve b) i := by
        unfold votes paid
        apply congrArg (fun f => sum f (List.finRange n))
        funext j
        obtain ⟨s,t⟩ := u j
        rcases t with z | y
        · simp [← s,z]
        · simp [x,y,s]
      rw [e,eq] at m
      simpa only [x,if_pos k] using (fixed b i).mpr m
    · simp [x,k]
  intro i k s
  have t := least a x cl i s
  simpa only [x,if_pos k] using t

def reset (b : Net n) (keep : Fin n → Bool) (old : State n) : Net n where
  need i := if keep i then (if old i = 0 then 0 else 1) else b.need i
  fan j := (b.fan j).filter (fun i => !keep i)

theorem replay (a b : Net n) (keep : Fin n → Bool) (h : Fence a b keep) :
    ∀ i, solve (reset b keep (solve a)) i = 0 ↔ solve b i = 0 := by
  let t := reset b keep (solve a)
  have rev : Fence b a keep := by
    intro i k
    obtain ⟨u,v⟩ := h i k
    refine ⟨u.symm,fun j => ?_⟩
    obtain ⟨e,z⟩ := v j
    exact ⟨e.symm,by rw [← e]; exact z⟩
  have keepVotes (x : State n) (i : Fin n) (k : keep i = true) : votes t x i = 0 := by
    have noHit (j) : (t.fan j).count i = 0 := by
      apply List.count_eq_zero_of_not_mem
      simp [t,reset,k]
    unfold votes paid sum
    induction List.finRange n with
    | nil => rfl
    | cons j js ih => rw [List.map_cons,List.sum_cons,ih]; dsimp only; rw [noHit j]; simp
  have workVotes (x : State n) (i : Fin n) (k : keep i = false) :
      votes t x i = votes b x i := by
    unfold votes paid
    apply congrArg (fun f => sum f (List.finRange n))
    funext j
    have e : (t.fan j).count i = (b.fan j).count i :=
      List.count_filter (l := b.fan j) (a := i) (p := fun z => !keep z) (by simp [k])
    dsimp only
    rw [e]
  have cl : Closed t (solve b) := by
    intro i m
    cases k : keep i with
    | false =>
      rw [workVotes _ _ k] at m
      apply (fixed b i).mpr
      simpa [t,reset,k] using m
    | true =>
      rw [keepVotes _ _ k] at m
      apply boundary a b keep h i k
      by_cases e : solve a i = 0
      · exact e
      · simp [t,reset,k,e] at m
  have sub := least t _ cl
  have back : Closed b (solve t) := by
    intro i m
    apply (fixed t i).mpr
    cases k : keep i with
    | false =>
      rw [workVotes _ _ k]
      simpa [t,reset,k] using m
    | true =>
      have val := (fixed b i).mpr (Nat.le_trans m (monotone b _ _ sub i))
      have old := boundary b a keep rev i k val
      simp [t,reset,k,old]
  exact fun i => ⟨sub i,least b _ back i⟩

-- Two mutually attacking gates have two total choices and no forced sign.
def pair : Net 4 := ⟨fun _ => 1,fun i => [3-i]⟩

def choice (left : Bool) : State 4 :=
  fun j => if decide (j = 0 ∨ j = 3) = left then 0 else 1

def totalCheck (x : State 4) :=
  (List.finRange 4).all (fun j => decide (x j = 0 ↔ pair.need j ≤ votes pair x j))

theorem held :
    solve pair 0 ≠ 0 ∧ solve pair 1 ≠ 0 ∧ solve pair 2 ≠ 0 ∧ solve pair 3 ≠ 0 ∧
    (eval pair).2 = 4 ∧ choice true 0 ≠ choice false 0 ∧
    totalCheck (choice true) = true ∧ totalCheck (choice false) = true := by decide

end SignedQueue26
