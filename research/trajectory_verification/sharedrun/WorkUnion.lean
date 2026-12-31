import Init

namespace WorkUnion
variable {α : Type}

def Clean (id : α → Nat) (xs : List α) : Prop :=
  ∀ a ∈ xs, ∀ b ∈ xs, id a = id b → a = b

def bill (fee : α → Nat) (xs : List α) : Nat := (xs.map fee).sum

-- The two streams partition the occurrences, including repeats within one worker.
def takeNew (id : α → Nat) (s : List Nat) : List α → List α
  | [] => []
  | a :: xs =>
    if id a ∈ s then takeNew id s xs else a :: takeNew id (id a :: s) xs

def takeOld (id : α → Nat) (s : List Nat) : List α → List α
  | [] => []
  | a :: xs =>
    if id a ∈ s then a :: takeOld id s xs else takeOld id (id a :: s) xs

def first (id : α → Nat) (xs : List α) := takeNew id [] xs
def repeated (id : α → Nat) (xs : List α) := takeOld id [] xs

private theorem key (id : α → Nat) (s : List Nat) (xs : List α) (k : Nat) :
    k ∈ (takeNew id s xs).map id ↔ k ∈ xs.map id ∧ k ∉ s := by
  induction xs generalizing s with
  | nil => simp [takeNew]
  | cons a xs ih =>
    by_cases h : id a ∈ s
    · simp only [takeNew,h,if_true,ih,List.map_cons,List.mem_cons]
      grind
    · simp only [takeNew,h,if_false,List.map_cons,List.mem_cons,ih]
      grind

private theorem once (id : α → Nat) (s : List Nat) (xs : List α) :
    (takeNew id s xs).map id |>.Nodup := by
  induction xs generalizing s with
  | nil => simp [takeNew]
  | cons a xs ih =>
    by_cases h : id a ∈ s
    · simpa only [takeNew,h,if_true] using ih s
    · simp [takeNew,h,key,ih]

private theorem order (id : α → Nat) (s : List Nat) (xs : List α) :
    (takeNew id s xs).Sublist xs ∧ (takeOld id s xs).Sublist xs := by
  induction xs generalizing s with
  | nil => simp [takeNew,takeOld]
  | cons a xs ih =>
    by_cases h : id a ∈ s
    · simp only [takeNew,takeOld,h,if_true]
      exact ⟨(ih s).1.cons a,(ih s).2.cons_cons a⟩
    · simp only [takeNew,takeOld,h,if_false]
      exact ⟨(ih _).1.cons_cons a,(ih _).2.cons a⟩

private theorem partition (id : α → Nat) (s : List Nat) (xs : List α) :
    xs.Perm (takeNew id s xs ++ takeOld id s xs) := by
  induction xs generalizing s with
  | nil => simp [takeNew,takeOld]
  | cons a xs ih =>
    by_cases h : id a ∈ s
    · simp only [takeNew,takeOld,h,if_true]
      exact ((ih s).cons a).trans List.perm_middle.symm
    · simp only [takeNew,takeOld,h,if_false,List.cons_append]
      exact (ih _).cons a

private theorem billEq (fee : α → Nat) {xs ys : List α} (p : xs.Perm ys) :
    bill fee xs = bill fee ys := by
  unfold bill
  induction p with
  | nil => rfl
  | cons a _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap a b _ => simp only [List.map_cons,List.sum_cons,Nat.add_left_comm]
  | trans _ _ h g => exact h.trans g

theorem billAppend (fee : α → Nat) (xs ys : List α) :
    bill fee (xs ++ ys) = bill fee xs + bill fee ys := by
  simp [bill]

private theorem keep (id : α → Nat) (xs : List α) (ok : Clean id xs) (a : α) :
    a ∈ first id xs ↔ a ∈ xs := by
  constructor
  · exact fun h => (order id [] xs).1.subset h
  · intro m
    have e := (key id [] xs (id a)).mpr ⟨List.mem_map_of_mem m,by simp⟩
    obtain ⟨b,h,u⟩ := List.mem_map.mp e
    rwa [← ok b ((order id [] xs).1.subset h) a m u]

-- Moving the worker boundary changes only the initial seen set of the suffix.
private theorem splitAtKeys (id : α → Nat) (s t : List Nat) (xs ys : List α)
    (same : ∀ k, k ∈ t ↔ k ∈ xs.map id ∨ k ∈ s) :
    takeNew id s (xs ++ ys) = takeNew id s xs ++ takeNew id t ys := by
  induction xs generalizing s with
  | nil =>
    simp only [List.map_nil,List.not_mem_nil,false_or] at same
    simp only [List.nil_append,takeNew]
    induction ys generalizing s t with
    | nil => rfl
    | cons a ys ih =>
      by_cases h : id a ∈ s
      · simp only [takeNew,h,(same _).mpr h,if_true]
        exact ih t s same
      · simp only [takeNew,h,mt (same _).mp h,if_false,List.cons.injEq,true_and]
        apply ih
        simp only [List.mem_cons,same,implies_true]
  | cons a xs ih =>
    simp only [List.map_cons,List.mem_cons] at same
    by_cases h : id a ∈ s
    · simp only [List.cons_append,takeNew,h,if_true]
      apply ih
      grind
    · simp only [List.cons_append,takeNew,h,if_false,List.cons.injEq,true_and]
      apply ih
      simp only [List.mem_cons]
      grind

private theorem doubleScan (id : α → Nat) (s t u : List Nat) (xs : List α)
    (same : ∀ k, k ∈ u ↔ k ∈ s ∨ k ∈ t) :
    takeNew id s (takeNew id t xs) = takeNew id u xs := by
  induction xs generalizing s t u with
  | nil => rfl
  | cons a xs ih =>
    by_cases ht : id a ∈ t
    · simp only [takeNew,ht,(same _).mpr (Or.inr ht),if_true]
      exact ih s t u same
    · by_cases hs : id a ∈ s
      · simp only [takeNew,ht,hs,(same _).mpr (Or.inl hs),if_true,if_false]
        apply ih
        simp only [List.mem_cons]
        grind
      · have hu : id a ∉ u := by simp only [same,hs,ht,or_self,not_false_eq_true]
        simp only [takeNew,ht,hs,hu,if_false,List.cons.injEq,true_and]
        apply ih
        simp only [List.mem_cons]
        grind

theorem prefixFormula (id : α → Nat) (xs ys : List α) :
    first id (xs ++ ys) = first id xs ++ takeNew id (xs.map id) ys := by
  exact splitAtKeys id [] _ _ _ (by simp)

private theorem firstLeft (id : α → Nat) (xs ys : List α) :
    first id (first id xs ++ ys) = first id (xs ++ ys) := by
  have e : first id (first id xs) = first id xs :=
    doubleScan id [] [] [] xs (by simp)
  unfold first at e ⊢
  rw [splitAtKeys id [] (xs.map id) _ ys (by simp [key]),e]
  exact (prefixFormula id xs ys).symm

private theorem firstRight (id : α → Nat) (xs ys : List α) :
    first id (xs ++ first id ys) = first id (xs ++ ys) := by
  rw [prefixFormula,prefixFormula id xs ys]
  exact congrArg _ (doubleScan id (xs.map id) [] (xs.map id) ys (by simp))

private theorem sameClean (id : α → Nat) (xs ys : List α)
    (e : ∀ a, a ∈ xs ↔ a ∈ ys) : Clean id xs ↔ Clean id ys := by
  simp only [Clean,e]

private theorem restrict (id : α → Nat) {xs ys : List α} (s : xs ⊆ ys) (h : Clean id ys) :
    Clean id xs := fun a m b n => h a (s m) b (s n)

private theorem singles (id : α → Nat) (xs : List α) (h : (xs.map id).Nodup) :
    Clean id xs := by
  induction xs with
  | nil => simp [Clean]
  | cons a xs ih =>
    rw [List.map_cons,List.nodup_cons] at h
    intro b p c q e
    rcases List.mem_cons.mp p with rfl | m
    · rcases List.mem_cons.mp q with rfl | n
      · rfl
      · exact (h.1 (List.mem_map.mpr ⟨c,n,e.symm⟩)).elim
    · rcases List.mem_cons.mp q with rfl | n
      · exact (h.1 (List.mem_map.mpr ⟨b,m,e⟩)).elim
      · exact ih h.2 b m c n e

private theorem positive (fee : α → Nat) (xs : List α) :
    0 < bill fee xs ↔ ∃ a ∈ xs, 0 < fee a := by
  induction xs with
  | nil => simp [bill]
  | cons a xs ih =>
    change 0 < fee a + bill fee xs ↔ _
    rw [Nat.add_pos_iff_pos_or_pos,ih]
    simp

variable [DecidableEq α]

def valid (id : α → Nat) (xs : List α) : Bool :=
  xs.all fun a => xs.all fun b => decide (id a = id b → a = b)

def pack (id : α → Nat) (xs : List α) : Option (List α) :=
  if valid id xs then some (first id xs) else none

def merge (id : α → Nat) (xs ys : List α) : Option (List α) :=
  pack id (xs ++ ys)

theorem exactCheck (id : α → Nat) (xs : List α) : valid id xs = true ↔ Clean id xs := by
  simp only [valid,List.all_eq_true,Clean,decide_eq_true_iff]

private theorem result (id : α → Nat) (xs out : List α) :
    pack id xs = some out ↔ Clean id xs ∧ first id xs = out := by
  simp [pack,exactCheck]

theorem criterion (id : α → Nat) (xs ys : List α) :
    (∃ out, merge id xs ys = some out) ↔ Clean id (xs ++ ys) := by
  simp only [merge,result]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩

theorem accounts (id fee : α → Nat) (xs ys out : List α)
    (h : merge id xs ys = some out) :
    Clean id (xs ++ ys) ∧ out.Sublist (xs ++ ys) ∧
    (∀ a, a ∈ out ↔ a ∈ xs ∨ a ∈ ys) ∧ (out.map id).Nodup ∧
    bill fee xs + bill fee ys = bill fee out + bill fee (repeated id (xs ++ ys)) := by
  obtain ⟨ok,rfl⟩ := (result id (xs ++ ys) out).mp h
  refine ⟨ok,(order id [] _).1,fun a => (keep id _ ok a).trans List.mem_append,
          once id [] _,?_⟩
  rw [← billAppend,← billAppend]
  exact billEq fee (partition id [] _)

theorem reject (id : α → Nat) (xs : List α) :
    pack id xs = none ↔ ¬ Clean id xs := by
  simp [pack,← exactCheck]

theorem stageLeft (id : α → Nat) (xs ys : List α) :
    (pack id xs).bind (fun us => merge id us ys) = pack id (xs ++ ys) := by
  by_cases ok : Clean id xs
  · rw [(result id xs _).mpr ⟨ok,rfl⟩,Option.bind_some,merge]
    apply Option.ext
    intro out
    rw [result,result,firstLeft]
    rw [sameClean id (first id xs ++ ys) (xs ++ ys) (by simp only [List.mem_append,keep id xs ok,implies_true])]
  · rw [(reject id xs).mpr ok]
    exact ((reject id _).mpr (fun h => ok (restrict id (fun _ m => List.mem_append.mpr (.inl m)) h))).symm

theorem stageRight (id : α → Nat) (xs ys : List α) :
    (pack id ys).bind (fun us => merge id xs us) = pack id (xs ++ ys) := by
  by_cases ok : Clean id ys
  · rw [(result id ys _).mpr ⟨ok,rfl⟩,Option.bind_some,merge]
    apply Option.ext
    intro out
    rw [result,result,firstRight]
    rw [sameClean id (xs ++ first id ys) (xs ++ ys) (by simp only [List.mem_append,keep id ys ok,implies_true])]
  · rw [(reject id ys).mpr ok]
    exact ((reject id _).mpr (fun h => ok (restrict id (fun _ m => List.mem_append.mpr (.inr m)) h))).symm

theorem associative (id : α → Nat) (xs ys zs : List α) :
    (merge id xs ys).bind (fun us => merge id us zs) =
      (merge id ys zs).bind (fun vs => merge id xs vs) := by
  change (pack id (xs ++ ys)).bind (fun us => merge id us zs) =
      (pack id (ys ++ zs)).bind (fun vs => merge id xs vs)
  rw [stageLeft,stageRight,List.append_assoc]

theorem conflict (id : α → Nat) (xs ys : List α) :
    merge id xs ys = none ↔
      ∃ a ∈ xs ++ ys, ∃ b ∈ xs ++ ys, id a = id b ∧ a ≠ b := by
  rw [merge,reject]
  constructor
  · intro h
    apply Classical.byContradiction
    intro bad
    exact h (fun a m b n e => by
      apply Classical.byContradiction
      intro ne
      exact bad ⟨a,m,b,n,e,ne⟩)
  · rintro ⟨a,m,b,n,e,ne⟩ clean
    exact ne (clean a m b n e)

theorem occurrences (id : α → Nat) (xs ys out : List α)
    (h : merge id xs ys = some out) :
    (repeated id (xs ++ ys)).Sublist (xs ++ ys) ∧
    (xs ++ ys).Perm (out ++ repeated id (xs ++ ys)) ∧
    (∀ k, List.count k ((xs ++ ys).map id) =
      (if k ∈ (xs ++ ys).map id then 1 else 0) +
      List.count k ((repeated id (xs ++ ys)).map id)) := by
  obtain ⟨_,rfl⟩ := (result id (xs ++ ys) out).mp h
  refine ⟨(order id [] _).2,partition id [] _,fun k => ?_⟩
  have e := List.perm_iff_count.mp ((partition id [] (xs ++ ys)).map id) k
  rw [List.map_append (l₁ := takeNew id [] _),List.count_append,(once id [] _).count] at e
  simpa only [key,List.not_mem_nil,not_false_eq_true,and_true,repeated] using e

theorem keepsFirst (id : α → Nat) (xs ys out : List α)
    (h : merge id xs ys = some out) (u v : List α) (a : α)
    (e : xs ++ ys = u ++ a :: v) :
    (id a ∉ u.map id → (first id u ++ [a]).IsPrefix out) ∧
    (id a ∈ u.map id → out = first id (u ++ v)) := by
  obtain ⟨_,rfl⟩ := (result id (xs ++ ys) out).mp h
  rw [e,prefixFormula]
  constructor
  · intro fresh
    rw [takeNew,if_neg fresh]
    exact ⟨takeNew id (id a :: u.map id) v,by simp⟩
  · intro old
    rw [takeNew,if_pos old,prefixFormula]

private theorem sameEntries (id : α → Nat) {us vs : List α}
    (a : (us.map id).Nodup) (b : (vs.map id).Nodup)
    (s : ∀ x, x ∈ us ↔ x ∈ vs) : us.Perm vs := by
  rw [List.nodup_iff_pairwise_ne,List.pairwise_map] at a b
  have au : us.Nodup := a.imp (fun h e => h (congrArg id e))
  have bv : vs.Nodup := b.imp (fun h e => h (congrArg id e))
  exact List.perm_iff_count.mpr (fun x => by simp only [au.count,bv.count,s])

theorem permute (id fee : α → Nat) (xs ys us vs out : List α)
    (p : (xs ++ ys).Perm (us ++ vs)) (h : merge id xs ys = some out) :
    ∃ dest, merge id us vs = some dest ∧ out.Perm dest ∧ bill fee out = bill fee dest ∧
      bill fee (repeated id (xs ++ ys)) = bill fee (repeated id (us ++ vs)) := by
  obtain ⟨ok,_,e,n,u⟩ := accounts id fee _ _ _ h
  have next := (sameClean id _ _ (fun _ => p.mem_iff)).mp ok
  obtain ⟨dest,k⟩ := (criterion id us vs).mpr next
  obtain ⟨_,_,f,m,v⟩ := accounts id fee _ _ _ k
  have q : out.Perm dest := sameEntries id n m (fun a => by rw [e,f,← List.mem_append,
    ← List.mem_append,p.mem_iff])
  refine ⟨dest,k,q,billEq fee q,?_⟩
  rw [← billAppend,billEq fee p,billEq fee q] at u
  rw [← billAppend] at v
  exact Nat.add_left_cancel (u.symm.trans v)

theorem swap (id fee : α → Nat) (xs ys out : List α)
    (h : merge id xs ys = some out) :
    ∃ dest, merge id ys xs = some dest ∧ out.Perm dest ∧ bill fee out = bill fee dest :=
  let ⟨dest,e,p,u,_⟩ := permute id fee xs ys ys xs out List.perm_append_comm h
  ⟨dest,e,p,u⟩

def workers (id : α → Nat) : List (List α) → Option (List α)
  | [] => some []
  | xs :: more => (workers id more).bind (fun ys => merge id xs ys)

theorem flattened (id : α → Nat) (logs : List (List α)) :
    workers id logs = pack id logs.flatten := by
  induction logs with
  | nil => rfl
  | cons xs rest ih => rw [workers,ih,stageRight,List.flatten_cons]

theorem many (id fee : α → Nat) (logs : List (List α)) (out : List α)
    (h : workers id logs = some out) :
    Clean id logs.flatten ∧ out.Sublist logs.flatten ∧
    (∀ a, a ∈ out ↔ ∃ xs ∈ logs, a ∈ xs) ∧ (out.map id).Nodup ∧
    (logs.map (bill fee)).sum = bill fee out + bill fee (repeated id logs.flatten) := by
  rw [flattened] at h
  obtain ⟨ok,rfl⟩ := (result id _ _).mp h
  have e : (logs.map (bill fee)).sum = bill fee logs.flatten := by
    clear h ok
    induction logs with
    | nil => rfl
    | cons _ _ ih => rw [List.map_cons,List.sum_cons,List.flatten_cons,billAppend,ih]
  refine ⟨ok,(order id [] _).1,fun a => (keep id _ ok a).trans List.mem_flatten,
          once id [] _,?_⟩
  rw [e,← billAppend]
  exact billEq fee (partition id [] _)

-- Conflict means no table with unique identifiers could even contain all the evidence.
theorem representable (id : α → Nat) (xs ys : List α) :
    (∃ out, merge id xs ys = some out) ↔
    ∃ zs, (zs.map id).Nodup ∧ xs ++ ys ⊆ zs := by
  constructor
  · rintro ⟨out,h⟩
    obtain ⟨_,_,e,n,_⟩ := accounts id id _ _ _ h
    exact ⟨out,n,fun a m => (e a).mpr (List.mem_append.mp m)⟩
  · rintro ⟨zs,n,s⟩
    exact (criterion id _ _).mpr (restrict id s (singles id zs n))

theorem strict (id fee : α → Nat) (xs ys out : List α)
    (h : merge id xs ys = some out) :
    bill fee out < bill fee xs + bill fee ys ↔
      ∃ a ∈ repeated id (xs ++ ys), 0 < fee a := by
  obtain ⟨_,_,_,_,e⟩ := accounts id fee _ _ _ h
  rw [e,Nat.lt_add_right_iff_pos,positive]

theorem disjoint (id : α → Nat) (xs ys out : List α)
    (h : merge id xs ys = some out) :
    repeated id (xs ++ ys) = [] ↔ ((xs ++ ys).map id).Nodup := by
  obtain ⟨_,p,m⟩ := occurrences id _ _ _ h
  constructor
  · intro e
    rw [e,List.append_nil] at p
    rw [(p.map id).nodup_iff]
    exact (accounts id id _ _ _ h).2.2.2.1
  · intro n
    cases e : repeated id (xs ++ ys) with
    | nil => rfl
    | cons a rest =>
      have c := m (id a)
      rw [n.count,e] at c
      have pos : 0 < List.count (id a) ((a :: rest).map id) :=
        List.count_pos_iff.mpr (List.mem_map_of_mem List.mem_cons_self)
      omega

-- After a successful pairwise merge the discarded rows need not be held
-- to compute the total. Carry their amount forward in addition to the table.
def settle (id fee : α → Nat) : List (List α) → Option (List α × Nat)
  | [] => some ([],0)
  | xs :: more => (settle id fee more).bind fun r =>
    (merge id xs r.1).map fun out => (out,r.2 + bill fee (repeated id (xs ++ r.1)))

theorem settlement (id fee : α → Nat) (logs : List (List α)) :
    settle id fee logs =
      (workers id logs).map (fun out => (out,bill fee (repeated id logs.flatten))) := by
  induction logs with
  | nil => rfl
  | cons xs rest ih =>
    rw [settle,ih,workers]
    cases p : workers id rest with
    | none => rfl
    | some ys =>
      simp only [Option.map_some,Option.bind_some]
      cases q : merge id xs ys with
      | none => rfl
      | some zs =>
        have w : workers id (xs :: rest) = some zs := by
          rw [workers,p,Option.bind_some,q]
        have a := (many id fee _ _ w).2.2.2.2
        have b := (many id fee _ _ p).2.2.2.2
        have c := (accounts id fee _ _ _ q).2.2.2.2
        rw [List.map_cons,List.sum_cons] at a
        have eq : bill fee (repeated id rest.flatten) + bill fee (repeated id (xs ++ ys)) =
            bill fee (repeated id (xs :: rest).flatten) := by omega
        rw [eq]

-- Synthetic records are triples (physical serial, action, tariff).
private abbrev Mark := Nat × Nat × Nat
private def serial (m : Mark) : Nat := m.1
private def price (m : Mark) : Nat := m.2.2

theorem retry :
    let a : Mark := (51,7,6)
    let b : Mark := (52,7,6)
    let c : Mark := (53,9,4)
    let logs := [[a,a],[a,b],[c,a,b]]
    settle serial price logs = some ([a,b,c],24) ∧
    (logs.map (bill price)).sum = 40 ∧ bill price [a,b,c] = 16 ∧
    merge serial [a,b] [b,a] = some [a,b] ∧
    merge serial [b,a] [a,b] = some [b,a] := by
  decide +kernel

theorem refused :
    let a : Mark := (51,7,6)
    let b : Mark := (51,9,6)
    let c : Mark := (51,7,5)
    bill price [a] = bill price [b] ∧ merge serial [a] [b] = none ∧
    merge serial [a,c] [] = none ∧
    settle serial price [[a],[],[c]] = none ∧
    settle serial price [[(1,9,0)],[(1,9,0)]] = some ([(1,9,0)],0) := by
  decide +kernel

-- Dropping the physical serial erases the only distinction between
-- a duplicate report and an independent invocation of the same action.
theorem erasedSerial :
    let a : Mark := (51,7,6)
    let b : Mark := (52,7,6)
    [a,a].map Prod.snd = [a,b].map Prod.snd ∧
    settle serial price [[a],[a]] = some ([a],6) ∧
    settle serial price [[a],[b]] = some ([a,b],0) ∧
    ¬ ∃ f : List (Nat × Nat) → Nat, ∀ us : List Mark,
      f (us.map Prod.snd) = bill price (first serial us) := by
  dsimp only
  refine ⟨by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  rintro ⟨f,h⟩
  have eq : bill price (first serial [(51,7,6),(51,7,6)]) =
      bill price (first serial [(51,7,6),(52,7,6)]) := by
    rw [← h,← h]
    rfl
  exact (by decide +kernel : bill price (first serial [(51,7,6),(51,7,6)]) ≠
      bill price (first serial [(51,7,6),(52,7,6)])) eq

end WorkUnion
