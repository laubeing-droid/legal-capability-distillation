import Std

namespace TripleFront

structure Key where
  x : Int
  y : Int
  z : Int
  deriving DecidableEq, Repr

structure Pt where
  id : Nat
  key : Key
  deriving DecidableEq, Repr

abbrev LexGT (a b : Key) : Prop :=
  b.x < a.x ∨ (a.x = b.x ∧ (b.y < a.y ∨ (a.y = b.y ∧ b.z < a.z)))

abbrev Dominates (a b : Key) : Prop :=
  b.x ≤ a.x ∧ b.y ≤ a.y ∧ b.z ≤ a.z ∧
    (b.x < a.x ∨ b.y < a.y ∨ b.z < a.z)

def keyCmp (a b : Key) : Bool := decide (LexGT a b ∨ a = b)

private theorem lex_trans (a b c : Key) (h : LexGT a b) (h' : LexGT b c) : LexGT a c := by
  omega

private theorem lex_asymm (a b : Key) (h : LexGT a b) : ¬ LexGT b a := by
  intro h'
  omega

private theorem dom_lex {a b : Key} (h : Dominates a b) : LexGT a b := by omega

private theorem lex_dom_iff {a b : Key} (h : LexGT a b) :
    Dominates a b ↔ b.y ≤ a.y ∧ b.z ≤ a.z := by omega

private theorem cmp_trans (a b c : Key) (hab : keyCmp a b) (hbc : keyCmp b c) : keyCmp a c := by
  simp only [keyCmp, decide_eq_true_eq] at *
  rcases hab with h | h
  · rcases hbc with h' | h'
    · exact Or.inl (lex_trans a b c h h')
    · subst c; exact Or.inl h
  · subst b; exact hbc

private theorem cmp_total (a b : Key) : keyCmp a b || keyCmp b a := by
  cases a with
  | mk x y z =>
    cases b with
    | mk x' y' z' =>
      simp [keyCmp, LexGT, Key.mk.injEq] <;> omega

-- Counted comparison sort; the returned list is exactly Std's mergeSort.
def mergeMeter {α : Type} (le : α → α → Bool) (xs ys : List α) : List α × Nat :=
  match xs, ys with
  | [], ys => (ys,0)
  | xs, [] => (xs,0)
  | x::xs,y::ys =>
    if le x y then
      let r := mergeMeter le xs (y::ys)
      (x::r.1,r.2+1)
    else
      let r := mergeMeter le (x::xs) ys
      (y::r.1,r.2+1)
  termination_by xs.length + ys.length

theorem mergeMeter_spec {α : Type} (le : α → α → Bool) (xs ys : List α) :
    (mergeMeter le xs ys).1 = List.merge xs ys le ∧
    (mergeMeter le xs ys).2 ≤ xs.length+ys.length := by
  cases xs with
  | nil => simp [mergeMeter]
  | cons x xs =>
    cases ys with
    | nil => simp [mergeMeter]
    | cons y ys =>
      by_cases h : le x y = true
      · have hh := mergeMeter_spec le xs (y::ys)
        rw [mergeMeter,if_pos h,List.merge,if_pos h]
        simp only [List.length_cons] at *
        exact ⟨by rw [hh.1], by omega⟩
      · have hh := mergeMeter_spec le (x::xs) ys
        rw [mergeMeter,if_neg h,List.merge,if_neg h]
        simp only [List.length_cons] at *
        exact ⟨by rw [hh.1], by omega⟩
  termination_by xs.length + ys.length

def sortMeter {α : Type} (le : α → α → Bool) (xs : List α) : List α × Nat :=
  match xs with
  | [] => ([],0)
  | [x] => ([x],0)
  | x :: y :: zs =>
    let lr := List.MergeSort.Internal.splitInTwo ⟨x::y::zs,rfl⟩
    have := by simpa using lr.1.2
    have := by simpa using lr.2.2
    let l := sortMeter le lr.1.1
    let r := sortMeter le lr.2.1
    let m := mergeMeter le l.1 r.1
    (m.1,l.2+r.2+m.2)
  termination_by xs.length

theorem sortMeter_eq {α : Type} (le : α → α → Bool) (xs : List α) :
    (sortMeter le xs).1 = xs.mergeSort le := by
  cases xs with
  | nil => simp [sortMeter]
  | cons x xs =>
    cases xs with
    | nil => simp [sortMeter]
    | cons y zs =>
      let lr := List.MergeSort.Internal.splitInTwo ⟨x::y::zs,rfl⟩
      have := by simpa using lr.1.2
      have := by simpa using lr.2.2
      rw [sortMeter]
      change (mergeMeter le (sortMeter le lr.1.1).1 (sortMeter le lr.2.1).1).1 = _
      rw [(mergeMeter_spec _ _ _).1,sortMeter_eq le lr.1.1,sortMeter_eq le lr.2.1]
      rw [List.mergeSort]
  termination_by xs.length

theorem sortMeter_bound {α : Type} (le : α → α → Bool) (d : Nat) (xs : List α)
    (hcap : xs.length ≤ 2^d) : (sortMeter le xs).2 ≤ xs.length*d := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [sortMeter]
    | cons x xs =>
      cases xs with
      | nil => simp [sortMeter]
      | cons y zs => simp at hcap
  | succ d ih =>
    cases xs with
    | nil => simp [sortMeter]
    | cons x xs =>
      cases xs with
      | nil => simp [sortMeter]
      | cons y zs =>
        let ls := x::y::zs
        let lr := List.MergeSort.Internal.splitInTwo ⟨ls,rfl⟩
        have hleft := lr.1.2
        have hright := lr.2.2
        have hsum : lr.1.1.length+lr.2.1.length = ls.length := by omega
        have hc : ls.length ≤ 2^(d+1) := hcap
        rw [Nat.pow_succ] at hc
        have hl : lr.1.1.length ≤ 2^d := by omega
        have hr : lr.2.1.length ≤ 2^d := by omega
        have hcl := ih lr.1.1 hl
        have hcr := ih lr.2.1 hr
        have hm := (mergeMeter_spec le (sortMeter le lr.1.1).1 (sortMeter le lr.2.1).1).2
        rw [sortMeter_eq,sortMeter_eq,List.length_mergeSort,List.length_mergeSort,hsum] at hm
        rw [sortMeter]
        change (sortMeter le lr.1.1).2+(sortMeter le lr.2.1).2+
          (mergeMeter le (sortMeter le lr.1.1).1 (sortMeter le lr.2.1).1).2 ≤ ls.length*(d+1)
        have hprod : lr.1.1.length*d + lr.2.1.length*d = ls.length*d := by
          rw [← Nat.add_mul, hsum]
        rw [sortMeter_eq,sortMeter_eq,Nat.mul_succ]
        omega

theorem sortMeter_log_bound {α : Type} (le : α → α → Bool) (xs : List α) :
    (sortMeter le xs).2 ≤ xs.length*(xs.length.log2+1) :=
  sortMeter_bound le _ _ (Nat.le_of_lt (Nat.lt_log2_self (n := xs.length)))


-- Collapse only adjacent equal values, after sorting.
def adjUniq {α : Type} [DecidableEq α] : List α → List α
  | [] => []
  | x :: xs =>
    match adjUniq xs with
    | [] => [x]
    | y :: ys => if x = y then y :: ys else x :: y :: ys

theorem adjUniq_mem {α : Type} [DecidableEq α] (q : α) (xs : List α) :
    q ∈ adjUniq xs ↔ q ∈ xs := by
  induction xs with
  | nil => simp [adjUniq]
  | cons x xs ih =>
    cases he : adjUniq xs with
    | nil =>
      rw [he] at ih
      simp only [List.not_mem_nil, false_iff] at ih
      simp [adjUniq, he, ih]
    | cons y ys =>
      rw [he] at ih
      by_cases h : x = y
      · subst y
        simp [adjUniq, he, ← ih]
      · simp [adjUniq, he, h, ← ih]

private theorem adjUniq_sublist {α : Type} [DecidableEq α] (xs : List α) :
    List.Sublist (adjUniq xs) xs := by
  induction xs with
  | nil => simp [adjUniq]
  | cons x xs ih =>
    cases he : adjUniq xs with
    | nil => simp [adjUniq, he, List.cons_sublist_cons]
    | cons y ys =>
      rw [he] at ih
      by_cases h : x = y
      · simpa [adjUniq, he, h] using ih.cons x
      · simpa [adjUniq, he, h] using ih.cons_cons x

private theorem adjUniq_nodup_sorted {α : Type} [DecidableEq α]
    (le : α → α → Prop) (anti : ∀ a b, le a b → le b a → a = b)
    (xs : List α) (hs : xs.Pairwise le) : (adjUniq xs).Nodup := by
  induction xs with
  | nil => simp [adjUniq]
  | cons x xs ih =>
    have hp := List.pairwise_cons.mp hs
    have ht := ih hp.2
    have htailSort := hp.2.sublist (adjUniq_sublist xs)
    cases he : adjUniq xs with
    | nil => simp [adjUniq, he]
    | cons y ys =>
      rw [he] at ht htailSort
      by_cases hxy : x = y
      · simpa [adjUniq, he, hxy] using ht
      · simp only [adjUniq, he, if_neg hxy]
        apply List.nodup_cons.mpr
        refine ⟨?_, ht⟩
        intro hm
        rcases List.mem_cons.mp hm with heq | hm
        · exact hxy heq
        · have hy : y ∈ xs := (adjUniq_mem y xs).mp (by rw [he]; simp)
          exact hxy (anti _ _ (hp.1 y hy) ((List.pairwise_cons.mp htailSort).1 x hm))

def sortedKeys (ps : List Pt) : List Key := adjUniq (sortMeter keyCmp (ps.map Pt.key)).1

def compressedY (ps : List Pt) : List Int :=
  adjUniq (sortMeter (fun a b => decide (a ≤ b)) (ps.map fun p => p.key.y)).1

private theorem keys_mem (ps : List Pt) (q : Key) :
    q ∈ sortedKeys ps ↔ ∃ p ∈ ps, p.key = q := by
  simp only [sortedKeys, sortMeter_eq, adjUniq_mem, List.mem_mergeSort, List.mem_map]

private theorem strict_of_sorted (ks : List Key)
    (hs : ks.Pairwise (fun a b => keyCmp a b = true)) (hn : ks.Nodup) :
    ks.Pairwise LexGT := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hp := List.pairwise_cons.mp hs
    have hd := List.nodup_cons.mp hn
    apply List.pairwise_cons.mpr
    refine ⟨?_, ih hp.2 hd.2⟩
    intro q hq
    have h := hp.1 q hq
    simp only [keyCmp, decide_eq_true_eq] at h
    rcases h with h | h
    · exact h
    · subst q; exact False.elim (hd.1 hq)

theorem sortedKeys_strict (ps : List Pt) : (sortedKeys ps).Pairwise LexGT := by
  unfold sortedKeys
  rw [sortMeter_eq]
  have hs := List.pairwise_mergeSort cmp_trans cmp_total (ps.map Pt.key)
  apply strict_of_sorted
  · exact hs.sublist (adjUniq_sublist _)
  · apply adjUniq_nodup_sorted (fun a b => keyCmp a b = true) _ _ hs
    intro a b hab hba
    simp only [keyCmp, decide_eq_true_eq] at hab hba
    rcases hab with hab | hab
    · rcases hba with hba | hba
      · exact False.elim (lex_asymm a b hab hba)
      · exact hba.symm
    · exact hab

private theorem intStrict {xs : List Int} (hs : xs.Pairwise (· ≤ ·)) (hn : xs.Nodup) :
    xs.Pairwise (· < ·) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have hp := List.pairwise_cons.mp hs
    have hd := List.nodup_cons.mp hn
    refine List.pairwise_cons.mpr ⟨?_, ih hp.2 hd.2⟩
    intro y hy
    have hle := hp.1 y hy
    have hne : x ≠ y := by intro he; exact hd.1 (he ▸ hy)
    omega

theorem compressedY_spec (ps : List Pt) :
    (compressedY ps).Nodup ∧
    (compressedY ps).Pairwise (· < ·) ∧
    ∀ y, y ∈ compressedY ps ↔ ∃ p ∈ ps, p.key.y = y := by
  unfold compressedY
  rw [sortMeter_eq]
  have h := List.pairwise_mergeSort
    (le := fun a b : Int => decide (a ≤ b))
    (by intro a b c h h'; simp only [decide_eq_true_eq] at *; omega)
    (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
    (ps.map fun p => p.key.y)
  have hle : ((ps.map fun p => p.key.y).mergeSort (fun a b => decide (a ≤ b))).Pairwise (· ≤ ·) :=
    h.imp (fun hh => of_decide_eq_true hh)
  have hnd := adjUniq_nodup_sorted (· ≤ ·) (by intro a b h₁ h₂; omega) _ hle
  refine ⟨hnd, intStrict (hle.sublist (adjUniq_sublist _)) hnd, ?_⟩
  intro y
  rw [adjUniq_mem, List.mem_mergeSort, List.mem_map]

theorem compressedY_length (ps : List Pt) : (compressedY ps).length ≤ ps.length := by
  unfold compressedY
  rw [sortMeter_eq]
  simpa using (adjUniq_sublist ((ps.map fun p => p.key.y).mergeSort
    (fun a b => decide (a ≤ b)))).length_le

theorem sortedKeys_length (ps : List Pt) : (sortedKeys ps).length ≤ ps.length := by
  unfold sortedKeys
  rw [sortMeter_eq]
  simpa using (adjUniq_sublist ((ps.map Pt.key).mergeSort keyCmp)).length_le

-- All negative z values are supported, since the empty bucket is none.
def joinMax : Option Int → Option Int → Option Int
  | none, b => b
  | a, none => a
  | some a, some b => some (if a ≤ b then b else a)

def hit : Option Int → Int → Prop
  | none, _ => False
  | some a, z => z ≤ a

def hitB : Option Int → Int → Bool
  | none, _ => false
  | some a, z => decide (z ≤ a)

private theorem hitB_iff (v : Option Int) (z : Int) : hitB v z = true ↔ hit v z := by
  cases v <;> simp [hitB, hit]

private theorem join_hit (a b : Option Int) (z : Int) :
    hit (joinMax a b) z ↔ hit a z ∨ hit b z := by
  cases a <;> cases b <;> simp [joinMax, hit]
  split <;> omega

-- Cached max, pivot = least coordinate in the right half.
inductive Tree where
  | empty
  | leaf (y : Int) (v : Option Int)
  | fork (p : Int) (v : Option Int) (l r : Tree)
  deriving Repr

def coords : Tree → List Int
  | .empty => []
  | .leaf y _ => [y]
  | .fork _ _ l r => coords l ++ coords r

def summary : Tree → Option Int
  | .empty => none
  | .leaf _ v => v
  | .fork _ v _ _ => v

def height : Tree → Nat
  | .empty => 0
  | .leaf _ _ => 1
  | .fork _ _ l r => 1 + max (height l) (height r)

def mkFork (p : Int) (l r : Tree) : Tree :=
  .fork p (joinMax (summary l) (summary r)) l r

def WF : Tree → Prop
  | .empty => True
  | .leaf _ _ => True
  | .fork p v l r => WF l ∧ WF r ∧
      (∀ y ∈ coords l, y < p) ∧ (∀ y ∈ coords r, p ≤ y) ∧
      v = joinMax (summary l) (summary r)

def bucket : Tree → Int → Option Int
  | .empty, _ => none
  | .leaf y v, q => if q = y then v else none
  | .fork p _ l r, q => if q < p then bucket l q else bucket r q

def query : Tree → Int → Option Int
  | .empty, _ => none
  | .leaf y v, q => if q ≤ y then v else none
  | .fork p _ l r, q =>
    if q < p then joinMax (query l q) (summary r) else query r q

def update : Tree → Int → Int → Tree
  | .empty, _, _ => .empty
  | .leaf y v, k, z => .leaf y (if k = y then joinMax v (some z) else v)
  | .fork p _ l r, k, z =>
    if k < p then mkFork p (update l k z) r else mkFork p l (update r k z)

theorem update_coords (t : Tree) (k z : Int) : coords (update t k z) = coords t := by
  induction t with
  | empty => rfl
  | leaf y v => rfl
  | fork p v l r ihl ihr =>
    by_cases h : k < p <;> simp [update, h, mkFork, coords, ihl, ihr]

theorem update_height (t : Tree) (k z : Int) : height (update t k z) = height t := by
  induction t with
  | empty => rfl
  | leaf y v => rfl
  | fork p v l r ihl ihr =>
    by_cases h : k < p <;> simp [update, h, mkFork, height, ihl, ihr]

theorem update_wf (t : Tree) (k z : Int) (hw : WF t) : WF (update t k z) := by
  induction t with
  | empty => trivial
  | leaf y v => trivial
  | fork p v l r ihl ihr =>
    obtain ⟨hl,hr,hleft,hright,_⟩ := hw
    by_cases h : k < p
    · simpa [update,h,mkFork,WF,update_coords] using
        (show WF (update l k z) ∧ WF r ∧
          (∀ y ∈ coords (update l k z), y < p) ∧ (∀ y ∈ coords r, p ≤ y) from
          ⟨ihl hl,hr,by simpa [update_coords] using hleft,hright⟩)
    · simpa [update,h,mkFork,WF,update_coords] using
        (show WF l ∧ WF (update r k z) ∧
          (∀ y ∈ coords l, y < p) ∧ (∀ y ∈ coords (update r k z), p ≤ y) from
          ⟨hl,ihr hr,hleft,by simpa [update_coords] using hright⟩)

private theorem bucket_absent (t : Tree) (q : Int) (hn : q ∉ coords t) : bucket t q = none := by
  induction t with
  | empty => rfl
  | leaf y v =>
    have h : q ≠ y := by intro he; apply hn; simp [coords,he]
    simp [bucket,h]
  | fork p v l r ihl ihr =>
    have hl : q ∉ coords l := fun h => hn (by simp [coords,h])
    have hr : q ∉ coords r := fun h => hn (by simp [coords,h])
    by_cases h : q < p <;> simp [bucket,h,ihl hl,ihr hr]

theorem bucket_update (t : Tree) (k z q : Int) (hw : WF t) :
    bucket (update t k z) q =
      if q = k ∧ q ∈ coords t then joinMax (bucket t q) (some z) else bucket t q := by
  induction t with
  | empty => simp [bucket,update,coords]
  | leaf y v =>
    by_cases hq : q = y <;> by_cases hk : k = y
    · subst q; subst k; simp [bucket,update,coords]
    · subst q; simp [bucket,update,coords,hk,Ne.symm hk]
    · subst k; simp [bucket,update,coords,hq]
    · simp [bucket,update,coords,hq,hk]
  | fork p v l r ihl ihr =>
    obtain ⟨hl,hr,hleft,hright,_⟩ := hw
    by_cases hq : q < p
    · have hnr : q ∉ coords r := fun hm => by have := hright _ hm; omega
      by_cases hk : k < p
      · simp [update,mkFork,bucket,coords,hq,hk,hnr,ihl hl]
      · have hne : q ≠ k := by omega
        simp [update,mkFork,bucket,coords,hq,hk,hne]
    · have hnl : q ∉ coords l := fun hm => by have := hleft _ hm; omega
      by_cases hk : k < p
      · have hne : q ≠ k := by omega
        simp [update,mkFork,bucket,coords,hq,hk,hne]
      · simp [update,mkFork,bucket,coords,hq,hk,hnl,ihr hr]

theorem summary_hit (t : Tree) (hw : WF t) (z : Int) :
    hit (summary t) z ↔ ∃ y ∈ coords t, hit (bucket t y) z := by
  induction t with
  | empty => simp [summary,hit,coords]
  | leaf y v => simp [summary,coords,bucket]
  | fork p v l r ihl ihr =>
    obtain ⟨hl,hr,hleft,hright,hmax⟩ := hw
    change hit v z ↔ _
    rw [hmax,join_hit,ihl hl,ihr hr]
    constructor
    · rintro (⟨y,hy,hz⟩ | ⟨y,hy,hz⟩)
      · exact ⟨y,by simp [coords,hy],by simpa [bucket,hleft y hy] using hz⟩
      · have hn : ¬ y < p := by have := hright y hy; omega
        exact ⟨y,by simp [coords,hy],by simpa [bucket,hn] using hz⟩
    · rintro ⟨y,hy,hz⟩
      change y ∈ coords l ++ coords r at hy
      rcases List.mem_append.mp hy with hy | hy
      · exact Or.inl ⟨y,hy,by simpa [bucket,hleft y hy] using hz⟩
      · have hn : ¬ y < p := by have := hright y hy; omega
        exact Or.inr ⟨y,hy,by simpa [bucket,hn] using hz⟩

theorem query_exact (t : Tree) (hw : WF t) (q z : Int) :
    hit (query t q) z ↔ ∃ y ∈ coords t, q ≤ y ∧ hit (bucket t y) z := by
  induction t with
  | empty => simp [query,hit,coords]
  | leaf y v =>
    by_cases h : q ≤ y <;> simp [query,h,hit,coords,bucket]
  | fork p v l r ihl ihr =>
    obtain ⟨hl,hr,hleft,hright,_⟩ := hw
    by_cases hq : q < p
    · rw [query,if_pos hq,join_hit,ihl hl,summary_hit r hr]
      constructor
      · rintro (⟨y,hy,hqy,hz⟩ | ⟨y,hy,hz⟩)
        · exact ⟨y,by simp [coords,hy],hqy,by simpa [bucket,hleft y hy] using hz⟩
        · have hp := hright y hy
          exact ⟨y,by simp [coords,hy],by omega,by simpa [bucket,show ¬ y < p by omega] using hz⟩
      · rintro ⟨y,hy,hqy,hz⟩
        change y ∈ coords l ++ coords r at hy
        rcases List.mem_append.mp hy with hy | hy
        · exact Or.inl ⟨y,hy,hqy,by simpa [bucket,hleft y hy] using hz⟩
        · have hp := hright y hy
          exact Or.inr ⟨y,hy,by simpa [bucket,show ¬ y < p by omega] using hz⟩
    · rw [query,if_neg hq,ihr hr]
      constructor
      · rintro ⟨y,hy,hqy,hz⟩
        have hp := hright y hy
        exact ⟨y,by simp [coords,hy],hqy,by simpa [bucket,show ¬ y < p by omega] using hz⟩
      · rintro ⟨y,hy,hqy,hz⟩
        change y ∈ coords l ++ coords r at hy
        rcases List.mem_append.mp hy with hy | hy
        · have hp := hleft y hy
          omega
        · have hp := hright y hy
          exact ⟨y,hy,hqy,by simpa [bucket,show ¬ y < p by omega] using hz⟩

-- The split is by consecutive halves. The fuel only establishes termination;
-- top-level fuel is logarithmic and the proof shows that no coordinate is dropped.
def build : Nat → List Int → Tree
  | _, [] => .empty
  | _, [x] => .leaf x none
  | 0, x :: _ :: _ => .leaf x none
  | d+1, x :: y :: ys =>
    let xs := x :: y :: ys
    let k := xs.length / 2
    let right := xs.drop k
    mkFork (right.headD x) (build d (xs.take k)) (build d right)

private theorem split_headD (xs : List Int) (d : Int) (h : xs ≠ []) :
    xs.headD d ∈ xs ∧ ∀ y ∈ xs, xs.Pairwise (· < ·) → xs.headD d ≤ y := by
  cases xs with
  | nil => contradiction
  | cons x xs =>
    refine ⟨by simp, ?_⟩
    intro y hy hs
    rcases List.mem_cons.mp hy with rfl | hy
    · simp
    · have hx := (List.pairwise_cons.mp hs).1 y hy
      simpa using (show x ≤ y by omega)

theorem build_spec (d : Nat) (xs : List Int)
    (hcap : xs.length ≤ 2 ^ d) (hs : xs.Pairwise (· < ·)) :
    coords (build d xs) = xs ∧ WF (build d xs) ∧
      (∀ q, bucket (build d xs) q = none) ∧ height (build d xs) ≤ d+1 := by
  induction d generalizing xs with
  | zero =>
    cases xs with
    | nil => simp [build,coords,WF,bucket,height]
    | cons x xs =>
      cases xs with
      | nil => simp [build,coords,WF,bucket,height]
      | cons y ys =>
        simp at hcap
  | succ d ih =>
    cases xs with
    | nil => simp [build,coords,WF,bucket,height]
    | cons x xs =>
      cases xs with
      | nil => simp [build,coords,WF,bucket,height]
      | cons y ys =>
        let zs := x :: y :: ys
        let k := zs.length / 2
        let a := zs.take k
        let b := zs.drop k
        have he : a ++ b = zs := List.take_append_drop _ _
        have hc : zs.length ≤ 2 ^ (d+1) := hcap
        rw [Nat.pow_succ] at hc
        have hk : k ≤ zs.length := Nat.div_le_self _ _
        have ha : a.length ≤ 2 ^ d := by
          simp [a,List.length_take,k]; omega
        have hb : b.length ≤ 2 ^ d := by simp [b,List.length_drop,k]; omega
        have hbn : b ≠ [] := by
          have hpos : 0 < b.length := by simp [b,List.length_drop,k,zs]; omega
          intro hnil
          simp [hnil] at hpos
        have hs' : zs.Pairwise (· < ·) := hs
        have hsa : a.Pairwise (· < ·) := hs'.take
        have hsb : b.Pairwise (· < ·) := hs'.drop
        have hcross := (List.pairwise_append.mp (show (a ++ b).Pairwise (· < ·) by rwa [he])).2.2
        have hp := split_headD b x hbn
        obtain ⟨hca,hwa,hba,hda⟩ := ih a ha hsa
        obtain ⟨hcb,hwb,hbb,hdb⟩ := ih b hb hsb
        change coords (mkFork (b.headD x) (build d a) (build d b)) = zs ∧
          WF (mkFork (b.headD x) (build d a) (build d b)) ∧
          (∀ q, bucket (mkFork (b.headD x) (build d a) (build d b)) q = none) ∧
          height (mkFork (b.headD x) (build d a) (build d b)) ≤ d+1+1
        refine ⟨by simp [mkFork,coords,hca,hcb,he], ?_, ?_, ?_⟩
        · simp only [mkFork,WF,hca,hcb]
          exact ⟨hwa,hwb,(fun t ht => hcross _ ht _ hp.1),(fun t ht => hp.2 t ht hsb),True.intro⟩
        · intro q
          by_cases hq : q < b.headD x <;> simp [bucket,mkFork,hba,hbb] <;> done
        · change 1 + max (height (build d a)) (height (build d b)) ≤ d+1+1
          omega

def buildInitial (ys : List Int) : Tree := build (ys.length.log2+1) ys

theorem buildInitial_spec (ys : List Int) (hs : ys.Pairwise (· < ·)) :
    coords (buildInitial ys) = ys ∧ WF (buildInitial ys) ∧
    (∀ q, bucket (buildInitial ys) q = none) ∧
    height (buildInitial ys) ≤ ys.length.log2+2 := by
  exact build_spec _ _ (Nat.le_of_lt (Nat.lt_log2_self (n := ys.length))) hs

abbrev Rep (t : Tree) (past : List Key) : Prop :=
  ∀ y z, hit (bucket t y) z ↔ ∃ p ∈ past, p.y = y ∧ z ≤ p.z

private theorem register_rep (t : Tree) (past : List Key) (k : Key)
    (hw : WF t) (hr : Rep t past) (hk : k.y ∈ coords t) :
    Rep (update t k.y k.z) (k :: past) := by
  intro y z
  rw [bucket_update _ _ _ _ hw]
  by_cases hy : y = k.y
  · have hm : y ∈ coords t := hy.symm ▸ hk
    rw [if_pos ⟨hy,hm⟩,join_hit,hr]
    simp only [hit,List.mem_cons]
    constructor
    · rintro (⟨p,hp,he,hz⟩ | hz)
      · exact ⟨p,Or.inr hp,he,hz⟩
      · exact ⟨k,Or.inl rfl,hy.symm,hz⟩
    · rintro ⟨p,hp,he,hz⟩
      rcases hp with rfl | hp
      · exact Or.inr hz
      · exact Or.inl ⟨p,hp,he,hz⟩
  · rw [if_neg (fun h => hy h.1),hr]
    constructor
    · rintro ⟨p,hp,he,hz⟩
      exact ⟨p,List.mem_cons_of_mem _ hp,he,hz⟩
    · rintro ⟨p,hp,he,hz⟩
      rcases List.mem_cons.mp hp with rfl | hp
      · exact False.elim (hy he.symm)
      · exact ⟨p,hp,he,hz⟩

theorem suffix_exact (t : Tree) (past : List Key)
    (hw : WF t) (hr : Rep t past) (cover : ∀ p ∈ past, p.y ∈ coords t) (y z : Int) :
    hit (query t y) z ↔ ∃ p ∈ past, y ≤ p.y ∧ z ≤ p.z := by
  rw [query_exact t hw]
  constructor
  · rintro ⟨k,hk,hy,hz⟩
    obtain ⟨p,hp,he,hz⟩ := (hr k z).mp hz
    exact ⟨p,hp,he ▸ hy,hz⟩
  · rintro ⟨p,hp,hy,hz⟩
    exact ⟨p.y,cover p hp,hy,(hr p.y z).mpr ⟨p,hp,rfl,hz⟩⟩

-- One query and one registration per equal-valued group, regardless of duplicate IDs.
def sweep (t : Tree) : List Key → List Key
  | [] => []
  | k :: ks =>
    if hitB (query t k.y) k.z then sweep (update t k.y k.z) ks
    else k :: sweep (update t k.y k.z) ks

def HasDom (ps : List Key) (q : Key) : Prop :=
  ∃ p ∈ ps, Dominates p q

private theorem dom_move_head (past tail : List Key) (k q : Key) :
    HasDom ((k :: past) ++ tail) q ↔ HasDom (past ++ k :: tail) q := by
  unfold HasDom
  simp only [List.mem_append, List.mem_cons, List.cons_append]
  grind

private theorem sweep_correct :
    ∀ (ks past : List Key) (t : Tree) (q : Key),
      ks.Pairwise LexGT →
      (∀ p ∈ past, ∀ k ∈ ks, LexGT p k) →
      WF t →
      Rep t past →
      (∀ p ∈ past ++ ks, p.y ∈ coords t) →
      (q ∈ sweep t ks ↔ q ∈ ks ∧ ¬ HasDom (past ++ ks) q) := by
  intro ks
  induction ks with
  | nil =>
    intro past t q _ _ _ _ _
    simp [sweep]
  | cons k ks ih =>
    intro past t q hs hp hw hr hc
    have hpair := List.pairwise_cons.mp hs
    have hprior : ∀ p ∈ k :: past, ∀ t ∈ ks, LexGT p t := by
      intro p hp' t ht
      rcases List.mem_cons.mp hp' with h | h
      · subst p; exact hpair.1 t ht
      · exact hp p h t (List.mem_cons_of_mem _ ht)
    have hcover : ∀ p ∈ (k :: past) ++ ks, p.y ∈ coords (update t k.y k.z) := by
      intro p h
      rw [update_coords]
      apply hc p
      simp only [List.mem_append, List.mem_cons, List.cons_append] at *
      grind
    have hk : k.y ∈ coords t := hc k (List.mem_append_right _ (by simp))
    have htail := ih (k :: past) (update t k.y k.z) q hpair.2 hprior
      (update_wf t k.y k.z hw) (register_rep t past k hw hr hk) hcover
    have hcPast : ∀ p ∈ past, p.y ∈ coords t := fun p h => hc p (List.mem_append_left _ h)
    have hquery : hitB (query t k.y) k.z = true ↔ HasDom past k := by
      rw [hitB_iff, suffix_exact t past hw hr hcPast]
      constructor
      · rintro ⟨p,hp',hy,hz⟩
        exact ⟨p,hp',(lex_dom_iff (hp p hp' k (by simp))).mpr ⟨hy,hz⟩⟩
      · rintro ⟨p,hp',hd⟩
        exact ⟨p,hp',hd.2.1,hd.2.2.1⟩
    by_cases he : q = k
    · subst q
      have hnot : k ∉ ks := by
        intro h
        exact (lex_asymm k k (hpair.1 k h)) (hpair.1 k h)
      have htailnot : k ∉ sweep (update t k.y k.z) ks := by
        intro h
        exact hnot (htail.mp h).1
      have hall : HasDom (past ++ k :: ks) k ↔ HasDom past k := by
        constructor
        · rintro ⟨p,hm,hd⟩
          rcases List.mem_append.mp hm with hm | hm
          · exact ⟨p,hm,hd⟩
          · rcases List.mem_cons.mp hm with h | h
            · subst p; have hcontra := dom_lex hd
              exact False.elim ((lex_asymm k k hcontra) hcontra)
            · exact False.elim ((lex_asymm k p (hpair.1 p h)) (dom_lex hd))
        · rintro ⟨p,hp',hd⟩
          exact ⟨p,List.mem_append_left _ hp',hd⟩
      by_cases hb : hitB (query t k.y) k.z = true
      · have hd := hquery.mp hb
        simp [sweep,hb,htailnot,hall,hd]
      · have hd : ¬ HasDom past k := fun h => hb (hquery.mpr h)
        simp [sweep,hb,htailnot,hall,hd]
    · rw [dom_move_head] at htail
      by_cases hb : hitB (query t k.y) k.z = true
      · simpa [sweep,hb,he] using htail
      · simpa [sweep,hb,he] using htail

def frontierKeys (ps : List Pt) : List Key :=
  sweep (buildInitial (compressedY ps)) (sortedKeys ps)

theorem frontier_keys_spec (ps : List Pt) (q : Key) :
    q ∈ frontierKeys ps ↔
      q ∈ sortedKeys ps ∧ ¬ HasDom (sortedKeys ps) q := by
  obtain ⟨hcoords,hw,hbucket,_⟩ := buildInitial_spec (compressedY ps) (compressedY_spec ps).2.1
  have hr : Rep (buildInitial (compressedY ps)) [] := by
    intro y z
    simp [hbucket,hit]
  have hc : ∀ p ∈ [] ++ sortedKeys ps, p.y ∈ coords (buildInitial (compressedY ps)) := by
    intro p hp
    simp only [List.nil_append] at hp
    rw [hcoords]
    obtain ⟨a,ha,he⟩ := (keys_mem ps p).mp hp
    exact (compressedY_spec ps).2.2 p.y |>.mpr ⟨a,ha,by rw [he]⟩
  simpa [frontierKeys] using sweep_correct (sortedKeys ps) []
    (buildInitial (compressedY ps)) q (sortedKeys_strict ps) (by simp) hw hr hc

theorem sweep_sublist (ks : List Key) (t : Tree) : List.Sublist (sweep t ks) ks := by
  induction ks generalizing t with
  | nil => simp [sweep]
  | cons k ks ih =>
    by_cases h : hitB (query t k.y) k.z = true
    · simpa [sweep,h] using (ih (update t k.y k.z)).cons k
    · simpa [sweep,h] using (ih (update t k.y k.z)).cons_cons k

def sortedPoints (ps : List Pt) : List Pt :=
  (sortMeter (fun a b => keyCmp a.key b.key) ps).1

private theorem sortedPoints_spec (ps : List Pt) :
    (sortedPoints ps).Pairwise (fun a b => keyCmp a.key b.key = true) := by
  rw [sortedPoints,sortMeter_eq]
  exact List.pairwise_mergeSort
    (by intro a b c; exact cmp_trans a.key b.key c.key)
    (by intro a b; exact cmp_total a.key b.key) _

-- Linear merge-join of winner keys with the sorted original records.
-- Every equal-valued record is copied, including its unique ID.
def emitGroups : List Key → List Pt → List Pt
  | [], _ => []
  | _, [] => []
  | k :: ks, p :: ps =>
    if p.key = k then p :: emitGroups (k :: ks) ps
    else if keyCmp p.key k then emitGroups (k :: ks) ps
    else emitGroups ks (p :: ps)
  termination_by ws ps => ws.length + ps.length

private theorem cmp_strict_of_ne {a b : Key} (h : keyCmp a b = true) (hne : a ≠ b) :
    LexGT a b := by
  simp only [keyCmp,decide_eq_true_eq] at h
  exact h.resolve_right hne

private theorem cmp_false_strict {a b : Key} (h : ¬ keyCmp a b = true) : LexGT b a := by
  have ht := cmp_total a b
  simp only [Bool.or_eq_true] at ht
  have hb := ht.resolve_left h
  have hn : b ≠ a := by
    intro he
    subst b
    exact h (by simp [keyCmp])
  exact cmp_strict_of_ne hb hn

theorem emitGroups_spec (ws : List Key) (ps : List Pt) (q : Pt)
    (hw : ws.Pairwise LexGT)
    (hp : ps.Pairwise (fun a b => keyCmp a.key b.key = true)) :
    q ∈ emitGroups ws ps ↔ q ∈ ps ∧ q.key ∈ ws := by
  cases ws with
  | nil => simp [emitGroups]
  | cons k ks =>
    cases ps with
    | nil => simp [emitGroups]
    | cons p ps =>
      have hws := List.pairwise_cons.mp hw
      have hps := List.pairwise_cons.mp hp
      by_cases he : p.key = k
      · rw [emitGroups,if_pos he, List.mem_cons,emitGroups_spec (k::ks) ps q hw hps.2]
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | ⟨hq,hk⟩)
          · exact ⟨Or.inl rfl,Or.inl he⟩
          · exact ⟨Or.inr hq,hk⟩
        · rintro ⟨(rfl | hq),hk⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hq,hk⟩
      · by_cases hcmp : keyCmp p.key k = true
        · have hstrict := cmp_strict_of_ne hcmp he
          have hn : p.key ∉ k :: ks := by
            intro hm
            rcases List.mem_cons.mp hm with h | h
            · exact he h
            · exact lex_asymm _ _ hstrict (hws.1 p.key h)
          rw [emitGroups,if_neg he,if_pos hcmp,emitGroups_spec (k::ks) ps q hw hps.2]
          constructor
          · rintro ⟨hq,hk⟩
            exact ⟨List.mem_cons_of_mem _ hq,hk⟩
          · rintro ⟨hq,hk⟩
            rcases List.mem_cons.mp hq with rfl | hq
            · exact False.elim (hn hk)
            · exact ⟨hq,hk⟩
        · have hstrict := cmp_false_strict hcmp
          have hn : ∀ a ∈ p :: ps, a.key ≠ k := by
            intro a ha h
            rcases List.mem_cons.mp ha with rfl | ha
            · exact he h
            · have hh := hps.1 a ha
              rw [h] at hh
              exact hcmp hh
          rw [emitGroups,if_neg he,if_neg hcmp,emitGroups_spec ks (p::ps) q hws.2 hp]
          constructor
          · rintro ⟨hq,hk⟩
            exact ⟨hq,List.mem_cons_of_mem _ hk⟩
          · rintro ⟨hq,hk⟩
            rcases List.mem_cons.mp hk with h | h
            · exact False.elim (hn q hq h)
            · exact ⟨hq,h⟩
  termination_by ws.length + ps.length

theorem emitGroups_sublist (ws : List Key) (ps : List Pt) : List.Sublist (emitGroups ws ps) ps := by
  cases ws with
  | nil => simp [emitGroups]
  | cons k ks =>
    cases ps with
    | nil => simp [emitGroups]
    | cons p ps =>
      by_cases he : p.key = k
      · simpa [emitGroups,he] using (emitGroups_sublist (k::ks) ps).cons_cons p
      · by_cases hc : keyCmp p.key k = true
        · simpa [emitGroups,he,hc] using (emitGroups_sublist (k::ks) ps).cons p
        · simpa [emitGroups,he,hc] using emitGroups_sublist ks (p::ps)
  termination_by ws.length + ps.length

def frontier (ps : List Pt) : List Pt :=
  emitGroups (frontierKeys ps) (sortedPoints ps)

theorem frontier_iff (ps : List Pt) (p : Pt) :
    p ∈ frontier ps ↔ p ∈ ps ∧ ¬ ∃ q ∈ ps, Dominates q.key p.key := by
  have hw : (frontierKeys ps).Pairwise LexGT :=
    (sortedKeys_strict ps).sublist (sweep_sublist _ _)
  rw [frontier,emitGroups_spec _ _ _ hw (sortedPoints_spec ps),frontier_keys_spec]
  simp only [sortedPoints,sortMeter_eq,List.mem_mergeSort]
  constructor
  · rintro ⟨hp,_,hn⟩
    refine ⟨hp,?_⟩
    rintro ⟨q,hq,hd⟩
    exact hn ⟨q.key,(keys_mem ps q.key).mpr ⟨q,hq,rfl⟩,hd⟩
  · rintro ⟨hp,hn⟩
    refine ⟨hp,(keys_mem ps p.key).mpr ⟨p,hp,rfl⟩,?_⟩
    rintro ⟨q,hq,hd⟩
    obtain ⟨a,ha,he⟩ := (keys_mem ps q).mp hq
    exact hn ⟨a,ha,he ▸ hd⟩

theorem keeps_unique_ids (ps : List Pt) (h : (ps.map Pt.id).Nodup) :
    ((frontier ps).map Pt.id).Nodup := by
  have hs : List.Sublist (frontier ps) (sortedPoints ps) := emitGroups_sublist _ _
  have hp := (List.mergeSort_perm ps (fun a b => keyCmp a.key b.key)).map Pt.id
  have hn : ((sortedPoints ps).map Pt.id).Nodup := by simpa [sortedPoints,sortMeter_eq] using hp.nodup_iff.mpr h
  exact (hs.map Pt.id).nodup hn

theorem equal_key_membership (ps : List Pt) (p q : Pt)
    (hp : p ∈ ps) (hq : q ∈ ps) (he : p.key = q.key) :
    p ∈ frontier ps ↔ q ∈ frontier ps := by
  rw [frontier_iff, frontier_iff]
  simp [hp,hq,he]

theorem empty_query (y : Int) : query .empty y = none := rfl

theorem negative_query : query (.leaf (-2) (some (-7))) (-3) = some (-7) := rfl

def demo : List Pt :=
  [{id := 1, key := ⟨-1,-2,-3⟩}, {id := 2, key := ⟨-1,-2,-3⟩},
   {id := 3, key := ⟨-1,-3,-3⟩}, {id := 4, key := ⟨-2,-1,-2⟩}]


-- Actual tree visits: a single selected child plus cached summaries.
-- Query accesses one cached sibling maximum when crossing the pivot.
def queryVisits : Tree → Int → Nat
  | .empty,_ => 1
  | .leaf _ _,_ => 1
  | .fork p _ l r,q => if q < p then 2 + queryVisits l q else 1 + queryVisits r q

-- Update allocates/recomputes the selected path and reads both child cache values.
def updateVisits : Tree → Int → Nat
  | .empty,_ => 1
  | .leaf _ _,_ => 1
  | .fork p _ l r,q => 3 + (if q < p then updateVisits l q else updateVisits r q)

theorem queryVisits_bound (t : Tree) (q : Int) :
    queryVisits t q ≤ 2*height t+1 := by
  induction t with
  | empty => simp [queryVisits,height]
  | leaf => simp [queryVisits,height]
  | fork p v l r ihl ihr =>
    by_cases h : q < p <;> simp only [queryVisits,height,h,if_true,if_false] <;> omega

theorem updateVisits_bound (t : Tree) (q : Int) :
    updateVisits t q ≤ 3*height t+1 := by
  induction t with
  | empty => simp [updateVisits,height]
  | leaf => simp [updateVisits,height]
  | fork p v l r ihl ihr =>
    by_cases h : q < p <;> simp only [updateVisits,height,h,if_true,if_false] <;> omega

def sweepVisits (t : Tree) : List Key → Nat
  | [] => 0
  | k::ks => queryVisits t k.y + updateVisits t k.y +
      sweepVisits (update t k.y k.z) ks

theorem sweepVisits_bound (ks : List Key) (t : Tree) :
    sweepVisits t ks ≤ ks.length * (5 * height t + 2) := by
  induction ks generalizing t with
  | nil => simp [sweepVisits]
  | cons k ks ih =>
    have hq := queryVisits_bound t k.y
    have hu := updateVisits_bound t k.y
    have ht := ih (update t k.y k.z)
    rw [update_height] at ht
    simp only [sweepVisits,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem frontier_tree_visits_bound (ps : List Pt) :
    sweepVisits (buildInitial (compressedY ps)) (sortedKeys ps) ≤
      ps.length * (5 * ((compressedY ps).length.log2+2) + 2) := by
  have h := sweepVisits_bound (sortedKeys ps) (buildInitial (compressedY ps))
  obtain ⟨_,_,_,hh⟩ := buildInitial_spec (compressedY ps) (compressedY_spec ps).2.1
  exact Nat.le_trans h (Nat.mul_le_mul (sortedKeys_length ps) (by omega))


-- The following counters mirror the actual executed branches.
def adjComparisons {α : Type} [DecidableEq α] : List α → Nat
  | [] => 0
  | _::xs => adjComparisons xs + (if adjUniq xs = [] then 0 else 1)

theorem adjComparisons_bound {α : Type} [DecidableEq α] (xs : List α) :
    adjComparisons xs ≤ xs.length := by
  induction xs with
  | nil => simp [adjComparisons]
  | cons x xs ih =>
    by_cases h : adjUniq xs = [] <;> simp [adjComparisons,h] <;> omega

def emitComparisons : List Key → List Pt → Nat
  | [],_ => 0
  | _,[] => 0
  | k::ks,p::ps =>
    if p.key = k then 1 + emitComparisons (k::ks) ps
    else if keyCmp p.key k then 2 + emitComparisons (k::ks) ps
    else 2 + emitComparisons ks (p::ps)
  termination_by ws ps => ws.length+ps.length

theorem emitComparisons_bound (ws : List Key) (ps : List Pt) :
    emitComparisons ws ps ≤ 2 * (ws.length+ps.length) := by
  cases ws with
  | nil => simp [emitComparisons]
  | cons k ks =>
    cases ps with
    | nil => simp [emitComparisons]
    | cons p ps =>
      by_cases h : p.key = k
      · have hh := emitComparisons_bound (k::ks) ps
        simp [emitComparisons,h] at *
        omega
      · by_cases hc : keyCmp p.key k = true
        · have hh := emitComparisons_bound (k::ks) ps
          simp [emitComparisons,h,hc] at *
          omega
        · have hh := emitComparisons_bound ks (p::ps)
          simp [emitComparisons,h,hc] at *
          omega
  termination_by ws.length+ps.length

-- Count an equality or ordering operation on a key as a single comparator
-- call (each key comprises exactly three integer coordinates).
-- Count joinMax once even when an empty argument makes it free.
def queryComparisons : Tree → Int → Nat
  | .empty,_ => 0
  | .leaf _ _,_ => 1
  | .fork p _ l r,q =>
    if q < p then 2+queryComparisons l q else 1+queryComparisons r q

def updateComparisons : Tree → Int → Nat
  | .empty,_ => 0
  | .leaf _ _,_ => 2
  | .fork p _ l r,q =>
    2+(if q < p then updateComparisons l q else updateComparisons r q)

theorem queryComparisons_bound (t : Tree) (q : Int) :
    queryComparisons t q ≤ queryVisits t q := by
  induction t with
  | empty => simp [queryComparisons,queryVisits]
  | leaf => simp [queryComparisons,queryVisits]
  | fork p v l r ihl ihr =>
    by_cases h : q < p <;> simp [queryComparisons,queryVisits,h] <;> omega

theorem updateComparisons_bound (t : Tree) (q : Int) :
    updateComparisons t q ≤ 2*updateVisits t q := by
  induction t with
  | empty => simp [updateComparisons,updateVisits]
  | leaf => simp [updateComparisons,updateVisits]
  | fork p v l r ihl ihr =>
    by_cases h : q < p <;> simp [updateComparisons,updateVisits,h] <;> omega

def sweepComparisons (t : Tree) : List Key → Nat
  | [] => 0
  | k::ks => queryComparisons t k.y + updateComparisons t k.y + 1 +
      sweepComparisons (update t k.y k.z) ks

theorem sweepComparisons_bound (ks : List Key) (t : Tree) :
    sweepComparisons t ks ≤ 2*sweepVisits t ks + ks.length := by
  induction ks generalizing t with
  | nil => simp [sweepComparisons,sweepVisits]
  | cons k ks ih =>
    have hq := queryComparisons_bound t k.y
    have hu := updateComparisons_bound t k.y
    have hh := ih (update t k.y k.z)
    simp only [sweepComparisons,sweepVisits,List.length_cons]
    omega

theorem frontierKeys_length (ps : List Pt) : (frontierKeys ps).length ≤ ps.length :=
  Nat.le_trans (sweep_sublist _ _).length_le (sortedKeys_length ps)

-- Three sorts (keys, second-axis coordinates, original IDs), two adjacent
-- group-collapse passes, one suffix-query/update sweep, one merge-join.
def comparisonBudget (ps : List Pt) : Nat :=
  (sortMeter keyCmp (ps.map Pt.key)).2 +
  (sortMeter (fun a b => decide (a ≤ b)) (ps.map fun p => p.key.y)).2 +
  (sortMeter (fun a b => keyCmp a.key b.key) ps).2 +
  adjComparisons (sortMeter keyCmp (ps.map Pt.key)).1 +
  adjComparisons (sortMeter (fun a b => decide (a ≤ b)) (ps.map fun p => p.key.y)).1 +
  sweepComparisons (buildInitial (compressedY ps)) (sortedKeys ps) +
  emitComparisons (frontierKeys ps) (sortedPoints ps)

-- Explicit finite comparison upper bound (logarithmic in the input length
-- and number of distinct y coordinates, not a claim about processor time).
theorem full_comparison_bound (ps : List Pt) :
    comparisonBudget ps ≤
      3*(ps.length*(ps.length.log2+1)) + 7*ps.length +
      2*(ps.length*(5*((compressedY ps).length.log2+2)+2)) := by
  have h1 := sortMeter_log_bound keyCmp (ps.map Pt.key)
  have h2 := sortMeter_log_bound (fun a b : Int => decide (a ≤ b)) (ps.map fun p => p.key.y)
  have h3 := sortMeter_log_bound (fun a b : Pt => keyCmp a.key b.key) ps
  have h4 := adjComparisons_bound (sortMeter keyCmp (ps.map Pt.key)).1
  have h5 := adjComparisons_bound (sortMeter (fun a b => decide (a ≤ b))
    (ps.map fun p => p.key.y)).1
  rw [sortMeter_eq,List.length_mergeSort,List.length_map] at h4 h5
  simp only [List.length_map] at h1 h2
  have h6 := sweepComparisons_bound (sortedKeys ps) (buildInitial (compressedY ps))
  have hv := frontier_tree_visits_bound ps
  have h7 := emitComparisons_bound (frontierKeys ps) (sortedPoints ps)
  rw [sortedPoints,sortMeter_eq,List.length_mergeSort] at h7
  have h8 := frontierKeys_length ps
  have h9 := sortedKeys_length ps
  unfold comparisonBudget
  rw [sortMeter_eq, sortMeter_eq, sortedPoints, sortMeter_eq]
  omega

-- Construction reads two cached child values and allocates one fork;
-- allocation of an empty or leaf node costs one visit. No comparisons of
-- coordinates are needed for the construction from the sorted distinct list.
def nodeCount : Tree → Nat
  | .empty => 0
  | .leaf _ _ => 1
  | .fork _ _ l r => 1 + nodeCount l + nodeCount r

def constructionVisits : Tree → Nat
  | .empty => 1
  | .leaf _ _ => 1
  | .fork _ _ l r => 3 + constructionVisits l + constructionVisits r

theorem constructionVisits_bound (t : Tree) :
    constructionVisits t ≤ 4*nodeCount t+1 := by
  induction t with
  | empty => simp [constructionVisits,nodeCount]
  | leaf => simp [constructionVisits,nodeCount]
  | fork p v l r ihl ihr =>
    simp only [constructionVisits,nodeCount]
    omega

theorem nodeCount_lt_power (t : Tree) : nodeCount t < 2^(height t) := by
  induction t with
  | empty => simp [nodeCount,height]
  | leaf => simp [nodeCount,height]
  | fork p v l r ihl ihr =>
    have hl := Nat.pow_le_pow_right (n := 2) (by decide)
      (Nat.le_max_left (height l) (height r))
    have hr := Nat.pow_le_pow_right (n := 2) (by decide)
      (Nat.le_max_right (height l) (height r))
    change 1+nodeCount l+nodeCount r < 2^(1+max (height l) (height r))
    rw [show 1+max (height l) (height r) = max (height l) (height r)+1 by omega, Nat.pow_succ]
    omega

theorem full_tree_visits_bound (ps : List Pt) :
    constructionVisits (buildInitial (compressedY ps)) +
    sweepVisits (buildInitial (compressedY ps)) (sortedKeys ps) ≤
    4*2^((compressedY ps).length.log2+2)+1 +
    ps.length*(5*((compressedY ps).length.log2+2)+2) := by
  obtain ⟨_,_,_,hh⟩ := buildInitial_spec (compressedY ps) (compressedY_spec ps).2.1
  have hn := nodeCount_lt_power (buildInitial (compressedY ps))
  have hp := Nat.pow_le_pow_right (n:=2) (by decide) hh
  have hc := constructionVisits_bound (buildInitial (compressedY ps))
  have hs := frontier_tree_visits_bound ps
  omega

end TripleFront
