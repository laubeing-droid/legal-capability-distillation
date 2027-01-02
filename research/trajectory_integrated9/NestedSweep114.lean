import NestedIndex114
namespace NestedSweep114
open TripleFront NestedIndex114

def GE : (k : Nat) → Key k → Key k → Prop
  | 0,a,b => b≤a
  | k+1,a,b => b.1≤a.1 ∧ GE k a.2 b.2

def LexGT : (k : Nat) → Key k → Key k → Prop
  | 0,a,b => b<a
  | k+1,a,b => b.1<a.1 ∨ (a.1=b.1 ∧ LexGT k a.2 b.2)

instance lexDec (k : Nat) (a b : Key k) : Decidable (LexGT k a b) := by
  induction k with
  | zero => exact inferInstanceAs (Decidable (b<a))
  | succ k ih =>
    letI := ih a.2 b.2
    exact inferInstanceAs (Decidable (b.1<a.1 ∨ (a.1=b.1 ∧ LexGT k a.2 b.2)))

def cmp (k : Nat) (a b : Key k) : Bool := decide (LexGT k a b ∨ a=b)

theorem lex_asymm (k : Nat) (a b : Key k) (h : LexGT k a b) : ¬ LexGT k b a := by
  induction k with
  | zero => exact Int.not_lt_of_ge (Int.le_of_lt h)
  | succ k ih =>
    intro z
    rcases h with h | ⟨e,h⟩
    · rcases z with z | ⟨z,_⟩ <;> omega
    · rcases z with z | ⟨z,t⟩
      · omega
      · exact ih a.2 b.2 h t

theorem lex_trans (k : Nat) (a b c : Key k) (h : LexGT k a b) (h' : LexGT k b c) : LexGT k a c := by
  induction k with
  | zero => exact Int.lt_trans h' h
  | succ k ih =>
    rcases h with h | ⟨e,h⟩
    · rcases h' with h' | ⟨e',h'⟩ <;> exact Or.inl (by omega)
    · rcases h' with h' | ⟨e',h'⟩
      · exact Or.inl (by omega)
      · exact Or.inr ⟨e.trans e',ih _ _ _ h h'⟩

theorem lex_trichotomy (k : Nat) (a b : Key k) : LexGT k a b ∨ a=b ∨ LexGT k b a := by
  induction k with
  | zero =>
    rcases Int.lt_trichotomy b a with z | z | z
    · exact Or.inl z
    · exact Or.inr (Or.inl z.symm)
    · exact Or.inr (Or.inr z)
  | succ k ih =>
    by_cases h : a.1=b.1
    · rcases ih a.2 b.2 with z | z | z
      · exact Or.inl (Or.inr ⟨h,z⟩)
      · exact Or.inr (Or.inl (Prod.ext h z))
      · exact Or.inr (Or.inr (Or.inr ⟨h.symm,z⟩))
    · by_cases z : b.1<a.1
      · exact Or.inl (Or.inl z)
      · exact Or.inr (Or.inr (Or.inl (by omega)))

theorem cmp_trans (k : Nat) (a b c : Key k) (h : cmp k a b = true) (h' : cmp k b c = true) :
    cmp k a c = true := by
  simp only [cmp,decide_eq_true_eq] at *
  rcases h with h | rfl
  · rcases h' with z | rfl
    · exact Or.inl (lex_trans k _ _ _ h z)
    · exact Or.inl h
  · exact h'

theorem cmp_total (k : Nat) (a b : Key k) : cmp k a b || cmp k b a := by
  simp only [Bool.or_eq_true,cmp,decide_eq_true_eq]
  rcases lex_trichotomy k a b with h | h | h
  · exact Or.inl (Or.inl h)
  · exact Or.inl (Or.inr h)
  · exact Or.inr (Or.inl h)

def dominates (k : Nat) (a b : Key k) : Prop := GE k a b ∧ a≠b

theorem dom_lex (k : Nat) (a b : Key k) (h : dominates k a b) : LexGT k a b := by
  induction k with
  | zero =>
    obtain ⟨le,ne⟩ := h
    rcases Int.lt_trichotomy b a with z | z | z
    · exact z
    · exact False.elim (ne z.symm)
    · exact False.elim (Int.not_lt_of_ge le z)
  | succ k ih =>
    obtain ⟨⟨le,g⟩,ne⟩ := h
    by_cases eq : a.1=b.1
    · have n : a.2≠b.2 := fun z => ne (Prod.ext eq z)
      exact Or.inr ⟨eq,ih _ _ ⟨g,n⟩⟩
    · exact Or.inl (by omega)

theorem sat_all_coordinates (k : Nat) (q p : Key k) :
    Sat k q p (last k q) ↔ GE k p q := by
  induction k with
  | zero => rfl
  | succ k ih => simp [Sat,last,GE,ih]

theorem lex_dom_suffix (k : Nat) (a b : Key (k+1)) (h : LexGT (k+1) a b) :
    dominates (k+1) a b ↔ Sat k b.2 a.2 (last k b.2) := by
  rw [sat_all_coordinates]
  have first : b.1≤a.1 := by rcases h with h | h <;> omega
  have ne : a≠b := by intro e; subst a; exact lex_asymm _ _ _ h h
  exact ⟨fun z => z.1.2,fun z => ⟨⟨first,z⟩,ne⟩⟩

private theorem uniqSub {α : Type} [DecidableEq α] (xs : List α) :
    List.Sublist (adjUniq xs) xs := by
  induction xs with
  | nil => simp [adjUniq]
  | cons x xs ih =>
    cases h : adjUniq xs with
    | nil => simp [adjUniq,h,List.cons_sublist_cons]
    | cons y ys =>
      rw [h] at ih
      by_cases e : x=y
      · simpa [adjUniq,h,e] using ih.cons x
      · simpa [adjUniq,h,e] using ih.cons_cons x

private theorem uniq_nodup (k : Nat) (xs : List (Key k))
    (hs : xs.Pairwise (fun a b => cmp k a b = true)) : (adjUniq xs).Nodup := by
  induction xs with
  | nil => simp [adjUniq]
  | cons x xs ih =>
    have hp := List.pairwise_cons.mp hs
    have ht := ih hp.2
    have htailSort := hp.2.sublist (uniqSub xs)
    cases e : adjUniq xs with
    | nil => simp [adjUniq,e]
    | cons y ys =>
      rw [e] at ht htailSort
      by_cases hxy : x=y
      · simpa [adjUniq,e,hxy] using ht
      · simp only [adjUniq,e,if_neg hxy]
        refine List.nodup_cons.mpr ⟨?_,ht⟩
        intro m
        rcases List.mem_cons.mp m with z | z
        · exact hxy z
        · have hy : y∈xs := (adjUniq_mem y xs).mp (by rw [e]; simp)
          have h1 := hp.1 y hy
          have h2 := (List.pairwise_cons.mp htailSort).1 x z
          simp only [cmp,decide_eq_true_eq] at h1 h2
          rcases h1 with h1 | h1
          · rcases h2 with h2 | h2
            · exact lex_asymm _ _ _ h1 h2
            · exact hxy h2.symm
          · exact hxy h1

private theorem strict_sorted (k : Nat) (xs : List (Key k))
    (hs : xs.Pairwise (fun a b => cmp k a b = true)) (hn : xs.Nodup) : xs.Pairwise (LexGT k) := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨hp,ht⟩ := List.pairwise_cons.mp hs
    obtain ⟨hd,hn⟩ := List.nodup_cons.mp hn
    apply List.pairwise_cons.mpr
    refine ⟨?_,ih ht hn⟩
    intro b hb
    have z := hp b hb
    simp only [cmp,decide_eq_true_eq] at z
    exact z.resolve_right (fun e => hd (e.symm ▸ hb))

def sortedKeys (k : Nat) (xs : List (Key k)) := adjUniq (sortMeter (cmp k) xs).1

theorem sorted_keys_strict (k : Nat) (xs : List (Key k)) :
    (sortedKeys k xs).Pairwise (LexGT k) := by
  unfold sortedKeys
  rw [sortMeter_eq]
  have hs := List.pairwise_mergeSort (cmp_trans k) (cmp_total k) xs
  exact strict_sorted k _ (hs.sublist (uniqSub _)) (uniq_nodup k _ hs)

theorem sorted_keys_exact (k : Nat) (xs : List (Key k)) (q : Key k) :
    q∈sortedKeys k xs ↔ q∈xs := by
  simp [sortedKeys,sortMeter_eq,adjUniq_mem,List.mem_mergeSort]

theorem sorted_keys_length (k : Nat) (xs : List (Key k)) :
    (sortedKeys k xs).length≤xs.length := by
  unfold sortedKeys
  rw [sortMeter_eq]
  simpa using (uniqSub (xs.mergeSort (cmp k))).length_le

def sweep (k : Nat) (t : Index k) : List (Key (k+1)) → List (Key (k+1))
  | [] => []
  | p::ps => if hitB (queryN k t p.2) (last k p.2) then sweep k (updateN k t p.2) ps
    else p::sweep k (updateN k t p.2) ps

def HasDom (k : Nat) (ps : List (Key k)) (q : Key k) : Prop := ∃ p∈ps, dominates k p q

private theorem dom_move (k : Nat) (past tail : List (Key k)) (p q : Key k) :
    HasDom k ((p::past)++tail) q ↔ HasDom k (past++p::tail) q := by
  unfold HasDom
  simp only [List.mem_append,List.mem_cons,List.cons_append]
  grind

private theorem hit_iff (v : Option Int) (w : Int) : hitB v w = true ↔ hit v w := by
  cases v <;> simp [hitB,hit]

theorem sweep_correct (k : Nat) (ks past : List (Key (k+1))) (t : Index k) (a : Axes k)
    (q : Key (k+1)) (hs : ks.Pairwise (LexGT (k+1)))
    (hp : ∀ p∈past, ∀ x∈ks, LexGT (k+1) p x)
    (hg : Good k t a (past.map Prod.snd))
    (hc : ∀ p∈past++ks, covered k a p.2) :
    q∈sweep k t ks ↔ q∈ks ∧ ¬HasDom (k+1) (past++ks) q := by
  induction ks generalizing past t with
  | nil => simp [sweep]
  | cons p ps ih =>
    obtain ⟨pair,sort⟩ := List.pairwise_cons.mp hs
    have prior : ∀ x∈p::past, ∀ y∈ps, LexGT (k+1) x y := by
      intro x hx y hy
      rcases List.mem_cons.mp hx with rfl | hx
      · exact pair y hy
      · exact hp x hx y (List.mem_cons_of_mem _ hy)
    have cover : ∀ x∈(p::past)++ps, covered k a x.2 := by
      intro x hx; apply hc x
      simp only [List.mem_cons,List.mem_append,List.cons_append] at *
      grind
    have hup := update_goodN k t a (past.map Prod.snd) hg p.2 (hc p (List.mem_append_right _ (by simp)))
    have tail := ih (p::past) (updateN k t p.2) sort prior hup cover
    have hquery : hitB (queryN k t p.2) (last k p.2) = true ↔ HasDom (k+1) past p := by
      rw [hit_iff,query_exactN k t a _ hg]
      constructor
      · rintro ⟨z,hz,hrel⟩
        obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hz
        exact ⟨x,hx,(lex_dom_suffix k x p (hp x hx p (by simp))).mpr hrel⟩
      · rintro ⟨x,hx,hd⟩
        exact ⟨x.2,List.mem_map_of_mem hx,(lex_dom_suffix k x p (hp x hx p (by simp))).mp hd⟩
    by_cases e : q=p
    · subst q
      have hn : p∉ps := fun h => lex_asymm _ _ _ (pair p h) (pair p h)
      have htailnot : p∉sweep k (updateN k t p.2) ps := fun h => hn (tail.mp h).1
      have hall : HasDom (k+1) (past++p::ps) p ↔ HasDom (k+1) past p := by
        constructor
        · rintro ⟨x,hx,hd⟩
          rcases List.mem_append.mp hx with hx | hx
          · exact ⟨x,hx,hd⟩
          · rcases List.mem_cons.mp hx with rfl | hx
            · exact False.elim (hd.2 rfl)
            · exact False.elim (lex_asymm _ _ _ (pair x hx) (dom_lex _ _ _ hd))
        · rintro ⟨x,hx,hd⟩; exact ⟨x,List.mem_append_left _ hx,hd⟩
      by_cases h : hitB (queryN k t p.2) (last k p.2) = true
      · have yes := hquery.mp h
        simp [sweep,h,htailnot,hall,yes]
      · have no : ¬HasDom (k+1) past p := fun h' => h (hquery.mpr h')
        simp [sweep,h,htailnot,hall,no]
    · rw [dom_move] at tail
      by_cases h : hitB (queryN k t p.2) (last k p.2) = true <;> simpa [sweep,h,e] using tail

theorem sweep_sublist (k : Nat) (ks : List (Key (k+1))) (t : Index k) :
    (sweep k t ks).Sublist ks := by
  induction ks generalizing t with
  | nil => simp [sweep]
  | cons p ps ih =>
    by_cases h : hitB (queryN k t p.2) (last k p.2) = true
    · simpa [sweep,h] using (ih (updateN k t p.2)).cons p
    · simpa [sweep,h] using (ih (updateN k t p.2)).cons_cons p

def frontierKeys (k : Nat) (xs : List (Key (k+1))) : List (Key (k+1)) :=
  let axes := compressAxes k (xs.map Prod.snd)
  sweep k (emptyIndex k axes) (sortedKeys (k+1) xs)

theorem frontier_keys_exact (k : Nat) (xs : List (Key (k+1))) (q : Key (k+1)) :
    q∈frontierKeys k xs ↔ q∈xs ∧ ¬HasDom (k+1) xs q := by
  let a := compressAxes k (xs.map Prod.snd)
  let ks := sortedKeys (k+1) xs
  obtain ⟨sort,c⟩ := compress_axes_correct k (xs.map Prod.snd)
  have hg := empty_good k a sort
  have cover : ∀ p∈([] : List (Key (k+1)))++ks, covered k a p.2 := by
    intro p hp
    have m : p∈xs := (sorted_keys_exact _ _ _).mp (by simpa using hp)
    exact c _ (List.mem_map_of_mem m)
  have e := sweep_correct k ks [] (emptyIndex k a) a q (sorted_keys_strict _ _) (by simp) hg cover
  have hdom : HasDom (k+1) ks q ↔ HasDom (k+1) xs q := by
    unfold HasDom
    simp only [ks,sorted_keys_exact]
  simpa [frontierKeys,a,ks,sorted_keys_exact,hdom] using e
end NestedSweep114
