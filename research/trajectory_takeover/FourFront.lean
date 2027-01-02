import TripleFront

namespace FourFront
open TripleFront

structure Key4 where
  x : Int
  y : Int
  z : Int
  w : Int
  deriving DecidableEq, Repr

structure Pt4 where
  id : Nat
  key : Key4
  deriving DecidableEq, Repr

abbrev LexGT4 (a b : Key4) : Prop :=
  b.x < a.x ∨ (a.x = b.x ∧ (b.y < a.y ∨ (a.y = b.y ∧
    (b.z < a.z ∨ (a.z = b.z ∧ b.w < a.w)))))

abbrev Dominates4 (a b : Key4) : Prop :=
  b.x ≤ a.x ∧ b.y ≤ a.y ∧ b.z ≤ a.z ∧ b.w ≤ a.w ∧
    (b.x < a.x ∨ b.y < a.y ∨ b.z < a.z ∨ b.w < a.w)

def cmp4 (a b : Key4) : Bool := decide (LexGT4 a b ∨ a = b)

private theorem lex_trans (a b c : Key4) (h : LexGT4 a b) (h' : LexGT4 b c) : LexGT4 a c := by omega
private theorem lex_asymm (a b : Key4) (h : LexGT4 a b) : ¬ LexGT4 b a := by omega
private theorem dom_lex {a b : Key4} (h : Dominates4 a b) : LexGT4 a b := by omega
private theorem lex_dom_iff {a b : Key4} (h : LexGT4 a b) :
    Dominates4 a b ↔ b.y ≤ a.y ∧ b.z ≤ a.z ∧ b.w ≤ a.w := by omega
private theorem cmp_trans (a b c : Key4) (hab : cmp4 a b) (hbc : cmp4 b c) : cmp4 a c := by
  simp only [cmp4, decide_eq_true_eq] at *
  rcases hab with h | h
  · rcases hbc with h' | h'
    · exact Or.inl (lex_trans a b c h h')
    · subst c; exact Or.inl h
  · subst b; exact hbc
private theorem cmp_total (a b : Key4) : cmp4 a b || cmp4 b a := by
  cases a with
  | mk x y z w =>
    cases b with
    | mk x' y' z' w' =>
      simp [cmp4, LexGT4, Key4.mk.injEq] <;> omega

-- Use the pinned, proved three-dimensional integer compression on the
-- selected coordinate projection, entirely independent of the other fields.
def project (axis : Key4 → Int) (ps : List Pt4) : List TripleFront.Pt :=
  ps.map fun p => ⟨p.id,⟨0,axis p.key,0⟩⟩

def compress (axis : Key4 → Int) (ps : List Pt4) : List Int :=
  compressedY (project axis ps)

theorem compress_spec (axis : Key4 → Int) (ps : List Pt4) :
    (compress axis ps).Nodup ∧ (compress axis ps).Pairwise (· < ·) ∧
      ∀ x, x ∈ compress axis ps ↔ ∃ p ∈ ps, axis p.key = x := by
  obtain ⟨hn,hs,hm⟩ := compressedY_spec (project axis ps)
  refine ⟨hn,hs,?_⟩
  intro x
  change x ∈ compressedY (project axis ps) ↔ _
  rw [hm]
  constructor
  · rintro ⟨p,hp,hx⟩
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact ⟨q,hq,hx⟩
  · rintro ⟨p,hp,hx⟩
    exact ⟨⟨p.id,⟨0,axis p.key,0⟩⟩,List.mem_map_of_mem hp,hx⟩

theorem compress_length (axis : Key4 → Int) (ps : List Pt4) :
    (compress axis ps).length ≤ ps.length := by
  simpa [compress,project] using compressedY_length (project axis ps)

private theorem uniqSub {α : Type} [DecidableEq α] (xs : List α) :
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

private theorem uniqNodup4 (xs : List Key4)
    (hs : xs.Pairwise (fun a b => cmp4 a b = true)) : (adjUniq xs).Nodup := by
  induction xs with
  | nil => simp [adjUniq]
  | cons x xs ih =>
    have hp := List.pairwise_cons.mp hs
    have ht := ih hp.2
    have htailSort := hp.2.sublist (uniqSub xs)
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
          have h1 := hp.1 y hy
          have h2 := (List.pairwise_cons.mp htailSort).1 x hm
          simp only [cmp4,decide_eq_true_eq] at h1 h2
          rcases h1 with h1 | h1
          · rcases h2 with h2 | h2
            · exact lex_asymm x y h1 h2
            · exact hxy h2.symm
          · exact hxy h1

def sortedKeys4 (ps : List Pt4) : List Key4 := adjUniq (sortMeter cmp4 (ps.map Pt4.key)).1

theorem keys4_mem (ps : List Pt4) (q : Key4) :
    q ∈ sortedKeys4 ps ↔ ∃ p ∈ ps, p.key = q := by
  simp only [sortedKeys4,sortMeter_eq,adjUniq_mem,List.mem_mergeSort,List.mem_map]

private theorem strict4 (ks : List Key4)
    (hs : ks.Pairwise (fun a b => cmp4 a b = true)) (hn : ks.Nodup) :
    ks.Pairwise LexGT4 := by
  induction ks with
  | nil => simp
  | cons k ks ih =>
    have hp := List.pairwise_cons.mp hs
    have hd := List.nodup_cons.mp hn
    refine List.pairwise_cons.mpr ⟨?_,ih hp.2 hd.2⟩
    intro q hq
    have h := hp.1 q hq
    simp only [cmp4,decide_eq_true_eq] at h
    rcases h with h | h
    · exact h
    · subst q; exact False.elim (hd.1 hq)

theorem sortedKeys4_strict (ps : List Pt4) : (sortedKeys4 ps).Pairwise LexGT4 := by
  unfold sortedKeys4
  rw [sortMeter_eq]
  have hs := List.pairwise_mergeSort cmp_trans cmp_total (ps.map Pt4.key)
  exact strict4 _ (hs.sublist (uniqSub _)) (uniqNodup4 _ hs)

theorem sortedKeys4_length (ps : List Pt4) : (sortedKeys4 ps).length ≤ ps.length := by
  unfold sortedKeys4
  rw [sortMeter_eq]
  simpa using (uniqSub ((ps.map Pt4.key).mergeSort cmp4)).length_le

private theorem join_hit4 (a b : Option Int) (w : Int) :
    hit (joinMax a b) w ↔ hit a w ∨ hit b w := by
  cases a <;> cases b <;> simp [joinMax,hit]
  split <;> omega
private theorem hitB_iff4 (v : Option Int) (w : Int) : hitB v w = true ↔ hit v w := by
  cases v <;> simp [hitB,hit]

structure InnerGood (s : TripleFront.Tree) (zs : List Int) (past : List Key4) : Prop where
  wf : WF s
  coord : coords s = zs
  cover : ∀ p ∈ past, p.z ∈ zs
  rep : ∀ z w, hit (bucket s z) w ↔ ∃ p ∈ past, p.z = z ∧ w ≤ p.w

theorem innerQuery_exact (s : TripleFront.Tree) (zs : List Int) (past : List Key4)
    (h : InnerGood s zs past) (z w : Int) :
    hit (query s z) w ↔ ∃ p ∈ past, z ≤ p.z ∧ w ≤ p.w := by
  rw [query_exact s h.wf]
  constructor
  · rintro ⟨u,hu,hz,hw⟩
    obtain ⟨p,hp,he,hw⟩ := (h.rep u w).mp hw
    exact ⟨p,hp,he ▸ hz,hw⟩
  · rintro ⟨p,hp,hz,hw⟩
    exact ⟨p.z,h.coord.symm ▸ h.cover p hp,hz,(h.rep p.z w).mpr ⟨p,hp,rfl,hw⟩⟩

theorem innerUpdate_good (s : TripleFront.Tree) (zs : List Int) (past : List Key4) (k : Key4)
    (h : InnerGood s zs past) (hk : k.z ∈ zs) :
    InnerGood (update s k.z k.w) zs (k :: past) := by
  refine ⟨update_wf s k.z k.w h.wf,(update_coords s k.z k.w).trans h.coord,?_,?_⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hk
    · exact h.cover p hp
  · intro z w
    rw [bucket_update _ _ _ _ h.wf]
    by_cases hz : z = k.z
    · have hm : z ∈ coords s := by rw [h.coord,hz]; exact hk
      rw [if_pos ⟨hz,hm⟩,join_hit4,h.rep]
      simp only [hit,List.mem_cons]
      constructor
      · rintro (⟨p,hp,he,hw⟩ | hw)
        · exact ⟨p,Or.inr hp,he,hw⟩
        · exact ⟨k,Or.inl rfl,hz.symm,hw⟩
      · rintro ⟨p,hp,he,hw⟩
        rcases hp with rfl | hp
        · exact Or.inr hw
        · exact Or.inl ⟨p,hp,he,hw⟩
    · rw [if_neg (fun h' => hz h'.1),h.rep]
      constructor
      · rintro ⟨p,hp,he,hw⟩
        exact ⟨p,List.mem_cons_of_mem _ hp,he,hw⟩
      · rintro ⟨p,hp,he,hw⟩
        rcases List.mem_cons.mp hp with rfl | hp
        · exact False.elim (hz he.symm)
        · exact ⟨p,hp,he,hw⟩

theorem initialInner_good (zs : List Int) (hs : zs.Pairwise (· < ·)) :
    InnerGood (buildInitial zs) zs [] := by
  obtain ⟨hc,hw,hb,_⟩ := buildInitial_spec zs hs
  exact ⟨hw,hc,by simp,by intro z w; simp [hb,hit]⟩

inductive Outer where
  | empty
  | leaf (y : Int) (s : TripleFront.Tree)
  | fork (pivot : Int) (s : TripleFront.Tree) (l r : Outer)
  deriving Repr

def ys : Outer → List Int
  | .empty => []
  | .leaf y _ => [y]
  | .fork _ _ l r => ys l ++ ys r

def below (v : Int) (past : List Key4) : List Key4 := past.filter fun k => decide (k.y < v)
def above (v : Int) (past : List Key4) : List Key4 := past.filter fun k => decide (v ≤ k.y)

theorem below_iff (v : Int) (past : List Key4) (k : Key4) :
    k ∈ below v past ↔ k ∈ past ∧ k.y < v := by simp [below]
theorem above_iff (v : Int) (past : List Key4) (k : Key4) :
    k ∈ above v past ↔ k ∈ past ∧ v ≤ k.y := by simp [above]

def Good (t : Outer) (zs : List Int) (past : List Key4) : Prop :=
  match t with
  | .empty => past = []
  | .leaf y s => InnerGood s zs past ∧ (∀ k ∈ past, k.y = y)
  | .fork v s l r =>
      InnerGood s zs past ∧ Good l zs (below v past) ∧ Good r zs (above v past) ∧
      (∀ y ∈ ys l, y < v) ∧ (∀ y ∈ ys r, v ≤ y)

def attach (s : TripleFront.Tree) : TripleFront.Tree → Outer
  | .empty => .empty
  | .leaf y _ => .leaf y s
  | .fork v _ l r => .fork v s (attach s l) (attach s r)

theorem attach_coords (s t : TripleFront.Tree) : ys (attach s t) = coords t := by
  induction t with
  | empty => rfl
  | leaf => rfl
  | fork v w l r ihl ihr => simp [attach,ys,coords,ihl,ihr]

theorem attach_good (s t : TripleFront.Tree) (zs : List Int)
    (hs : InnerGood s zs []) (ht : WF t) : Good (attach s t) zs [] := by
  induction t with
  | empty => rfl
  | leaf => exact ⟨hs,by simp⟩
  | fork v w l r ihl ihr =>
    obtain ⟨hl,hr,hlo,hhi,_⟩ := ht
    simp only [attach,Good,below,above,List.filter_nil,attach_coords]
    exact ⟨hs,ihl hl,ihr hr,hlo,hhi⟩

def init (ys' zs' : List Int) : Outer :=
  let ztree := buildInitial zs'
  let ytree := buildInitial ys'
  attach ztree ytree

theorem init_good (ys' zs' : List Int) (hy : ys'.Pairwise (· < ·)) (hz : zs'.Pairwise (· < ·)) :
    Good (init ys' zs') zs' [] ∧ ys (init ys' zs') = ys' := by
  obtain ⟨hc,hw,_,_⟩ := buildInitial_spec ys' hy
  exact ⟨attach_good _ _ _ (initialInner_good zs' hz) hw, (attach_coords _ _).trans hc⟩

-- A fully covered outer interval contributes its inner suffix query.
def rootQuery : Outer → Int → Option Int
  | .empty, _ => none
  | .leaf _ s, z => query s z
  | .fork _ s _ _, z => query s z

def query4 : Outer → Int → Int → Option Int
  | .empty, _, _ => none
  | .leaf y s, q, z => if q ≤ y then query s z else none
  | .fork v _ l r, q, z =>
      if q < v then joinMax (query4 l q z) (rootQuery r z) else query4 r q z

def update4 : Outer → Key4 → Outer
  | .empty, _ => .empty
  | .leaf y s, k => .leaf y (update s k.z k.w)
  | .fork v s l r, k =>
      if k.y < v then .fork v (update s k.z k.w) (update4 l k) r
      else .fork v (update s k.z k.w) l (update4 r k)

theorem update4_coords (t : Outer) (k : Key4) : ys (update4 t k) = ys t := by
  induction t with
  | empty => rfl
  | leaf => rfl
  | fork v s l r ihl ihr =>
    by_cases hk : k.y < v <;> simp [update4,ys,hk,ihl,ihr]

theorem rootQuery_exact (t : Outer) (zs : List Int) (past : List Key4) (h : Good t zs past)
    (z w : Int) : hit (rootQuery t z) w ↔ ∃ p ∈ past, z ≤ p.z ∧ w ≤ p.w := by
  cases t with
  | empty =>
    change past = [] at h
    simp [h,rootQuery,hit]
  | leaf y s => exact innerQuery_exact s zs past h.1 z w
  | fork v s l r => exact innerQuery_exact s zs past h.1 z w

theorem update4_good (t : Outer) (zs : List Int) (past : List Key4) (k : Key4)
    (h : Good t zs past) (hy : k.y ∈ ys t) (hz : k.z ∈ zs) :
    Good (update4 t k) zs (k :: past) := by
  induction t generalizing past with
  | empty => simp [ys] at hy
  | leaf y s =>
    have he : k.y = y := by simpa [ys] using hy
    refine ⟨innerUpdate_good s zs past k h.1 hz,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact he
    · exact h.2 p hp
  | fork v s l r ihl ihr =>
    obtain ⟨hs,hl,hr,hlo,hhi⟩ := h
    have hyp : k.y ∈ ys l ∨ k.y ∈ ys r := by simpa [ys] using hy
    by_cases hk : k.y < v
    · have hyl : k.y ∈ ys l := hyp.resolve_right (fun hym => (Int.not_lt_of_ge (hhi _ hym)) hk)
      have hkr : ¬ v ≤ k.y := by omega
      simp only [update4,hk,if_pos,Good,below,above,List.filter_cons,decide_eq_true_eq,if_neg hkr,update4_coords]
      exact ⟨innerUpdate_good s zs past k hs hz,ihl (below v past) hl hyl,hr,hlo,hhi⟩
    · have hyr : k.y ∈ ys r := hyp.resolve_left (fun hym => hk (hlo _ hym))
      have hkr : v ≤ k.y := by omega
      rw [update4,if_neg hk]
      change InnerGood (update s k.z k.w) zs (k :: past) ∧
        Good l zs (below v (k :: past)) ∧ Good (update4 r k) zs (above v (k :: past)) ∧
        (∀ y ∈ ys l, y < v) ∧ (∀ y ∈ ys (update4 r k), v ≤ y)
      have hleq : below v (k :: past) = below v past := by simp [below,hk]
      have hreq : above v (k :: past) = k :: above v past := by simp [above,hkr]
      rw [hleq,hreq,update4_coords]
      exact ⟨innerUpdate_good s zs past k hs hz,hl,ihr (above v past) hr hyr,hlo,hhi⟩

theorem query4_exact (t : Outer) (zs : List Int) (past : List Key4) (h : Good t zs past)
    (y z w : Int) : hit (query4 t y z) w ↔ ∃ p ∈ past, y ≤ p.y ∧ z ≤ p.z ∧ w ≤ p.w := by
  induction t generalizing past with
  | empty =>
    change past = [] at h
    simp [query4,h,hit]
  | leaf v s =>
    obtain ⟨hs,hy⟩ := h
    by_cases hq : y ≤ v
    · simp only [query4,hq,if_true]
      rw [innerQuery_exact s zs past hs]
      constructor
      · rintro ⟨p,hp,hz,hw⟩
        exact ⟨p,hp,(hy p hp).symm ▸ hq,hz,hw⟩
      · rintro ⟨p,hp,_,hz,hw⟩
        exact ⟨p,hp,hz,hw⟩
    · simp only [query4,hq,if_false,hit,false_iff]
      rintro ⟨p,hp,hyp,_,_⟩
      exact hq ((hy p hp) ▸ hyp)
  | fork v s l r ihl ihr =>
    obtain ⟨hs,hl,hr,_,_⟩ := h
    by_cases hq : y < v
    · simp only [query4,hq,if_true]
      rw [join_hit4,ihl (below v past) hl,rootQuery_exact r zs (above v past) hr]
      constructor
      · rintro (⟨p,hp,hy,hz,hw⟩ | ⟨p,hp,hz,hw⟩)
        · exact ⟨p,(below_iff _ _ _).mp hp |>.1,hy,hz,hw⟩
        · have hp' := (above_iff _ _ _).mp hp
          exact ⟨p,hp'.1,by omega,hz,hw⟩
      · rintro ⟨p,hp,hy,hz,hw⟩
        by_cases h : p.y < v
        · exact Or.inl ⟨p,(below_iff _ _ _).mpr ⟨hp,h⟩,hy,hz,hw⟩
        · exact Or.inr ⟨p,(above_iff _ _ _).mpr ⟨hp,by omega⟩,hz,hw⟩
    · simp only [query4,hq,if_false]
      rw [ihr (above v past) hr]
      constructor
      · rintro ⟨p,hp,hy,hz,hw⟩
        exact ⟨p,(above_iff _ _ _).mp hp |>.1,hy,hz,hw⟩
      · rintro ⟨p,hp,hy,hz,hw⟩
        exact ⟨p,(above_iff _ _ _).mpr ⟨hp,by omega⟩,hy,hz,hw⟩

def sweep4 (t : Outer) : List Key4 → List Key4
  | [] => []
  | k :: ks => if hitB (query4 t k.y k.z) k.w then sweep4 (update4 t k) ks
      else k :: sweep4 (update4 t k) ks

def HasDom4 (ps : List Key4) (q : Key4) : Prop := ∃ p ∈ ps, Dominates4 p q

private theorem dom_move_head (past tail : List Key4) (k q : Key4) :
    HasDom4 ((k :: past) ++ tail) q ↔ HasDom4 (past ++ k :: tail) q := by
  unfold HasDom4
  simp only [List.mem_append,List.mem_cons,List.cons_append]
  grind

theorem sweep_correct4 :
    ∀ (ks past : List Key4) (t : Outer) (zs : List Int) (q : Key4),
      ks.Pairwise LexGT4 →
      (∀ p ∈ past, ∀ k ∈ ks, LexGT4 p k) →
      Good t zs past →
      (∀ p ∈ past ++ ks, p.y ∈ ys t ∧ p.z ∈ zs) →
      (q ∈ sweep4 t ks ↔ q ∈ ks ∧ ¬ HasDom4 (past ++ ks) q) := by
  intro ks
  induction ks with
  | nil =>
    intro past t zs q _ _ _ _
    simp [sweep4]
  | cons k ks ih =>
    intro past t zs q hs hp hg hc
    have hpair := List.pairwise_cons.mp hs
    have hprior : ∀ p ∈ k :: past, ∀ t ∈ ks, LexGT4 p t := by
      intro p hp' t ht
      rcases List.mem_cons.mp hp' with h | h
      · subst p; exact hpair.1 t ht
      · exact hp p h t (List.mem_cons_of_mem _ ht)
    have hcover : ∀ p ∈ (k :: past) ++ ks, p.y ∈ ys (update4 t k) ∧ p.z ∈ zs := by
      intro p h
      rw [update4_coords]
      apply hc p
      simp only [List.mem_append,List.mem_cons,List.cons_append] at *
      grind
    have hk := hc k (List.mem_append_right _ (by simp))
    have htail := ih (k :: past) (update4 t k) zs q hpair.2 hprior
      (update4_good t zs past k hg hk.1 hk.2) hcover
    have hquery : hitB (query4 t k.y k.z) k.w = true ↔ HasDom4 past k := by
      rw [hitB_iff4,query4_exact t zs past hg]
      constructor
      · rintro ⟨p,hp',hy,hz,hw⟩
        exact ⟨p,hp',(lex_dom_iff (hp p hp' k (by simp))).mpr ⟨hy,hz,hw⟩⟩
      · rintro ⟨p,hp',hd⟩
        exact ⟨p,hp',hd.2.1,hd.2.2.1,hd.2.2.2.1⟩
    by_cases he : q = k
    · subst q
      have hnot : k ∉ ks := by
        intro h
        exact (lex_asymm k k (hpair.1 k h)) (hpair.1 k h)
      have htailnot : k ∉ sweep4 (update4 t k) ks := by
        intro h
        exact hnot (htail.mp h).1
      have hall : HasDom4 (past ++ k :: ks) k ↔ HasDom4 past k := by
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
      by_cases hb : hitB (query4 t k.y k.z) k.w = true
      · have hd := hquery.mp hb
        simp [sweep4,hb,htailnot,hall,hd]
      · have hd : ¬ HasDom4 past k := fun h => hb (hquery.mpr h)
        simp [sweep4,hb,htailnot,hall,hd]
    · rw [dom_move_head] at htail
      by_cases hb : hitB (query4 t k.y k.z) k.w = true
      · simpa [sweep4,hb,he] using htail
      · simpa [sweep4,hb,he] using htail

def initial4 (ps : List Pt4) : Outer := init (compress Key4.y ps) (compress Key4.z ps)
def frontierKeys4 (ps : List Pt4) : List Key4 := sweep4 (initial4 ps) (sortedKeys4 ps)

theorem frontier_keys4_spec (ps : List Pt4) (q : Key4) :
    q ∈ frontierKeys4 ps ↔ q ∈ sortedKeys4 ps ∧ ¬ HasDom4 (sortedKeys4 ps) q := by
  let ys' := compress Key4.y ps
  let zs' := compress Key4.z ps
  obtain ⟨hg,hc⟩ := init_good ys' zs' (compress_spec _ _).2.1 (compress_spec _ _).2.1
  have hcover : ∀ p ∈ [] ++ sortedKeys4 ps, p.y ∈ ys (init ys' zs') ∧ p.z ∈ zs' := by
    intro p hp
    simp only [List.nil_append] at hp
    rw [hc]
    obtain ⟨a,ha,he⟩ := (keys4_mem ps p).mp hp
    exact ⟨(compress_spec Key4.y ps).2.2 p.y |>.mpr ⟨a,ha,by rw [he]⟩,
      (compress_spec Key4.z ps).2.2 p.z |>.mpr ⟨a,ha,by rw [he]⟩⟩
  simpa [frontierKeys4,initial4,ys',zs'] using
    sweep_correct4 (sortedKeys4 ps) [] (init ys' zs') zs' q (sortedKeys4_strict ps) (by simp) hg hcover

theorem sweep4_sublist (ks : List Key4) (t : Outer) : List.Sublist (sweep4 t ks) ks := by
  induction ks generalizing t with
  | nil => simp [sweep4]
  | cons k ks ih =>
    by_cases h : hitB (query4 t k.y k.z) k.w = true
    · simpa [sweep4,h] using (ih (update4 t k)).cons k
    · simpa [sweep4,h] using (ih (update4 t k)).cons_cons k

def sortedPoints4 (ps : List Pt4) : List Pt4 :=
  (sortMeter (fun a b => cmp4 a.key b.key) ps).1

private theorem sortedPoints4_spec (ps : List Pt4) :
    (sortedPoints4 ps).Pairwise (fun a b => cmp4 a.key b.key = true) := by
  rw [sortedPoints4,sortMeter_eq]
  exact List.pairwise_mergeSort
    (by intro a b c; exact cmp_trans a.key b.key c.key)
    (by intro a b; exact cmp_total a.key b.key) _

-- Linear merge-join of winner keys with the sorted original records.
-- Every equal-valued record is copied, including its unique ID.
def emitGroups4 : List Key4 → List Pt4 → List Pt4
  | [], _ => []
  | _, [] => []
  | k :: ks, p :: ps =>
    if p.key = k then p :: emitGroups4 (k :: ks) ps
    else if cmp4 p.key k then emitGroups4 (k :: ks) ps
    else emitGroups4 ks (p :: ps)
  termination_by ws ps => ws.length + ps.length

private theorem cmp_strict_of_ne {a b : Key4} (h : cmp4 a b = true) (hne : a ≠ b) :
    LexGT4 a b := by
  simp only [cmp4,decide_eq_true_eq] at h
  exact h.resolve_right hne

private theorem cmp_false_strict {a b : Key4} (h : ¬ cmp4 a b = true) : LexGT4 b a := by
  have ht := cmp_total a b
  simp only [Bool.or_eq_true] at ht
  have hb := ht.resolve_left h
  have hn : b ≠ a := by
    intro he
    subst b
    exact h (by simp [cmp4])
  exact cmp_strict_of_ne hb hn

theorem emitGroups4_spec (ws : List Key4) (ps : List Pt4) (q : Pt4)
    (hw : ws.Pairwise LexGT4)
    (hp : ps.Pairwise (fun a b => cmp4 a.key b.key = true)) :
    q ∈ emitGroups4 ws ps ↔ q ∈ ps ∧ q.key ∈ ws := by
  cases ws with
  | nil => simp [emitGroups4]
  | cons k ks =>
    cases ps with
    | nil => simp [emitGroups4]
    | cons p ps =>
      have hws := List.pairwise_cons.mp hw
      have hps := List.pairwise_cons.mp hp
      by_cases he : p.key = k
      · rw [emitGroups4,if_pos he, List.mem_cons,emitGroups4_spec (k::ks) ps q hw hps.2]
        simp only [List.mem_cons]
        constructor
        · rintro (rfl | ⟨hq,hk⟩)
          · exact ⟨Or.inl rfl,Or.inl he⟩
          · exact ⟨Or.inr hq,hk⟩
        · rintro ⟨(rfl | hq),hk⟩
          · exact Or.inl rfl
          · exact Or.inr ⟨hq,hk⟩
      · by_cases hcmp : cmp4 p.key k = true
        · have hstrict := cmp_strict_of_ne hcmp he
          have hn : p.key ∉ k :: ks := by
            intro hm
            rcases List.mem_cons.mp hm with h | h
            · exact he h
            · exact lex_asymm _ _ hstrict (hws.1 p.key h)
          rw [emitGroups4,if_neg he,if_pos hcmp,emitGroups4_spec (k::ks) ps q hw hps.2]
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
          rw [emitGroups4,if_neg he,if_neg hcmp,emitGroups4_spec ks (p::ps) q hws.2 hp]
          constructor
          · rintro ⟨hq,hk⟩
            exact ⟨hq,List.mem_cons_of_mem _ hk⟩
          · rintro ⟨hq,hk⟩
            rcases List.mem_cons.mp hk with h | h
            · exact False.elim (hn q hq h)
            · exact ⟨hq,h⟩
  termination_by ws.length + ps.length

theorem emitGroups4_sublist (ws : List Key4) (ps : List Pt4) : List.Sublist (emitGroups4 ws ps) ps := by
  cases ws with
  | nil => simp [emitGroups4]
  | cons k ks =>
    cases ps with
    | nil => simp [emitGroups4]
    | cons p ps =>
      by_cases he : p.key = k
      · simpa [emitGroups4,he] using (emitGroups4_sublist (k::ks) ps).cons_cons p
      · by_cases hc : cmp4 p.key k = true
        · simpa [emitGroups4,he,hc] using (emitGroups4_sublist (k::ks) ps).cons p
        · simpa [emitGroups4,he,hc] using emitGroups4_sublist ks (p::ps)
  termination_by ws.length + ps.length

def frontier4 (ps : List Pt4) : List Pt4 :=
  emitGroups4 (frontierKeys4 ps) (sortedPoints4 ps)

theorem frontier4_iff (ps : List Pt4) (p : Pt4) :
    p ∈ frontier4 ps ↔ p ∈ ps ∧ ¬ ∃ q ∈ ps, Dominates4 q.key p.key := by
  have hw : (frontierKeys4 ps).Pairwise LexGT4 :=
    (sortedKeys4_strict ps).sublist (sweep4_sublist _ _)
  rw [frontier4,emitGroups4_spec _ _ _ hw (sortedPoints4_spec ps),frontier_keys4_spec]
  simp only [sortedPoints4,sortMeter_eq,List.mem_mergeSort]
  constructor
  · rintro ⟨hp,_,hn⟩
    refine ⟨hp,?_⟩
    rintro ⟨q,hq,hd⟩
    exact hn ⟨q.key,(keys4_mem ps q.key).mpr ⟨q,hq,rfl⟩,hd⟩
  · rintro ⟨hp,hn⟩
    refine ⟨hp,(keys4_mem ps p.key).mpr ⟨p,hp,rfl⟩,?_⟩
    rintro ⟨q,hq,hd⟩
    obtain ⟨a,ha,he⟩ := (keys4_mem ps q).mp hq
    exact hn ⟨a,ha,he ▸ hd⟩

theorem keeps_unique_ids4 (ps : List Pt4) (h : (ps.map Pt4.id).Nodup) :
    ((frontier4 ps).map Pt4.id).Nodup := by
  have hs : List.Sublist (frontier4 ps) (sortedPoints4 ps) := emitGroups4_sublist _ _
  have hp := (List.mergeSort_perm ps (fun a b => cmp4 a.key b.key)).map Pt4.id
  have hn : ((sortedPoints4 ps).map Pt4.id).Nodup := by simpa [sortedPoints4,sortMeter_eq] using hp.nodup_iff.mpr h
  exact (hs.map Pt4.id).nodup hn

theorem equal_key_membership4 (ps : List Pt4) (p q : Pt4)
    (hp : p ∈ ps) (hq : q ∈ ps) (he : p.key = q.key) :
    p ∈ frontier4 ps ↔ q ∈ frontier4 ps := by
  rw [frontier4_iff, frontier4_iff]
  simp [hp,hq,he]

def emitComparisons4 : List Key4 → List Pt4 → Nat
  | [],_ => 0
  | _,[] => 0
  | k::ks,p::ps =>
    if p.key = k then 1 + emitComparisons4 (k::ks) ps
    else if cmp4 p.key k then 2 + emitComparisons4 (k::ks) ps
    else 2 + emitComparisons4 ks (p::ps)
  termination_by ws ps => ws.length+ps.length

theorem emitComparisons4_bound (ws : List Key4) (ps : List Pt4) :
    emitComparisons4 ws ps ≤ 2 * (ws.length+ps.length) := by
  cases ws with
  | nil => simp [emitComparisons4]
  | cons k ks =>
    cases ps with
    | nil => simp [emitComparisons4]
    | cons p ps =>
      by_cases h : p.key = k
      · have hh := emitComparisons4_bound (k::ks) ps
        simp [emitComparisons4,h] at *
        omega
      · by_cases hc : cmp4 p.key k = true
        · have hh := emitComparisons4_bound (k::ks) ps
          simp [emitComparisons4,h,hc] at *
          omega
        · have hh := emitComparisons4_bound ks (p::ps)
          simp [emitComparisons4,h,hc] at *
          omega
  termination_by ws.length+ps.length


def hOuter : Outer → Nat
  | .empty => 0
  | .leaf _ _ => 1
  | .fork _ _ l r => 1 + max (hOuter l) (hOuter r)

def hInner : Outer → Nat
  | .empty => 0
  | .leaf _ s => height s
  | .fork _ s l r => max (height s) (max (hInner l) (hInner r))

theorem attach_hOuter (s t : TripleFront.Tree) : hOuter (attach s t) = height t := by
  induction t with
  | empty => rfl
  | leaf => rfl
  | fork p v l r ihl ihr => simp [attach,hOuter,height,ihl,ihr]

theorem attach_hInner (s t : TripleFront.Tree) : hInner (attach s t) ≤ height s := by
  induction t with
  | empty => simp [attach,hInner]
  | leaf => simp [attach,hInner]
  | fork p v l r ihl ihr => simp only [attach,hInner]; omega

theorem update4_hOuter (t : Outer) (k : Key4) : hOuter (update4 t k) = hOuter t := by
  induction t with
  | empty => rfl
  | leaf => rfl
  | fork p s l r ihl ihr =>
    by_cases h : k.y < p <;> simp [update4,hOuter,h,ihl,ihr]

theorem update4_hInner (t : Outer) (k : Key4) : hInner (update4 t k) = hInner t := by
  induction t with
  | empty => rfl
  | leaf y s => exact update_height s k.z k.w
  | fork p s l r ihl ihr =>
    by_cases h : k.y < p <;> simp [update4,hInner,h,ihl,ihr,update_height]

-- Counts on the actual executed structure. An outer visit is a read of its
-- node; an update also charges an allocation. An entire covered outer
-- subtree is queried only through its root's inner tree.
def rootVisits : Outer → Int → Nat
  | .empty,_ => 1
  | .leaf _ s,z => 1 + queryVisits s z
  | .fork _ s _ _,z => 1 + queryVisits s z

def queryVisits4 : Outer → Int → Int → Nat
  | .empty,_,_ => 1
  | .leaf y s,q,z => 1 + (if q ≤ y then queryVisits s z else 0)
  | .fork p _ l r,q,z =>
      if q < p then 1 + queryVisits4 l q z + rootVisits r z else 1 + queryVisits4 r q z

def updateVisits4 : Outer → Key4 → Nat
  | .empty,_ => 1
  | .leaf _ s,k => 2 + updateVisits s k.z
  | .fork p s l r,k =>
      2 + updateVisits s k.z +
        (if k.y < p then updateVisits4 l k else updateVisits4 r k)


theorem rootVisits_bound (t : Outer) (z : Int) (H : Nat) (hi : hInner t ≤ H) :
    rootVisits t z ≤ 2*H+2 := by
  cases t with
  | empty => simp [rootVisits]
  | leaf y s =>
    have hb := queryVisits_bound s z
    simp only [hInner] at hi
    simp only [rootVisits]
    omega
  | fork p s l r =>
    have hb := queryVisits_bound s z
    simp only [hInner] at hi
    simp only [rootVisits]
    omega

theorem queryVisits4_bound (t : Outer) (y z : Int) (H : Nat) (hi : hInner t ≤ H) :
    queryVisits4 t y z ≤ hOuter t * (2*H+3) + 1 := by
  induction t with
  | empty => simp [queryVisits4,hOuter]
  | leaf v s =>
    have hb := queryVisits_bound s z
    simp only [hInner] at hi
    by_cases h : y ≤ v <;> simp [queryVisits4,hOuter,h] <;> omega
  | fork p s l r ihl ihr =>
    have hinner := hi
    simp only [hInner] at hinner
    have hl : hInner l ≤ H := by omega
    have hr : hInner r ≤ H := by omega
    have hleft := ihl hl
    have hright := ihr hr
    have hroot := rootVisits_bound r z H hr
    have hm1 := Nat.mul_le_mul_right (2*H+3) (Nat.le_max_left (hOuter l) (hOuter r))
    have hm2 := Nat.mul_le_mul_right (2*H+3) (Nat.le_max_right (hOuter l) (hOuter r))
    by_cases h : y < p <;>
      simp only [queryVisits4,hOuter,h,if_true,if_false,Nat.add_mul,Nat.one_mul] <;> omega

theorem updateVisits4_bound (t : Outer) (k : Key4) (H : Nat) (hi : hInner t ≤ H) :
    updateVisits4 t k ≤ hOuter t * (3*H+3) + 1 := by
  induction t with
  | empty => simp [updateVisits4,hOuter]
  | leaf v s =>
    have hb := updateVisits_bound s k.z
    simp only [hInner] at hi
    simp [updateVisits4,hOuter]
    omega
  | fork p s l r ihl ihr =>
    simp only [hInner] at hi
    have hs : height s ≤ H := by omega
    have hl : hInner l ≤ H := by omega
    have hr : hInner r ≤ H := by omega
    have hleft := ihl hl
    have hright := ihr hr
    have hroot := updateVisits_bound s k.z
    have hm1 := Nat.mul_le_mul_right (3*H+3) (Nat.le_max_left (hOuter l) (hOuter r))
    have hm2 := Nat.mul_le_mul_right (3*H+3) (Nat.le_max_right (hOuter l) (hOuter r))
    by_cases h : k.y < p <;>
      simp only [updateVisits4,hOuter,h,if_true,if_false,Nat.add_mul,Nat.one_mul] <;> omega

def rootCmp : Outer → Int → Nat
  | .empty,_ => 0
  | .leaf _ s,z => queryComparisons s z
  | .fork _ s _ _,z => queryComparisons s z

def queryCmp4 : Outer → Int → Int → Nat
  | .empty,_,_ => 0
  | .leaf y s,q,z => 1 + (if q ≤ y then queryComparisons s z else 0)
  | .fork p _ l r,q,z =>
      if q < p then 2 + queryCmp4 l q z + rootCmp r z else 1 + queryCmp4 r q z

def updateCmp4 : Outer → Key4 → Nat
  | .empty,_ => 0
  | .leaf _ s,k => updateComparisons s k.z
  | .fork p s l r,k =>
      1 + updateComparisons s k.z +
        (if k.y < p then updateCmp4 l k else updateCmp4 r k)

theorem rootCmp_bound (t : Outer) (z : Int) : rootCmp t z + 1 ≤ rootVisits t z := by
  cases t with
  | empty => simp [rootCmp,rootVisits]
  | leaf y s =>
    have h := queryComparisons_bound s z
    simp [rootCmp,rootVisits]; omega
  | fork p s l r =>
    have h := queryComparisons_bound s z
    simp [rootCmp,rootVisits]; omega

theorem queryCmp4_bound (t : Outer) (y z : Int) : queryCmp4 t y z ≤ queryVisits4 t y z := by
  induction t with
  | empty => simp [queryCmp4,queryVisits4]
  | leaf v s =>
    have hq := queryComparisons_bound s z
    by_cases h : y ≤ v <;> simp [queryCmp4,queryVisits4,h] <;> omega
  | fork p s l r ihl ihr =>
    have hroot := rootCmp_bound r z
    by_cases h : y < p <;> simp [queryCmp4,queryVisits4,h] <;> omega

theorem updateCmp4_bound (t : Outer) (k : Key4) : updateCmp4 t k ≤ 2*updateVisits4 t k := by
  induction t with
  | empty => simp [updateCmp4,updateVisits4]
  | leaf v s =>
    have h := updateComparisons_bound s k.z
    simp [updateCmp4,updateVisits4]; omega
  | fork p s l r ihl ihr =>
    have hroot := updateComparisons_bound s k.z
    by_cases h : k.y < p <;> simp [updateCmp4,updateVisits4,h] <;> omega

def sweepVisits4 (t : Outer) : List Key4 → Nat
  | [] => 0
  | k :: ks => queryVisits4 t k.y k.z + updateVisits4 t k + sweepVisits4 (update4 t k) ks

def sweepCmp4 (t : Outer) : List Key4 → Nat
  | [] => 0
  | k :: ks => queryCmp4 t k.y k.z + updateCmp4 t k + 1 + sweepCmp4 (update4 t k) ks

theorem sweepVisits4_bound (t : Outer) (ks : List Key4) :
    sweepVisits4 t ks ≤ ks.length *
      (hOuter t * (2*hInner t+3) + hOuter t * (3*hInner t+3) + 2) := by
  induction ks generalizing t with
  | nil => simp [sweepVisits4]
  | cons k ks ih =>
    have hq := queryVisits4_bound t k.y k.z (hInner t) (Nat.le_refl _)
    have hu := updateVisits4_bound t k (hInner t) (Nat.le_refl _)
    have hh := ih (update4 t k)
    rw [update4_hOuter,update4_hInner] at hh
    simp only [sweepVisits4,List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem sweepCmp4_bound (t : Outer) (ks : List Key4) :
    sweepCmp4 t ks ≤ 2*sweepVisits4 t ks + ks.length := by
  induction ks generalizing t with
  | nil => simp [sweepCmp4,sweepVisits4]
  | cons k ks ih =>
    have hq := queryCmp4_bound t k.y k.z
    have hu := updateCmp4_bound t k
    have hh := ih (update4 t k)
    simp only [sweepCmp4,sweepVisits4,List.length_cons]
    omega

def YH (ps : List Pt4) : Nat := (compress Key4.y ps).length.log2+2
def ZH (ps : List Pt4) : Nat := (compress Key4.z ps).length.log2+2

theorem initial4_heights (ps : List Pt4) :
    hOuter (initial4 ps) ≤ YH ps ∧ hInner (initial4 ps) ≤ ZH ps := by
  obtain ⟨_,_,_,hy⟩ := buildInitial_spec (compress Key4.y ps) (compress_spec _ _).2.1
  obtain ⟨_,_,_,hz⟩ := buildInitial_spec (compress Key4.z ps) (compress_spec _ _).2.1
  constructor
  · simpa [initial4,init,attach_hOuter,YH] using hy
  · exact Nat.le_trans (attach_hInner _ _) hz

def pairVisitBound (ps : List Pt4) : Nat :=
  YH ps * (2*ZH ps+3) + YH ps * (3*ZH ps+3) + 2

theorem frontier4_sweepBound (ps : List Pt4) :
    sweepVisits4 (initial4 ps) (sortedKeys4 ps) ≤ ps.length * pairVisitBound ps := by
  have h := sweepVisits4_bound (initial4 ps) (sortedKeys4 ps)
  obtain ⟨hy,hz⟩ := initial4_heights ps
  have hm1 := Nat.mul_le_mul hy (show 2*hInner (initial4 ps)+3 ≤ 2*ZH ps+3 by omega)
  have hm2 := Nat.mul_le_mul hy (show 3*hInner (initial4 ps)+3 ≤ 3*ZH ps+3 by omega)
  exact Nat.le_trans h (Nat.mul_le_mul (sortedKeys4_length ps) (by unfold pairVisitBound; omega))

def attachVisits : TripleFront.Tree → Nat
  | .empty => 1
  | .leaf _ _ => 2
  | .fork _ _ l r => 2 + attachVisits l + attachVisits r

theorem attachVisits_bound (t : TripleFront.Tree) :
    attachVisits t ≤ 4*nodeCount t+2 := by
  induction t with
  | empty => simp [attachVisits,nodeCount]
  | leaf => simp [attachVisits,nodeCount]
  | fork p v l r ihl ihr => simp only [attachVisits,nodeCount]; omega

def construction4 (ps : List Pt4) : Nat :=
  constructionVisits (buildInitial (compress Key4.y ps)) +
  constructionVisits (buildInitial (compress Key4.z ps)) +
  attachVisits (buildInitial (compress Key4.y ps))

theorem buildVisits4_bound (ps : List Pt4) :
    construction4 ps ≤ 8*2^(YH ps)+4*2^(ZH ps)+4 := by
  obtain ⟨_,_,_,hy⟩ := buildInitial_spec (compress Key4.y ps) (compress_spec _ _).2.1
  obtain ⟨_,_,_,hz⟩ := buildInitial_spec (compress Key4.z ps) (compress_spec _ _).2.1
  have hyn := nodeCount_lt_power (buildInitial (compress Key4.y ps))
  have hzn := nodeCount_lt_power (buildInitial (compress Key4.z ps))
  have hyp := Nat.pow_le_pow_right (n:=2) (by decide) hy
  have hzp := Nat.pow_le_pow_right (n:=2) (by decide) hz
  have h1 := constructionVisits_bound (buildInitial (compress Key4.y ps))
  have h2 := constructionVisits_bound (buildInitial (compress Key4.z ps))
  have h3 := attachVisits_bound (buildInitial (compress Key4.y ps))
  unfold construction4 YH ZH
  omega

theorem full_tree_visits4_bound (ps : List Pt4) :
    construction4 ps + sweepVisits4 (initial4 ps) (sortedKeys4 ps) ≤
      8*2^(YH ps)+4*2^(ZH ps)+4 + ps.length * pairVisitBound ps := by
  have h1 := buildVisits4_bound ps
  have h2 := frontier4_sweepBound ps
  omega

theorem frontierKeys4_length (ps : List Pt4) : (frontierKeys4 ps).length ≤ ps.length :=
  Nat.le_trans (sweep4_sublist _ _).length_le (sortedKeys4_length ps)

def coordSort (axis : Key4 → Int) (ps : List Pt4) : List Int × Nat :=
  sortMeter (fun a b : Int => decide (a ≤ b)) ((project axis ps).map fun p => p.key.y)

def fullCmp4 (ps : List Pt4) : Nat :=
  (sortMeter cmp4 (ps.map Pt4.key)).2 +
  (coordSort Key4.y ps).2 + (coordSort Key4.z ps).2 +
  (sortMeter (fun a b : Pt4 => cmp4 a.key b.key) ps).2 +
  adjComparisons (sortMeter cmp4 (ps.map Pt4.key)).1 +
  adjComparisons (coordSort Key4.y ps).1 + adjComparisons (coordSort Key4.z ps).1 +
  sweepCmp4 (initial4 ps) (sortedKeys4 ps) +
  emitComparisons4 (frontierKeys4 ps) (sortedPoints4 ps)

theorem full_comparison4_bound (ps : List Pt4) :
    fullCmp4 ps ≤ 4*(ps.length*(ps.length.log2+1)) + 8*ps.length +
      2*(ps.length * pairVisitBound ps) := by
  have h1 := sortMeter_log_bound cmp4 (ps.map Pt4.key)
  have h2 := sortMeter_log_bound (fun a b : Int => decide (a ≤ b)) ((project Key4.y ps).map fun p => p.key.y)
  have h3 := sortMeter_log_bound (fun a b : Int => decide (a ≤ b)) ((project Key4.z ps).map fun p => p.key.y)
  have h4 := sortMeter_log_bound (fun a b : Pt4 => cmp4 a.key b.key) ps
  have h5 := adjComparisons_bound (sortMeter cmp4 (ps.map Pt4.key)).1
  have h6 := adjComparisons_bound (coordSort Key4.y ps).1
  have h7 := adjComparisons_bound (coordSort Key4.z ps).1
  have h8 := sweepCmp4_bound (initial4 ps) (sortedKeys4 ps)
  have h9 := frontier4_sweepBound ps
  have h10 := emitComparisons4_bound (frontierKeys4 ps) (sortedPoints4 ps)
  have h11 := frontierKeys4_length ps
  have h12 := sortedKeys4_length ps
  simp only [List.length_map,project] at h1 h2 h3
  rw [sortMeter_eq,List.length_mergeSort,List.length_map] at h5
  simp only [coordSort,sortMeter_eq,List.length_mergeSort,List.length_map,project] at h6 h7
  rw [sortedPoints4,sortMeter_eq,List.length_mergeSort] at h10
  unfold fullCmp4 coordSort project
  rw [sortMeter_eq,sortMeter_eq,sortMeter_eq,sortedPoints4,sortMeter_eq]
  omega

theorem empty_query4 (y z : Int) : query4 .empty y z = none := rfl

theorem negative_query4 : query4 (.leaf (-2) (.leaf (-3) (some (-7)))) (-3) (-4) = some (-7) := rfl

end FourFront
