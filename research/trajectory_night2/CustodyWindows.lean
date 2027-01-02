import Std

namespace CustodyWindows

structure Edge where
  src : Nat
  dst : Nat
  early : Nat
  latest : Nat
  dur : Nat
  permit : Bool

def Edge.next (e : Edge) (t : Nat) : Nat :=
  Nat.max t e.early + e.dur

def Edge.Can (e : Edge) (t : Nat) : Prop :=
  e.permit = true ∧ e.next t ≤ e.latest

def Edge.canB (e : Edge) (t : Nat) : Bool :=
  e.permit && decide (e.next t ≤ e.latest)

theorem Edge.canB_eq_true (e : Edge) (t : Nat) :
    e.canB t = true ↔ e.Can t := by
  unfold Edge.canB Edge.Can
  cases e.permit <;> simp

theorem Edge.next_mono (e : Edge) {t1 t2 : Nat} (h : t1 ≤ t2) :
    e.next t1 ≤ e.next t2 := by
  unfold Edge.next
  exact Nat.add_le_add_right
    (Nat.max_le_of_le_of_le (Nat.le_trans h (Nat.le_max_left _ _))
      (Nat.le_max_right _ _)) e.dur

theorem Edge.Can_mono (e : Edge) {t1 t2 : Nat} (h : t1 ≤ t2)
    (hc : e.Can t2) : e.Can t1 := by
  exact ⟨hc.1, Nat.le_trans (e.next_mono h) hc.2⟩

def omin : Option Nat → Option Nat → Option Nat
  | none, b => b
  | some a, none => some a
  | some a, some b => some (if a ≤ b then a else b)

theorem omin_eq_none_iff (a b : Option Nat) :
    omin a b = none ↔ a = none ∧ b = none := by
  cases a <;> cases b <;> simp [omin]

theorem omin_some_witness {a b : Option Nat} {t : Nat}
    (h : omin a b = some t) : a = some t ∨ b = some t := by
  cases a with
  | none =>
      change b = some t at h
      exact Or.inr h
  | some x =>
      cases b with
      | none =>
          change some x = some t at h
          injection h with hxt
          exact Or.inl (by rw [hxt])
      | some y =>
          change some (if x ≤ y then x else y) = some t at h
          by_cases hxy : x ≤ y
          · rw [if_pos hxy] at h
            injection h with hxt
            exact Or.inl (by rw [hxt])
          · rw [if_neg hxy] at h
            injection h with hyt
            exact Or.inr (by rw [hyt])

theorem omin_some_le_left {a b : Option Nat} {t : Nat}
    (h : omin a b = some t) : ∀ {x : Nat}, a = some x → t ≤ x := by
  intro x hx
  rw [hx] at h
  cases b with
  | none =>
      change some x = some t at h
      injection h with hxt
      omega
  | some y =>
      change some (if x ≤ y then x else y) = some t at h
      by_cases hxy : x ≤ y
      · rw [if_pos hxy] at h
        injection h with hxt
        omega
      · rw [if_neg hxy] at h
        injection h with hyt
        omega

theorem omin_some_le_right {a b : Option Nat} {t : Nat}
    (h : omin a b = some t) : ∀ {x : Nat}, b = some x → t ≤ x := by
  intro x hx
  rw [hx] at h
  cases a with
  | none =>
      change some x = some t at h
      injection h with hxt
      omega
  | some y =>
      change some (if y ≤ x then y else x) = some t at h
      by_cases hyx : y ≤ x
      · rw [if_pos hyx] at h
        injection h with hyt
        omega
      · rw [if_neg hyx] at h
        injection h with hxt
        omega

theorem omin_some_of_left_some (x : Nat) (b : Option Nat) :
    ∃ t, omin (some x) b = some t ∧ t ≤ x := by
  cases b with
  | none =>
      exact ⟨x, rfl, Nat.le_refl x⟩
  | some y =>
      by_cases hxy : x ≤ y
      · refine ⟨x, ?_, Nat.le_refl x⟩
        change some (if x ≤ y then x else y) = some x
        rw [if_pos hxy]
      · have hyx : y ≤ x := by omega
        refine ⟨y, ?_, hyx⟩
        change some (if x ≤ y then x else y) = some y
        rw [if_neg hxy]

theorem omin_some_of_right_some (a : Option Nat) (x : Nat) :
    ∃ t, omin a (some x) = some t ∧ t ≤ x := by
  cases a with
  | none =>
      exact ⟨x, rfl, Nat.le_refl x⟩
  | some y =>
      by_cases hyx : y ≤ x
      · refine ⟨y, ?_, hyx⟩
        change some (if y ≤ x then y else x) = some y
        rw [if_pos hyx]
      · refine ⟨x, ?_, Nat.le_refl x⟩
        change some (if y ≤ x then y else x) = some x
        rw [if_neg hyx]

def Extends (prev : Nat → Option Nat) (e : Edge) (v : Nat) (t : Nat) : Prop :=
  e.dst = v ∧ ∃ τ : Nat, prev e.src = some τ ∧ e.Can τ ∧ t = e.next τ

def edgeCand (prev : Nat → Option Nat) (v : Nat) (e : Edge) : Option Nat :=
  if e.dst = v then
    match prev e.src with
    | none => none
    | some τ => if e.canB τ = true then some (e.next τ) else none
  else none

def viaEdges (edges : List Edge) (prev : Nat → Option Nat) (v : Nat) : Option Nat :=
  match edges with
  | [] => none
  | e :: es => omin (edgeCand prev v e) (viaEdges es prev v)

theorem edgeCand_some_of_extends {prev : Nat → Option Nat} {e : Edge} {v t : Nat}
    (h : Extends prev e v t) : edgeCand prev v e = some t := by
  rcases h with ⟨hdst, τ, hprev, hcan, ht⟩
  unfold edgeCand
  rw [if_pos hdst]
  rw [hprev]
  change (if e.canB τ = true then some (e.next τ) else none) = some t
  have hb : e.canB τ = true := (Edge.canB_eq_true e τ).mpr hcan
  rw [if_pos hb]
  rw [ht]

theorem extends_of_edgeCand_some {prev : Nat → Option Nat} {e : Edge} {v t : Nat}
    (h : edgeCand prev v e = some t) : Extends prev e v t := by
  unfold edgeCand at h
  by_cases hdst : e.dst = v
  · rw [if_pos hdst] at h
    cases hprev : prev e.src with
    | none =>
        rw [hprev] at h
        change none = some t at h
        cases h
    | some τ =>
        rw [hprev] at h
        change (if e.canB τ = true then some (e.next τ) else none) = some t at h
        by_cases hb : e.canB τ = true
        · rw [if_pos hb] at h
          change some (e.next τ) = some t at h
          injection h with hnext
          exact ⟨hdst, τ, hprev, (Edge.canB_eq_true e τ).mp hb, hnext.symm⟩
        · rw [if_neg hb] at h
          change none = some t at h
          cases h
  · rw [if_neg hdst] at h
    change none = some t at h
    cases h

theorem edgeCand_eq_some_iff (prev : Nat → Option Nat) (v : Nat) (e : Edge)
    (t : Nat) :
    edgeCand prev v e = some t ↔ Extends prev e v t :=
  ⟨extends_of_edgeCand_some, edgeCand_some_of_extends⟩

theorem viaEdges_eq_none_iff (edges : List Edge) (prev : Nat → Option Nat)
    (v : Nat) :
    viaEdges edges prev v = none ↔
      ∀ e, e ∈ edges → edgeCand prev v e = none := by
  induction edges with
  | nil =>
      constructor
      · intro _ e he
        cases he
      · intro _
        rfl
  | cons e es ih =>
      change omin (edgeCand prev v e) (viaEdges es prev v) = none ↔
        ∀ e', e' ∈ e :: es → edgeCand prev v e' = none
      rw [omin_eq_none_iff]
      constructor
      · rintro ⟨he, hes⟩ e' he'
        rw [List.mem_cons] at he'
        rcases he' with rfl | htail
        · exact he
        · exact (ih.mp hes) e' htail
      · intro hall
        constructor
        · exact hall e (by simp)
        · apply ih.mpr
          intro e' htail
          exact hall e' (by simp [htail])

theorem viaEdges_some_cand {edges : List Edge} {prev : Nat → Option Nat}
    {v t : Nat} (h : viaEdges edges prev v = some t) :
    ∃ e, e ∈ edges ∧ edgeCand prev v e = some t := by
  induction edges with
  | nil =>
      change none = some t at h
      cases h
  | cons e es ih =>
      change omin (edgeCand prev v e) (viaEdges es prev v) = some t at h
      have hw := omin_some_witness h
      rcases hw with hleft | hright
      · exact ⟨e, by simp, hleft⟩
      · obtain ⟨e', hmem, hcand⟩ := ih hright
        exact ⟨e', by simp [hmem], hcand⟩

theorem viaEdges_some_le_cand {edges : List Edge} {prev : Nat → Option Nat}
    {v t : Nat} (h : viaEdges edges prev v = some t) :
    ∀ e, e ∈ edges → ∀ x, edgeCand prev v e = some x → t ≤ x := by
  induction edges generalizing t with
  | nil =>
      change none = some t at h
      cases h
  | cons e0 es ih =>
      change omin (edgeCand prev v e0) (viaEdges es prev v) = some t at h
      intro e he x hx
      rw [List.mem_cons] at he
      rcases he with rfl | htail
      · exact omin_some_le_left h hx
      · cases hv : viaEdges es prev v with
        | none =>
            have hc0 : edgeCand prev v e = none :=
              (viaEdges_eq_none_iff es prev v).mp hv e htail
            rw [hc0] at hx
            cases hx
        | some y =>
            have hty : t ≤ y := omin_some_le_right h hv
            have hyx : y ≤ x := ih hv e htail x hx
            exact Nat.le_trans hty hyx

theorem viaEdges_some_witness {edges : List Edge} {prev : Nat → Option Nat}
    {v t : Nat} (h : viaEdges edges prev v = some t) :
    ∃ e, e ∈ edges ∧ Extends prev e v t := by
  obtain ⟨e, he, hc⟩ := viaEdges_some_cand h
  exact ⟨e, he, (edgeCand_eq_some_iff prev v e t).mp hc⟩

theorem viaEdges_some_le {edges : List Edge} {prev : Nat → Option Nat}
    {v t : Nat} (h : viaEdges edges prev v = some t) :
    ∀ e, e ∈ edges → ∀ x, Extends prev e v x → t ≤ x := by
  intro e he x hx
  exact viaEdges_some_le_cand h e he x (edgeCand_some_of_extends hx)

def relaxStep (edges : List Edge) (prev : Nat → Option Nat) :
    Nat → Option Nat :=
  fun v => omin (prev v) (viaEdges edges prev v)

def round (edges : List Edge) (s : Nat) (s0 : Nat) (k : Nat) :
    Nat → Option Nat :=
  match k with
  | 0 => fun v => if v = s then some s0 else none
  | k + 1 => relaxStep edges (round edges s s0 k)

theorem round_zero (edges : List Edge) (s s0 v : Nat) :
    round edges s s0 0 v = (if v = s then some s0 else none) := rfl

theorem round_succ (edges : List Edge) (s s0 k v : Nat) :
    round edges s s0 (k + 1) v =
      omin (round edges s s0 k v)
        (viaEdges edges (round edges s s0 k) v) := rfl

inductive Feasible (edges : List Edge) :
    Nat → Nat → List Edge → Nat → Nat → Prop
  | nil (u : Nat) (t : Nat) :
      Feasible edges u t [] u t
  | cons {u v w : Nat} {t t' tf : Nat} {e : Edge} {rest : List Edge}
      (hmem : e ∈ edges)
      (hsrc : e.src = u)
      (hdst : e.dst = v)
      (hcan : e.Can t)
      (hnext : t' = e.next t)
      (hrest : Feasible edges v t' rest w tf) :
      Feasible edges u t (e :: rest) w tf

def ArrivesWithin (edges : List Edge) (s s0 k v t : Nat) : Prop :=
  ∃ p : List Edge, p.length ≤ k ∧ Feasible edges s s0 p v t

theorem arrivesWithin_zero_iff (edges : List Edge) (s s0 v T : Nat) :
    ArrivesWithin edges s s0 0 v T ↔ v = s ∧ T = s0 := by
  constructor
  · rintro ⟨p, hlen, hfeas⟩
    have hp : p = [] := by
      cases p with
      | nil => rfl
      | cons e es =>
          simp only [List.length_cons] at hlen
          omega
    rw [hp] at hfeas
    cases hfeas
    exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, rfl⟩
    exact ⟨[], Nat.le_refl 0,
      Feasible.nil (edges := edges) _ _⟩

theorem list_nil_or_exists_snoc {α : Type} (xs : List α) :
    xs = [] ∨ ∃ p e, xs = p ++ [e] := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons a rest ih =>
      cases rest with
      | nil => exact Or.inr ⟨[], a, rfl⟩
      | cons b bs =>
          rcases ih with hnil | ⟨p, e, hp⟩
          · cases hnil
          · refine Or.inr ⟨a :: p, e, ?_⟩
            simp [hp]

theorem exists_snoc_of_length_eq_succ {α : Type} {q : List α} {k : Nat}
    (h : q.length = k + 1) : ∃ p e, q = p ++ [e] ∧ p.length = k := by
  rcases list_nil_or_exists_snoc q with hnil | ⟨p, e, hq⟩
  · rw [hnil] at h
    change (0 : Nat) = k + 1 at h
    cases h
  · refine ⟨p, e, hq, ?_⟩
    rw [hq] at h
    simp [List.length_append] at h
    omega

theorem Feasible.append {edges : List Edge} {p q : List Edge} :
    ∀ {u t v tf w tw : Nat},
      Feasible edges u t p v tf →
      Feasible edges v tf q w tw →
      Feasible edges u t (p ++ q) w tw := by
  induction p with
  | nil =>
      intro u t v tf w tw h1 h2
      cases h1
      simpa using h2
  | cons e0 rest ih =>
      intro u t v tf w tw h1 h2
      cases h1 with
      | cons hmem hsrc hdst hcan hnext hrest =>
          exact Feasible.cons hmem hsrc hdst hcan hnext (ih hrest h2)

theorem Feasible.appendEdge {edges : List Edge} {u t v tf w : Nat}
    {p : List Edge} {e : Edge}
    (h : Feasible edges u t p v tf)
    (he : e ∈ edges) (hsrc : e.src = v) (hdst : e.dst = w)
    (hcan : e.Can tf) :
    Feasible edges u t (p ++ [e]) w (e.next tf) := by
  have hsingle : Feasible edges v tf [e] w (e.next tf) :=
    Feasible.cons (edges := edges) (u := v) (v := w) (w := w)
      (t := tf) (t' := e.next tf) (tf := e.next tf)
      (e := e) (rest := [])
      he hsrc hdst hcan rfl
      (Feasible.nil (edges := edges) (u := w) (t := e.next tf))
  exact Feasible.append h hsingle

theorem Feasible.snoc_inv {edges : List Edge} {p : List Edge} :
    ∀ {s s0 : Nat} {e : Edge} {v T : Nat},
      Feasible edges s s0 (p ++ [e]) v T →
      ∃ u τ, Feasible edges s s0 p u τ ∧ e ∈ edges ∧
        e.src = u ∧ e.dst = v ∧ e.Can τ ∧ T = e.next τ := by
  induction p with
  | nil =>
      intro s s0 e v T h
      change Feasible edges s s0 [e] v T at h
      cases h with
      | cons hmem hsrc hdst hcan hnext hrest =>
          cases hrest
          exact ⟨s, s0, Feasible.nil (edges := edges) (u := s) (t := s0),
            hmem, hsrc, hdst, hcan, hnext⟩
  | cons e0 ps ih =>
      intro s s0 e v T h
      change Feasible edges s s0 (e0 :: (ps ++ [e])) v T at h
      cases h with
      | cons hmem0 hsrc0 hdst0 hcan0 hnext0 hrest =>
          obtain ⟨u, τ, hpref, he, hsrcE, hdstE, hcanE, hT⟩ := ih hrest
          refine ⟨u, τ, ?_, he, hsrcE, hdstE, hcanE, hT⟩
          exact Feasible.cons hmem0 hsrc0 hdst0 hcan0 hnext0 hpref

theorem Feasible.mono_start {edges : List Edge} {p : List Edge} :
    ∀ {u t1 t2 v tf : Nat},
      Feasible edges u t2 p v tf → t1 ≤ t2 →
      ∃ tf1, Feasible edges u t1 p v tf1 ∧ tf1 ≤ tf := by
  induction p with
  | nil =>
      intro u t1 t2 v tf h ht
      cases h
      exact ⟨t1, Feasible.nil (edges := edges) (u := u) (t := t1), ht⟩
  | cons e rest ih =>
      intro u t1 t2 v tf h ht
      cases h with
      | cons hmem hsrc hdst hcan hnext hrest =>
          have hcan1 : e.Can t1 := Edge.Can_mono e ht hcan
          obtain ⟨tf1, hrest1, hle⟩ := ih hrest (by
            rw [hnext]
            exact Edge.next_mono e ht)
          exact ⟨tf1, Feasible.cons hmem hsrc hdst hcan1 rfl hrest1, hle⟩

theorem round_spec (edges : List Edge) (s s0 : Nat) :
    ∀ k v,
      (round edges s s0 k v = none →
          ∀ t, ¬ ArrivesWithin edges s s0 k v t) ∧
      (∀ t, round edges s s0 k v = some t →
          ArrivesWithin edges s s0 k v t) ∧
      (∀ t T, round edges s s0 k v = some t →
          ArrivesWithin edges s s0 k v T → t ≤ T) ∧
      (∀ T, ArrivesWithin edges s s0 k v T →
          ∃ t, round edges s s0 k v = some t ∧ t ≤ T) := by
  intro k
  induction k with
  | zero =>
      intro v
      have hz : ∀ T, ArrivesWithin edges s s0 0 v T ↔ v = s ∧ T = s0 :=
        fun T => arrivesWithin_zero_iff edges s s0 v T
      by_cases hvs : v = s
      · have hr : round edges s s0 0 v = some s0 := by
          change (if v = s then some s0 else none) = some s0
          rw [if_pos hvs]
        constructor
        · intro hnone
          rw [hr] at hnone
          cases hnone
        · constructor
          · intro t hres
            rw [hr] at hres
            injection hres with ht
            have ht' : t = s0 := ht.symm
            rw [ht']
            exact (hz s0).mpr ⟨hvs, rfl⟩
          · constructor
            · intro t T hres hT
              rw [hr] at hres
              injection hres with ht
              have ht' : t = s0 := ht.symm
              have hTeq : T = s0 := ((hz T).mp hT).2
              rw [ht', hTeq]
              exact Nat.le_refl s0
            · intro T hT
              have hTeq : T = s0 := ((hz T).mp hT).2
              refine ⟨s0, hr, ?_⟩
              rw [hTeq]
              exact Nat.le_refl s0
      · have hrn : round edges s s0 0 v = none := by
          change (if v = s then some s0 else none) = none
          rw [if_neg hvs]
        constructor
        · intro _ T hT
          exact hvs ((hz T).mp hT).1
        · constructor
          · intro t hres
            rw [hrn] at hres
            cases hres
          · constructor
            · intro t T hres hT
              rw [hrn] at hres
              cases hres
            · intro T hT
              exact False.elim (hvs ((hz T).mp hT).1)
  | succ k ih =>
      intro v
      constructor
      · intro hnone T hT
        rw [round_succ] at hnone
        have hparts :
            round edges s s0 k v = none ∧
              viaEdges edges (round edges s s0 k) v = none :=
          (omin_eq_none_iff (round edges s s0 k v)
            (viaEdges edges (round edges s s0 k) v)).mp hnone
        rcases hparts with ⟨hprevNone, hviaNone⟩
        rcases hT with ⟨p, hlen, hfeas⟩
        by_cases hk : p.length ≤ k
        · exact (ih v).1 hprevNone T ⟨p, hk, hfeas⟩
        · have hplen : p.length = k + 1 := by omega
          obtain ⟨q, e, hp, hqlen⟩ :=
            exists_snoc_of_length_eq_succ (k := k) hplen
          rw [hp] at hfeas
          obtain ⟨u, τ, hqfeas, he, hsrcE, hdstE, hcanE, hTeq⟩ :=
            Feasible.snoc_inv hfeas
          obtain ⟨τ0, hrku, hτ0τ⟩ :=
            (ih u).2.2.2 τ ⟨q, by omega, hqfeas⟩
          have hext : Extends (round edges s s0 k) e v (e.next τ0) := by
            refine ⟨hdstE, τ0, ?_, Edge.Can_mono e hτ0τ hcanE, rfl⟩
            rw [hsrcE]
            exact hrku
          have hcand : edgeCand (round edges s s0 k) v e = some (e.next τ0) :=
            edgeCand_some_of_extends hext
          have hnoneCand : edgeCand (round edges s s0 k) v e = none :=
            (viaEdges_eq_none_iff edges (round edges s s0 k) v).mp hviaNone e he
          rw [hcand] at hnoneCand
          cases hnoneCand
      constructor
      · intro t hsome
        rw [round_succ] at hsome
        have hw := omin_some_witness hsome
        rcases hw with hleft | hright
        · rcases (ih v).2.1 t hleft with ⟨p, hlen, hfeas⟩
          exact ⟨p, by omega, hfeas⟩
        · obtain ⟨e, he, hext⟩ := viaEdges_some_witness hright
          rcases hext with ⟨hdstE, τ, hrku, hcanE, htEq⟩
          rcases (ih e.src).2.1 τ hrku with ⟨p, hlen, hfeas⟩
          have hfeasApp : Feasible edges s s0 (p ++ [e]) v (e.next τ) :=
            Feasible.appendEdge (e := e) hfeas he rfl hdstE hcanE
          refine ⟨p ++ [e], ?_, ?_⟩
          · simp [List.length_append]
            omega
          · rw [htEq]
            exact hfeasApp
      constructor
      · intro t T hsome hT
        rw [round_succ] at hsome
        rcases hT with ⟨p, hlen, hfeas⟩
        by_cases hk : p.length ≤ k
        · obtain ⟨pv, hrkv, hpvT⟩ := (ih v).2.2.2 T ⟨p, hk, hfeas⟩
          exact Nat.le_trans (omin_some_le_left hsome hrkv) hpvT
        · have hplen : p.length = k + 1 := by omega
          obtain ⟨q, e, hp, hqlen⟩ :=
            exists_snoc_of_length_eq_succ (k := k) hplen
          rw [hp] at hfeas
          obtain ⟨u, τ, hqfeas, he, hsrcE, hdstE, hcanE, hTeq⟩ :=
            Feasible.snoc_inv hfeas
          obtain ⟨τ0, hrku, hτ0τ⟩ :=
            (ih u).2.2.2 τ ⟨q, by omega, hqfeas⟩
          have hext : Extends (round edges s s0 k) e v (e.next τ0) := by
            refine ⟨hdstE, τ0, ?_, Edge.Can_mono e hτ0τ hcanE, rfl⟩
            rw [hsrcE]
            exact hrku
          have hcand : edgeCand (round edges s s0 k) v e = some (e.next τ0) :=
            edgeCand_some_of_extends hext
          have hvianotnone : viaEdges edges (round edges s s0 k) v ≠ none := by
            intro hvnone
            have hc0 : edgeCand (round edges s s0 k) v e = none :=
              (viaEdges_eq_none_iff edges (round edges s s0 k) v).mp hvnone e he
            rw [hcand] at hc0
            cases hc0
          cases hvia : viaEdges edges (round edges s s0 k) v with
          | none => exact False.elim (hvianotnone hvia)
          | some b =>
              have htb : t ≤ b := omin_some_le_right hsome hvia
              have hbc : b ≤ e.next τ0 :=
                viaEdges_some_le hvia e he (e.next τ0) hext
              have hnextT : e.next τ0 ≤ T := by
                rw [hTeq]
                exact Edge.next_mono e hτ0τ
              exact Nat.le_trans htb (Nat.le_trans hbc hnextT)
      · intro T hT
        rcases hT with ⟨p, hlen, hfeas⟩
        by_cases hk : p.length ≤ k
        · obtain ⟨pv, hrkv, hpvT⟩ := (ih v).2.2.2 T ⟨p, hk, hfeas⟩
          obtain ⟨t0, hres, ht0pv⟩ :=
            omin_some_of_left_some pv (viaEdges edges (round edges s s0 k) v)
          refine ⟨t0, ?_, Nat.le_trans ht0pv hpvT⟩
          rw [round_succ, hrkv]
          exact hres
        · have hplen : p.length = k + 1 := by omega
          obtain ⟨q, e, hp, hqlen⟩ :=
            exists_snoc_of_length_eq_succ (k := k) hplen
          rw [hp] at hfeas
          obtain ⟨u, τ, hqfeas, he, hsrcE, hdstE, hcanE, hTeq⟩ :=
            Feasible.snoc_inv hfeas
          obtain ⟨τ0, hrku, hτ0τ⟩ :=
            (ih u).2.2.2 τ ⟨q, by omega, hqfeas⟩
          have hext : Extends (round edges s s0 k) e v (e.next τ0) := by
            refine ⟨hdstE, τ0, ?_, Edge.Can_mono e hτ0τ hcanE, rfl⟩
            rw [hsrcE]
            exact hrku
          have hcand : edgeCand (round edges s s0 k) v e = some (e.next τ0) :=
            edgeCand_some_of_extends hext
          have hvianotnone : viaEdges edges (round edges s s0 k) v ≠ none := by
            intro hvnone
            have hc0 : edgeCand (round edges s s0 k) v e = none :=
              (viaEdges_eq_none_iff edges (round edges s s0 k) v).mp hvnone e he
            rw [hcand] at hc0
            cases hc0
          cases hvia : viaEdges edges (round edges s s0 k) v with
          | none => exact False.elim (hvianotnone hvia)
          | some b =>
              obtain ⟨t0, hres, ht0b⟩ :=
                omin_some_of_right_some (round edges s s0 k v) b
              refine ⟨t0, ?_, ?_⟩
              · rw [round_succ, hvia]
                exact hres
              · have hbc : b ≤ e.next τ0 :=
                  viaEdges_some_le hvia e he (e.next τ0) hext
                have hnextT : e.next τ0 ≤ T := by
                  rw [hTeq]
                  exact Edge.next_mono e hτ0τ
                exact Nat.le_trans ht0b (Nat.le_trans hbc hnextT)

theorem round_eq_earliest (edges : List Edge) (s s0 k v t : Nat) :
    (round edges s s0 k v = some t ↔
      ArrivesWithin edges s s0 k v t ∧
        ∀ T, ArrivesWithin edges s s0 k v T → t ≤ T) ∧
    (round edges s s0 k v = none ↔
      ¬ ∃ T, ArrivesWithin edges s s0 k v T) := by
  have hs := round_spec edges s s0 k v
  rcases hs with ⟨hnone, hsound, hopt, hcomp⟩
  constructor
  · constructor
    · intro h
      exact ⟨hsound t h, fun T hT => hopt t T h hT⟩
    · rintro ⟨hpath, hleast⟩
      obtain ⟨t0, hr, ht0t⟩ := hcomp t hpath
      have ht_le : t ≤ t0 := hleast t0 (hsound t0 hr)
      have heq : t0 = t := Nat.le_antisymm ht0t ht_le
      rw [heq] at hr
      exact hr
  · constructor
    · intro h
      rintro ⟨T, hT⟩
      exact hnone h T hT
    · intro hno
      cases h : round edges s s0 k v with
      | none => rfl
      | some t =>
          exact False.elim (hno ⟨t, hsound t h⟩)

theorem round_some_has_path (edges : List Edge) (s s0 k v t : Nat)
    (h : round edges s s0 k v = some t) :
    ∃ p : List Edge, p.length ≤ k ∧ Feasible edges s s0 p v t := by
  exact ((round_eq_earliest edges s s0 k v t).1.mp h).1

theorem round_some_is_earliest (edges : List Edge) (s s0 k v t : Nat)
    (h : round edges s s0 k v = some t) :
    ∀ T, ArrivesWithin edges s s0 k v T → t ≤ T := by
  exact ((round_eq_earliest edges s s0 k v t).1.mp h).2

theorem round_none_iff_unreachable (edges : List Edge) (s s0 k v : Nat) :
    round edges s s0 k v = none ↔
      ¬ ∃ T, ArrivesWithin edges s s0 k v T :=
  (round_eq_earliest edges s s0 k v 0).2

theorem round_some_of_path (edges : List Edge) (s s0 k v T : Nat)
    (h : ArrivesWithin edges s s0 k v T) :
    ∃ t, round edges s s0 k v = some t ∧ t ≤ T :=
  (round_spec edges s s0 k v).2.2.2 T h

inductive FeasibleWait (edges : List Edge) :
    Nat → Nat → List Edge → Nat → Nat → Prop
  | nil (u : Nat) (t : Nat) :
      FeasibleWait edges u t [] u t
  | wait {u v : Nat} {t t' tf : Nat} {p : List Edge}
      (hle : t ≤ t')
      (h : FeasibleWait edges u t' p v tf) :
      FeasibleWait edges u t p v tf
  | cons {u v w : Nat} {t t' tf : Nat} {e : Edge} {rest : List Edge}
      (hmem : e ∈ edges)
      (hsrc : e.src = u)
      (hdst : e.dst = v)
      (hcan : e.Can t)
      (hnext : t' = e.next t)
      (hrest : FeasibleWait edges v t' rest w tf) :
      FeasibleWait edges u t (e :: rest) w tf

theorem Feasible.toWait {edges : List Edge} {u t v tf : Nat}
    {p : List Edge} (h : Feasible edges u t p v tf) :
    FeasibleWait edges u t p v tf := by
  induction h with
  | nil u t =>
      exact FeasibleWait.nil (edges := edges) (u := u) (t := t)
  | cons hmem hsrc hdst hcan hnext hrest ih =>
      exact FeasibleWait.cons hmem hsrc hdst hcan hnext ih

theorem FeasibleWait.toFeasible_le {edges : List Edge} {u t v tf : Nat}
    {p : List Edge} (h : FeasibleWait edges u t p v tf) :
    ∃ tf1, Feasible edges u t p v tf1 ∧ tf1 ≤ tf := by
  induction h with
  | nil u t =>
      exact ⟨t, Feasible.nil (edges := edges) (u := u) (t := t),
        Nat.le_refl t⟩
  | wait hle hrest ih =>
      rcases ih with ⟨tf1, hfeas1, hle1⟩
      obtain ⟨tf2, hfeas2, hle2⟩ := Feasible.mono_start hfeas1 hle
      exact ⟨tf2, hfeas2, Nat.le_trans hle2 hle1⟩
  | cons hmem hsrc hdst hcan hnext hrest ih =>
      rcases ih with ⟨tf1, hfeas1, hle1⟩
      exact ⟨tf1, Feasible.cons hmem hsrc hdst hcan hnext hfeas1, hle1⟩

theorem earlier_wait_simulates_later {edges : List Edge}
    {u t1 t2 v tf : Nat} {p : List Edge}
    (ht : t1 ≤ t2) (h : Feasible edges u t2 p v tf) :
    FeasibleWait edges u t1 p v tf :=
  FeasibleWait.wait ht (Feasible.toWait h)

theorem earlier_path_no_later {edges : List Edge}
    {u t1 t2 v tf : Nat} {p : List Edge}
    (ht : t1 ≤ t2) (h : Feasible edges u t2 p v tf) :
    ∃ tf1, Feasible edges u t1 p v tf1 ∧ tf1 ≤ tf :=
  Feasible.mono_start h ht

theorem wait_elim_no_later {edges : List Edge} {u t v tf : Nat}
    {p : List Edge} (h : FeasibleWait edges u t p v tf) :
    ∃ tf1, Feasible edges u t p v tf1 ∧ tf1 ≤ tf :=
  FeasibleWait.toFeasible_le h

def noPermitEdge : Edge :=
  { src := 0, dst := 1, early := 0, latest := 10, dur := 1, permit := false }

def noPermitGraph : List Edge := [noPermitEdge]

theorem no_permit_record_but_unreachable :
    noPermitEdge ∈ noPermitGraph ∧
    noPermitEdge.src = 0 ∧ noPermitEdge.dst = 1 ∧
    noPermitEdge.permit = false ∧
    round noPermitGraph 0 0 1 1 = none := by
  have hmem : noPermitEdge ∈ noPermitGraph := by simp [noPermitGraph]
  have hrest :
      noPermitEdge.src = 0 ∧ noPermitEdge.dst = 1 ∧
      noPermitEdge.permit = false ∧
      round noPermitGraph 0 0 1 1 = none := by
    decide
  exact ⟨hmem, hrest⟩

def relayFirst : Edge :=
  { src := 0, dst := 1, early := 0, latest := 10, dur := 5, permit := true }

def relaySecond : Edge :=
  { src := 1, dst := 2, early := 0, latest := 4, dur := 1, permit := true }

def relayMismatchGraph : List Edge := [relayFirst, relaySecond]

theorem relay_graph_records_present_and_permitted :
    relayFirst ∈ relayMismatchGraph ∧ relaySecond ∈ relayMismatchGraph ∧
    relayFirst.src = 0 ∧ relayFirst.dst = 1 ∧
    relaySecond.src = 1 ∧ relaySecond.dst = 2 ∧
    relayFirst.permit = true ∧ relaySecond.permit = true := by
  have h1 : relayFirst ∈ relayMismatchGraph := by simp [relayMismatchGraph]
  have h2 : relaySecond ∈ relayMismatchGraph := by simp [relayMismatchGraph]
  have hrest :
      relayFirst.src = 0 ∧ relayFirst.dst = 1 ∧
      relaySecond.src = 1 ∧ relaySecond.dst = 2 ∧
      relayFirst.permit = true ∧ relaySecond.permit = true := by
    decide
  exact ⟨h1, h2, hrest⟩

theorem relay_mismatch_round_none :
    round relayMismatchGraph 0 0 2 2 = none := by
  decide

end CustodyWindows
