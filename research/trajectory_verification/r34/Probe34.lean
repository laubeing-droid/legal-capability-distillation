import GroupB19

namespace Probe34

section Library

variable {C Z Y : Type} [DecidableEq Y]

-- Immutable, independently authorized query list. Missing responses stop extraction.
def distinguish (f : C → Z → Y) (a b : C) (legal : List Z) : Option Z :=
  legal.find? (fun z => decide (f a z ≠ f b z))

def retain (f : C → Z → Y) (z : Z) (y : Y) (cs : List C) : List C :=
  cs.filter (fun a => decide (f a z = y))

def active (f : C → Z → Y) (legal : List Z) (reply : Z → Option Y) :
    Nat → List C → Option C × List (Z × Option Y)
  | _, [] => (none, [])
  | _, [a] => (some a, [])
  | 0, _ :: _ :: _ => (none, [])
  | fuel+1, a :: b :: tail =>
    match distinguish f a b legal with
    | none => (none, [])
    | some z =>
      match reply z with
      | none => (none, [(z, none)])
      | some y =>
        let r := active f legal reply fuel (retain f z y (a :: b :: tail))
        (r.1, (z, some y) :: r.2)

theorem strictProgress (f : C → Z → Y) (a b : C) (tail : List C) (z : Z) (y : Y)
    (split : f a z ≠ f b z) :
    (retain f z y (a :: b :: tail)).length < (a :: b :: tail).length := by
  unfold retain
  apply Nat.lt_of_le_of_ne (List.length_filter_le _ _)
  intro h
  have t := List.length_filter_eq_length_iff.mp h
  exact split ((of_decide_eq_true (t a (by simp))).trans
    (of_decide_eq_true (t b (by simp))).symm)

theorem activeCalls (f : C → Z → Y) (legal : List Z) (reply : Z → Option Y)
    (fuel : Nat) (cs : List C) :
    (active f legal reply fuel cs).2.length ≤ fuel ∧
    ∀ p ∈ (active f legal reply fuel cs).2, p.1 ∈ legal ∧ reply p.1 = p.2 := by
  induction fuel generalizing cs with
  | zero => cases cs with
    | nil => simp [active]
    | cons a xs => cases xs <;> simp [active]
  | succ n ih =>
    match cs with
    | [] => simp [active]
    | [_] => simp [active]
    | a :: b :: tail =>
      rw [active]
      cases hd : distinguish f a b legal with
      | none => simp
      | some z =>
        have hz : z ∈ legal := List.mem_of_find?_eq_some hd
        dsimp only
        cases hr : reply z with
        | none => simp [hz,hr]
        | some y =>
          have ht := ih (retain f z y (a :: b :: tail))
          exact ⟨Nat.succ_le_succ ht.1, by
            intro p hp
            rcases List.mem_cons.mp hp with rfl | h
            · exact ⟨hz, hr⟩
            · exact ht.2 _ h⟩

theorem identify (f : C → Z → Y) (legal : List Z) (reply : Z → Option Y)
    (target : C) (truth : ∀ z ∈ legal, reply z = some (f target z))
    (fuel : Nat) (cs : List C) (mem : target ∈ cs)
    (pairs : cs.Pairwise (fun a b => ∃ z ∈ legal, f a z ≠ f b z))
    (room : cs.length ≤ fuel+1) :
    (active f legal reply fuel cs).1 = some target := by
  induction fuel generalizing cs with
  | zero =>
    match cs with
    | [] => simp at mem
    | [a] => rw [List.eq_of_mem_singleton mem,active]
    | _ :: _ :: _ => simp at room
  | succ n ih =>
    match cs with
    | [] => simp at mem
    | [a] => rw [List.eq_of_mem_singleton mem,active]
    | a :: b :: tail =>
      rw [active]
      cases hd : distinguish f a b legal with
      | none =>
        obtain ⟨z, hz, ne⟩ := (List.pairwise_cons.mp pairs).1 b (by simp)
        exact False.elim ((List.find?_eq_none.mp hd) z hz (decide_eq_true ne))
      | some z =>
        have hz : z ∈ legal := List.mem_of_find?_eq_some hd
        have hraw : decide (f a z ≠ f b z) = true := List.find?_some (p := fun x => decide (f a x ≠ f b x)) hd
        have ne : f a z ≠ f b z := of_decide_eq_true hraw
        dsimp only
        rw [truth z hz]
        have drop := strictProgress f a b tail z (f target z) ne
        exact ih (retain f z (f target z) (a :: b :: tail))
          (List.mem_filter.mpr ⟨mem, by simp⟩) (List.Pairwise.filter _ pairs) (by omega)

end Library

-- No probe can restore a target outside the supplied library.
theorem badContracts :
    active (fun a z : Nat => a+z) [] (fun z => some z) 1 [0,1] = (none, []) ∧
    active (fun a z : Nat => a+z) [0] (fun _ => none) 1 [0,1] = (none, [(0,none)]) ∧
    active (fun a z : Nat => a+z) [0] (fun z => some (1+z)) 1 [0] = (some 0, []) := by
  exact ⟨rfl,rfl,rfl⟩

-- Capacity argument for a list of possible outputs, allowing repeats.
private theorem covered (h : Nat) (xs : List Nat)
    (ok : ∀ i : Nat, 1 ≤ i → i ≤ h → i ∈ xs) : h ≤ xs.length := by
  have index (i : Fin h) : ∃ k, xs.get k = i.val + 1 :=
    List.mem_iff_get.mp (ok (i.val+1) (by omega) (by omega))
  apply Nat.le_of_not_lt
  intro small
  obtain ⟨i,j,ne,eq⟩ := GroupB19.finitePigeonholeCollision19 small
    (fun i => Classical.choose (index i))
  have heq := (Classical.choose_spec (index i)).symm.trans
    ((congrArg xs.get eq).trans (Classical.choose_spec (index j)))
  exact ne (Fin.ext (by omega))


-- Decision trees here model the possible branches of deterministic binary observations.
-- Execution of a threshold search needs only the active interval, see narrow.
inductive Tree where
  | stop (answer : Nat)
  | ask (z : Nat) (yes no : Tree)

def play (f : Nat → Bool) : Tree → Nat
  | .stop a => a
  | .ask z l r => if f z then play f l else play f r

def depth : Tree → Nat
  | .stop _ => 0
  | .ask _ l r => max (depth l) (depth r) + 1

def answers : Tree → List Nat
  | .stop a => [a]
  | .ask _ l r => answers l ++ answers r

private theorem plays (f : Nat → Bool) (t : Tree) : play f t ∈ answers t := by
  induction t with
  | stop a => simp [play,answers]
  | ask z l r hl hr =>
    rw [play,answers,List.mem_append]
    split
    · exact Or.inl hl
    · exact Or.inr hr

private theorem leafCount (t : Tree) : (answers t).length ≤ 2 ^ depth t := by
  induction t with
  | stop a => simp [answers,depth]
  | ask z l r hl hr =>
    rw [answers,List.length_append,depth,Nat.pow_succ]
    have ll := Nat.le_trans hl (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_max_left (depth l) (depth r)))
    have rr := Nat.le_trans hr (Nat.pow_le_pow_right (by decide : 0 < 2)
      (Nat.le_max_right (depth l) (depth r)))
    omega

def bits (h : Nat) : Nat := if h ≤ 1 then 0 else (h-1).log2 + 1

theorem bitsIff (h k : Nat) : bits h ≤ k ↔ h ≤ 2 ^ k := by
  unfold bits
  split
  · have p := Nat.pow_pos (n := k) (by decide : 0 < 2)
    omega
  · have b := Nat.log2_lt (n := h-1) (k := k) (by omega)
    omega

def Solves (h : Nat) (family : Nat → Nat → Bool) (t : Tree) : Prop :=
  ∀ i, 1 ≤ i → i ≤ h → play (family i) t = i

theorem binaryBound {h : Nat} {family : Nat → Nat → Bool} {t : Tree}
    (ok : Solves h family t) : bits h ≤ depth t := by
  apply (bitsIff h _).mpr
  apply Nat.le_trans _ (leafCount t)
  apply covered
  intro i lo hi
  have mem := plays (family i) t
  rw [ok i lo hi] at mem
  exact mem

def threshold (i z : Nat) : Bool := decide (i ≤ z)

-- Refuse to guess at a non-singleton interval when out of fuel.
def narrow (f : Nat → Bool) : Nat → Nat → Nat → Option Nat × List Nat
  | 0, a, b => (if a = b then some a else none, [])
  | k+1, a, b =>
    if a < b then
      let z := (a+b)/2
      let r := if f z then narrow f k a z else narrow f k (z+1) b
      (r.1, z :: r.2)
    else (if a = b then some a else none, [])

def splitTree : Nat → Nat → Nat → Tree
  | 0, a, _ => .stop a
  | k+1, a, b =>
    if a < b then
      let z := (a+b)/2
      .ask z (splitTree k a z) (splitTree k (z+1) b)
    else .stop a

private theorem splitDepth (k a b : Nat) : depth (splitTree k a b) ≤ k := by
  induction k generalizing a b with
  | zero => simp [splitTree,depth]
  | succ n ih =>
    rw [splitTree]
    split
    · dsimp only
      rw [depth]
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨ih _ _,ih _ _⟩)
    · simp [depth]

theorem narrowBound (k a b i : Nat) (lo : a ≤ i) (hi : i ≤ b)
    (width : b-a+1 ≤ 2^k) :
    (narrow (threshold i) k a b).1 = some i ∧
    play (threshold i) (splitTree k a b) = i ∧
    (narrow (threshold i) k a b).2.length ≤ k ∧
    (∀ z ∈ (narrow (threshold i) k a b).2, a ≤ z ∧ z < b) := by
  induction k generalizing a b with
  | zero =>
    rw [Nat.pow_zero] at width
    have ha : a = i := by omega
    have hb : b = i := by omega
    simp [narrow,splitTree,play,ha,hb]
  | succ k ih =>
    rw [Nat.pow_succ] at width
    by_cases hab : a < b
    · rw [narrow,splitTree,if_pos hab, if_pos hab]
      dsimp only
      rw [play]
      by_cases h : i ≤ (a+b)/2
      · have hit : threshold i ((a+b)/2) = true := decide_eq_true h
        rw [if_pos hit, if_pos hit]
        obtain ⟨hx, hp, hn, hz⟩ := ih a ((a+b)/2) lo h (by omega)
        refine ⟨hx,hp,Nat.succ_le_succ hn,?_⟩
        intro z hm
        rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · have hq := hz z hm
          omega
      · have miss : ¬ (threshold i ((a+b)/2) = true) := by
          intro hh
          exact h (of_decide_eq_true hh)
        rw [if_neg miss, if_neg miss]
        obtain ⟨hx,hp,hn,hz⟩ := ih ((a+b)/2+1) b (by omega) hi (by omega)
        refine ⟨hx,hp,Nat.succ_le_succ hn,?_⟩
        intro z hm
        rcases List.mem_cons.mp hm with rfl | hm
        · omega
        · have hq := hz z hm
          omega
    · have ha : a = i := by omega
      have hb : b = i := by omega
      simp [narrow,splitTree,play,ha,hb]

theorem optimalThreshold (h : Nat) (pos : 0 < h) :
    Solves h threshold (splitTree (bits h) 1 h) ∧
    depth (splitTree (bits h) 1 h) = bits h ∧
    (∀ t, Solves h threshold t → bits h ≤ depth t) := by
  have hk := (bitsIff h (bits h)).mp (Nat.le_refl _)
  have ok : Solves h threshold (splitTree (bits h) 1 h) := by
    intro i lo hi
    exact (narrowBound (bits h) 1 h i lo hi (by omega)).2.1
  exact ⟨ok, Nat.le_antisymm (splitDepth _ _ _) (binaryBound ok),
    fun _ ht => binaryBound ht⟩


-- An offline plan is sufficient iff no two different threshold labels agree everywhere on it.
def Fixed (h : Nat) (zs : List Nat) : Prop :=
  ∀ i j, 1 ≤ i → i < j → j ≤ h → ∃ z ∈ zs, threshold i z ≠ threshold j z

theorem fixedIff (h : Nat) (zs : List Nat) :
    Fixed h zs ↔ ∀ z : Nat, 1 ≤ z → z ≤ h-1 → z ∈ zs := by
  constructor
  · intro ok z pos le
    obtain ⟨q, mem, ne⟩ := ok z (z+1) pos (by omega) (by omega)
    have eq : q = z := by
      by_cases hq : q < z
      · exact False.elim (ne (by simp [threshold, show ¬z ≤ q by omega, show ¬z+1 ≤ q by omega]))
      · by_cases hq' : z < q
        · exact False.elim (ne (by simp [threshold,show z ≤ q by omega,show z+1 ≤ q by omega]))
        · omega
    exact eq ▸ mem
  · intro ok i j pos lt le
    exact ⟨i,ok i pos (by omega),by simp [threshold,show ¬j ≤ i by omega]⟩

theorem optimalFixed (h : Nat) :
    Fixed h (List.range' 1 (h-1)) ∧ (List.range' 1 (h-1)).length = h-1 ∧
    ∀ zs, Fixed h zs → h-1 ≤ zs.length := by
  refine ⟨(fixedIff _ _).mpr ?_, List.length_range', ?_⟩
  · intro z hz le
    exact List.mem_range'.mpr ⟨z-1,by omega, by omega⟩
  · intro zs hz
    exact covered _ _ ((fixedIff _ _).mp hz)

-- An equality query can peel off only one target on its all-negative path.
def spike (i z : Nat) : Bool := decide (i = z)

def negativePath : Tree → List Nat
  | .stop a => [a]
  | .ask z _ r => z :: negativePath r

private theorem negativeCount (t : Tree) :
    (negativePath t).length ≤ depth t + 1 := by
  induction t with
  | stop a => simp [negativePath,depth]
  | ask z l r _ hr =>
    rw [negativePath,depth,List.length_cons]
    have h := Nat.le_max_right (depth l) (depth r)
    omega

private theorem negativeCover (i : Nat) (t : Tree)
    (ok : play (spike i) t = i) : i ∈ negativePath t := by
  induction t with
  | stop a => simp [play] at ok; simp [negativePath,ok]
  | ask z l r _ hr =>
    by_cases e : i = z
    · simp [negativePath,e]
    · rw [play, if_neg (by simp [spike,e] : ¬ spike i z = true)] at ok
      exact List.mem_cons_of_mem _ (hr ok)

theorem unbalanced (h : Nat) :
    (∀ i j, 1 ≤ i → i < j → j ≤ h →
      ∃ z, 1 ≤ z ∧ z < h ∧ spike i z ≠ spike j z) ∧
    (∀ t, Solves h spike t → h-1 ≤ depth t) := by
  refine ⟨?_, ?_⟩
  · intro i j hi hij hj
    exact ⟨i,hi,by omega,by simp [spike,show j ≠ i by omega]⟩
  · intro t ok
    have he := covered h (negativePath t) (fun i lo hi => negativeCover i t (ok i lo hi))
    have hn := negativeCount t
    omega

theorem synthetic32 :
    bits 32 = 5 ∧ (List.range' 1 (32-1)).length = 31 ∧
    (∀ t, Solves 32 spike t → 31 ≤ depth t) :=
  ⟨by decide, by decide, (unbalanced 32).2⟩

-- depth counts inaccessible branches too. Cut the plan at an alleged uniform
-- execution budget, preserving exactly those runs that actually meet it.
def calls (f : Nat → Bool) : Tree → Nat
  | .stop _ => 0
  | .ask z l r => (if f z then calls f l else calls f r) + 1

def cut : Nat → Tree → Tree
  | _, .stop a => .stop a
  | 0, .ask _ _ _ => .stop 0
  | k+1, .ask z l r => .ask z (cut k l) (cut k r)

private theorem cutDepth (k : Nat) (t : Tree) : depth (cut k t) ≤ k := by
  induction t generalizing k with
  | stop a => simp [cut,depth]
  | ask z l r hl hr =>
    cases k with
    | zero => simp [cut,depth]
    | succ n =>
      rw [cut,depth]
      exact Nat.succ_le_succ (Nat.max_le.mpr ⟨hl _,hr _⟩)

private theorem cutPlay (f : Nat → Bool) (t : Tree) (k : Nat)
    (fits : calls f t ≤ k) : play f (cut k t) = play f t := by
  induction t generalizing k with
  | stop a => simp [cut]
  | ask z l r hl hr =>
    rw [calls] at fits
    cases k with
    | zero => omega
    | succ n =>
      rw [cut,play,play]
      split
      · rename_i yes
        rw [if_pos yes] at fits
        exact hl _ (by omega)
      · rename_i no
        rw [if_neg no] at fits
        exact hr _ (by omega)

theorem reachableLower (h : Nat) (pos : 0 < h) (family : Nat → Nat → Bool)
    (b : Nat) (lower : ∀ t, Solves h family t → b ≤ depth t)
    (t : Tree) (ok : Solves h family t) :
    ∃ i, 1 ≤ i ∧ i ≤ h ∧ b ≤ calls (family i) t := by
  by_cases bz : b = 0
  · exact ⟨1, by decide, pos, by omega⟩
  apply Classical.byContradiction
  intro ne
  have short : Solves h family (cut (b-1) t) := by
    intro i lo hi
    have bad : ¬ b ≤ calls (family i) t := fun x => ne ⟨i,lo,hi,x⟩
    rw [cutPlay _ _ _ (by omega), ok i lo hi]
  have cmp := Nat.le_trans (lower _ short) (cutDepth _ _)
  omega

theorem intervalCalls (f : Nat → Bool) (k a b : Nat) :
    (narrow f k a b).2.length = calls f (splitTree k a b) := by
  induction k generalizing a b with
  | zero => simp [narrow,splitTree,calls]
  | succ n ih =>
    by_cases e : a < b
    · rw [narrow,splitTree,if_pos e,if_pos e]
      dsimp only
      rw [calls]
      split <;> simp [ih]
    · simp [narrow,splitTree,calls,e]

theorem worstThreshold (h : Nat) (pos : 0 < h) :
    (∀ i, 1 ≤ i → i ≤ h →
      (narrow (threshold i) (bits h) 1 h).1 = some i ∧
      (narrow (threshold i) (bits h) 1 h).2.length ≤ bits h) ∧
    (∃ i, 1 ≤ i ∧ i ≤ h ∧
      (narrow (threshold i) (bits h) 1 h).2.length = bits h) ∧
    (∀ t, Solves h threshold t →
      ∃ i, 1 ≤ i ∧ i ≤ h ∧ bits h ≤ calls (threshold i) t) ∧
    (∀ t, Solves h spike t →
      ∃ i, 1 ≤ i ∧ i ≤ h ∧ h-1 ≤ calls (spike i) t) := by
  have upper : ∀ i, 1 ≤ i → i ≤ h →
      (narrow (threshold i) (bits h) 1 h).1 = some i ∧
      (narrow (threshold i) (bits h) 1 h).2.length ≤ bits h := by
    intro i lo hi
    have cap := (bitsIff h (bits h)).mp (Nat.le_refl _)
    have good := narrowBound (bits h) 1 h i lo hi (by omega)
    exact ⟨good.1,good.2.2.1⟩
  have lb := reachableLower h pos threshold (bits h) (optimalThreshold h pos).2.2
  refine ⟨upper,?_,lb,reachableLower h pos spike (h-1) (unbalanced h).2⟩
  obtain ⟨i,lo,hi,il⟩ := lb _ (optimalThreshold h pos).1
  rw [← intervalCalls] at il
  exact ⟨i,lo,hi,Nat.le_antisymm (upper i lo hi).2 il⟩

theorem finiteBudget {C Z Y : Type} [DecidableEq Y]
    (f : C → Z → Y) (legal : List Z) (reply : Z → Option Y)
    (target : C) (truth : ∀ z ∈ legal, reply z = some (f target z))
    (cs : List C) (mem : target ∈ cs)
    (pairs : cs.Pairwise (fun a b => ∃ z ∈ legal, f a z ≠ f b z)) :
    let r := active f legal reply (cs.length-1) cs
    r.1 = some target ∧ r.2.length ≤ cs.length-1 ∧
    ∀ p ∈ r.2, p.1 ∈ legal ∧ reply p.1 = p.2 :=
  ⟨identify f legal reply target truth (cs.length-1) cs mem pairs (by omega),
   activeCalls f legal reply (cs.length-1) cs⟩

-- Decode materialized fixed answers in order. No new observation in this decoder.
def firstHit (a : Nat) : List Bool → Nat
  | [] => a
  | true :: _ => a
  | false :: tail => firstHit (a+1) tail

private theorem firstHitAt (k a i : Nat) (lo : a ≤ i) (hi : i ≤ a+k) :
    firstHit a ((List.range' a k).map (threshold i)) = i := by
  induction k generalizing a with
  | zero => simp [List.range', firstHit]; omega
  | succ k ih =>
    rw [List.range',List.map_cons]
    by_cases h : i ≤ a
    · rw [show threshold i a = true from decide_eq_true h,firstHit]
      omega
    · rw [show threshold i a = false by simp [threshold,h],firstHit]
      exact ih (a+1) (by omega) (by omega)

theorem fixedReadout (h i : Nat) (lo : 1 ≤ i) (hi : i ≤ h) :
    let recorded := (List.range' 1 (h-1)).map (threshold i)
    recorded.length = h-1 ∧ firstHit 1 recorded = i := by
  exact ⟨by simp, firstHitAt _ _ _ lo (by omega)⟩

end Probe34
