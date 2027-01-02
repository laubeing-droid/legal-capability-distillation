import Std

namespace SharedTent

/-! ### Integer points and the Chebyshev distance -/

structure Point (d : Nat) where
  coords : List Int
  len_eq : coords.length = d

def cheb : List Int → List Int → Nat
  | [], _ => 0
  | _ :: _, [] => 0
  | x :: xs, y :: ys => max (Int.natAbs (x - y)) (cheb xs ys)

def Point.dist {d : Nat} (p q : Point d) : Nat :=
  cheb p.coords q.coords

theorem int_natAbs_sub_comm (a b : Int) :
    Int.natAbs (a - b) = Int.natAbs (b - a) := by
  have h : b - a = -(a - b) := by omega
  rw [h, Int.natAbs_neg]

theorem int_natAbs_sub_triangle (a b c : Int) :
    Int.natAbs (a - c) ≤
      Int.natAbs (a - b) + Int.natAbs (b - c) := by
  have h : a - c = (a - b) + (b - c) := by omega
  rw [h]
  exact Int.natAbs_add_le (a - b) (b - c)

theorem cheb_comm (xs ys : List Int) : cheb xs ys = cheb ys xs := by
  induction xs generalizing ys with
  | nil =>
      cases ys <;> rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          simp only [cheb]
          rw [int_natAbs_sub_comm x y, ih ys]

theorem cheb_self (xs : List Int) : cheb xs xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx : x - x = 0 := by omega
      simp [cheb, hx, ih]

theorem cheb_triangle (xs ys zs : List Int)
    (hxy : xs.length = ys.length) (hyz : ys.length = zs.length) :
    cheb xs zs ≤ cheb xs ys + cheb ys zs := by
  induction xs generalizing ys zs with
  | nil =>
      cases ys with
      | nil =>
          cases zs with
          | nil => simp [cheb]
          | cons z zs =>
              simp only [List.length_nil, List.length_cons] at hyz
              omega
      | cons y ys =>
          simp only [List.length_nil, List.length_cons] at hxy
          omega
  | cons x xs ih =>
      cases ys with
      | nil =>
          simp only [List.length_cons, List.length_nil] at hxy
          omega
      | cons y ys =>
          cases zs with
          | nil =>
              simp only [List.length_cons, List.length_nil] at hyz
              omega
          | cons z zs =>
              have hxy' : xs.length = ys.length := by
                simp only [List.length_cons] at hxy
                omega
              have hyz' : ys.length = zs.length := by
                simp only [List.length_cons] at hyz
                omega
              simp only [cheb]
              exact Nat.max_le_of_le_of_le
                (Nat.le_trans (int_natAbs_sub_triangle x y z)
                  (Nat.add_le_add (Nat.le_max_left _ _) (Nat.le_max_left _ _)))
                (Nat.le_trans (ih ys zs hxy' hyz')
                  (Nat.add_le_add (Nat.le_max_right _ _) (Nat.le_max_right _ _)))

theorem Point.dist_self {d : Nat} (p : Point d) : Point.dist p p = 0 :=
  cheb_self p.coords

theorem Point.dist_comm {d : Nat} (p q : Point d) :
    Point.dist p q = Point.dist q p :=
  cheb_comm p.coords q.coords

theorem Point.dist_triangle {d : Nat} (x y z : Point d) :
    Point.dist x z ≤ Point.dist x y + Point.dist y z := by
  have hxy : x.coords.length = y.coords.length := by
    rw [x.len_eq, y.len_eq]
  have hyz : y.coords.length = z.coords.length := by
    rw [y.len_eq, z.len_eq]
  exact cheb_triangle x.coords y.coords z.coords hxy hyz

/-! ### Maximum of a nonempty list of integers -/

def maxListAcc (acc : Int) : List Int → Int
  | [] => acc
  | a :: as => maxListAcc (max acc a) as

def maxList : List Int → Int
  | [] => 0
  | a :: as => maxListAcc a as

theorem maxListAcc_ge_acc (acc : Int) (xs : List Int) :
    acc ≤ maxListAcc acc xs := by
  induction xs generalizing acc with
  | nil => exact Int.le_refl acc
  | cons a as ih =>
      change acc ≤ maxListAcc (max acc a) as
      exact Int.le_trans (Int.le_max_left acc a) (ih (max acc a))

theorem maxListAcc_ge_mem (acc : Int) {x : Int} {xs : List Int}
    (hx : x ∈ xs) : x ≤ maxListAcc acc xs := by
  induction xs generalizing acc with
  | nil => cases hx
  | cons a as ih =>
      rcases List.mem_cons.mp hx with hxa | htail
      · rw [hxa]
        change a ≤ maxListAcc (max acc a) as
        exact Int.le_trans (Int.le_max_right acc a)
          (maxListAcc_ge_acc (max acc a) as)
      · change x ≤ maxListAcc (max acc a) as
        exact ih (max acc a) htail

theorem maxListAcc_le_of_all_le (acc : Int) {xs : List Int} {v : Int}
    (hacc : acc ≤ v) (h : ∀ x ∈ xs, x ≤ v) :
    maxListAcc acc xs ≤ v := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons a as ih =>
      exact ih (max acc a) (Int.max_le.mpr ⟨hacc, h a (by simp)⟩)
        (fun x hx => h x (by simp [hx]))

theorem maxList_le_of_all_le {xs : List Int} {v : Int}
    (hne : xs ≠ []) (h : ∀ x ∈ xs, x ≤ v) : maxList xs ≤ v := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons a as =>
      change maxListAcc a as ≤ v
      exact maxListAcc_le_of_all_le a (h a (by simp))
        (fun x hx => h x (by simp [hx]))

theorem maxList_le_of_all_le_of_mem {a : Int} {xs : List Int} {v : Int}
    (hmem : a ∈ xs) (h : ∀ x ∈ xs, x ≤ v) : maxList xs ≤ v := by
  cases xs with
  | nil => cases hmem
  | cons b bs =>
      change maxListAcc b bs ≤ v
      exact maxListAcc_le_of_all_le b (h b (by simp))
        (fun x hx => h x (by simp [hx]))

theorem maxList_ge_of_mem {x : Int} {xs : List Int} (hx : x ∈ xs) :
    x ≤ maxList xs := by
  cases xs with
  | nil => cases hx
  | cons a as =>
      change x ≤ maxListAcc a as
      rw [List.mem_cons] at hx
      rcases hx with hxa | htail
      · rw [hxa]
        exact maxListAcc_ge_acc a as
      · exact maxListAcc_ge_mem a htail

theorem maxList_eq_of_all_le_and_mem {v : Int} {xs : List Int}
    (hmem : v ∈ xs) (h : ∀ x ∈ xs, x ≤ v) : maxList xs = v := by
  apply Int.le_antisymm
  · exact maxList_le_of_all_le_of_mem hmem h
  · exact maxList_ge_of_mem hmem

/-! ### Shared-distance readout and its local properties -/

def distances {d : Nat} (q : Point d) (points : List (Point d)) : List Nat :=
  points.map (fun p => Point.dist q p)

def columnReadout (L : Nat) (vals : List Int) (ds : List Nat) : Int :=
  maxList (List.zipWith
    (fun (v : Int) (m : Nat) => v - (L : Int) * (m : Int)) vals ds)

def scoreEntry {d : Nat} (L : Nat) (q : Point d)
    (e : Point d × Int) : Int :=
  e.2 - (L : Int) * (Point.dist q e.1 : Int)

def EntryLipschitz {d : Nat} (points : List (Point d))
    (vals : List Int) (L : Nat) : Prop :=
  ∀ {p q : Point d} {a b : Int},
    (p, a) ∈ List.zip points vals →
    (q, b) ∈ List.zip points vals →
    Int.natAbs (a - b) ≤ L * Point.dist p q

theorem score_mem_zipWith_of_mem_zip {d : Nat} (q : Point d) (L : Nat)
    (points : List (Point d)) (vals : List Int)
    {p : Point d} {v : Int}
    (h : (p, v) ∈ List.zip points vals) :
    scoreEntry L q (p, v) ∈
      List.zipWith
        (fun (x : Int) (m : Nat) => x - (L : Int) * (m : Int))
        vals (distances q points) := by
  induction points generalizing vals with
  | nil =>
      change (p, v) ∈ ([] : List (Point d × Int)) at h
      cases h
  | cons p0 ps ih =>
      cases vals with
      | nil =>
          change (p, v) ∈ ([] : List (Point d × Int)) at h
          cases h
      | cons v0 vs =>
          change (p, v) ∈ (p0, v0) :: List.zip ps vs at h
          rw [List.mem_cons] at h
          rcases h with hhead | htail
          · cases hhead
            simp [scoreEntry, distances]
          · change scoreEntry L q (p, v) ∈
              scoreEntry L q (p0, v0) ::
                List.zipWith
                  (fun (x : Int) (m : Nat) => x - (L : Int) * (m : Int))
                  vs (distances q ps)
            rw [List.mem_cons]
            exact Or.inr (ih vs htail)

theorem mem_zip_of_score_mem_zipWith {d : Nat} (q : Point d) (L : Nat)
    (points : List (Point d)) (vals : List Int) {z : Int}
    (h : z ∈ List.zipWith
        (fun (x : Int) (m : Nat) => x - (L : Int) * (m : Int))
        vals (distances q points)) :
    ∃ (p : Point d) (v : Int),
      (p, v) ∈ List.zip points vals ∧ z = scoreEntry L q (p, v) := by
  induction points generalizing vals with
  | nil =>
      cases vals with
      | nil =>
          change z ∈ ([] : List Int) at h
          cases h
      | cons v vs =>
          change z ∈ ([] : List Int) at h
          cases h
  | cons p0 ps ih =>
      cases vals with
      | nil =>
          change z ∈ ([] : List Int) at h
          cases h
      | cons v0 vs =>
          change z ∈
            scoreEntry L q (p0, v0) ::
              List.zipWith
                (fun (x : Int) (m : Nat) => x - (L : Int) * (m : Int))
                vs (distances q ps) at h
          rw [List.mem_cons] at h
          rcases h with hhead | htail
          · refine ⟨p0, v0, ?_, hhead⟩
            change (p0, v0) ∈ (p0, v0) :: List.zip ps vs
            rw [List.mem_cons]
            exact Or.inl rfl
          · obtain ⟨p, v, hmem, hz⟩ := ih vs htail
            refine ⟨p, v, ?_, hz⟩
            change (p, v) ∈ (p0, v0) :: List.zip ps vs
            rw [List.mem_cons]
            exact Or.inr hmem

theorem zipWith_distances_ne_nil {d : Nat} (q : Point d) (L : Nat)
    (points : List (Point d)) (vals : List Int)
    (hne : points ≠ [])
    (hlen : vals.length = points.length) :
    List.zipWith
      (fun (x : Int) (m : Nat) => x - (L : Int) * (m : Int))
      vals (distances q points) ≠ [] := by
  cases points with
  | nil => exact absurd rfl hne
  | cons p ps =>
      cases vals with
      | nil =>
          exfalso
          simp only [List.length_nil, List.length_cons] at hlen
          omega
      | cons v vs =>
          intro hnil
          change ((v - (L : Int) * (Point.dist q p : Int)) ::
            List.zipWith
              (fun (x : Int) (m : Nat) => x - (L : Int) * (m : Int))
              vs (distances q ps)) = [] at hnil
          cases hnil

theorem natAbs_le_iff_int {z : Int} {n : Nat} :
    Int.natAbs z ≤ n ↔ -(n : Int) ≤ z ∧ z ≤ (n : Int) := by
  constructor
  · intro h
    have hcast : (Int.natAbs z : Int) ≤ (n : Int) := Int.ofNat_le.mpr h
    by_cases hz : 0 ≤ z
    · rw [Int.ofNat_natAbs_of_nonneg hz] at hcast
      constructor <;> omega
    · have hneg : z ≤ 0 := by omega
      rw [Int.ofNat_natAbs_of_nonpos hneg] at hcast
      constructor <;> omega
  · intro h
    apply Int.ofNat_le.mp
    by_cases hz : 0 ≤ z
    · rw [Int.ofNat_natAbs_of_nonneg hz]
      exact h.2
    · have hneg : z ≤ 0 := by omega
      rw [Int.ofNat_natAbs_of_nonpos hneg]
      omega

theorem int_le_of_natAbs_le {z : Int} {n : Nat}
    (h : Int.natAbs z ≤ n) : z ≤ (n : Int) :=
  (natAbs_le_iff_int.mp h).2

theorem int_mul_le_of_nat_le {L a b : Nat} (h : a ≤ b) :
    (L : Int) * (a : Int) ≤ (L : Int) * (b : Int) := by
  have h1 : L * a ≤ L * b := Nat.mul_le_mul_left L h
  have h2 : ((L * a : Nat) : Int) ≤ ((L * b : Nat) : Int) :=
    Int.ofNat_le.mpr h1
  simpa [Int.natCast_mul] using h2

theorem int_mul_le_add_of_le {L a b c : Nat} (h : a ≤ b + c) :
    (L : Int) * (a : Int) ≤
      (L : Int) * (b : Int) + (L : Int) * (c : Int) := by
  have h1 : L * a ≤ L * (b + c) := Nat.mul_le_mul_left L h
  rw [Nat.mul_add] at h1
  have h2 : ((L * a : Nat) : Int) ≤
      ((L * b + L * c : Nat) : Int) :=
    Int.ofNat_le.mpr h1
  simpa [Int.natCast_add, Int.natCast_mul] using h2

theorem columnReadout_at_sample {d : Nat} (L : Nat)
    (points : List (Point d)) (vals : List Int)
    (hlip : EntryLipschitz points vals L)
    {p : Point d} {v : Int}
    (hpv : (p, v) ∈ List.zip points vals) :
    columnReadout L vals (distances p points) = v := by
  let S := List.zipWith
    (fun (x : Int) (m : Nat) => x - (L : Int) * (m : Int))
    vals (distances p points)
  have hscoreMem : v ∈ S := by
    have hmem := score_mem_zipWith_of_mem_zip p L points vals hpv
    have hval : scoreEntry L p (p, v) = v := by
      show v - (L : Int) * (Point.dist p p : Int) = v
      rw [Point.dist_self p]
      simp
    rw [← hval]
    exact hmem
  have hall : ∀ z ∈ S, z ≤ v := by
    intro z hz
    obtain ⟨q, w, hqw, hzEq⟩ :=
      mem_zip_of_score_mem_zipWith p L points vals hz
    have hbound := hlip hqw hpv
    have hdiff : w - v ≤ (L : Int) * (Point.dist q p : Int) := by
      have h := int_le_of_natAbs_le hbound
      simpa [Int.natCast_mul] using h
    have hdist : Point.dist p q = Point.dist q p := Point.dist_comm p q
    rw [hzEq]
    show w - (L : Int) * (Point.dist p q : Int) ≤ v
    rw [hdist]
    omega
  unfold columnReadout
  change maxList S = v
  exact maxList_eq_of_all_le_and_mem hscoreMem hall

theorem columnReadout_shift_le {d : Nat} (L : Nat)
    (points : List (Point d)) (vals : List Int)
    (hne : points ≠ [])
    (hlen : vals.length = points.length)
    (x y : Point d) :
    columnReadout L vals (distances x points) ≤
      columnReadout L vals (distances y points) +
        (L : Int) * (Point.dist x y : Int) := by
  let SX := List.zipWith
    (fun (v : Int) (m : Nat) => v - (L : Int) * (m : Int))
    vals (distances x points)
  let SY := List.zipWith
    (fun (v : Int) (m : Nat) => v - (L : Int) * (m : Int))
    vals (distances y points)
  have hSXne : SX ≠ [] :=
    zipWith_distances_ne_nil x L points vals hne hlen
  have hall : ∀ z ∈ SX,
      z ≤ maxList SY + (L : Int) * (Point.dist x y : Int) := by
    intro z hz
    obtain ⟨p, v, hpv, hzEq⟩ :=
      mem_zip_of_score_mem_zipWith x L points vals hz
    have hmemY : scoreEntry L y (p, v) ∈ SY :=
      score_mem_zipWith_of_mem_zip y L points vals hpv
    have hterm : scoreEntry L y (p, v) ≤ maxList SY :=
      maxList_ge_of_mem hmemY
    have hterm' :
        v - (L : Int) * (Point.dist y p : Int) ≤ maxList SY := by
      simpa [scoreEntry] using hterm
    have htri' :
        Point.dist y p ≤ Point.dist x p + Point.dist x y := by
      have h := Point.dist_triangle y x p
      rw [Point.dist_comm y x] at h
      rw [Nat.add_comm (Point.dist x y) (Point.dist x p)] at h
      exact h
    have hprod :
        (L : Int) * (Point.dist y p : Int) ≤
          (L : Int) * (Point.dist x p : Int) +
            (L : Int) * (Point.dist x y : Int) :=
      int_mul_le_add_of_le (L := L) (a := Point.dist y p)
        (b := Point.dist x p) (c := Point.dist x y) htri'
    rw [hzEq]
    show v - (L : Int) * (Point.dist x p : Int) ≤
      maxList SY + (L : Int) * (Point.dist x y : Int)
    omega
  unfold columnReadout
  change maxList SX ≤ maxList SY + (L : Int) * (Point.dist x y : Int)
  exact maxList_le_of_all_le hSXne hall

theorem columnReadout_lipschitz {d : Nat} (L : Nat)
    (points : List (Point d)) (vals : List Int)
    (hne : points ≠ [])
    (hlen : vals.length = points.length)
    (x y : Point d) :
    Int.natAbs (columnReadout L vals (distances x points) -
      columnReadout L vals (distances y points)) ≤
        L * Point.dist x y := by
  let gx := columnReadout L vals (distances x points)
  let gy := columnReadout L vals (distances y points)
  change Int.natAbs (gx - gy) ≤ L * Point.dist x y
  have hxy : gx ≤ gy + (L : Int) * (Point.dist x y : Int) :=
    columnReadout_shift_le L points vals hne hlen x y
  have hyx : gy ≤ gx + (L : Int) * (Point.dist y x : Int) :=
    columnReadout_shift_le L points vals hne hlen y x
  rw [Point.dist_comm y x] at hyx
  have hcast : ((L * Point.dist x y : Nat) : Int) =
      (L : Int) * (Point.dist x y : Int) := by
    rw [Int.natCast_mul]
  have hxyCast : gx ≤ gy + ((L * Point.dist x y : Nat) : Int) := by
    rw [hcast]
    exact hxy
  have hyxCast : gy ≤ gx + ((L * Point.dist x y : Nat) : Int) := by
    rw [hcast]
    exact hyx
  have h1 : gx - gy ≤ ((L * Point.dist x y : Nat) : Int) := by
    omega
  have h2 : -(((L * Point.dist x y : Nat) : Int)) ≤ gx - gy := by
    omega
  exact natAbs_le_iff_int.mpr ⟨h2, h1⟩

/-! ### Sample table, output table, shared readout and cost -/

structure OutputColumn where
  L : Nat
  values : List Int

structure SampleTable (d : Nat) where
  points : List (Point d)
  positiveDim : 0 < d
  nonempty : points ≠ []

structure OutputTable where
  columns : List OutputColumn

structure Table (d : Nat) where
  samples : SampleTable d
  outputs : OutputTable

def WellAligned {d : Nat} (t : Table d) : Prop :=
  ∀ c ∈ t.outputs.columns, c.values.length = t.samples.points.length

def ColumnLipschitz {d : Nat} (t : Table d) (c : OutputColumn) : Prop :=
  EntryLipschitz t.samples.points c.values c.L

def AllColumnsLipschitz {d : Nat} (t : Table d) : Prop :=
  ∀ c ∈ t.outputs.columns, ColumnLipschitz t c

def Table.sharedDistances {d : Nat} (t : Table d) (q : Point d) : List Nat :=
  distances q t.samples.points

def Table.readoutColumn {d : Nat} (t : Table d)
    (c : OutputColumn) (q : Point d) : Int :=
  columnReadout c.L c.values (t.sharedDistances q)

def Table.readout {d : Nat} (t : Table d) (q : Point d) : List Int :=
  let ds := t.sharedDistances q
  t.outputs.columns.map (fun c => columnReadout c.L c.values ds)

theorem readout_length {d : Nat} (t : Table d) (q : Point d) :
    (t.readout q).length = t.outputs.columns.length := by
  simp [Table.readout]

theorem readoutColumn_mem_readout {d : Nat} (t : Table d)
    (c : OutputColumn) (hc : c ∈ t.outputs.columns) (q : Point d) :
    t.readoutColumn c q ∈ t.readout q := by
  unfold Table.readout Table.readoutColumn Table.sharedDistances
  dsimp only
  rw [List.mem_map]
  exact ⟨c, hc, rfl⟩

theorem readout_exact {d : Nat} (t : Table d) (c : OutputColumn)
    (hc : c ∈ t.outputs.columns) (hlip : ColumnLipschitz t c)
    {p : Point d} {v : Int}
    (hpv : (p, v) ∈ List.zip t.samples.points c.values) :
    t.readoutColumn c p = v ∧ v ∈ t.readout p := by
  have hcol : t.readoutColumn c p = v := by
    unfold Table.readoutColumn Table.sharedDistances
    exact columnReadout_at_sample c.L t.samples.points c.values hlip hpv
  refine ⟨hcol, ?_⟩
  have hmem : t.readoutColumn c p ∈ t.readout p :=
    readoutColumn_mem_readout t c hc p
  rwa [hcol] at hmem

theorem readout_lipschitz {d : Nat} (t : Table d)
    (halign : WellAligned t) (c : OutputColumn)
    (hc : c ∈ t.outputs.columns) (x y : Point d) :
    Int.natAbs (t.readoutColumn c x - t.readoutColumn c y) ≤
      c.L * Point.dist x y := by
  unfold Table.readoutColumn Table.sharedDistances
  exact columnReadout_lipschitz c.L t.samples.points c.values
    t.samples.nonempty (halign c hc) x y

/-! ### Target-column sandwich theorem -/

def MatchesOnSamples {d : Nat} (points : List (Point d))
    (vals : List Int) (f : Point d → Int) : Prop :=
  ∀ {p : Point d} {v : Int},
    (p, v) ∈ List.zip points vals → f p = v

def GlobalLipschitz {d : Nat} (L : Nat) (f : Point d → Int) : Prop :=
  ∀ x y : Point d, Int.natAbs (f x - f y) ≤ L * Point.dist x y

def WithinRadius {d : Nat} (points : List (Point d)) (r : Nat) : Prop :=
  ∀ q : Point d, ∃ p ∈ points, Point.dist q p ≤ r

theorem exists_zip_of_mem_left {α β : Type}
    {xs : List α} {ys : List β} {x : α}
    (hlen : xs.length = ys.length) (hx : x ∈ xs) :
    ∃ y : β, (x, y) ∈ List.zip xs ys := by
  induction xs generalizing ys with
  | nil => cases hx
  | cons a as ih =>
      cases ys with
      | nil =>
          exfalso
          simp only [List.length_cons, List.length_nil] at hlen
          omega
      | cons b bs =>
          have hlen' : as.length = bs.length := by
            simp only [List.length_cons] at hlen
            omega
          rw [List.mem_cons] at hx
          rcases hx with hxa | hmem
          · refine ⟨b, ?_⟩
            change (x, b) ∈ (a, b) :: List.zip as bs
            rw [List.mem_cons]
            left
            rw [hxa]
          · obtain ⟨y, hy⟩ := ih hlen' hmem
            refine ⟨y, ?_⟩
            change (x, y) ∈ (a, b) :: List.zip as bs
            rw [List.mem_cons]
            exact Or.inr hy

theorem readout_target_sandwich {d : Nat} (points : List (Point d))
    (vals : List Int) (L r : Nat)
    (hne : points ≠ [])
    (hlen : vals.length = points.length)
    (f : Point d → Int)
    (hmatch : MatchesOnSamples points vals f)
    (hlipf : GlobalLipschitz L f)
    (hclose : WithinRadius points r)
    (q : Point d) :
    columnReadout L vals (distances q points) ≤ f q ∧
      f q - columnReadout L vals (distances q points) ≤
        2 * ((L : Int) * (r : Int)) := by
  let S := List.zipWith
    (fun (v : Int) (m : Nat) => v - (L : Int) * (m : Int))
    vals (distances q points)
  let R := maxList S
  have hSne : S ≠ [] :=
    zipWith_distances_ne_nil q L points vals hne hlen
  have hupper : R ≤ f q := by
    change maxList S ≤ f q
    apply maxList_le_of_all_le hSne
    intro z hz
    obtain ⟨p, v, hpv, hzEq⟩ :=
      mem_zip_of_score_mem_zipWith q L points vals hz
    have hdiffNat := hlipf p q
    have hdiff : f p - f q ≤ (L : Int) * (Point.dist p q : Int) := by
      have h := int_le_of_natAbs_le hdiffNat
      simpa [Int.natCast_mul] using h
    have hdist : Point.dist q p = Point.dist p q := Point.dist_comm q p
    have hv : v = f p := (hmatch hpv).symm
    rw [hzEq]
    show v - (L : Int) * (Point.dist q p : Int) ≤ f q
    rw [hdist, hv]
    omega
  constructor
  · unfold columnReadout
    exact hupper
  · obtain ⟨p, hp_mem, hp_dist⟩ := hclose q
    obtain ⟨v, hpv⟩ :=
      exists_zip_of_mem_left (xs := points) (ys := vals) (x := p)
        hlen.symm hp_mem
    have hscoreMem : scoreEntry L q (p, v) ∈ S :=
      score_mem_zipWith_of_mem_zip q L points vals hpv
    have hscoreLe : scoreEntry L q (p, v) ≤ R :=
      maxList_ge_of_mem hscoreMem
    have hdiffNat := hlipf q p
    have hdiff : f q - f p ≤ (L : Int) * (Point.dist q p : Int) := by
      have h := int_le_of_natAbs_le hdiffNat
      simpa [Int.natCast_mul] using h
    have hmul :
        (L : Int) * (Point.dist q p : Int) ≤ (L : Int) * (r : Int) :=
      int_mul_le_of_nat_le (L := L) hp_dist
    have hv : v = f p := (hmatch hpv).symm
    have hscoreLe' :
        v - (L : Int) * (Point.dist q p : Int) ≤ R := by
      simpa [scoreEntry] using hscoreLe
    have hgap : f q - R ≤ 2 * ((L : Int) * (r : Int)) := by
      rw [hv] at hscoreLe'
      omega
    unfold columnReadout
    exact hgap

theorem readout_target_sandwich_table {d : Nat} (t : Table d)
    (c : OutputColumn) (hc : c ∈ t.outputs.columns)
    (halign : WellAligned t) (r : Nat)
    (f : Point d → Int)
    (hmatch : MatchesOnSamples t.samples.points c.values f)
    (hlipf : GlobalLipschitz c.L f)
    (hclose : WithinRadius t.samples.points r) (q : Point d) :
    t.readoutColumn c q ≤ f q ∧
      f q - t.readoutColumn c q ≤ 2 * ((c.L : Int) * (r : Int)) := by
  unfold Table.readoutColumn Table.sharedDistances
  exact readout_target_sandwich t.samples.points c.values c.L r
    t.samples.nonempty (halign c hc) f hmatch hlipf hclose q

/-! ### Per-query operation cost -/

def distanceWork {d : Nat} (t : Table d) : Nat :=
  t.samples.points.length * d

def columnWork {d : Nat} (t : Table d) : Nat :=
  t.samples.points.length * t.outputs.columns.length

def perQueryOps {d : Nat} (t : Table d) : Nat :=
  distanceWork t + columnWork t

theorem perQueryOps_eq {d : Nat} (t : Table d) :
    perQueryOps t =
      t.samples.points.length * (d + t.outputs.columns.length) := by
  unfold perQueryOps distanceWork columnWork
  exact (Nat.mul_add t.samples.points.length d
    t.outputs.columns.length).symm

/-! ### Rejecting the same point with different values -/

def conflictWith {d : Nat} (p : Point d) (v : Int) :
    List (Point d × Int) → Bool
  | [] => false
  | (q, w) :: rest =>
      if q.coords = p.coords then
        if w = v then conflictWith p v rest else true
      else conflictWith p v rest

theorem conflictWith_false_iff {d : Nat} (p : Point d) (v : Int)
    (es : List (Point d × Int)) :
    conflictWith p v es = false ↔
      ∀ e ∈ es, e.1.coords = p.coords → e.2 = v := by
  induction es with
  | nil => simp [conflictWith]
  | cons e rest ih =>
      rcases e with ⟨q, w⟩
      by_cases hc : q.coords = p.coords
      · by_cases hw : w = v
        · have hcf :
              conflictWith p v ((q, w) :: rest) =
                conflictWith p v rest := by
            simp [conflictWith, hc, hw]
          rw [hcf, ih]
          constructor
          · intro hrest e' he' hcoord
            rcases e' with ⟨q', w'⟩
            rw [List.mem_cons] at he'
            rcases he' with heq | hmem
            · cases heq
              exact hw
            · exact hrest (q', w') hmem hcoord
          · intro hall e' he' hcoord
            exact hall e' (by
              rw [List.mem_cons]
              exact Or.inr he') hcoord
        · have hcf :
              conflictWith p v ((q, w) :: rest) = true := by
            simp [conflictWith, hc, hw]
          rw [hcf]
          constructor
          · intro hfalse
            cases hfalse
          · intro hall
            have hv : w = v := hall (q, w) (by simp) hc
            exact absurd hv hw
      · have hcf :
            conflictWith p v ((q, w) :: rest) =
              conflictWith p v rest := by
          simp [conflictWith, hc]
        rw [hcf, ih]
        constructor
        · intro hrest e' he' hcoord
          rcases e' with ⟨q', w'⟩
          rw [List.mem_cons] at he'
          rcases he' with heq | hmem
          · cases heq
            exact absurd hcoord hc
          · exact hrest (q', w') hmem hcoord
        · intro hall e' he' hcoord
          exact hall e' (by
            rw [List.mem_cons]
            exact Or.inr he') hcoord

def checkEntries {d : Nat} : List (Point d × Int) → Bool
  | [] => true
  | (p, v) :: rest =>
      (!conflictWith p v rest) && checkEntries rest

theorem checkEntries_sound {d : Nat} (es : List (Point d × Int))
    (h : checkEntries es = true) :
    ∀ e ∈ es, ∀ f ∈ es,
      e.1.coords = f.1.coords → e.2 = f.2 := by
  induction es with
  | nil => simp
  | cons e rest ih =>
      rcases e with ⟨p, v⟩
      have hnconf : conflictWith p v rest = false := by
        cases hc : conflictWith p v rest with
        | false => rfl
        | true =>
            have hfalse : checkEntries ((p, v) :: rest) = false := by
              simp [checkEntries, hc]
            rw [hfalse] at h
            cases h
      have hrest : checkEntries rest = true := by
        cases hr : checkEntries rest with
        | true => rfl
        | false =>
            have hfalse : checkEntries ((p, v) :: rest) = false := by
              simp [checkEntries, hnconf, hr]
            rw [hfalse] at h
            cases h
      have hproper :
          ∀ e ∈ rest, e.1.coords = p.coords → e.2 = v :=
        (conflictWith_false_iff p v rest).mp hnconf
      intro e he f hf hsame
      rcases e with ⟨p1, v1⟩
      rcases f with ⟨p2, v2⟩
      rw [List.mem_cons] at he hf
      rcases he with heq | he_rest
      · cases heq
        rcases hf with hf_eq | hf_rest
        · cases hf_eq
          rfl
        · have hv2 : v2 = v :=
            hproper (p2, v2) hf_rest hsame.symm
          exact hv2.symm
      · rcases hf with hf_eq | hf_rest
        · cases hf_eq
          exact hproper (p1, v1) he_rest hsame
        · exact ih hrest (p1, v1) he_rest (p2, v2) hf_rest hsame

theorem checkEntries_rejects_conflict {d : Nat}
    (es : List (Point d × Int))
    {p q : Point d} {a b : Int}
    (ha : (p, a) ∈ es) (hb : (q, b) ∈ es)
    (hsame : p.coords = q.coords) (hne : a ≠ b) :
    checkEntries es = false := by
  cases h : checkEntries es with
  | false => rfl
  | true =>
      have hsound := checkEntries_sound es h
      have hab : a = b := hsound (p, a) ha (q, b) hb hsame
      exact absurd hab hne

def checkColumn {d : Nat} (points : List (Point d))
    (vals : List Int) : Bool :=
  checkEntries (List.zip points vals)

theorem checkColumn_sound {d : Nat} (points : List (Point d))
    (vals : List Int) (h : checkColumn points vals = true) :
    ∀ {p q : Point d} {a b : Int},
      (p, a) ∈ List.zip points vals →
      (q, b) ∈ List.zip points vals →
      p.coords = q.coords → a = b := by
  intro p q a b ha hb hsame
  exact checkEntries_sound (List.zip points vals) h
    (p, a) ha (q, b) hb hsame

theorem checkColumn_rejects_conflict {d : Nat}
    (points : List (Point d)) (vals : List Int)
    {p q : Point d} {a b : Int}
    (ha : (p, a) ∈ List.zip points vals)
    (hb : (q, b) ∈ List.zip points vals)
    (hsame : p.coords = q.coords) (hne : a ≠ b) :
    checkColumn points vals = false :=
  checkEntries_rejects_conflict (List.zip points vals)
    ha hb hsame hne

end SharedTent
