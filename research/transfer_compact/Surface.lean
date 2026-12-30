import Binary

namespace Surface
open LegalAnonymizer.Spec.DistillationBound

-- Positions are grid indices. Every index in the search trace represents
-- the two external calls at j and j+1, never an activation or derivative.
def seek (p : Nat → Bool) : Nat → Nat → Nat → Nat × List Nat
  | 0, l, _ => (l, [])
  | k+1, l, h =>
    if l < h then
      let m := (l+h)/2
      let u := if p m then seek p k l m else seek p k (m+1) h
      (u.1,m :: u.2)
    else (l, [])

theorem binarySearch (p : Nat → Bool) (k l h b : Nat)
    (size : h-l < 2^k) (lo : l ≤ b) (hi : b ≤ h)
    (cut : ∀ i, l ≤ i → i < h → (p i = true ↔ b ≤ i)) :
    (seek p k l h).1 = b := by
  induction k generalizing l h with
  | zero =>
    simp only [Nat.pow_zero] at size
    rw [seek]
    exact show l = b by omega
  | succ k ih =>
    rw [Nat.pow_succ] at size
    by_cases lt : l < h
    · simp only [seek,if_pos lt]
      have m := cut ((l+h)/2) (by omega) (by omega)
      by_cases yes : p ((l+h)/2) = true
      · rw [if_pos yes]
        exact ih l ((l+h)/2) (by omega) lo (m.mp yes)
          (fun i a u => cut i a (by omega))
      · rw [if_neg yes]
        have notLeft : ¬ b ≤ (l+h)/2 := fun e => yes (m.mpr e)
        exact ih ((l+h)/2+1) h (by omega) (by omega) hi
          (fun i a u => cut i (by omega) u)
    · simp only [seek,if_neg lt]
      omega

theorem searchCost (p : Nat → Bool) (k l h : Nat) (ok : l ≤ h) :
    l ≤ (seek p k l h).1 ∧ (seek p k l h).1 ≤ h ∧
    (seek p k l h).2.length ≤ k ∧
    ∀ i, i ∈ (seek p k l h).2 → l ≤ i ∧ i < h := by
  induction k generalizing l h with
  | zero => simp [seek,ok]
  | succ k ih =>
    by_cases lt : l < h
    · by_cases yes : p ((l+h)/2) = true
      · have o := ih l ((l+h)/2) (by omega)
        simp only [seek,if_pos lt,if_pos yes,List.length_cons,List.mem_cons]
        refine ⟨o.1,by omega,by omega,?_⟩
        intro i mem
        rcases mem with e | e
        · omega
        · have u := o.2.2.2 i e
          omega
      · have o := ih ((l+h)/2+1) h (by omega)
        simp only [seek,if_pos lt,if_neg yes,List.length_cons,List.mem_cons]
        refine ⟨by omega,o.2.1,by omega,?_⟩
        intro i mem
        rcases mem with e | e
        · omega
        · have u := o.2.2.2 i e
          omega
    · simp [seek,lt,ok]

variable {I : Type}

structure Setup (I : Type) where
  n : Nat
  depth : Nat
  fuel : Nat
  noise : Int
  marker : I
  heads : List I
  width : Nat
  peak : Int
  probeFee : Nat
  sample : Nat → I → Int

def slope (f : Nat → I → Int) (i : I) (a : Nat) := f (a+1) i - f a i

def change (c : Setup I) (a : Nat) : Nat → Bool :=
  let low := slope c.sample c.marker a + 4*c.noise
  fun j => decide (low < slope c.sample c.marker j)

def nextCut (c : Setup I) (a : Nat) := seek (change c a) c.depth (a+1) c.n

-- The first component is a sorted list of right endpoints. No true
-- endpoint, jump magnitude or internal model parameter is passed in.
def sweep (c : Setup I) : Nat → Nat → List Nat × List Nat
  | 0, _ => ([],[])
  | k+1, a =>
    if a < c.n then
      let b := nextCut c a
      let rest := sweep c k b.1
      (b.1 :: rest.1,a :: (b.2 ++ rest.2))
    else ([],[])

theorem traceBound (c : Setup I) (k a : Nat) :
    (sweep c k a).1.length ≤ k ∧
    (sweep c k a).2.length ≤ k*(c.depth+1) ∧
    (∀ i, i ∈ (sweep c k a).1 → a < i ∧ i ≤ c.n) ∧
    ∀ i, i ∈ (sweep c k a).2 → a ≤ i ∧ i < c.n := by
  induction k generalizing a with
  | zero => simp [sweep]
  | succ k ih =>
    by_cases lt : a < c.n
    · have h : a+1 ≤ (nextCut c a).1 ∧ (nextCut c a).1 ≤ c.n ∧
          (nextCut c a).2.length ≤ c.depth ∧
          ∀ i, i ∈ (nextCut c a).2 → a+1 ≤ i ∧ i < c.n :=
        searchCost (change c a) c.depth (a+1) c.n lt
      have o := ih (nextCut c a).1
      simp only [sweep,if_pos lt,List.length_cons,List.length_append,
        List.mem_cons,List.mem_append,Nat.succ_mul]
      refine ⟨by omega,by omega,?_,?_⟩
      · intro i mem
        rcases mem with e | e
        · omega
        · have u := o.2.2.1 i e
          omega
      · intro i mem
        rcases mem with e | e | e
        · omega
        · have u := h.2.2.2 i e
          omega
        · have u := o.2.2.2 i e
          omega
    · simp [sweep,lt]

def Noise (c : Setup I) (f : Nat → I → Int) :=
  ∀ j, j ≤ c.n → ∀ i, iabs (f j i - c.sample j i) ≤ c.noise

-- Every coordinate has constant forward differences on one patch.
-- Only the marker's jumps must be positive and larger than 8*noise.
structure Patch (c : Setup I) (f : Nat → I → Int) (a b : Nat) : Prop where
  ordered : a < b
  inside : b ≤ c.n
  flat : ∀ j, a ≤ j → j < b → ∀ i, slope f i j = slope f i a
  gap : ∀ j, b ≤ j → j < c.n → slope f c.marker a + 8*c.noise < slope f c.marker j

def Cover (c : Setup I) (f : Nat → I → Int) : Nat → List Nat → Prop
  | a, [] => a = c.n
  | a, b :: bs => Patch c f a b ∧ Cover c f b bs

private theorem slopeNoise (c : Setup I) (f : Nat → I → Int) (near : Noise c f)
    (i : I) (j : Nat) (h : j < c.n) :
    iabs (slope f i j - slope c.sample i j) ≤ 2*c.noise := by
  have l := (iabs_le_iff _ _).mp (near j (by omega) i)
  have r := (iabs_le_iff _ _).mp (near (j+1) h i)
  unfold slope
  apply (iabs_le_iff _ _).mpr
  omega

theorem cutFound (c : Setup I) (f : Nat → I → Int) (near : Noise c f)
    (sz : c.n ≤ 2^c.depth) (a b : Nat) (h : Patch c f a b) :
    (nextCut c a).1 = b := by
  have ord := h.ordered
  have hi := h.inside
  apply binarySearch (change c a) c.depth (a+1) c.n b (by omega) ord hi
  intro j l u
  simp only [change,decide_eq_true_eq]
  have e := (iabs_le_iff _ _).mp (slopeNoise c f near c.marker a (by omega))
  have g := (iabs_le_iff _ _).mp (slopeNoise c f near c.marker j u)
  by_cases right : b ≤ j
  · have s := h.gap j right u
    omega
  · have s := h.flat j (by omega) (by omega) c.marker
    omega

theorem knots (c : Setup I) (f : Nat → I → Int) (near : Noise c f)
    (sz : c.n ≤ 2^c.depth) (a k : Nat) (bs : List Nat)
    (ok : Cover c f a bs) (len : bs.length ≤ k) :
    (sweep c k a).1 = bs := by
  induction bs generalizing a k with
  | nil =>
    rw [Cover] at ok
    subst a
    cases k <;> simp [sweep]
  | cons b bs ih =>
    rw [Cover] at ok
    obtain ⟨h,rest⟩ := ok
    have ord := h.ordered
    have hi := h.inside
    cases k with
    | zero => simp at len
    | succ k =>
      rw [List.length_cons] at len
      have active : a < c.n := by omega
      simp only [sweep,if_pos active,cutFound c f near sz a b h,ih b k rest (by omega)]


structure Auth (c : Setup I) (f : Nat → I → Int) : Prop where
  near : Noise c f
  enough : c.n ≤ 2^c.depth
  shape : ∃ bs : List Nat, bs.length ≤ c.fuel ∧ Cover c f 0 bs
  heads : ∀ i, i ∈ c.heads
  address : (c.n:Int) < 2^c.width
  peakPos : 0 ≤ c.peak
  threshold : 0 ≤ c.noise ∧ c.noise < 2^c.width
  counters : c.fuel + c.depth + c.heads.length < 2^c.width
  amplitude : c.peak < 2^c.width
  product : (c.n:Int)*c.peak < 2^c.width
  range : ∀ j, j ≤ c.n → ∀ i, iabs (c.sample j i) ≤ c.peak

private theorem rise (c : Setup I) (f : Nat → I → Int) (a b : Nat)
    (p : Patch c f a b) (i : I) (t : Nat) (l : a ≤ t) (r : t ≤ b) :
    f t i = f a i + ((t:Int)-a)*slope f i a := by
  induction t with
  | zero =>
    have e : a = 0 := by omega
    subst a
    simp
  | succ t ih =>
    by_cases atLeft : a ≤ t
    · have e := p.flat t atLeft r i
      change f (t+1) i - f t i = slope f i a at e
      have u := ih atLeft (by omega)
      rw [show ((t+1:Nat):Int)-a = ((t:Int)-a)+1 by omega,Int.add_mul,Int.one_mul]
      omega
    · have e : a = t+1 := by omega
      subst a
      simp

def chord (w a b : Nat) (x y : Int) (t : Nat) : Int :=
  Binary.nearest w ((b:Int)-a)
    (Binary.mul w ((b:Int)-t) x + Binary.mul w ((t:Int)-a) y)

private theorem rounded (w : Nat) (d x e z : Int)
    (hd : 0 < d ∧ d < 2^w) (hx : -(2^w:Int) < x ∧ x < 2^w)
    (lo : d*(z-e) ≤ x) (hi : x ≤ d*(z+e)) :
    iabs (z - Binary.nearest w d x) ≤ e := by
  have q := Binary.centered w d x hd hx
  apply (iabs_le_iff _ _).mpr
  by_cases high : z+e < Binary.nearest w d x
  · have m := Int.mul_le_mul_of_nonneg_left
      (show z+e+1 ≤ Binary.nearest w d x by omega) (show 0 ≤ d by omega)
    rw [Int.mul_add,Int.mul_one] at m
    omega
  by_cases low : Binary.nearest w d x < z-e
  · have m := Int.mul_le_mul_of_nonneg_left
      (show Binary.nearest w d x+1 ≤ z-e by omega) (show 0 ≤ d by omega)
    rw [Int.mul_add,Int.mul_one] at m
    omega
  omega

private theorem blend (l r x y z k : Int) (ok : l*x+r*y = (l+r)*z)
    (left : 0 ≤ l) (right : 0 ≤ r) (u v : Int)
    (a : iabs (x-u) ≤ k) (b : iabs (y-v) ≤ k) :
    (l+r)*(z-k) ≤ l*u+r*v ∧ l*u+r*v ≤ (l+r)*(z+k) := by
  have m := (iabs_le_iff _ _).mp a
  have n := (iabs_le_iff _ _).mp b
  have l1 := Int.mul_le_mul_of_nonneg_left (show x-k ≤ u by omega) left
  have l2 := Int.mul_le_mul_of_nonneg_left (show u ≤ x+k by omega) left
  have r1 := Int.mul_le_mul_of_nonneg_left (show y-k ≤ v by omega) right
  have r2 := Int.mul_le_mul_of_nonneg_left (show v ≤ y+k by omega) right
  rw [Int.mul_sub] at l1 r1
  rw [Int.mul_add] at l2 r2
  rw [Int.mul_sub,Int.mul_add,Int.add_mul l r k]
  omega

theorem interpolate (c : Setup I) (f : Nat → I → Int) (ok : Auth c f)
    (a b : Nat) (p : Patch c f a b) (i : I) (t : Nat) (lt : a ≤ t) (rt : t ≤ b) :
    iabs (f t i - chord c.width a b (c.sample a i) (c.sample b i) t) ≤ c.noise := by
  have step := p.ordered
  have endB := p.inside
  let l := (b:Int)-t
  let r := (t:Int)-a
  have ln : 0 ≤ l := by unfold l; omega
  have rn : 0 ≤ r := by unfold r; omega
  have d : (b:Int)-a = l+r := by unfold l r; omega
  have mon : l+r ≤ (c.n:Int) := by omega
  have eq : l*f a i+r*f b i = (l+r)*f t i := by
    rw [rise c f a b p i b (by omega) (by omega),rise c f a b p i t lt rt]
    rw [d]
    change l*f a i+r*(f a i+(l+r)*slope f i a) =
      (l+r)*(f a i+r*slope f i a)
    grind
  have fit := blend l r (f a i) (f b i) (f t i) c.noise eq ln rn
    (c.sample a i) (c.sample b i) (ok.near a (by omega) i) (ok.near b endB i)
  have m := ok.range a (by omega) i
  have n := ok.range b endB i
  have small := blend l r 0 0 0 c.peak (by simp) ln rn
    (c.sample a i) (c.sample b i)
    (by rw [iabs_sub_comm,Int.sub_zero]; exact m) (by rw [iabs_sub_comm,Int.sub_zero]; exact n)
  simp only [Int.zero_sub,Int.mul_neg,Int.zero_add] at small
  have cap := Int.mul_le_mul_of_nonneg_right mon ok.peakPos
  have amp := ok.amplitude
  have rangeBound := ok.product
  have addr := ok.address
  have ma := (iabs_le_iff _ _).mp m
  have mb := (iabs_le_iff _ _).mp n
  unfold chord
  rw [d,Binary.mul_eq c.width l _ (by omega) (by omega),
    Binary.mul_eq c.width r _ (by omega) (by omega)]
  exact rounded _ _ _ _ _ (by omega) (by omega) fit.1 fit.2

structure Model where
  width : Nat
  origin : Int
  sent : List (Nat × Int)

def curve (w : Nat) : Nat → Int → List (Nat × Int) → Nat → Int
  | _, x, [], _ => x
  | a, x, (b,y) :: rest, t =>
    if t ≤ b then chord w a b x y t else curve w b y rest t

def eval (m : Model) (t : Nat) := curve m.width 0 m.origin m.sent t

def store (c : Setup I) (bs : List Nat) (i : I) : Model :=
  ⟨c.width,c.sample 0 i,bs.map (fun b => (b,c.sample b i))⟩

def extract (c : Setup I) (i : I) := store c (sweep c c.fuel 0).1 i

-- One shared search. Materialize a separate closed list for each head.
def book (c : Setup I) :=
  let bs := (sweep c c.fuel 0).1
  c.heads.map (fun i => (i,store c bs i))

private theorem entire (c : Setup I) (f : Nat → I → Int) (ok : Auth c f)
    (i : I) (a t : Nat) (bs : List Nat) (h : Cover c f a bs)
    (l : a ≤ t) (r : t ≤ c.n) :
    iabs (f t i - curve c.width a (c.sample a i)
      (bs.map (fun b => (b,c.sample b i))) t) ≤ c.noise := by
  induction bs generalizing a with
  | nil =>
    rw [Cover] at h
    have e : t = a := by omega
    subst t
    exact ok.near a r i
  | cons b bs ih =>
    rw [Cover] at h
    have u := h.1.ordered
    simp only [List.map_cons,curve]
    split
    · exact interpolate c f ok a b h.1 i t l (by omega)
    · exact ih b h.2 (by omega)

theorem accuracy (c : Setup I) (f : Nat → I → Int) (ok : Auth c f)
    (t : Nat) (ht : t ≤ c.n) (i : I) :
    iabs (f t i - eval (extract c i) t) ≤ c.noise := by
  obtain ⟨bs,len,okBs⟩ := ok.shape
  unfold extract
  rw [knots c f ok.near ok.enough 0 c.fuel bs okBs len]
  exact entire c f ok i 0 t bs okBs (by omega) ht

theorem published (c : Setup I) (f : Nat → I → Int) (ok : Auth c f)
    (i : I) : (i,extract c i) ∈ book c := by
  exact List.mem_map.mpr ⟨i,ok.heads i,rfl⟩

theorem equivalent (c : Setup I) (f g : Nat → I → Int) (a : Auth c f) (b : Auth c g)
    (t : Nat) (ht : t ≤ c.n) (i : I) :
    iabs (f t i - g t i) ≤ 2*c.noise := by
  have u := (iabs_le_iff _ _).mp (accuracy c f a t ht i)
  have v := (iabs_le_iff _ _).mp (accuracy c g b t ht i)
  apply (iabs_le_iff _ _).mpr
  omega

def calls (c : Setup I) :=
  let s := sweep c c.fuel 0
  2*s.2.length + c.heads.length*(s.1.length+1)

def cap (c : Setup I) := 2*(c.fuel*(c.depth+1)) + c.heads.length*(c.fuel+1)

-- Includes the detector log, reading and retaining the endpoints,
-- and one scan plus interpolation for each materialized output.
def unitFee (c : Setup I) := c.probeFee + 16*Binary.fee c.width + 1
def cost (c : Setup I) := calls c * unitFee c
def budget (c : Setup I) := cap c * unitFee c

theorem metered (c : Setup I) :
    calls c ≤ cap c ∧ cost c ≤ budget c := by
  have a := traceBound c c.fuel 0
  have b := Nat.mul_le_mul_left c.heads.length (Nat.succ_le_succ a.1)
  have le : calls c ≤ cap c := by
    exact Nat.add_le_add (Nat.mul_le_mul_left 2 a.2.1) b
  exact ⟨le,Nat.mul_le_mul_right _ le⟩

private theorem samePath (p q : Nat → Bool) (k a b : Nat)
    (h : ∀ j, j ∈ (seek p k a b).2 → p j = q j) :
    seek p k a b = seek q k a b := by
  induction k generalizing a b with
  | zero => rfl
  | succ k ih =>
    by_cases lt : a < b
    · simp only [seek,if_pos lt] at h ⊢
      have m := h ((a+b)/2) (by simp)
      rw [← m]
      by_cases test : p ((a+b)/2) = true
      · simp only [if_pos test] at h ⊢
        rw [ih a ((a+b)/2) (fun j mem => h j (List.mem_cons.mpr (Or.inr mem)))]
      · simp only [if_neg test] at h ⊢
        rw [ih ((a+b)/2+1) b (fun j mem => h j (List.mem_cons.mpr (Or.inr mem)))]
    · simp [seek,lt]

def replaceSample (c : Setup I) (q : Nat → I → Int) : Setup I := { c with sample := q }

def pairRead (c : Setup I) (q : Nat → I → Int) (j : Nat) :=
  c.sample j c.marker = q j c.marker ∧ c.sample (j+1) c.marker = q (j+1) c.marker

private theorem sameSweep (c : Setup I) (q : Nat → I → Int) (k a : Nat)
    (h : ∀ j, j ∈ (sweep c k a).2 → pairRead c q j) :
    sweep c k a = sweep (replaceSample c q) k a := by
  induction k generalizing a with
  | zero => rfl
  | succ k ih =>
    have same : (replaceSample c q).n = c.n := rfl
    by_cases lt : a < c.n
    · simp only [sweep,same,if_pos lt] at h ⊢
      have base := h a (by simp)
      have path : nextCut c a = nextCut (replaceSample c q) a := by
        apply samePath (change c a) (change (replaceSample c q) a) c.depth (a+1) c.n
        intro j mem
        have atJ := h j (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inl mem))))
        simp only [change,slope,replaceSample,base.1,base.2,atJ.1,atJ.2]
        rfl
      have tail := ih (nextCut c a).1 (fun j mem =>
        h j (List.mem_cons.mpr (Or.inr (List.mem_append.mpr (Or.inr mem)))))
      rw [← path,tail]
    · simp only [sweep,same,if_neg lt]

def Transcript (c : Setup I) (q : Nat → I → Int) :=
  (∀ j, j ∈ (sweep c c.fuel 0).2 → pairRead c q j) ∧
  ∀ j, j ∈ 0 :: (sweep c c.fuel 0).1 → ∀ i, c.sample j i = q j i

-- Unqueried values of the replacement oracle may differ arbitrarily.
theorem replay (c : Setup I) (q : Nat → I → Int) (h : Transcript c q) (i : I) :
    extract c i = extract (replaceSample c q) i := by
  have e := sameSweep c q c.fuel 0 h.1
  have all (bs : List Nat) (same : ∀ j, j ∈ bs → c.sample j i = q j i) :
      bs.map (fun j => (j,c.sample j i)) = bs.map (fun j => (j,q j i)) := by
    induction bs with
    | nil => rfl
    | cons j bs ih =>
      rw [List.map_cons,List.map_cons,same j (by simp),
        ih (fun k mem => same k (List.mem_cons.mpr (Or.inr mem)))]
  have same : (replaceSample c q).fuel = c.fuel := rfl
  unfold extract
  rw [same,← e]
  unfold store
  rw [all (sweep c c.fuel 0).1 (fun j mem => h.2 j (List.mem_cons.mpr (Or.inr mem)) i),
      h.2 0 (by simp) i] <;> rfl

theorem identified (c : Setup I) (q f g : Nat → I → Int)
    (h : Transcript c q) (u : Auth c f) (v : Auth (replaceSample c q) g)
    (t : Nat) (ht : t ≤ c.n) (i : I) :
    iabs (f t i - g t i) ≤ 2*c.noise := by
  have a := (iabs_le_iff _ _).mp (accuracy c f u t ht i)
  have fit : iabs (g t i - eval (extract (replaceSample c q) i) t) ≤ c.noise :=
    accuracy _ g v t ht i
  rw [← replay c q h i] at fit
  have b := (iabs_le_iff _ _).mp fit
  apply (iabs_le_iff _ _).mpr
  omega

end Surface
