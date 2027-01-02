import GraphTrace

namespace NormArithmetic
open Spine19 GroupE19 PrimitiveWidth OperatorTrace BitKernelMeter481

structure VectorTrace where
  values : List Int
  events : List Primitive

def vectorMap (f : Int → Trace) : List Int → VectorTrace
  | [] => ⟨[],[]⟩
  | x::xs => let h:=f x; let t:=vectorMap f xs
             ⟨h.out::t.values,h.events++t.events⟩

theorem vectorMap_values (f : Int → Trace) (xs : List Int) :
    (vectorMap f xs).values = xs.map fun x => (f x).out := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [vectorMap,ih]

theorem vectorMap_sound (f : Int → Trace) (xs : List Int)
    (h : ∀ x ∈ xs, allSound (f x)) :
    ∀ e ∈ (vectorMap f xs).events, Sound e := by
  induction xs with
  | nil => simp [vectorMap]
  | cons x xs ih =>
      intro e he
      rcases List.mem_append.mp he with he|he
      · exact h x (by simp) _ he
      · exact ih (fun y hy => h y (by simp [hy])) _ he

def center (k : Nat) (s x : Int) : Trace :=
  combine (mul (k:Int) x) (fun t => sub t s)

theorem center_value (k : Nat) (s x : Int) :
    (center k s x).out = centerCoord19 k s x := by
  simp [center,combine,mul_value,sub,issue,value,centerCoord19]

theorem center_sound (k : Nat) (s x : Int) : allSound (center k s x) :=
  combined_sound _ _ (mul_sound _ _) (sub_sound _ _)

def centers (xs : List Int) : VectorTrace :=
  let s := OperatorTrace.sum xs
  let cs := vectorMap (center xs.length s.out) xs
  ⟨cs.values,s.events++cs.events⟩

theorem centers_value (xs : List Int) : (centers xs).values = centerVec19 xs := by
  simp [centers,vectorMap_values,sum_value,center_value,centerVec19]

theorem centers_sound (xs : List Int) : ∀ e ∈ (centers xs).events, Sound e := by
  intro e he
  rcases List.mem_append.mp he with he|he
  · exact sum_sound _ _ he
  · exact vectorMap_sound _ _ (fun x _=> center_sound _ _ x) _ he

def squares : List Int → Trace
  | [] => PrimitiveWidth.pure 0
  | c::cs => plus (mul c c) (squares cs)

theorem squares_value (cs : List Int) : (squares cs).out = sumSqInt19 cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih => simp [squares,plus_value,mul_value,sumSqInt19,ih]

theorem squares_sound (cs : List Int) : allSound (squares cs) := by
  induction cs with
  | nil => exact pure_sound _
  | cons c cs ih => exact plus_sound _ _ (mul_sound _ _) ih

def radius (k eps : Nat) (cs : List Int) : Trace :=
  plus (times (PrimitiveWidth.pure (k:Int)) (squares cs))
    (mul (effScale19 eps) (effScale19 eps))

theorem radius_sound (k eps : Nat) (cs : List Int) : allSound (radius k eps cs) :=
  plus_sound _ _ (times_sound _ _ (pure_sound _) (squares_sound _)) (mul_sound _ _)

theorem radius_cast_exact (eps : Nat) (xs : List Int) :
    (radius xs.length eps (centers xs).values).out = (fullLayerNormRadicand19 eps xs : Int) := by
  have hs := Int.toNat_of_nonneg (sumSqInt19_nonneg (centerVec19 xs))
  simp only [radius,plus_value,times_value,PrimitiveWidth.pure,squares_value,mul_value,centers_value,
    fullLayerNormRadicand19,fullLayerNormVarNat19,Int.natCast_add,Int.natCast_mul,hs]
  by_cases he : eps=0 <;> simp [effScale19,he]

theorem radius_nat_exact (eps : Nat) (xs : List Int) :
    (radius xs.length eps (centers xs).values).out.toNat = fullLayerNormRadicand19 eps xs := by
  rw [radius_cast_exact]
  simp

-- Bit-level connection to the existing binary-search sqrt: same interval
-- loop, but each midpoint add/shift, midpoint square and branch comparison
-- now actually executes via tracked primitives. This reuses the old floor
-- sqrt theorem rather than adding another proof of its algorithm.
def midpoint (l h : Nat) : Trace := combine (add (l:Int) (h:Int)) half

theorem midpoint_value (l h : Nat) : (midpoint l h).out = ((l+h)/2 : Nat) := by
  simp [midpoint,combine,add,half,issue,value,Int.natCast_ediv,Int.natCast_add]

theorem midpoint_sound (l h : Nat) : allSound (midpoint l h) :=
  combined_sound _ _ (add_sound _ _) (half_sound _)

structure RootTrace where
  root : SqrtTrace
  events : List Primitive

def rootScan : Nat → Nat → Nat → Nat → RootTrace
  | 0,l,_,_ => ⟨⟨l,0,0⟩,[]⟩
  | k+1,l,h,n =>
      let mt := midpoint l h
      let mid := mt.out.toNat
      let sq := mul (mid:Int) (mid:Int)
      let test := leTest sq.out (n:Int)
      let rest := if test.out=1 then rootScan k mid h n else rootScan k l mid n
      ⟨⟨rest.root.val,rest.root.steps+1,max mid rest.root.maxMid⟩,
        mt.events++sq.events++test.events++rest.events⟩

theorem root_scan_same (k l h n : Nat) :
    (rootScan k l h n).root = sqrtLoop k l h n := by
  induction k generalizing l h with
  | zero => rfl
  | succ k ih =>
      have he : (leTest ((mul (((l+h)/2:Nat):Int) (((l+h)/2:Nat):Int)).out) (n:Int)).out = 1 ↔
        ((l+h)/2)*((l+h)/2) ≤ n := by
        simp only [leTest,issue,value,mul_value]
        rw [← Int.natCast_mul]
        by_cases hq : ((l+h)/2)*((l+h)/2) ≤ n
        · have hi : ((((l+h)/2)*((l+h)/2):Nat):Int) ≤ (n:Int) := Int.ofNat_le.mpr hq
          rw [if_pos hi]
          simp [hq]
        · have hi : ¬ (((((l+h)/2)*((l+h)/2):Nat):Int) ≤ (n:Int)) := fun ht => hq (Int.ofNat_le.mp ht)
          rw [if_neg hi]
          simp [hq]
      simp only [rootScan,sqrtLoop,midpoint_value,Int.toNat_natCast,he]
      split <;> simp [ih]

theorem root_scan_sound (k l h n : Nat) :
    ∀ e ∈ (rootScan k l h n).events, Sound e := by
  induction k generalizing l h with
  | zero => simp [rootScan]
  | succ k ih =>
      simp only [rootScan]
      intro e he
      rcases List.mem_append.mp he with he|he
      · rcases List.mem_append.mp he with he|he
        · rcases List.mem_append.mp he with he|he
          · exact midpoint_sound _ _ _ he
          · exact mul_sound _ _ _ he
        · exact le_test_sound _ _ _ he
      · split at he
        · exact ih _ _ _ he
        · exact ih _ _ _ he

def sqrtBits (n : Nat) : Nat := width (n:Int) 0

theorem sqrtBits_bound (n : Nat) : n < 2^(sqrtBits n)*2^(sqrtBits n) := by
  have hn : n < 2^(sqrtBits n) := by
    simpa [sqrtBits,width] using (mag_width n 0).1
  have hp : 1 ≤ 2^(sqrtBits n) := Nat.one_le_two_pow
  have hm := Nat.mul_le_mul_left (2^(sqrtBits n)) hp
  simp only [Nat.mul_one] at hm
  exact Nat.lt_of_lt_of_le hn hm

def actualRoot (n : Nat) : RootTrace := rootScan (sqrtBits n) 0 (2^(sqrtBits n)) n

theorem actual_root_value (n : Nat) : (actualRoot n).root.val = intSqrt19 n := by
  rw [actualRoot,root_scan_same]
  exact (sqrt_matches _ _ (sqrtBits_bound n)).1

theorem actual_root_steps (n : Nat) : (actualRoot n).root.steps = sqrtBits n := by
  rw [actualRoot,root_scan_same]
  exact sqrt_steps _ _ _ _

theorem actual_root_sound (n : Nat) : ∀ e ∈ (actualRoot n).events, Sound e :=
  root_scan_sound _ _ _ _

def normCoord (den gk beta c : Int) : Trace :=
  combine (mul gk c) fun num => combine (round den num) (add beta)

theorem normCoord_value (den gk beta c : Int) (hd : 0 < den) :
    (normCoord den gk beta c).out = beta+Delta.nearest den (gk*c) := by
  simp [normCoord,combine,mul_value,round_value _ _ hd,add,issue,value]

theorem normCoord_sound (den gk beta c : Int) (hd : 0 < den) :
    allSound (normCoord den gk beta c) :=
  combined_sound _ _ (mul_sound _ _) (combined_sound _ _ (round_sound _ _ hd) (add_sound _ _))

theorem sigma_always_pos (eps : Nat) (xs : List Int) : 0 < fullLayerNormSigma19 eps xs := by
  by_cases he : eps=0
  · have hs : fullLayerNormSigma19 0 xs = fullLayerNormSigma19 1 xs := by
      simp [fullLayerNormSigma19,fullLayerNormRadicand19]
    rw [he,hs]
    have h := fullLayerNormSigma19_ge_floor (show 0 < (1:Nat) by decide) xs
    omega
  · have h := fullLayerNormSigma19_ge_floor (show 0 < eps by omega) xs
    omega

-- The actual normalization shares center vector, variance, sqrt, denominator
-- and gamma*k; every output division uses the same real materialized operand.
structure SharedNorm where
  values : List Int
  events : List Primitive
  rootSteps : Nat

def shared (sc eps : Nat) (gamma beta : Int) (xs : List Int) : SharedNorm :=
  let cs := centers xs
  let rad := radius xs.length eps cs.values
  let root := actualRoot rad.out.toNat
  let den := mul (root.root.val:Int) (effScale19 sc)
  let gk := mul gamma (xs.length:Int)
  let ys := vectorMap (normCoord den.out gk.out beta) cs.values
  ⟨ys.values,cs.events++rad.events++root.events++den.events++gk.events++ys.events,root.root.steps⟩

theorem shared_values_exact (sc eps : Nat) (gamma beta : Int) (xs : List Int) :
    (shared sc eps gamma beta xs).values = fullLayerNormVec19 sc eps gamma beta xs := by
  have hd : 0 < ((fullLayerNormSigma19 eps xs : Nat):Int)*effScale19 sc :=
    Int.mul_pos (by have h := sigma_always_pos eps xs; omega) (effScale19_pos _)
  simp only [shared,vectorMap_values,mul_value]
  rw [radius_nat_exact,actual_root_value,centers_value]
  change (centerVec19 xs).map (fun c => (normCoord
    ((fullLayerNormSigma19 eps xs : Int)*effScale19 sc) (gamma*(xs.length:Int)) beta c).out) = _
  simp [normCoord_value _ _ _ _ hd,centerVec19,fullLayerNormVec19,fullLayerNormCoord19,List.map_map,Function.comp_def]

theorem shared_sound (sc eps : Nat) (gamma beta : Int) (xs : List Int) :
    ∀ e ∈ (shared sc eps gamma beta xs).events, Sound e := by
  have hd : 0 < ((fullLayerNormSigma19 eps xs : Nat):Int)*effScale19 sc :=
    Int.mul_pos (by have h := sigma_always_pos eps xs; omega) (effScale19_pos _)
  intro e he
  rcases List.mem_append.mp he with h|h
  · rcases List.mem_append.mp h with h|h
    · rcases List.mem_append.mp h with h|h
      · rcases List.mem_append.mp h with h|h
        · rcases List.mem_append.mp h with h|h
          · exact centers_sound _ _ h
          · exact radius_sound _ _ _ _ h
        · exact actual_root_sound _ _ h
      · exact mul_sound _ _ _ h
    · exact mul_sound _ _ _ h
  · apply vectorMap_sound _ _ _ _ h
    intro c hc
    apply normCoord_sound
    rw [mul_value,radius_nat_exact,actual_root_value]
    exact hd

theorem shared_root_count (sc eps : Nat) (gamma beta : Int) (xs : List Int) :
    (shared sc eps gamma beta xs).rootSteps = sqrtBits (fullLayerNormRadicand19 eps xs) := by
  simp [shared,actual_root_steps,radius_nat_exact]

end NormArithmetic
