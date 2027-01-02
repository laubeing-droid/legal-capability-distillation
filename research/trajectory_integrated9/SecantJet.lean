import ProperFibres
namespace SecantJet
open Lean.Grind ProperFibres
variable {K X : Type} [Field K]
def dot (s : List X) (u v : X → K) := total s (fun x => u x*v x)
def norm2 (s : List X) (v : X → K) := dot s v v
def comb (u v : X → K) (a b : K) := fun x => a*u x+b*v x
theorem expand (s : List X) (u v : X → K) (a b : K) :
    norm2 s (comb u v a b) =
      a*a*norm2 s u + 2*a*b*dot s u v+b*b*norm2 s v := by
  induction s with
  | nil => simp only [norm2,dot,total,List.map_nil,List.sum_nil];grind
  | cons _ _ ih =>
    simp only [norm2,dot,total,List.map_cons,List.sum_cons,comb] at *
    grind

def residual (s : List X) (v : X → K) (d e a : K) := norm2 s v-d*(a*a-e)
theorem exactLoss (s : List X) (v w : X → K) (d e a b : K) :
    a*b*norm2 s (comb v w 1 (-1)) - norm2 s (comb v w b (-a)) =
     d*(a*b+e)*(a-b)*(a-b) +
      (a-b)*(b*residual s v d e a - a*residual s w d e b) := by
  rw [expand,expand]
  unfold residual
  grind

-- Dimensionless jets. l² = 1+2ct+t². Inverse scale r obeys r²l²=1.
-- First and second derivatives of this polynomial identity at r(0)=1.
theorem jetUnique (c r1 r2 : K) (h : 2*r1 + 2*c = 0)
    (k : 2*r2+2*r1*r1+8*c*r1+2=0) [IsCharP K 0] :
    r1 = -c ∧ r2 = 3*c*c-1 := by
  grind

variable [LE K] [LT K] [Std.IsLinearOrder K] [Std.LawfulOrderLT K] [OrderedRing K]
theorem endpoints (s : List X) (v w : X → K) (d e a b : K)
    (hd : 0 ≤ d) (he : 0 ≤ e) (pa : 0 < a) (pb : 0 < b)
    (x : residual s v d e a = 0) (y : residual s w d e b = 0) :
    norm2 s (comb v w b (-a)) ≤ a*b*norm2 s (comb v w 1 (-1)) := by
  have := exactLoss s v w d e a b
  have z := OrderedRing.mul_pos pa pb
  have u := OrderedRing.mul_nonneg (OrderedRing.mul_nonneg hd (show 0 ≤ a*b+e by grind))
    ((show 0 ≤ (a-b)^2 from OrderedRing.sq_nonneg))
  rw [x,y] at this
  have z0 : a*b*norm2 s (comb v w 1 (-1))-norm2 s (comb v w b (-a)) = d*(a*b+e)*(a-b)^2 := by grind
  rw [←z0] at u
  grind

theorem jacobian (s : List X) (z u : X → K) (hz : norm2 s z ≤ 1) :
    norm2 s (comb u z 1 (-dot s u z)) ≤ norm2 s u := by
  rw [expand]
  have := OrderedRing.mul_nonneg ((show 0 ≤ (dot s u z)^2 from OrderedRing.sq_nonneg))
    (show 0 ≤ 2-norm2 s z by grind)
  grind

-- Exact sum of squares for the curvature deficit. No estimate on c is needed.
theorem curvature (s : List X) (z u : X → K) (hz : norm2 s z ≤ 1)
    (hu : norm2 s u = 1) :
    let c := dot s u z
    3*norm2 s (comb u z (-2*c) (3*c*c-1)) ≤ 4 := by
  dsimp only
  rw [expand,hu]
  let c := dot s u z
  have p : 0 ≤ (3*c*c-1)^2 := OrderedRing.sq_nonneg
  have q := OrderedRing.mul_nonneg p (show 0 ≤ 1-norm2 s z by grind)
  unfold c at *
  grind

theorem scaleFail (a b t e x g : K) (pa : 0 < a) (pb : 0 < b)
    (pe : 0 < e) (pt : 0 < t) (hx : x ≠ 0) (hg : g ≠ 0)
    (eq : b*b=t*t*(a*a-e)+e) :
    g*t*x/b = g*x/a ↔ t = 1 := by
  have l : b ≠ 0 := by grind
  have m : a ≠ 0 := by grind
  constructor
  · intro h
    have q : t*a = b := by
      have v : (g*t*x/b)*a*b = (g*x/a)*a*b := by rw [h]
      have k : g*x*(t*a-b) = 0 := by grind
      grind
    have f : (t-1)*(t+1)*e=0 := by grind
    have ne : t+1 ≠ 0 := by grind
    have r : e ≠ 0 := by grind
    grind
  · intro h
    have k : (a-b)*(a+b)=0 := by grind
    have ne : a+b ≠ 0 := by grind
    have u : a=b := by grind
    rw [h,u]
    grind
end SecantJet
