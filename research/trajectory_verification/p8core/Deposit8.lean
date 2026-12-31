import Init

namespace Deposit8

-- Four input fields are p, d, p+d, p-d. They describe integer minor units.
-- Three blocks of four neurons each. Signed scores remain exact.
def raw (a b k p d u v : Int) :=
  max 0 ((k*a-7)*p + (k*b+1)*d + 3*u + 4*v)

def small (a b p d : Int) := max 0 (a*p + b*d)

def originalTerm (a b c p d u v : Int) :=
  (c-5)*raw a b 1 p d u v + raw a b 2 p d u v + raw a b 3 p d u v

def oldHead (x y p d u v : Int) :=
  max 0 (originalTerm (-1) 5 x p d u v + originalTerm 1 (-5) y p d u v +
         originalTerm 1 0 1 p d u v + originalTerm 0 1 1 p d u v)

def newHead (x y p d : Int) :=
  max 0 (x*small (-1) 5 p d + y*small 1 (-5) p d + small 1 0 p d + small 0 1 p d)

theorem compress (a b c p d : Int) :
    originalTerm a b c p d (p+d) (p-d) = c*small a b p d := by
  unfold originalTerm raw small
  have t (k : Int) : (k*a-7)*p+(k*b+1)*d+3*(p+d)+4*(p-d) = k*(a*p+b*d) := by
    simp only [Int.sub_mul,Int.add_mul,Int.mul_add,Int.mul_sub,Int.mul_assoc,Int.one_mul]
    omega
  rw [t,t,t]
  simp only [Int.one_mul]
  generalize a*p+b*d = z
  have l : max 0 (2*z) = 2*max 0 z := by omega
  have r : max 0 (3*z) = 3*max 0 z := by omega
  rw [l,r]
  rw [Int.sub_mul]
  omega

theorem readout (x y p d : Int) :
    oldHead x y p d (p+d) (p-d) = newHead x y p d := by
  simp [oldHead,newHead,compress]

def run (p d u v : Int) : Option Int :=
  if u=p+d ∧ v=p-d ∧ p>0 ∧ d≥0 then
    some (2*(newHead 2 1 p d-newHead 1 2 p d)-1)
  else none

-- Independent test for the excess portion only. No rounding to whole units.
theorem business (p d : Int) (hp : p>0) (hd : d≥0) :
    let a := oldHead 2 1 p d (p+d) (p-d)
    let b := oldHead 1 2 p d (p+d) (p-d)
    run p d (p+d) (p-d) = some (2*(a-b)-1) ∧
    (0 < 2*(a-b)-1 ↔ 100*d > 20*p) ∧ (2*(a-b)-1).natAbs ≥ 1 := by
  have gap : newHead 2 1 p d - newHead 1 2 p d = 5*d-p := by
    have pos (i j : Int) : 0 ≤ small i j p d := by unfold small; omega
    have pos1 := pos (-1) 5
    have pos2 := pos 1 (-5)
    have pos3 := pos 1 0
    have pos4 := pos 0 1
    have diff : small (-1) 5 p d - small 1 (-5) p d = 5*d-p := by
      simp only [small, Int.neg_mul,Int.one_mul]; omega
    unfold newHead
    omega
  simp [readout,run,hp,hd,gap]
  omega

theorem wrongPort (p d u v : Int) (bad : u ≠ p+d ∨ v ≠ p-d) :
    run p d u v = none := by unfold run; split
                             · omega
                             · rfl

-- Sufficient for this explicit dense MAC tariff. Both guards and both
-- postprocessing charges are common. Added work includes the offline pass.
theorem priced (p d : Int) (hp : p>0) (hd : d≥0)
    (N common setup per : Nat) (room : setup+N*per < 56*N) :
    (∃ s, run p d (p+d) (p-d) = some s ∧ (0 < s ↔ 100*d > 20*p)) ∧
    common + setup + N*per + N*(4*2+2*4) < common + N*(12*4+2*12) := by
  have h := business p d hp hd
  exact ⟨⟨_,h.1,h.2.1⟩,by omega⟩

end Deposit8
