import Envelope34
import Inverse34

namespace Scale34
open Envelope34

def separate (c e p q : Int) := max 0 (2*c-p) + max 0 (e-q)
def pooled (c e p q : Int) := max 0 (2*c+e-p-q)

-- Inputs may all be expressed in the same scaled unit.
theorem agree (c e p q : Int) (hp : p ≤ 2*c) (hq : q ≤ e) :
    separate c e p q = pooled c e p q := by
  unfold separate pooled
  omega

theorem distinguish (c e p q : Int) (hp : p < 2*c) (hq : e < q) :
    separate c e p q - pooled c e p q = min (2*c-p) (q-e) ∧
    0 < separate c e p q - pooled c e p q := by
  unfold separate pooled
  omega

-- One input unit equals five internal ticks. No integer division at the cap.
def cap5 (m d : Int) := min (5*d) m
def extra5 (m d : Int) := 5*d - cap5 m d
def results (m d p q : Int) :=
  (separate (cap5 m d) (extra5 m d) (5*p) (5*q),
   pooled (cap5 m d) (extra5 m d) (5*p) (5*q))

theorem unitLaw (k d p q : Int) :
    cap5 (5*k) d = 5 * min d k ∧
    extra5 (5*k) d = 5 * (d - min d k) ∧
    results (5*k) d p q =
      (5 * separate (min d k) (d-min d k) p q,
       5 * pooled (min d k) (d-min d k) p q) := by
  simp only [results,cap5,extra5,separate,pooled,Prod.mk.injEq]
  omega

theorem illustration :
    results 100 25 3 7 = (5*37,5*35) ∧
    extra5 101 25 = 24 ∧ extra5 101 25 ≠ 5 * (25 - 101 / 5) := by
  decide

theorem normalize (m d : Int) : extra5 m d = max 0 (5*d-m) := by
  unfold extra5 cap5
  omega

-- State initially [d,m,0]. The newest value always occupies address zero.
def raw : Net := [⟨0,0,.scale 5⟩,⟨2,0,.lower⟩,⟨1,0,.minus⟩]
def reduced : Net := [⟨0,0,.scale 5⟩,⟨0,2,.minus⟩,⟨4,0,.upper⟩]
def view (g : Net) (m d : Int) : Option Int := do
  let ys ← run g [d,m,0]
  ys[0]?

theorem sameOutput (m d : Int) :
    view raw m d = some (extra5 m d) ∧ view reduced m d = some (extra5 m d) := by
  constructor
  · change some (5*d - min m (5*d)) = some (extra5 m d)
    rw [show min m (5*d) = min (5*d) m by omega]
    rfl
  · rw [normalize]
    rfl

def enclosure : List Cell18.Box := [⟨10,15⟩,⟨100,100⟩,⟨0,0⟩]
def ends (g : Net) : Option (Int × Int) := do
  let boxes ← bound g enclosure
  let b ← boxes[0]?
  return (b.lo,b.hi)

theorem localEvidence :
    ends raw = some (-25,25) ∧ certify raw enclosure 0 = none ∧
    ends reduced = some (0,0) ∧ certify reduced enclosure 0 = some 0 := by
  decide

-- From the computed certificate to every input in the box, not sampled endpoints.
theorem delivered (d : Int) (lo : 10 ≤ d) (hi : d ≤ 15) :
    view raw 100 d = some 0 ∧ extra5 100 d = 0 := by
  have cov : Covers enclosure [d,100,0] := by
    refine ⟨rfl, ?_⟩
    intro i b hb
    match i with
    | 0 => exact ⟨d,rfl,(Option.some.inj hb) ▸ (show (Cell18.Box.mk 10 15).covers d from ⟨lo,hi⟩)⟩
    | 1 => exact ⟨100,rfl,(Option.some.inj hb) ▸ (show (Cell18.Box.mk 100 100).covers 100 from ⟨by decide,by decide⟩)⟩
    | 2 => exact ⟨0,rfl,(Option.some.inj hb) ▸ (show (Cell18.Box.mk 0 0).covers 0 from ⟨by decide,by decide⟩)⟩
    | i+3 => simp [enclosure] at hb
  obtain ⟨ys,hy,read⟩ := constantAt _ _ _ _ localEvidence.2.2.2 _ cov
  have h : view reduced 100 d = some 0 := by
    unfold view
    rw [hy]
    exact read
  have he := Option.some.inj ((sameOutput 100 d).2.symm.trans h)
  exact ⟨(sameOutput 100 d).1.trans (congrArg some he),he⟩

end Scale34
