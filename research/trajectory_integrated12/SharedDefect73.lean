import DirectionalDAG
namespace SharedDefect73
open DirectionalDAG JetBound28
noncomputable section

structure Defect where
 real : V→ℝ
 tangent : V→ℝ
 amp : ℝ
 quad : ℝ

def sound (R:ℝ) (e:Defect):Prop :=
 e.real (fun _=>0)=0 ∧ 0≤e.amp ∧ 0≤e.quad ∧ homogeneous e.tangent ∧
 (∀ (r:ℝ) (h:V), 0 ≤ r → r ≤ R → (∀ i, |h i| ≤ r) →
 |e.tangent h| ≤ e.amp*r ∧ |e.real h-e.tangent h| ≤ e.quad*r^2)

-- A defect is injected once at its actual row. The updated certificate is
-- subsequently read at each use exactly like any other shared old wire.
def inject (R:ℝ) (p:Dir) (e:Defect):Dir :=
 ⟨p.center,fun h=>p.tangent h+e.tangent h,p.amp+e.amp+R*e.quad,p.quad+e.quad⟩

theorem inject_good (R r:ℝ) (x y:ℝ) (h:V) (p:Dir) (e:Defect)
 (gp:Good r h x y p) (he:sound R e) (hr:0≤r) (hR:r≤R) (box:∀i,|h i|≤r) :
 Good r h x (y+e.real h) (inject R p e) := by
 obtain ⟨zero,amp,quad,hom,hb⟩:=he
 obtain ⟨v,q⟩:=hb r h hr hR box
 have RP:0≤R:=hr.trans hR
 have err : |e.real h|≤r*(e.amp+R*e.quad):=by
   have a:=abs_add_le (e.real h-e.tangent h) (e.tangent h)
   rw [sub_add_cancel] at a
   have b:=mul_le_mul_of_nonneg_right (show r^2≤r*R by nlinarith) quad
   linarith [a,q,v,b]
 constructor
 · exact gp.center
 · change 0≤p.amp+e.amp+R*e.quad
   have :=gp.amp_nonneg;positivity
 · exact add_nonneg gp.quad_nonneg quad
 · intro t g ht;simp only [inject,gp.hom t g ht,hom t g ht];ring
 · change |y+e.real h-p.center|≤r*(p.amp+e.amp+R*e.quad)
   rw [show y+e.real h-p.center=(y-p.center)+e.real h by ring]
   have a:=abs_add_le (y-p.center) (e.real h)
   linarith [gp.move,err,a]
 · change |y+e.real h-p.center-(p.tangent h+e.tangent h)|≤r^2*(p.quad+e.quad)
   rw [show y+e.real h-p.center-(p.tangent h+e.tangent h)=(y-p.center-p.tangent h)+(e.real h-e.tangent h) by ring,mul_add]
   exact (abs_add_le _ _).trans (add_le_add gp.remainder (by simpa [mul_comm] using q))

def injectWire (R:ℝ) (s:JetBound28.Vec Dir) (p:Dir) (e:Defect):JetBound28.Vec Dir :=
 push (inject R p e) s

theorem fresh_row_once (R:ℝ) (s:JetBound28.Vec Dir) (p:Dir) (e:Defect) (h:V):
 ((injectWire R s p e) 0).tangent h=p.tangent h+e.tangent h ∧
 ((injectWire R s p e) 0).quad=p.quad+e.quad ∧
 ∀i,injectWire R s p e (i+1)=s i := by
 exact ⟨rfl,rfl,fun _=>rfl⟩

-- Multiple occurrences of the same wire share its already-injected tangent.
-- Cancellation with opposite coefficients is exact; unrelated independent
-- noise variables would invalidate this equation.
theorem shared_cancel (R:ℝ) (s:JetBound28.Vec Dir) (p:Dir) (e:Defect) (h:V) (a:ℝ):
 a*((injectWire R s p e) 0).tangent h-a*((injectWire R s p e) 0).tangent h=0 := by ring

theorem shared_affine_reuse (R:ℝ) (s:JetBound28.Vec Dir) (p:Dir) (e:Defect) (h:V) (a b:ℝ):
 a*((injectWire R s p e) 0).tangent h+b*((injectWire R s p e) 0).tangent h =
 (a+b)*(p.tangent h+e.tangent h) := by simp only [injectWire,push,inject];ring

end
end SharedDefect73
