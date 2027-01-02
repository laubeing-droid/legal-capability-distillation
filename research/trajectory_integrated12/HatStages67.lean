import LocalSectors67
import OctaveHats

namespace HatStages67
open RawCompose67 RawRounding67 LocalSectors67

def R (x : Raw) : ℝ := (Q x:ℝ)

def weightLeft (a z : ℚ) := minus (ofRat 2) (times (ofRat z) (inverse (ofRat a)))
def weightRight (a z : ℚ) := minus (times (ofRat z) (inverse (ofRat a))) one

theorem hat_left_actual (a z : ℚ) (ha:0<a) (lo:a≤z) (hi:z≤2*a) :
    OctaveHats.hat a z=2-z/a := by
  have l : 1≤z/a := (le_div_iff₀ ha).mpr (by linarith)
  have u : z/a≤2 := (div_le_iff₀ ha).mpr hi
  unfold OctaveHats.hat OctaveHats.relu
  dsimp only
  split <;> split <;> split <;> linarith

theorem weights_exact (a z : ℚ) (ha:0<a) (lo:a≤z) (hi:z≤2*a) :
    positive (weightLeft a z) ∧ positive (weightRight a z) ∧
    Q (weightLeft a z)=OctaveHats.hat a z ∧
    Q (weightRight a z)=OctaveHats.hat (2*a) z := by
  obtain ⟨p,q⟩:=inverse_exact (ofRat a) (ofRat_positive _) (by simpa [ofRat_Q] using ha)
  obtain ⟨r,s⟩:=times_exact (ofRat z) (inverse (ofRat a)) (ofRat_positive _) p
  obtain ⟨t,u⟩:=minus_exact (ofRat 2) _ (ofRat_positive _) r
  obtain ⟨v,w⟩:=minus_exact _ one r (by norm_num [positive,one])
  have l : Q (weightLeft a z)=2-z/a := by unfold weightLeft;rw [u,s,q];simp [ofRat_Q,div_eq_mul_inv]
  have k : Q (weightRight a z)=z/a-1 := by unfold weightRight;rw [w,s,q];simp only [ofRat_Q]; simp [Q,one,div_eq_mul_inv]
  have e:=hat_left_actual a z ha lo hi
  obtain ⟨_,_,sum⟩:=OctaveHats.hinges ha lo hi
  exact ⟨t,v,l.trans e.symm,by linarith⟩

theorem weights_partition (a z : ℚ) (ha:0<a) (lo:a≤z) (hi:z≤2*a) :
    positive (weightLeft a z) ∧ positive (weightRight a z) ∧
    0≤R (weightLeft a z) ∧ 0≤R (weightRight a z) ∧
    R (weightLeft a z)+R (weightRight a z)=1 := by
  obtain ⟨p,q,l,r⟩:=weights_exact a z ha lo hi
  obtain ⟨x,y,e⟩:=OctaveHats.hinges ha lo hi
  unfold R
  rw [l,r]
  exact ⟨p,q,by exact_mod_cast x,by exact_mod_cast y,by exact_mod_cast e⟩

noncomputable def eta (bits : ℕ) : ℝ := 1/(2*(2:ℝ)^bits)

theorem roundR (x : Raw) (b : ℕ) (h:positive x) :
    positive (roundedRaw x b) ∧ |R (roundedRaw x b)-R x|≤eta b :=
  ⟨(rounded_raw_exact x b h).1,rounded_raw_error x b h⟩

private theorem timesR (x y : Raw) (hx:positive x) (hy:positive y) :
    positive (times x y) ∧ R (times x y)=R x*R y := by
  obtain ⟨p,q⟩:=times_exact x y hx hy
  exact ⟨p,by unfold R;rw [q,Rat.cast_mul]⟩

private theorem plusR (x y : Raw) (hx:positive x) (hy:positive y) :
    positive (plus x y) ∧ R (plus x y)=R x+R y := by
  obtain ⟨p,q⟩:=plus_exact x y hx hy
  exact ⟨p,by unfold R;rw [q,Rat.cast_add]⟩

structure Stages where
  w1 : Raw
  w2 : Raw
  y1 : Raw
  y2 : Raw
  p1 : Raw
  p2 : Raw
  sum : Raw
  out : Raw

-- The two hat weights, two local values, two products and final sum are
-- each rounded through the actual old Binary kernel, with separate precisions.
def stages (w1 w2 y1 y2 : Raw) (bw byy bp bs : ℕ) : Stages :=
  let u1:=roundedRaw w1 bw
  let u2:=roundedRaw w2 bw
  let v1:=roundedRaw y1 byy
  let v2:=roundedRaw y2 byy
  let p1:=roundedRaw (times u1 v1) bp
  let p2:=roundedRaw (times u2 v2) bp
  let s:=plus p1 p2
  ⟨u1,u2,v1,v2,p1,p2,s,roundedRaw s bs⟩

private theorem mulError (w u v target deltaW deltaV : ℝ)
    (hw:0≤w) (dw:0≤deltaW) (dv:0≤deltaV)
    (wu:|u-w|≤deltaW) (vt:|v-target|≤deltaV) :
    |u*v-w*target|≤w*deltaV+deltaW*(|target|+deltaV) := by
  have vv : |v|≤|target|+deltaV := by
    have t:=abs_add_le (v-target) target
    rw [sub_add_cancel] at t
    linarith
  have e : u*v-w*target=w*(v-target)+(u-w)*v := by ring
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_of_nonneg hw,abs_mul]
  exact add_le_add (mul_le_mul_of_nonneg_left vt hw)
    (mul_le_mul wu vv (abs_nonneg v) dw)

theorem stages_error (w1 w2 y1 y2 : Raw) (bw byy bp bs : ℕ)
    (target eps : ℝ) (hW1:positive w1) (hW2:positive w2) (hY1:positive y1) (hY2:positive y2)
    (w1pos:0≤R w1) (w2pos:0≤R w2) (wsum:R w1+R w2=1)
    (he:0≤eps) (e1:|R y1-target|≤eps) (e2:|R y2-target|≤eps) :
    let out:=(stages w1 w2 y1 y2 bw byy bp bs).out
    positive out ∧ |R out-target|≤eps+eta byy+
      2*eta bw*(|target|+eps+eta byy)+2*eta bp+eta bs := by
  let s:=stages w1 w2 y1 y2 bw byy bp bs
  have w1r:=roundR w1 bw hW1
  have w2r:=roundR w2 bw hW2
  have y1r:=roundR y1 byy hY1
  have y2r:=roundR y2 byy hY2
  obtain ⟨p1pos,p1eq⟩:=timesR s.w1 s.y1 w1r.1 y1r.1
  obtain ⟨p2pos,p2eq⟩:=timesR s.w2 s.y2 w2r.1 y2r.1
  obtain ⟨q1pos,q1err⟩:=roundR (times s.w1 s.y1) bp p1pos
  obtain ⟨q2pos,q2err⟩:=roundR (times s.w2 s.y2) bp p2pos
  obtain ⟨sumpos,sumeq⟩:=plusR s.p1 s.p2 q1pos q2pos
  obtain ⟨outpos,outerr⟩:=roundR s.sum bs sumpos
  have v1 : |R s.y1-target|≤eps+eta byy := by
    have t:=abs_sub_le (R s.y1) (R y1) target
    have er:=y1r.2
    change |R s.y1-R y1|≤eta byy at er
    linarith
  have v2 : |R s.y2-target|≤eps+eta byy := by
    have t:=abs_sub_le (R s.y2) (R y2) target
    have er:=y2r.2
    change |R s.y2-R y2|≤eta byy at er
    linarith
  have dw : 0≤eta bw := by unfold eta;positivity
  have dy : 0≤eps+eta byy := by unfold eta;positivity
  have u1 : |R s.w1-R w1|≤eta bw := w1r.2
  have u2 : |R s.w2-R w2|≤eta bw := w2r.2
  have eP1:=mulError (R w1) (R s.w1) (R s.y1) target (eta bw) (eps+eta byy) w1pos dw dy u1 v1
  have eP2:=mulError (R w2) (R s.w2) (R s.y2) target (eta bw) (eps+eta byy) w2pos dw dy u2 v2
  have pp1 : |R s.p1 - R w1*target|≤
      eta bp+R w1*(eps+eta byy)+eta bw*(|target|+(eps+eta byy)) := by
    have t:=abs_sub_le (R s.p1) (R s.w1*R s.y1) (R w1*target)
    rw [p1eq] at q1err
    change |R s.p1-R s.w1*R s.y1|≤eta bp at q1err
    linarith
  have pp2 : |R s.p2 - R w2*target|≤
      eta bp+R w2*(eps+eta byy)+eta bw*(|target|+(eps+eta byy)) := by
    have t:=abs_sub_le (R s.p2) (R s.w2*R s.y2) (R w2*target)
    rw [p2eq] at q2err
    change |R s.p2-R s.w2*R s.y2|≤eta bp at q2err
    linarith
  have weighted : R w1*target+R w2*target=target := by rw [←add_mul,wsum,one_mul]
  have sumerr : |R s.sum-target|≤eps+eta byy+
      2*eta bw*(|target|+eps+eta byy)+2*eta bp := by
    change R s.sum=R s.p1+R s.p2 at sumeq
    have diff : R s.sum-target=(R s.p1-R w1*target)+(R s.p2-R w2*target) := by
      rw [sumeq];linarith only [weighted]
    rw [diff]
    have e:=(abs_add_le (R s.p1-R w1*target) (R s.p2-R w2*target)).trans (add_le_add pp1 pp2)
    have q : R w1*(eps+eta byy)+R w2*(eps+eta byy)=eps+eta byy := by rw [←add_mul,wsum,one_mul]
    nlinarith only [e,q]
  refine ⟨outpos,?_⟩
  change |R s.out-target|≤_
  have t:=abs_sub_le (R s.out) (R s.sum) target
  change |R s.out-R s.sum|≤eta bs at outerr
  linarith

end HatStages67
