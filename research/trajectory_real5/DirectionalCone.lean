import DirectionalDAG
namespace DirectionalCone
open JetBound28 (Op Vec run push)
open DirectionalDAG (V Dir Good step evalDir certificate scale homogeneous)
noncomputable section

inductive Lin where
 | zero
 | coord (i : ℕ)
 | plus (a b : Lin)
 | smul (c : ℝ) (a : Lin)

def Lin.eval : Lin → V → ℝ
 | .zero,_=>0
 | .coord i,h=>h i
 | .plus a b,h=>a.eval h+b.eval h
 | .smul c a,h=>c*a.eval h

theorem lin_add (l : Lin) (h g : V) : l.eval (fun i=>h i+g i)=l.eval h+l.eval g := by
 induction l with
 | zero => simp [Lin.eval]
 | coord i => rfl
 | plus a b ha hb => simp only [Lin.eval,ha,hb];ring
 | smul c a ha => simp only [Lin.eval,ha];ring

theorem lin_scale (l : Lin) (t : ℝ) (h : V) : l.eval (scale t h)=t*l.eval h := by
 induction l with
 | zero => simp [Lin.eval]
 | coord i => rfl
 | plus a b ha hb => simp only [Lin.eval,ha,hb]; ring
 | smul c a ha => simp only [Lin.eval,ha];ring

structure Inequality where
 row : Lin
 positive : Bool

def Inequality.holds (c : Inequality) (h : V) : Prop := if c.positive then 0≤c.row.eval h else c.row.eval h≤0

structure Piece where
 forms : Vec Lin
 signs : List Inequality

def Piece.holds (b : Piece) (h : V) : Prop := ∀ c ∈ b.signs, c.holds h

def Piece.add (b : Piece) (l : Lin) : Piece := ⟨push l b.forms,b.signs⟩
def Piece.withSign (b : Piece) (l : Lin) (c : Inequality) : Piece := ⟨push l b.forms,c::b.signs⟩

def Piece.correct (b : Piece) (s : Vec Dir) : Prop := ∀ h, b.holds h → ∀ i,(b.forms i).eval h=(s i).tangent h

def choices (s : Vec Dir) (b : Piece) : Op ℝ → List Piece
 | .lit _ => [b.add .zero]
 | .plus i j => [b.add (.plus (b.forms i) (b.forms j))]
 | .times i j => [b.add (.plus (.smul (s j).center (b.forms i)) (.smul (s i).center (b.forms j)))]
 | .gate i => if 0<(s i).center then [b.add (b.forms i)] else if (s i).center<0 then [b.add .zero]
      else [b.withSign (b.forms i) ⟨b.forms i,true⟩,b.withSign .zero ⟨b.forms i,false⟩]

def enumerate (R : ℝ) : List (Op ℝ) → Vec Dir → List Piece → List Piece
 | [],_,bs=>bs
 | o::os,s,bs=>enumerate R os (push (evalDir R s o) s) (bs.flatMap fun b=>choices s b o)

def initial : Piece := ⟨Lin.coord,[]⟩
def cover (R : ℝ) (u : V) (ops : List (Op ℝ)) : List Piece := enumerate R ops (DirectionalDAG.initial u) [initial]

private theorem add_correct (b : Piece) (s : Vec Dir) (o : Op ℝ) (R : ℝ) (l : Lin)
 (good : b.correct s) (row : ∀ h, b.holds h → l.eval h=(evalDir R s o).tangent h) :
 (b.add l).correct (push (evalDir R s o) s) := by
 intro h bh i
 cases i with
 | zero => exact row h bh
 | succ i => exact good h bh i

private theorem sign_correct (b : Piece) (s : Vec Dir) (o : Op ℝ) (R : ℝ) (l : Lin) (c : Inequality)
 (good : b.correct s) (row : ∀ h, b.holds h → c.holds h → l.eval h=(evalDir R s o).tangent h) :
 (b.withSign l c).correct (push (evalDir R s o) s) := by
 intro h bh i
 have bc : b.holds h:=by intro d hd; exact bh d (List.mem_cons_of_mem _ hd)
 have cc : c.holds h:=bh c (by simp [Piece.withSign])
 cases i with
 | zero => exact row h bc cc
 | succ i => exact good h bc i

private theorem choice_correct (s : Vec Dir) (b : Piece) (o : Op ℝ) (R : ℝ) (good : b.correct s) :
 ∀ b'∈choices s b o,b'.correct (push (evalDir R s o) s) := by
 intro b' hb
 cases o with
 | lit c => simp [choices] at hb;subst b'; apply add_correct _ _ _ _ _ good;intro h hh;rfl
 | plus i j => simp [choices] at hb;subst b';apply add_correct _ _ _ _ _ good;intro h hh; simp [Lin.eval,evalDir,DirectionalDAG.add,good h hh]
 | times i j => simp [choices] at hb;subst b';apply add_correct _ _ _ _ _ good;intro h hh;simp [Lin.eval,evalDir,DirectionalDAG.mul,good h hh]
 | gate i =>
   by_cases hp : 0<(s i).center
   · simp [choices,hp] at hb;subst b';apply add_correct _ _ _ _ _ good;intro h hh;simp [evalDir,DirectionalDAG.gate,hp,good h hh]
   · by_cases hn : (s i).center<0
     · simp [choices,hp,hn] at hb;subst b';apply add_correct _ _ _ _ _ good;intro h hh;simp [Lin.eval,evalDir,DirectionalDAG.gate,hp,hn]
     · simp [choices,hp,hn] at hb
       rcases hb with e|e
       · subst b';apply sign_correct _ _ _ _ _ _ good;intro h hh ch
         have p : 0≤((b.forms i).eval h):=ch
         simp [evalDir,DirectionalDAG.gate,hp,hn,DirectionalDAG.pos,← good h hh i,max_eq_left p]
       · subst b';apply sign_correct _ _ _ _ _ _ good;intro h hh ch
         have p : (b.forms i).eval h≤0:=ch
         simp [Lin.eval,evalDir,DirectionalDAG.gate,hp,hn,DirectionalDAG.pos,← good h hh i,max_eq_right p]

private theorem choice_cover (s : Vec Dir) (b : Piece) (o : Op ℝ) (h : V) (hh : b.holds h) :
 ∃ b'∈choices s b o,b'.holds h := by
 cases o with
 | lit c => exact ⟨b.add .zero,by simp [choices],hh⟩
 | plus i j => exact ⟨b.add (.plus (b.forms i) (b.forms j)),by simp [choices],hh⟩
 | times i j => exact ⟨b.add (.plus (.smul (s j).center (b.forms i)) (.smul (s i).center (b.forms j))),by simp [choices],hh⟩
 | gate i =>
   by_cases hp : 0<(s i).center
   · exact ⟨b.add (b.forms i),by simp [choices,hp],hh⟩
   · by_cases hn : (s i).center<0
     · exact ⟨b.add .zero,by simp [choices,hp,hn],hh⟩
     · by_cases hv : 0≤(b.forms i).eval h
       · refine ⟨b.withSign (b.forms i) ⟨b.forms i,true⟩,by simp [choices,hp,hn],?_⟩
         intro c hc; simp [Piece.withSign] at hc; rcases hc with e|e
         · subst c;exact hv
         · exact hh c e
       · refine ⟨b.withSign .zero ⟨b.forms i,false⟩,by simp [choices,hp,hn],?_⟩
         intro c hc;simp [Piece.withSign] at hc;rcases hc with e|e
         · subst c;exact le_of_not_ge hv
         · exact hh c e

private theorem iteration_correct (R : ℝ) (ops : List (Op ℝ)) (s : Vec Dir) (bs : List Piece)
 (ok : ∀ b∈bs,b.correct s) : ∀ b∈enumerate R ops s bs,b.correct (run (evalDir R) ops s) := by
 induction ops generalizing s bs with
 | nil => exact ok
 | cons o os ih =>
   apply ih (push (evalDir R s o) s) (bs.flatMap fun b=>choices s b o)
   intro b mem;obtain ⟨p,mp,mb⟩:=List.mem_flatMap.mp mem
   exact choice_correct s p o R (ok p mp) b mb

private theorem iteration_cover (R : ℝ) (ops : List (Op ℝ)) (s : Vec Dir) (bs : List Piece) (h : V)
 (inSome : ∃ b∈bs,b.holds h) : ∃ b∈enumerate R ops s bs,b.holds h := by
 induction ops generalizing s bs with
 | nil => exact inSome
 | cons o os ih =>
   apply ih (push (evalDir R s o) s) (bs.flatMap fun b=>choices s b o)
   obtain ⟨b,mem,bh⟩:=inSome
   obtain ⟨b',m,bh'⟩:=choice_cover s b o h bh
   exact ⟨b',List.mem_flatMap.mpr ⟨b,mem,m⟩,bh'⟩

-- The actual finite flag enumeration covers every common h, including zero and all lower-dimensional intersections.
theorem closed_cover_correct (R : ℝ) (u : V) (ops : List (Op ℝ)) :
 ∀ b∈cover R u ops,b.correct (certificate R u ops) := by
 apply iteration_correct
 intro b hb; simp at hb;subst b;intro h _ i;rfl

theorem closed_cover_total (R : ℝ) (u : V) (ops : List (Op ℝ)) (h : V) :
 ∃ b∈cover R u ops,b.holds h := by
 apply iteration_cover
 exact ⟨initial,by simp,by intro c hc;simp [initial] at hc⟩

theorem cone_nonempty (b : Piece) : b.holds (fun _=>0) := by
 intro c hc
 have z : c.row.eval (fun _=>0)=0 := by
   have e:=lin_scale c.row 0 (fun _=>0)
   have ee : scale 0 (fun _=>0)=(fun _=>0) := by funext i;simp [DirectionalDAG.scale]
   rw [ee,zero_mul] at e;exact e
 unfold Inequality.holds;rw [z];split <;> exact le_rfl

theorem cone_scale (b : Piece) (h : V) (t : ℝ) (ht : 0≤t) (bh : b.holds h) : b.holds (scale t h) := by
 intro c hc;have e:=bh c hc;unfold Inequality.holds at e ⊢
 rw [lin_scale]
 split <;> simp_all [mul_nonneg,mul_nonpos_of_nonneg_of_nonpos]

theorem cone_add (b : Piece) (h g : V) (bh : b.holds h) (bg : b.holds g) : b.holds (fun i=>h i+g i) := by
 intro c hc;have e:=bh c hc;have f:=bg c hc;unfold Inequality.holds at e f ⊢
 rw [lin_add]
 split <;> simp_all [add_nonneg,add_nonpos]

theorem boundary_consistency (R : ℝ) (u h : V) (ops : List (Op ℝ)) (b c : Piece)
 (bm : b∈cover R u ops) (cm : c∈cover R u ops) (bh : b.holds h) (ch : c.holds h) :
 ∀ i,(b.forms i).eval h=(c.forms i).eval h := by
 intro i; rw [closed_cover_correct R u ops b bm h bh i,closed_cover_correct R u ops c cm h ch i]

-- Connect the iff to the actual DAG output, not a free-standing assumed F.
theorem exact_output_iff (R : ℝ) (u : V) (ops : List (Op ℝ)) (i : ℕ) (L : V→ℝ)
 (hr : 0<R) (linear : homogeneous L) :
 (∃ M ρ : ℝ, 0≤M ∧ 0<ρ ∧ ∀ h r, 0≤r → r≤ρ → (∀ j, |h j|≤r) →
   |run step ops (fun j=>u j+h j) i-run step ops u i-L h|≤M*r^2) ↔
 ∀ h,(∃ s:ℝ,0≤s ∧ ∀ j, |h j|≤s) → (certificate R u ops i).tangent h=L h := by
 let d:=certificate R u ops i
 have e:=DirectionalDAG.uniform_direction R 0 u (fun _=>0) ops le_rfl hr.le (by intro j;simp) i
 apply DirectionalDAG.common_linear_iff d.tangent L d.quad
   (fun h=>run step ops (fun j=>u j+h j) i-run step ops u i) e.hom linear e.quad_nonneg R hr
 intro h r h0 hR box
 have b:=DirectionalDAG.uniform_direction R r u h ops h0 hR box i
 rw [← b.center]
 simpa only [mul_comm] using b.remainder

end
end DirectionalCone
