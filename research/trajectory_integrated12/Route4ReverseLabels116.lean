import Std
import Route4ReverseRoots116
import ThirdForest116

namespace Route4ReverseLabels116
open Route4LinearSccCert116 Route4Kosaraju116 Route4DfsFuel116
open Route4DfsCoverage116 Route4DfsAncestors116 Route4DfsOrder116
open Route4ReverseRoots116 ThirdForest116

structure LabelSem (g : Graph n m) (s : State n m) : Prop where
  sound : ∀ v, isSeen s v →
    sameScc g v s.labels[v].root ∧ isSeen s s.labels[v].root ∧
    (s.labels.get s.labels[v].root).root=s.labels[v].root ∧
    (s.labels.get s.labels[v].root).rank=s.labels[v].rank ∧ s.labels[v].rank<s.steps
  uniform : ∀ u v, isSeen s u → isSeen s v → sameScc g u v →
    s.labels[u].root=s.labels[v].root
  pred : ∀ v, isSeen s v → ∀ u, Reach g u v → ¬ Reach g v u →
    isSeen s u ∧ s.labels[u].rank<s.labels[v].rank

theorem sem_initial (g : Graph n m) (roots : List (Fin n)) : LabelSem g (initial roots) := by
  constructor <;> intro u
  · intro h; simp [isSeen,initial] at h
  · intro v h; simp [isSeen,initial] at h
  · intro h; simp [isSeen,initial] at h

theorem sem_same_rows (g : Graph n m) (s t : State n m)
    (h : LabelSem g s) (rows : t.labels=s.labels) (steps : s.steps≤t.steps) :
    LabelSem g t := by
  constructor
  · intro v hv
    have hv' : isSeen s v := by simpa [isSeen,rows] using hv
    obtain ⟨a,b,c,d,e⟩ := h.sound v hv'
    exact ⟨by simpa [rows] using a,by simpa [isSeen,rows] using b,
      by simpa [rows] using c,by simpa [rows] using d,by rw [rows];omega⟩
  · intro u v hu hv hs
    have hu' : isSeen s u := by simpa [isSeen,rows] using hu
    have hv' : isSeen s v := by simpa [isSeen,rows] using hv
    simpa [rows] using h.uniform u v hu' hv' hs
  · intro v hv u h1 h2
    have hv' : isSeen s v := by simpa [isSeen,rows] using hv
    simpa [isSeen,rows] using h.pred v hv' u h1 h2

theorem sem_mark (g : Graph n m) (s t : State n m) (h : LabelSem g s)
    (v r : Fin n) (k : Nat) (e : Option (Fin m)) (dep : Nat)
    (hv : ¬isSeen s v) (hscc : sameScc g v r)
    (hr : r=v ∨ (isSeen s r ∧ s.labels[r].root=r ∧ s.labels[r].rank=k))
    (ht : k<s.steps+1)
    (hSame : ∀ u, isSeen s u → sameScc g v u → s.labels[u].root=r)
    (hPred : ∀ u, Reach g u v → ¬Reach g v u → isSeen s u ∧ s.labels[u].rank<k)
    (rows : t.labels=s.labels.set v.val ⟨true,r,k,e,dep⟩) (steps : t.steps=s.steps+1) :
    LabelSem g t := by
  let lab : Label n m := ⟨true,r,k,e,dep⟩
  have hfalse : s.labels[v].seen=false := by
    change ¬s.labels[v].seen=true at hv
    cases he : s.labels[v].seen
    · rfl
    · exact False.elim (hv he)
  have new : t.labels[v]=lab := by
    rw [rows]
    change (s.labels.set v.val lab)[v.val]=lab
    simp
  have keep : ∀ u, isSeen s u → t.labels[u]=s.labels[u] := by
    intro u hu
    rw [rows]
    exact update_keep s.labels v lab hfalse u hu
  have keepSeen : ∀ u, isSeen s u → isSeen t u := by
    intro u hu
    change t.labels[u].seen=true
    rw [keep u hu]
    exact hu
  have seenSplit : ∀ u, isSeen t u → u=v ∨ isSeen s u := by
    intro u hu
    change t.labels[u].seen=true at hu
    rw [rows] at hu
    exact seen_update_split s.labels v u lab hu
  have newSeen : isSeen t v := by change t.labels[v].seen=true; rw [new]
  have newRoot : t.labels[r].root=r ∧ t.labels[r].rank=k ∧ isSeen t r := by
    rcases hr with eq | ⟨hs,he,hk⟩
    · subst r
      rw [new]
      exact ⟨rfl,rfl,newSeen⟩
    · rw [keep r hs]
      exact ⟨he,hk,keepSeen r hs⟩
  constructor
  · intro u hu
    rcases seenSplit u hu with eq | old
    · subst u
      rw [new]
      exact ⟨hscc,newRoot.2.2,newRoot.1,newRoot.2.1,by simpa [lab,steps] using ht⟩
    · obtain ⟨a,b,c,d,hh⟩ := h.sound u old
      rw [keep u old]
      have hk : t.labels.get s.labels[u].root = s.labels.get s.labels[u].root := keep _ b
      rw [hk]
      exact ⟨a,keepSeen _ b,c,d,by rw [steps];omega⟩
  · intro u w hu hw hS
    rcases seenSplit u hu with eq | old <;> rcases seenSplit w hw with eq2 | old2
    · subst u;subst w;rfl
    · subst u
      rw [new,keep w old2]
      exact (hSame w old2 hS).symm
    · subst w
      rw [keep u old,new]
      exact hSame u old ⟨hS.2,hS.1⟩
    · rw [keep u old,keep w old2]
      exact h.uniform u w old old2 hS
  · intro u hu w hwu hn
    rcases seenSplit u hu with eq | old
    · subst u
      obtain ⟨hSeen,hRank⟩ := hPred w hwu hn
      rw [keep w hSeen,new]
      exact ⟨keepSeen w hSeen,hRank⟩
    · obtain ⟨hSeen,hRank⟩ := h.pred u old w hwu hn
      rw [keep w hSeen,keep u old]
      exact ⟨keepSeen w hSeen,hRank⟩

structure RevInv (g : Graph n m) (adj : Adj n m) (s : State n m) : Prop where
  semantic : LabelSem g s
  forest : Forest g adj true none s
  fence : rootFence s.pending
  suffix : rootSuffix (firstOrder g) s
  edges : edgeInv g adj true s
  location : ∀ v, isSeen s v → located s v

theorem init_rev (g : Graph n m) (adj : Adj n m) :
    RevInv g adj (initial (firstOrder g)) :=
  ⟨sem_initial g _,initial_forest g adj true none _ (by simp [RootFits]),
    initial_fence _,initial_suffix _,initial_edgeInv g adj true _,initial_location _⟩

theorem root_mark_sem (g : Graph n m) (adj : Adj n m) (ex : ArcExact g adj true)
    (s : State n m) (h : RevInv g adj s) (v : Fin n) (e : Option (Fin m)) (d : Nat)
    (rest : List (Task n m)) (hp : s.pending=Task.enter v none e d::rest)
    (hv : s.labels[v].seen=false) :
    LabelSem g (step g adj true none s) := by
  have hn : ¬isSeen s v := by intro h; change s.labels[v].seen=true at h;rw [hv] at h;contradiction
  have hsame : ∀ u, isSeen s u → sameScc g v u → s.labels[u].root=v := by
    intro u hu hs
    exact False.elim ((new_root_same_unseen g adj ex s v u e d rest hp h.fence h.edges h.location hn hs) hu)
  have hpred : ∀ u, Reach g u v → ¬Reach g v u → isSeen s u ∧ s.labels[u].rank<s.steps := by
    intro u h1 h2
    have hSeen := new_root_predecessor_seen g adj ex s v u e d rest hp h.fence h.suffix h.edges h.location h1 h2
    exact ⟨hSeen,(h.semantic.sound u hSeen).2.2.2.2⟩
  apply sem_mark g s _ h.semantic v v s.steps e d hn ⟨Reach.same,Reach.same⟩ (Or.inl rfl) (by omega) hsame hpred
  · simp only [step,hp,hv,Bool.false_eq_true,if_false] <;> rfl
  · simp only [step,hp,hv,Bool.false_eq_true,if_false] <;> rfl

theorem child_mark_sem (g : Graph n m) (adj : Adj n m) (s : State n m)
    (h : RevInv g adj s) (v r : Fin n) (k : Nat) (e : Option (Fin m)) (d : Nat)
    (rest : List (Task n m)) (hp : s.pending=Task.enter v (some (r,k)) e d::rest)
    (hv : s.labels[v].seen=false) :
    LabelSem g (step g adj true none s) := by
  have hn : ¬isSeen s v := by intro h; change s.labels[v].seen=true at h;rw [hv] at h;contradiction
  obtain ⟨_,f,ef,edges⟩ := h.forest.enters v (some (r,k)) e d (by rw [hp];exact List.mem_cons_self)
  let u := source g true f
  have hu : isSeen s u := edges.2.1
  have hur : s.labels[u].root=r := edges.2.2.1
  have huk : s.labels[u].rank=k := edges.2.2.2.1
  obtain ⟨hScc,hr,hfix,hrank,hlt⟩ := h.semantic.sound u hu
  rw [hur] at hScc hr hfix hrank
  rw [huk] at hrank hlt
  change s.labels[r].rank=k at hrank
  have hArc : arc g v u := ⟨f,Prod.ext edges.1 rfl⟩
  have hvr : Reach g v r := reach_trans (Reach.extend Reach.same hArc) hScc.1
  have hrv : Reach g r v := by
    apply Classical.byContradiction
    intro hnot
    exact hn ((h.semantic.pred r hr v hvr hnot).1)
  have hSame : ∀ w, isSeen s w → sameScc g v w → s.labels[w].root=r := by
    intro w hw hsw
    have hs : sameScc g w r := ⟨reach_trans hsw.2 hvr,reach_trans hrv hsw.1⟩
    exact (h.semantic.uniform w r hw hr hs).trans hfix
  have hPred : ∀ w, Reach g w v → ¬Reach g v w → isSeen s w ∧ s.labels[w].rank<k := by
    intro w h1 h2
    have hwr : Reach g w r := reach_trans h1 hvr
    have hnot : ¬Reach g r w := fun q => h2 (reach_trans hvr q)
    have hh := h.semantic.pred r hr w hwr hnot
    rw [hrank] at hh
    exact hh
  apply sem_mark g s _ h.semantic v r k e d hn ⟨hvr,hrv⟩ (Or.inr ⟨hr,hfix,hrank⟩)
    (by omega) hSame hPred
  · simp only [step,hp,hv,Bool.false_eq_true,if_false] <;> rfl
  · simp only [step,hp,hv,Bool.false_eq_true,if_false] <;> rfl

theorem step_rev_sem (g : Graph n m) (adj : Adj n m) (ex : ArcExact g adj true)
    (s : State n m) (h : RevInv g adj s) :
    LabelSem g (step g adj true none s) := by
  cases hp : s.pending with
  | nil => simpa [step,hp] using h.semantic
  | cons t rest =>
    cases t with
    | enter v rk e d =>
      cases hv : s.labels[v].seen with
      | true =>
        apply sem_same_rows g s _ h.semantic
        · simp only [step,hp,hv,if_true]
        · simp only [step,hp,hv,if_true]; omega
      | false =>
        cases rk with
        | none => exact root_mark_sem g adj ex s h v e d rest hp hv
        | some pair =>
          rcases pair with ⟨r,k⟩
          exact child_mark_sem g adj s h v r k e d rest hp hv
    | scan v es =>
      cases es with
      | nil =>
        apply sem_same_rows g s _ h.semantic <;> simp [step,hp]
      | cons e es =>
        apply sem_same_rows g s _ h.semantic <;> simp [step,hp]

theorem step_rev (g : Graph n m) (adj : Adj n m) (ex : ArcExact g adj true)
    (s : State n m) (h : RevInv g adj s) :
    RevInv g adj (step g adj true none s) :=
  ⟨step_rev_sem g adj ex s h,step_forest g adj true none ex s h.forest,
    step_fence g adj s h.fence,step_suffix g adj s (firstOrder g) h.suffix,
    step_edgeInv g adj true s h.edges,step_location g adj true none s h.location⟩

theorem run_rev (g : Graph n m) (adj : Adj n m) (ex : ArcExact g adj true)
    (fuel : Nat) (s : State n m) (h : RevInv g adj s) :
    RevInv g adj (run g adj true none fuel s) := by
  induction fuel generalizing s with
  | zero => exact h
  | succ fuel ih =>
    unfold run
    split
    · exact h
    · exact ih _ (step_rev g adj ex s h)

def second (g : Graph n m) : State n m :=
  pass g (scatter g).2 true none (firstOrder g)

def classes (g : Graph n m) : Vector (Fin n) n :=
  Vector.ofFn fun v => (second g).labels[v].root

theorem second_all_seen (g : Graph n m) (v : Fin n) : isSeen (second g) v := by
  apply pass_roots_seen g (scatter g).2 true none (firstOrder g) v
  · exact pass_finish_vertices ..
  · exact (scatter_degree g).2
  · exact first_all_finish g v

theorem second_sem (g : Graph n m) : LabelSem g (second g) :=
  (run_rev g (scatter g).2 (scatter_exact g).2 (2*n+2*m)
    (initial (firstOrder g)) (init_rev g (scatter g).2)).semantic

theorem class_row (g : Graph n m) (v : Fin n) :
    (classes g)[v] = (second g).labels[v].root := by simp [classes]

theorem class_fixed (g : Graph n m) (v : Fin n) : (classes g)[(classes g)[v]] = (classes g)[v] := by
  have h := (second_sem g).sound v (second_all_seen g v)
  simpa [classes] using h.2.2.1

theorem class_accurate (g : Graph n m) (u v : Fin n) :
    (classes g)[u]=(classes g)[v] ↔ Reach g u v ∧ Reach g v u := by
  have h := second_sem g
  have hu := second_all_seen g u
  have hv := second_all_seen g v
  rw [class_row g u,class_row g v]
  constructor
  · intro eq
    have h1 := (h.sound u hu).1
    have h2 := (h.sound v hv).1
    rw [eq] at h1
    exact ⟨reach_trans h1.1 h2.2,reach_trans h2.1 h1.2⟩
  · exact h.uniform u v hu hv

theorem class_ranked (g : Graph n m) (i : Fin m) :
    (classes g)[g.edges[i].1]=(classes g)[g.edges[i].2] ∨
    (second g).labels[(classes g)[g.edges[i].1]].rank <
    (second g).labels[(classes g)[g.edges[i].2]].rank := by
  let u := g.edges[i].1
  let v := g.edges[i].2
  have h := second_sem g
  have hu := second_all_seen g u
  have hv := second_all_seen g v
  have he : Reach g u v := Reach.extend Reach.same ⟨i,Prod.eta _⟩
  classical
  by_cases back : Reach g v u
  · exact Or.inl ((class_accurate g u v).mpr ⟨he,back⟩)
  · right
    have hlt := (h.pred v hv u he back).2
    have h1 := (h.sound u hu).2.2.2.1
    have h2 := (h.sound v hv).2.2.2.1
    change ((second g).labels.get ((classes g)[u])).rank <
      ((second g).labels.get ((classes g)[v])).rank
    rw [class_row g u,class_row g v,h1,h2]
    exact hlt

end Route4ReverseLabels116
