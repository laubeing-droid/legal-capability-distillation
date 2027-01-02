import CandidateLoop73

namespace CandidateCost73
open CramerMeter73 IntegerCramer73 CandidateLoop73 QCone73 JetBound28

theorem combine_bound {α : Type} (f : α→Work) (xs : List α) (s : Work)
    (h : ∀ x∈xs,bounded (f x)) (hs : bounded s) : bounded (combineWork f xs s) := by
  induction xs generalizing s with
  | nil=>exact hs
  | cons x xs ih=>
    exact ih _ (fun j hj=>h j (List.mem_cons_of_mem _ hj))
      (seq_bound hs (h x List.mem_cons_self))

theorem clear_bound {m : Nat} (a : Fin m→ℚ) (j : Fin m) : bounded (clearRun a j).work := by
  unfold clearRun
  apply prodRun_bound
  · intro i hi;exact Nat.zero_le _
  · exact Nat.zero_le _

theorem prep_bound {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ) :
    bounded (prepWork (prepare a b)) := by
  unfold prepWork
  apply combine_bound
  · intro x hx
    simpa [prepare] using clear_bound (augRow (a x.1) (b x.1)) x.2
  · exact Nat.zero_le _

theorem dot_bound {d : Nat} (a b : Fin d→Int) : bounded (dotRun a b).work := by
  unfold dotRun; apply sumRun_bound
  · intro i hi;exact mulM_bound _ _
  · exact Nat.zero_le _

theorem solve_bound {s d : Nat} (t : Bank s d) (pick : Fin d→Fin s) :
    bounded (solveRun t pick).2 := by
  unfold solveRun
  dsimp only
  split
  · exact detRun_bound _ _ _
  · apply seq_bound _ (one_bound _ _ _ _)
    apply combine_bound
    · intro i hi
      apply hold_bound
      simpa [numerators] using detRun_bound d 0 ((selectedA t pick).updateCol i (selectedB t pick))
    · exact detRun_bound _ _ _

theorem solve_visits {s d : Nat} (t : Bank s d) (pick : Fin d→Fin s) :
    (solveRun t pick).2.visits≤(d+1)*detVisits d+1 := by
  unfold solveRun
  dsimp only
  split
  · rw [detRun_visits,Nat.add_mul,Nat.one_mul];omega
  · simp only [Work.seq,Work.one,combineWork_visits,detRun_visits,Work.hold]
    rw [show (fun j : Fin d=>(numerators (selectedA t pick) (selectedB t pick))[j].work.visits)=fun _=>detVisits d by
      funext i;simp [numerators,detRun_visits]]
    rw [List.map_const',List.sum_replicate_nat,List.length_finRange,Nat.add_mul,Nat.one_mul]
    omega

theorem row_bound {s d : Nat} (t : Bank s d) (i : Fin s) (p : RawPoint d) :
    bounded (checkPrepared t i p).2 := by
  exact seq_bound (seq_bound (dot_bound _ _) (mulM_bound _ _)) (one_bound _ _ _ _)

theorem all_check_bound {s d : Nat} (t : Bank s d) (p : RawPoint d) (is : List (Fin s))
    (ok : Bool) (w : Work) (h : bounded w) : bounded (checks t p is ok w).2 := by
  induction is generalizing w ok with
  | nil=>exact h
  | cons i is ih=>exact ih _ _ (seq_bound h (row_bound _ _ _))

def solveCap (s d : Nat) : Nat := (d+1)*detVisits d+1+s*(2*d+2)
def perCandidate (s d : Nat) : Nat := solveCap s d+2*d+4

theorem candidate_bound {s d : Nat} (t : Bank s d) (pick : Fin d→Fin s) :
    bounded (candidateRun t pick).2 := by
  unfold candidateRun
  dsimp only
  cases e:(solveRun t pick).1 with
  | none=>exact solve_bound _ _
  | some p=>exact all_check_bound _ _ _ _ _ (solve_bound _ _)

theorem candidate_visits {s d : Nat} (t : Bank s d) (pick : Fin d→Fin s) :
    (candidateRun t pick).2.visits≤solveCap s d := by
  unfold candidateRun solveCap
  dsimp only
  cases e:(solveRun t pick).1 with
  | none=>exact (solve_visits t pick).trans (Nat.le_add_right _ _)
  | some p=>
    change (checks t p (List.finRange s) true (solveRun t pick).2).2.visits≤_
    rw [checks_visits,List.length_finRange]
    exact Nat.add_le_add_right (solve_visits _ _) _

theorem pick_bound {s d : Nat} (t : Bank s d) (xs : List (Fin s)) :
    bounded (pickRun t xs).2 := by
  unfold pickRun
  split
  · exact candidate_bound _ _
  · exact Nat.zero_le _

theorem pick_visits {s d : Nat} (t : Bank s d) (xs : List (Fin s)) :
    (pickRun t xs).2.visits≤solveCap s d := by
  unfold pickRun
  split
  · exact candidate_visits _ _
  · exact Nat.zero_le _

theorem score_bound (n o : Score) : bounded (greaterRun n o).2 :=
  seq_bound (seq_bound (mulM_bound _ _) (mulM_bound _ _)) (one_bound _ _ _ _)

theorem score_visits (n o : Score) : (greaterRun n o).2.visits=3 := rfl

theorem update_bound {d : Nat} (obj : Objective d) (p : RawPoint d) (z : Scan d)
    (h : bounded z.work) : bounded (updateBest obj p z).work := by
  have b:=seq_bound (seq_bound h (dot_bound (fun i : Fin d=>obj.coefs[i].value) p.num))
      (mulM_bound obj.denom.value p.den)
  unfold updateBest
  dsimp only
  split
  · exact b
  · exact seq_bound b (score_bound _ _)

theorem update_visits {d : Nat} (obj : Objective d) (p : RawPoint d) (z : Scan d) :
    (updateBest obj p z).work.visits≤z.work.visits+2*d+4 := by
  unfold updateBest
  dsimp only
  split <;> simp [evalGoal,Work.seq,(dotRun_exact _ _).2,(mulM_exact _ _).2.1,score_visits]

theorem scan_bound {s d : Nat} (t : Bank s d) (obj : Objective d)
    (xs : List (List (Fin s))) (z : Scan d) (h : bounded z.work) :
    bounded (scan t obj xs z).work := by
  induction xs generalizing z with
  | nil=>exact h
  | cons p ps ih=>
    rw [scan]
    apply ih
    cases e:(pickRun t p).1 with
    | none=>exact seq_bound h (pick_bound _ _)
    | some v=>exact update_bound _ _ _ (seq_bound h (pick_bound _ _))

theorem scan_visits {s d : Nat} (t : Bank s d) (obj : Objective d)
    (xs : List (List (Fin s))) (z : Scan d) :
    (scan t obj xs z).work.visits≤z.work.visits+xs.length*perCandidate s d := by
  induction xs generalizing z with
  | nil=>simp [scan]
  | cons p ps ih=>
    rw [scan]
    apply le_trans (ih _)
    have hp:=pick_visits t p
    cases e:(pickRun t p).1 with
    | none=>simp [Work.seq,perCandidate,Nat.add_mul];omega
    | some v=>
      have h:=update_visits obj v {z with attempts:=z.attempts+1,work:=z.work.seq (pickRun t p).2}
      change (updateBest obj v {z with attempts:=z.attempts+1,work:=z.work.seq (pickRun t p).2}).work.visits+ps.length*perCandidate s d ≤ _
      have h2 : (updateBest obj v {z with attempts:=z.attempts+1,work:=z.work.seq (pickRun t p).2}).work.visits ≤ z.work.visits+(pickRun t p).2.visits+2*d+4 := h
      rw [List.length_cons,Nat.add_mul,Nat.one_mul]
      unfold perCandidate at *
      omega

def flagCap (s d : Nat) : Nat := s*(d+1)*d+s.choose d*perCandidate s d

theorem flag_bound {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ) (obj : Objective d)
    (z : Scan d) (h : bounded z.work) : bounded (runFlag a b obj z).work :=
  scan_bound _ _ _ _ (seq_bound h (prep_bound a b))

theorem flag_visits {s d : Nat} (a : Fin s→Fin d→ℚ) (b : Fin s→ℚ) (obj : Objective d)
    (z : Scan d) : (runFlag a b obj z).work.visits≤z.work.visits+flagCap s d := by
  unfold runFlag flagCap
  apply le_trans (scan_visits _ _ _ _)
  simp [Work.seq,prepare_visits,picks_exact_count,Nat.add_assoc]

theorem flags_bound {s d : Nat} (a : QPiece→Fin s→Fin d→ℚ) (b : QPiece→Fin s→ℚ)
    (obj : QPiece→Objective d) (fs : List QPiece) (z : Scan d) (h : bounded z.work) :
    bounded (runFlags a b obj fs z).work := by
  induction fs generalizing z with
  | nil=>exact h
  | cons f fs ih=>exact ih _ (flag_bound _ _ _ _ h)

theorem flags_visits {s d : Nat} (a : QPiece→Fin s→Fin d→ℚ) (b : QPiece→Fin s→ℚ)
    (obj : QPiece→Objective d) (fs : List QPiece) (z : Scan d) :
    (runFlags a b obj fs z).work.visits≤z.work.visits+fs.length*flagCap s d := by
  induction fs generalizing z with
  | nil=>simp [runFlags]
  | cons f fs ih=>
    exact (ih _).trans (by have h:=flag_visits (a f) (b f) (obj f) z;simp [Nat.add_mul];omega)

theorem cones_bound {n s d : Nat} (u : JetBound28.Vec ℚ) (ops : List (Op ℚ))
    (a : Fin n→QPiece→Fin s→Fin d→ℚ) (b : Fin n→QPiece→Fin s→ℚ)
    (obj : Fin n→QPiece→Objective d) (is : List (Fin n)) (z : Scan d) (h : bounded z.work) :
    bounded (runCones u ops a b obj is z).work := by
  induction is generalizing z with
  | nil=>exact h
  | cons i is ih=>exact ih _ (flags_bound _ _ _ _ _ h)

theorem cones_visits {n s d : Nat} (u : JetBound28.Vec ℚ) (ops : List (Op ℚ))
    (a : Fin n→QPiece→Fin s→Fin d→ℚ) (b : Fin n→QPiece→Fin s→ℚ)
    (obj : Fin n→QPiece→Objective d) (is : List (Fin n)) (z : Scan d) :
    (runCones u ops a b obj is z).work.visits≤z.work.visits+is.length*2^FlagCount73.zeroGates ops u*flagCap s d := by
  induction is generalizing z with
  | nil=>simp [runCones]
  | cons i is ih=>
    apply (ih _).trans
    have h:=flags_visits (a i) (b i) (obj i) (qCover u ops) z
    rw [FlagCount73.actual_flags] at h
    simp only [List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

theorem actual_loop_bit_budget {n s d : Nat} (u : JetBound28.Vec ℚ) (ops : List (Op ℚ))
    (a : Fin n→QPiece→Fin s→Fin d→ℚ) (b : Fin n→QPiece→Fin s→ℚ)
    (obj : Fin n→QPiece→Objective d) :
    let w:=(runCones u ops a b obj (List.finRange n) ⟨none,0,Work.zero⟩).work
    w.bits≤n*2^FlagCount73.zeroGates ops u*flagCap s d*w.maxFee := by
  dsimp only
  apply (cones_bound _ _ _ _ _ _ _ (Nat.zero_le _)).trans
  apply Nat.mul_le_mul_right
  simpa [Work.zero] using cones_visits u ops a b obj (List.finRange n) ⟨none,0,Work.zero⟩

end CandidateCost73
