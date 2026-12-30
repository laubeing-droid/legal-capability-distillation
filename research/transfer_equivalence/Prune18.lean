import Pack18

namespace Prune18
open Cell18 Graph18 LegalAnonymizer.Spec.DistillationBound

-- A single threshold in projection units. The changed coefficient pays
-- its *own* discrepancy, once per site, before any product is folded away.
def edit (cut : Nat) (r : Rule) :=
  match r.code with
  | .constant w =>
    if w.natAbs ≤ cut then { r with code := .constant 0, defect := r.defect + w.natAbs }
    else r
  | _ => r

def prune (cut : Nat) (l : Graph) := l.map (mapOp (edit cut))

theorem erase (cut : Nat) (r : Rule) (w : Int) (h : r.code = .constant w)
    (small : w.natAbs ≤ cut) :
    (edit cut r).code = .constant 0 ∧ (edit cut r).defect = r.defect + w.natAbs := by
  simp [edit,h,small]

theorem pay {X : Type} (m : Sem X) (cut : Nat) (r : Rule) (ok : Local m r) :
    Local m (edit cut r) := by
  cases h : r.code with
  | constant w =>
    by_cases small : w.natAbs ≤ cut
    · simp only [edit,h,if_pos small]
      intro x y a b
      have old := ok x y a b
      rw [h] at old
      have step := iabs_triangle (m.project (m.atom r.src x y)) w 0
      simp only [run] at old ⊢
      have cost : iabs (w-0) ≤ (w.natAbs : Int) := by unfold iabs; split <;> omega
      exact Int.le_trans step (by omega)
    · simpa only [edit,h,if_neg small] using ok
  | _ => simpa only [edit,h] using ok

theorem valid {X : Type} (m : Sem X) (cut : Nat) (l : Graph) (ok : Valid m l) :
    Valid m (prune cut l) := by
  intro n mem
  obtain ⟨p,h,rfl⟩ := List.mem_map.mp mem
  exact pay m cut p.op (ok p h)

theorem same (cut : Nat) (l : Graph) :
    source (prune cut l) = source l ∧
    ((lower (prune cut l)).map (fun n => Extract18.count n.op)).sum =
      ((lower l).map (fun n => Extract18.count n.op)).sum ∧
    (prune cut l).length = l.length := by
  have atNode (r : Rule) : (edit cut r).src = r.src ∧
      Extract18.count (edit cut r).code = Extract18.count r.code := by
    obtain ⟨op,code,l,r,e⟩ := r
    cases code with
    | constant w => by_cases small : w.natAbs ≤ cut <;> simp [edit,small,Extract18.count]
    | _ => exact ⟨rfl,rfl⟩
  induction l with
  | nil => exact ⟨rfl,rfl,rfl⟩
  | cons n l ih =>
    have z : mapOp Rule.src (mapOp (edit cut) n) = mapOp Rule.src n := by
      simp [mapOp,(atNode n.op).1]
    simp only [prune,source,lower,List.map_cons,List.sum_cons,List.length_cons] at ih ⊢
    rw [z,ih.1,ih.2.1,ih.2.2]
    simp [mapOp,(atNode n.op).2]

end Prune18
