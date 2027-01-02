import Std

namespace ConservativeHardGate

inductive Check where
  | passed | failed | unknown
deriving DecidableEq

-- A finite, explicitly nonempty set of compatible worlds is needed.
-- A route is deleted only when every surviving world has a known invalid gate.
def drop {W R : Type} (ws : List W) (checks : R → W → List Check) (r : R) : Bool :=
  !ws.isEmpty && ws.all (fun w => (checks r w).any (· == .failed))

def keep {W R : Type} (ws : List W) (checks : R → W → List Check) (rs : List R) :
    List R := rs.filter (fun r => !drop ws checks r)

theorem drop_iff {W R : Type} (ws : List W) (checks : R → W → List Check) (r : R) :
    drop ws checks r = true ↔ ws ≠ [] ∧
      ∀ w ∈ ws, Check.failed ∈ checks r w := by
  cases ws with
  | nil => simp [drop]
  | cons a ws => simp [drop,List.all_eq_true,List.any_eq_true]

theorem keep_iff {W R : Type} (ws : List W) (checks : R → W → List Check)
    (rs : List R) (r : R) :
    r ∈ keep ws checks rs ↔ r ∈ rs ∧ drop ws checks r = false := by
  simp [keep]

theorem cannot_prune_legal_world {W R : Type}
    (ws : List W) (checks : R → W → List Check) (legal : R → W → Prop)
    (sound : ∀ r w, w ∈ ws → Check.failed ∈ checks r w → ¬ legal r w)
    (rs : List R) (r : R) (hr : r ∈ rs) (w : W) (hw : w ∈ ws) (hl : legal r w) :
    r ∈ keep ws checks rs := by
  apply (keep_iff ws checks rs r).mpr
  refine ⟨hr,?_⟩
  cases h : drop ws checks r
  · rfl
  · exact False.elim (sound r w hw (((drop_iff ws checks r).mp h).2 w hw) hl)

theorem unknown_open_world_retains {W R : Type}
    (ws : List W) (checks : R → W → List Check)
    (rs : List R) (r : R) (hr : r ∈ rs)
    (w : W) (hw : w ∈ ws) (hn : Check.failed ∉ checks r w) :
    r ∈ keep ws checks rs := by
  apply (keep_iff ws checks rs r).mpr
  refine ⟨hr,?_⟩
  cases e : drop ws checks r
  · rfl
  · exact False.elim (hn (((drop_iff ws checks r).mp e).2 w hw))

theorem missing_compatible_set_not_exclusion {W R : Type}
    (checks : R → W → List Check) (rs : List R) :
    keep [] checks rs = rs := by simp [keep,drop]

theorem all_routes_open_zero_pruning {W R : Type}
    (ws : List W) (checks : R → W → List Check) (rs : List R)
    (h : ∀ r ∈ rs, ∃ w ∈ ws, Check.failed ∉ checks r w) :
    keep ws checks rs = rs := by
  unfold keep
  apply List.filter_eq_self.mpr
  intro r hr
  obtain ⟨w,hw,hn⟩ := h r hr
  have hm := (keep_iff ws checks rs r).mp
    (unknown_open_world_retains ws checks rs r hr w hw hn)
  simp [hm.2]

-- Four possible routes with no exclusion. No positive universal prune rate.
theorem zero_prune_counterexample :
    keep [0,1] (fun (_ : Nat) (_ : Nat) => [.unknown,.passed]) [0,1,2,3] =
      [0,1,2,3] := by decide

-- Same route fails in one world, yet its unconfirmed exception in another
-- forbids pruning (e.g. an arbitration agreement might be waived).
theorem exception_counterexample :
    keep [0,1] (fun (_ : Nat) w => if w = (0 : Nat) then [.failed] else [.unknown]) [7]
      = [7] := by decide

-- A known failed gate can differ across worlds, still every compatible
-- world is invalid even if there is no single common failed gate.
theorem different_failed_gates :
    keep [0,1] (fun (_ : Nat) w =>
      if w = (0 : Nat) then [.failed,.passed] else [.passed,.failed]) [7] = [] := by decide

end ConservativeHardGate
