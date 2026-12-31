import LiveChoice

namespace ActualDepth
open Frontier17 LawfulTree RiskValue LiveChoice
open Inquiry15 (total)

-- Replace unvisited subtrees with a lawful leaf. Observed transcripts
-- include every repeated key, its reply and the eventual command.
def trim (i : Nat) : Nat → Plan → Plan
  | _, .finish k => .finish k
  | 0, .ask .. => .finish i
  | n+1, .ask k y z => .ask k (trim i n y) (trim i n z)

theorem guarded (a : Terms) (i m n : Nat) (p : Plan) (legal : i ∈ a.ids)
    (ok : Safe a n p) : Safe a m (trim i m p) := by
  induction p generalizing n m with
  | finish k => cases m <;> cases n <;> exact ok
  | ask k y z iy iz =>
    cases n with
    | zero => contradiction
    | succ n =>
      cases m with
      | zero => exact legal
      | succ m => exact ⟨ok.1,ok.2.1,iy m n ok.2.2.1,iz m n ok.2.2.2⟩

theorem unchanged (i m : Nat) (p : Plan) (w : World) (len : (run w p).2.length ≤ m) :
    run w (trim i m p) = run w p := by
  induction p generalizing m with
  | finish k => cases m <;> rfl
  | ask k y z iy iz =>
    cases m with
    | zero => simp [run] at len
    | succ m =>
      cases b : w k <;> simp [run,b,trim] at len ⊢
      · simp [iz m len]
      · simp [iy m len]

private theorem sums (ws : List World) (f g : World → Rat)
    (eq : ∀ w ∈ ws, f w = g w) : total ws f = total ws g := by
  induction ws with
  | nil => rfl
  | cons w ws ih =>
    rw [total,total,eq w List.mem_cons_self,ih (fun v m => eq v (List.mem_cons_of_mem _ m))]

theorem preserve (j : Job) (ts : List Nat) (m n : Nat) (p q : Plan)
    (ok : Fit j ts n p) (safe : Safe j.c.terms m q)
    (same : ∀ ws ∈ groups j.c, ∀ w ∈ ws, run w q = run w p) :
    Fit j ts m q ∧ worst j.c q = worst j.c p := by
  have effect (ws) (a : ws ∈ groups j.c) : risk j.c q ws = risk j.c p ws ∧
      score j.c q ws = score j.c p ws := by
    rw [risk,risk,accounting,accounting]
    constructor
    · congr 1
      exact sums _ _ _ (fun w h => by rw [loss,loss,same _ a w h])
    · congr 1
      congr 1
      · exact sums _ _ _ (fun w h => by rw [same _ a w h])
      · exact sums _ _ _ (fun w h => by rw [same _ a w h])
  refine ⟨⟨⟨safe,?_⟩,?_⟩,?_⟩
  · intro ws a
    obtain ⟨ne,h,b⟩ := ok.1.2 ws a
    refine ⟨ne,?_,by rwa [(effect _ a).1]⟩
    intro w hw
    have := h w hw
    rw [gate] at this ⊢
    rwa [same _ a w hw]
  · have r := ok.2
    simp only [LiveChoice.ready,Bool.and_eq_true,List.all_eq_true] at r ⊢
    exact ⟨r.1,fun ws a w hw => by rw [same _ a w hw]; exact r.2 ws a w hw⟩
  · obtain ⟨l,v,hv,e⟩ := floorSpec (score j.c p) j.c.first j.c.others
    obtain ⟨r,u,hu,f⟩ := floorSpec (score j.c q) j.c.first j.c.others
    unfold worst
    apply Rat.le_antisymm
    · rw [e,← (effect _ hv).2]; exact r _ hv
    · rw [f,(effect _ hu).2]; exact l _ hu

-- Strict gain requires a longer actual inquiry in a represented row,
-- even if some branches never occur in the declared populations.
theorem reached (j : Job) (ts : List Nat) (m n : Nat) (b p : Plan)
    (win : b ∈ selectAll j ts m) (ok : Fit j ts n p)
    (gain : worst j.c b < worst j.c p) :
    ∃ ws ∈ groups j.c, ∃ w ∈ ws, m < (run w p).2.length := by
  apply Classical.byContradiction
  intro bad
  let i := (run (fun _ => false) p).1
  have legal : i ∈ j.c.terms.ids := (LawfulTree.replay _ _ _ ok.1.1 _).2.1
  have eq (ws) (a : ws ∈ groups j.c) (w) (h : w ∈ ws) :
      run w (trim i m p) = run w p :=
    unchanged i m p w (Nat.le_of_not_gt (fun g => bad ⟨ws,a,w,h,g⟩))
  obtain ⟨fits,e⟩ := preserve j ts m n p _ ok (guarded _ i _ _ _ legal ok.1.1) eq
  have z := ((exactChoice _ _ _ _).mp win).2 _ fits
  rw [e] at z
  exact Rat.not_le.mpr gain z

end ActualDepth
