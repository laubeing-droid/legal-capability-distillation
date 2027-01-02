import PageOptimality
namespace PageExtras
open PageSchedule PageOptimality

theorem one_field_capacity_needs_more_pages (q : List Nat) (hcap : q.length≤1) :
    ¬ Complete independent 2 yes (chosenRun yes (fun _=>none) [q]) := by
  intro hc
  have h0 : Applicable independent yes 0 := (applicable_spec independent yes 0).mpr (by simp [independent])
  have h1 : Applicable independent yes 1 := (applicable_spec independent yes 1).mpr (by simp [independent])
  have a0 := hc 0 (by decide) h0
  have a1 := hc 1 (by decide) h1
  have m0 : 0∈q := by
    by_cases h : 0∈q
    · exact h
    ·
      simp [chosenRun,submitChosen,h] at a0
  have m1 : 1∈q := by
    by_cases h : 1∈q
    · exact h
    ·
      simp [chosenRun,submitChosen,h] at a1
  cases q with
  | nil => simp at m0
  | cons a rest =>
    have hr : rest.length=0 := by rw [List.length_cons] at hcap; omega
    have he : rest=[] := List.length_eq_zero_iff.mp hr
    subst rest
    simp at m0 m1
    omega

end PageExtras

namespace PageExtras
open PageSchedule PageOptimality

theorem greedy_page_nodup (D : Dependencies) (n : Nat) (s : Known) :
    (page D n s).Nodup :=
  List.Pairwise.filter (eligible D n s) List.nodup_range

theorem greedy_page_legal (D : Dependencies) (n : Nat) (s : Known) (h : page D n s≠[]) :
    legalPage D n s (page D n s) :=
  ⟨h,greedy_page_nodup D n s,fun _ hm=>hm⟩

end PageExtras
