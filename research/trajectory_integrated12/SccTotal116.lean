import ThirdCert116
import Route4ReverseLabels116
namespace SccTotal116
open Route4LinearSccCert116 Route4Kosaraju116

/-- Actual second-pass semantics, both actual parent certificates, and strict
cross-component rank establish acceptance of the actual three-pass producer.
No acceptance or component oracle is an input. -/
theorem unconditional_check (g : Graph n m) : (check g (produce g).cert).1=true := by
  apply ThirdCert116.check_produce
  · exact Route4ReverseLabels116.class_fixed g
  · exact Route4ReverseLabels116.class_accurate g
  · exact Route4ReverseLabels116.class_ranked g

theorem unconditional_total (g : Graph n m) : (solve g).1=some (produce g).cert := by
  apply ThirdCert116.solve_total
  · exact Route4ReverseLabels116.class_fixed g
  · exact Route4ReverseLabels116.class_accurate g
  · exact Route4ReverseLabels116.class_ranked g

/-- Exact end-to-end SCC partition and explicit unit-word linear charge,
including all graph passes and the actual checker. -/
theorem total_exact_linear (g : Graph n m) :
    ∃ c : Certificate n m, c=(produce g).cert ∧ (solve g).1=some c ∧
      (check g c).1=true ∧
      (∀ u v : Fin n, root c u=root c v ↔
        v.val∈Route4Scc116.component (oldGraph g).verts (Route4Scc116.relation (oldGraph g)) u.val) ∧
      (solve g).2=(produce g).charge+n+m ∧
      (solve g).2≤19*n+10*m := by
  have ch : (solve g).2=(produce g).charge+n+m := by
    change (produce g).charge+(check g (produce g).cert).2=(produce g).charge+n+m
    rw [check_count]
    omega
  exact ⟨(produce g).cert,rfl,unconditional_total g,unconditional_check g,
    fun u v=>solve_exact g _ (unconditional_total g) u v,ch,solve_bound g⟩

end SccTotal116
