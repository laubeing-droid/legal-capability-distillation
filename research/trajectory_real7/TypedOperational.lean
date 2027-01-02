import TypedFactor
import Mathlib.Logic.Function.Basic
open scoped BigOperators
namespace TypedOperational
open TypedFactor
variable {n : Nat} (D : Vertex n→Type) [∀ i,Fintype (D i)]

/-- Operational evaluator. Each row is evaluated once in topological
order and its typed result saved. The arbitrary seed supplies placeholders
only; no already-known solution is required. Later rows read saved parents. -/
def runPrefix (g : DAG D) (seed : Assignment D) : Nat→Assignment D
  | 0=>seed
  | k+1 =>
    let s := runPrefix g seed k
    if hk : k<n then
      let i : Vertex n := ⟨k,hk⟩
      let v := gateEval D (g i) s
      Function.update s i v
    else s

theorem prefix_exact (g : DAG D) (seed : Assignment D) (k : Nat) (i : Vertex n)
    (h : i.val<k) : runPrefix D g seed k i=forward D g i := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    by_cases hk : k<n
    · rw [runPrefix,dif_pos hk]
      by_cases hi : i.val=k
      · have he : i=⟨k,hk⟩ := Fin.ext hi
        subst i
        rw [Function.update_self,forward_unfold]
        unfold gateEval
        congr 1
        funext j
        exact ih _ ((g ⟨k,hk⟩).topo j)
      · rw [Function.update_of_ne (fun he=>hi (congrArg Fin.val he))]
        exact ih i (by omega)
    · rw [runPrefix,dif_neg hk]
      exact ih i (by have hh := i.isLt; omega)

theorem operational_forward_exact (g : DAG D) (seed : Assignment D) :
    runPrefix D g seed n=forward D g := by
  funext i
  exact prefix_exact D g seed n i i.isLt

theorem operational_factors_exact (g : DAG D) (seed : Assignment D) :
    Satisfies D g (runPrefix D g seed n) :=
  (global_solution_iff D g _).mpr (operational_forward_exact D g seed)

structure Charge where
  visits : Nat
  ports : Nat
  gateWork : Nat
  deriving Repr

def runAccounted (g : DAG D) (seed : Assignment D) (opCost : Vertex n→Nat) :
    Nat→Assignment D×Charge
  | 0=>(seed,⟨0,0,0⟩)
  | k+1=>
    let prev := runAccounted g seed opCost k
    if hk : k<n then
      let i : Vertex n := ⟨k,hk⟩
      let v := gateEval D (g i) prev.1
      (Function.update prev.1 i v,⟨prev.2.visits+1,
        prev.2.ports+(g i).ports.length,prev.2.gateWork+opCost i⟩)
    else prev

theorem charged_result_exact (g : DAG D) (seed : Assignment D)
    (opCost : Vertex n→Nat) (k : Nat) :
    (runAccounted D g seed opCost k).1=runPrefix D g seed k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    by_cases hk : k<n <;> simp [runAccounted,runPrefix,hk,ih]

theorem row_visits_exact (g : DAG D) (seed : Assignment D)
    (opCost : Vertex n→Nat) (k : Nat) (hk : k≤n) :
    (runAccounted D g seed opCost k).2.visits=k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [runAccounted,show k<n by omega,ih (by omega)]

def atPort (g : DAG D) (k : Nat) : Nat :=
  if hk : k<n then (g ⟨k,hk⟩).ports.length else 0

def atGate (opCost : Vertex n→Nat) (k : Nat) : Nat :=
  if hk : k<n then opCost ⟨k,hk⟩ else 0

theorem port_visits_exact (g : DAG D) (seed : Assignment D)
    (opCost : Vertex n→Nat) (k : Nat) (hk : k≤n) :
    (runAccounted D g seed opCost k).2.ports=((List.range k).map (atPort D g)).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh : k<n := by omega
    simp [runAccounted,hh,ih (by omega),List.range_succ,atPort]

theorem gate_cost_exact (g : DAG D) (seed : Assignment D)
    (opCost : Vertex n→Nat) (k : Nat) (hk : k≤n) :
    (runAccounted D g seed opCost k).2.gateWork=((List.range k).map (atGate opCost)).sum := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hh : k<n := by omega
    simp [runAccounted,hh,ih (by omega),List.range_succ,atGate]

/-- Linked updates can cost up to n comparisons per saved-parent lookup.
This is a conservative structural bound, not a unit cost random-access claim. -/
theorem lookup_budget (g : DAG D) (seed : Assignment D) (opCost : Vertex n→Nat) :
    n*(runAccounted D g seed opCost n).2.ports =
      n*((List.range n).map (atPort D g)).sum := by
  rw [port_visits_exact D g seed opCost n (by omega)]

/-- One actual factor row per distinct typed assignment. Per-row cost
charges constructing each distinct value, each ordered input port AND
one supplied gate invocation cost. No gate-internal cost is assumed free. -/
def factorBudget {i : Vertex n} (g : Gate D i) (opCost : Nat) : Nat :=
    (localTable D g).card * ((parents D g).card + g.ports.length + opCost + 1)

theorem factor_budget_exact {i : Vertex n} (g : Gate D i) (opCost : Nat) :
    factorBudget D g opCost =
      (∏ p∈parents D g,Fintype.card (D p))*((parents D g).card+g.ports.length+opCost+1) := by
  rw [factorBudget,local_card]
  congr 1
  exact Finset.prod_coe_sort (parents D g) (fun p=>Fintype.card (D p))

def allFactorBudget (g : DAG D) (opCost : Vertex n→Nat) : Nat :=
  ∑ i,factorBudget D (g i) (opCost i)

theorem total_factor_budget (g : DAG D) (opCost : Vertex n→Nat) :
    allFactorBudget D g opCost =
      ∑ i,(∏ p∈parents D (g i),Fintype.card (D p)) *
        ((parents D (g i)).card+(g i).ports.length+opCost i+1) := by
  simp only [allFactorBudget,factor_budget_exact]

end TypedOperational
