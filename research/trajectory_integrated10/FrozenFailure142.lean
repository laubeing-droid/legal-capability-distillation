import FrozenBatchReplay
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum
namespace FrozenFailure142
open FrozenBatchReplay BudgetedBatchPreference

-- The serial time model uses one unit for every term. Actual measured H is
-- supplied, not inferred from the byte count. The denominator of the bound
-- is the remaining time after overhead, not the uncorrected total.
theorem serial_bandwidth (N B H T : ℚ) (hn : 0<N) (hb : 0<B) :
 H+72*N/B<T ↔ H<T ∧ 72*N/(T-H)<B := by
 have p : 0<72*N/B:=by positivity
 constructor
 · intro h
   have ht : H<T:=by linarith
   have dt : 0<T-H:=by linarith
   refine ⟨ht,(div_lt_iff₀ dt).mpr ?_⟩
   have a : 72*N/B<T-H:=by linarith
   have e:72*N<(T-H)*B:=(div_lt_iff₀ hb).mp a
   simpa [mul_comm] using e
 · rintro ⟨ht,h⟩
   have dt:0<T-H:=by linarith
   have a:= (div_lt_iff₀ dt).mp h
   have e : 72*N/B<T-H:=(div_lt_iff₀ hb).mpr (by simpa [mul_comm] using a)
   linarith

theorem raw_bandwidth_necessary (N B H T:ℚ) (hn:0<N) (hb:0<B) (hh:0≤H)
 (save:H+72*N/B<T) : 0<T ∧ 72*N/T<B := by
 have p : 0<72*N/B:=by positivity
 have t : 0<T:=by linarith
 refine ⟨t,(div_lt_iff₀ t).mpr ?_⟩
 have e : 72*N/B<T:=by linarith
 simpa [mul_comm] using (div_lt_iff₀ hb).mp e

theorem raw_bandwidth_counterexample :
 (72:ℚ)/2<48 ∧ 1+72/(48:ℚ)=5/2 ∧ ¬ 1+72/(48:ℚ)<2 := by norm_num

-- Same visible initial state, same goal, same positive one-unit cost, shared lock.
-- The success flag is supplied only by later reality, not available at selection.
def leftAction : Action := ⟨[],[7],[1],[0],1⟩
def rightAction : Action := ⟨[],[7],[1],[1],1⟩
def acts : List Action := [leftAction,rightAction]
def c : Catalog := ⟨fun _=>[],fun _ _ _=>1⟩
def start : Runtime := ⟨fun _=>0,[],1⟩
def isSuccess (world:Bool) (a:Action) : Bool :=
 if world then decide (a=rightAction) else decide (a=leftAction)
def trial (world:Bool) (b:Batch):Attempt:=⟨b,isSuccess world⟩

def outcome (world:Bool) (b:Batch):Bool :=
 ((next c acts start (trial world b)).map fun s=>reached [7] s.facts).getD false

theorem initial_choices : executable c acts start.facts start.budget = [[rightAction],[leftAction]] := by decide

theorem each_world_has_hindsight :
 outcome false [leftAction]=true ∧ outcome true [rightAction]=true := by decide

theorem actual_bad_world :
 outcome true [leftAction]=false ∧ outcome false [rightAction]=false := by decide

theorem no_preobserved_batch_succeeds_both (b:Batch) :
 ¬(outcome false b=true ∧ outcome true b=true) := by
 intro h
 have hb : b∈executable c acts start.facts start.budget:=by
   by_contra n
   have e : (executable c acts start.facts start.budget).contains b=false := by simpa using n
   unfold outcome next trial at h
   simp [n] at h
 rw [initial_choices] at hb
 simp at hb
 rcases hb with rfl|rfl <;> simp [actual_bad_world] at h

theorem valid_step_exhausts_budget (world:Bool) (b:Batch) (z:Runtime)
 (h:next c acts start (trial world b)=some z) : z.budget=0 := by
 have hb:=((next_spec c acts start (trial world b) z).mp h).1
 have e:= (executable_iff c acts start.facts start.budget b).mpr hb
 rw [initial_choices] at e
 simp at e
 have bill:cost b=1:=by rcases e with rfl|rfl <;> rfl
 have bud:=next_budget c acts start (trial world b) z h
 change z.budget+cost b=1 at bud
 omega

theorem no_retry_zero_budget (z:Runtime) (h:z.budget=0) (t:Attempt) :
 next c acts z t=none := by
 have ne : t.batch∉executable c acts z.facts z.budget:=by
   intro mem
   have m: t.batch∈candidates acts z.facts z.budget:=((executable_iff c acts z.facts z.budget t.batch).mp mem).1
   have p:=cand_pos acts z.facts z.budget t.batch m
   have cap:=((cand_iff acts z.facts z.budget t.batch).mp m).2.2
   omega
 have e : (executable c acts z.facts z.budget).contains t.batch=false:=by simpa using ne
 unfold next
 simp [ne]

end FrozenFailure142
