import AdaptiveParityCost
import Std

namespace ActualOrderGap
inductive Gate where
  | barred | unverified | eligible
  deriving DecidableEq, Repr
inductive Result where
  | reject | unknown | award (amount : Nat)
  deriving DecidableEq, Repr

structure World where
  bits : Nat → Bool
  gate : Gate

inductive Tree where
  | leaf (result : Result)
  | checkBit (i : Nat) (zero one : Tree)
  | checkGate (barred unknown eligible : Tree)

def run (w : World) : Tree → Result × Nat
  | .leaf r => (r,0)
  | .checkBit i a b =>
      if w.bits i then
        let r := run w b
        (r.1,r.2+10)
      else
        let r := run w a
        (r.1,r.2+10)
  | .checkGate a b c =>
      match w.gate with
      | .barred => let r := run w a; (r.1,r.2+1)
      | .unverified => let r := run w b; (r.1,r.2+1)
      | .eligible => let r := run w c; (r.1,r.2+1)

def sumBits (w : World) (start : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => (if w.bits start then 1 else 0) + sumBits w (start+1) n

def dataTree (finish : Nat → Tree) (start acc : Nat) : Nat → Tree
  | 0 => finish acc
  | n+1 => .checkBit start
      (dataTree finish (start+1) acc n)
      (dataTree finish (start+1) (acc+1) n)

theorem data_tree_accounts_actual_path (finish : Nat → Tree) (w : World)
    (start acc n : Nat) :
    run w (dataTree finish start acc n) =
    let r := run w (finish (acc+sumBits w start n))
    (r.1,r.2+10*n) := by
  induction n generalizing start acc with
  | zero => simp [dataTree,sumBits]
  | succ n ih =>
      cases hb : w.bits start <;> simp [dataTree,run,hb,sumBits,ih,Nat.mul_succ,Nat.add_assoc]

def finalResult (w : World) (n : Nat) : Result :=
  match w.gate with
  | .barred => .reject
  | .unverified => .unknown
  | .eligible => .award (sumBits w 0 n)

def teacher (n : Nat) : Tree :=
  dataTree (fun a => .checkGate (.leaf .reject) (.leaf .unknown) (.leaf (.award a))) 0 0 n

def reordered (n : Nat) : Tree :=
  .checkGate (.leaf .reject) (.leaf .unknown) (dataTree (fun a => .leaf (.award a)) 0 0 n)

theorem teacher_exact (w : World) (n : Nat) :
    run w (teacher n) = (finalResult w n,10*n+1) := by
  rw [teacher,data_tree_accounts_actual_path]
  cases h : w.gate <;> simp [run,finalResult,h,Nat.add_comm]

theorem reordered_exact (w : World) (n : Nat) :
    run w (reordered n) = (finalResult w n,if w.gate = .eligible then 10*n+1 else 1) := by
  unfold reordered
  cases h : w.gate <;> simp [run,finalResult,h,data_tree_accounts_actual_path]

theorem same_actual_result (w : World) (n : Nat) :
    (run w (teacher n)).1 = (run w (reordered n)).1 := by rw [teacher_exact,reordered_exact]

theorem no_data_certificate_before_gate (bits : Nat → Bool) (n : Nat) :
    finalResult ⟨bits,.barred⟩ n ≠ finalResult ⟨bits,.unverified⟩ n := by simp [finalResult]

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

theorem exact_words_count (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [words,ih,Nat.pow_succ]; omega

theorem exact_words_complete (n : Nat) (w : List Bool) :
    w ∈ words n ↔ w.length = n := by
  induction n generalizing w with
  | zero => cases w <;> simp [words]
  | succ n ih =>
      cases w with
      | nil => simp [words]
      | cons b bs =>
        cases b <;> simp [words,List.mem_map,ih]

def asWorld (bits : List Bool) (gate : Gate) : World :=
  ⟨fun i => bits[i]?.getD false,gate⟩

def scenarios (bits : List Bool) : List (World × Nat) :=
  [(asWorld bits .barred,2),(asWorld bits .unverified,1),(asWorld bits .eligible,2)]

def population (n : Nat) := (words n).flatMap scenarios

def totalCost (t : Tree) (rows : List (World × Nat)) : Nat :=
  (rows.map fun x => x.2 * (run x.1 t).2).sum

theorem per_bits_teacher_mass (n : Nat) (bits : List Bool) :
    totalCost (teacher n) (scenarios bits) = 5*(10*n+1) := by
  simp [totalCost,scenarios,teacher_exact]; omega

theorem per_bits_reordered_mass (n : Nat) (bits : List Bool) :
    totalCost (reordered n) (scenarios bits) = 5*(4*n+1) := by
  simp [totalCost,scenarios,asWorld,reordered_exact]; omega

private theorem sumBlocks (t : Tree) (rows : List (List Bool)) (k : Nat)
    (h : ∀ w, totalCost t (scenarios w) = k) :
    totalCost t (rows.flatMap scenarios) = rows.length*k := by
  induction rows with
  | nil => simp [totalCost]
  | cons w ws ih =>
      simp only [List.flatMap_cons,totalCost,List.map_append,List.sum_append,List.length_cons] at *
      rw [h,ih,Nat.succ_mul]
      omega

theorem population_teacher (n : Nat) :
    totalCost (teacher n) (population n) = 2^n*(5*(10*n+1)) := by
  unfold population
  rw [sumBlocks _ _ _ (per_bits_teacher_mass _),exact_words_count]

theorem population_reordered (n : Nat) :
    totalCost (reordered n) (population n) = 2^n*(5*(4*n+1)) := by
  unfold population
  rw [sumBlocks _ _ _ (per_bits_reordered_mass _),exact_words_count]

theorem exact_population_gap (n : Nat) :
    totalCost (teacher n) (population n) =
      totalCost (reordered n) (population n) + 2^n*(5*(6*n)) := by
  rw [population_teacher,population_reordered,← Nat.mul_add,← Nat.mul_add]
  congr 2
  omega

theorem scenarios_total_weight (w : List Bool) :
    ((scenarios w).map Prod.snd).sum = 5 := rfl

theorem population_total_weight (n : Nat) :
    ((population n).map Prod.snd).sum = 2^n*5 := by
  have hm (ws : List (List Bool)) : ((ws.flatMap scenarios).map Prod.snd).sum = ws.length*5 := by
    induction ws with
    | nil => rfl
    | cons w ws ih => simp [List.flatMap_cons,List.map_append,List.sum_append,ih,scenarios_total_weight,Nat.succ_mul,Nat.add_comm]
  unfold population
  rw [hm _,exact_words_count]

-- Recover actual query path for the old parity tree; count it instead
-- of equating a visited-membership assertion with a length bound.
namespace Parity
open AdaptiveParityCost

def actualPath {m : Nat} (w : List Bool) : AdaptiveParityCost.Tree m → List (Fin m)
  | .leaf _ => []
  | .query i a b => if bitAt w i.val then i :: actualPath w b else i :: actualPath w a

theorem actual_path_matches_old {m : Nat} {w : List Bool} {t : AdaptiveParityCost.Tree m}
    {b : Bool} {qs : List (Fin m)} (h : Reaches t w b qs) :
    actualPath w t = qs := by
  induction h with
  | leaf => rfl
  | queryFalse i a b w res qs he hr ih => simp [actualPath,he,ih]
  | queryTrue i a b w res qs he hr ih => simp [actualPath,he,ih]

private theorem pos_mem {m : Nat} (i : Fin m) (qs : List (Fin m)) :
    containsPos i qs = true ↔ i ∈ qs := by
  induction qs with
  | nil => simp [containsPos]
  | cons q qs ih =>
      by_cases h : q = i
      · simp [containsPos,h,ih]
      · have hn : i ≠ q := Ne.symm h
        simp [containsPos,h,ih,hn]

private theorem cover_count (m : Nat) (xs : List Nat)
    (h : ∀ i < m, i ∈ xs) : m ≤ xs.length := by
  induction m generalizing xs with
  | zero => omega
  | succ m ih =>
      have hbelow := ih (xs.filter fun i => i != m) (by
        intro i hi
        have hn : i ≠ m := by omega
        simp [List.mem_filter, h i (by omega),hn])
      have hlen := List.length_filter_le (p := fun i : Nat => i != m) xs
      have hne : (xs.filter fun i => i != m).length ≠ xs.length := by
        intro he
        have hh := List.length_filter_eq_length_iff.mp he m (h m (by omega))
        simp at hh
      omega

theorem actual_query_lower_bound {m : Nat} (t : AdaptiveParityCost.Tree m)
    (hcorrect : Correct t) (w : List Bool) (hw : w.length = m) :
    m ≤ (actualPath w t).length := by
  obtain ⟨b,qs,hr,ha⟩ := every_run_visits_all hcorrect w hw
  rw [actual_path_matches_old hr]
  have hmap : ∀ i < m, i ∈ qs.map Fin.val := by
    intro i hi
    exact List.mem_map.mpr ⟨⟨i,hi⟩,(pos_mem _ _).mp (ha ⟨i,hi⟩),rfl⟩
  have hh := cover_count _ _ hmap
  simpa using hh

-- Randomized zero-error strategies represented by any family of trees
-- whose every permitted seed gives a correct tree on the entire input space.
theorem each_correct_seed_cannot_save_queries {m : Nat} (family : Nat → AdaptiveParityCost.Tree m)
    (hcorrect : ∀ seed, Correct (family seed)) (w : List Bool) (hw : w.length = m) :
    ∀ seed, m ≤ (actualPath w (family seed)).length :=
  fun seed => actual_query_lower_bound _ (hcorrect seed) _ hw

end Parity
end ActualOrderGap
