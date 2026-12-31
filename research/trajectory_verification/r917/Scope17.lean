import Protocol11

namespace Scope17
open Protocol11

-- A final scope gate above the original projection. Check dispatch
-- authority at send time. For a notice its flag denotes independent
-- authenticity, even after the original sending grant has expired.
def closed (ks : List Key) (ms : List Msg) :=
  decide (ks ≠ [] ∧ ks.Nodup) && ms.all (fun m => decide (m.key ∈ ks) && m.permit)

-- A report cannot be ignored silently. Duplicates and out-of-order
-- notices here require reconciliation, even if honestly generated.
def record (s : Service) (k : Key) (x : State) (m : Msg) : Bool :=
  if m.key = k then
    match m.body with
    | .notice q => decide ((step s k x m).reports = (k,q)::x.reports)
    | _ => true
  else true

def ordered (s : Service) (k : Key) : State → List Msg → Bool
  | _,[] => true
  | x,m::ms => record s k x m && ordered s k (step s k x m) ms

def release (s : Service) (g : Goal) (ks : List Key) (ms : List Msg) :=
  closed ks ms && ks.all (fun k => ordered s k {} ms) && batch s g ks ms

theorem domain (s : Service) (g : Goal) (ks : List Key) (ms : List Msg)
    (ok : release s g ks ms = true) :
    ks ≠ [] ∧ ks.Nodup ∧ (∀ m ∈ ms, m.key ∈ ks ∧ m.permit = true) ∧
    (∀ k ∈ ks, (run s k ms).writes = 1 ∧ (k,(run s k ms).q) ∈ (run s k ms).reports) ∧
    ∀ j, j ∉ ks → run s j ms = {} := by
  simp only [release,closed,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at ok
  have h := ok.1.1
  refine ⟨h.1.1,h.1.2,h.2,?_,?_⟩
  · intro k hk
    have a := batchAudit s g ks ms ok.2 k hk
    exact ⟨a.1,a.2.1⟩
  · intro j hj
    have z : ∀ m ∈ ms, m.key ≠ j := by
      intro m hm eq
      exact hj (eq ▸ (h.2 m hm).1)
    clear ok h
    induction ms with
    | nil => rfl
    | cons m ms ih =>
      have ne := z m (by simp)
      simpa [run,step,enabled,ne] using ih (fun x hx => z x (by simp [hx]))

theorem notices (s : Service) (g : Goal) (ks : List Key) (pre post : List Msg)
    (k : Key) (p : Bool) (q : Phase)
    (ok : release s g ks (pre ++ (⟨k,p,.notice q⟩::post)) = true) :
    let x := run s k pre
    (step s k x ⟨k,p,.notice q⟩).reports = (k,q)::x.reports := by
  let m : Msg := ⟨k,p,.notice q⟩
  have a : m ∈ pre ++ m::post := by simp
  have b := (domain _ _ _ _ ok).2.2.1 m a
  have valid := List.all_eq_true.mp (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 k b.1
  have aux (x : State) (xs : List Msg)
      (h : ordered s k x (xs ++ m::post) = true) :
      record s k (xs.foldl (step s k) x) m = true := by
    induction xs generalizing x with
    | nil => exact (Bool.and_eq_true_iff.mp h).1
    | cons y ys ih => exact ih _ (Bool.and_eq_true_iff.mp h).2
  simpa [record,m,run] using aux {} pre valid

theorem gaps :
    let k : Key := ⟨1,2,3,4,5⟩
    let j : Key := ⟨2,2,3,4,5⟩
    let good : List Msg := [⟨k,true,.dispatch 0⟩,⟨k,true,.arrive⟩,⟨k,true,.notice .accepted⟩]
    let stale := good ++ [⟨k,false,.notice .superseded⟩]
    let extra := good ++ [⟨j,true,.dispatch 0⟩,⟨j,true,.arrive⟩]
    let early := ⟨k,true,.notice .superseded⟩::good
    release .atomic .accept [k] good = true ∧
    batch .atomic .accept [k] stale = true ∧ release .atomic .accept [k] stale = false ∧
    batch .atomic .accept [k] extra = true ∧ (run .atomic j extra).writes = 1 ∧
    release .atomic .accept [k] extra = false ∧
    batch .atomic .accept [k] early = true ∧ release .atomic .accept [k] early = false ∧
    release .atomic .accept [] [] = false := by decide +kernel

end Scope17
