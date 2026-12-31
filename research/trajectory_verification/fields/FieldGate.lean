import PolicyDiary

namespace FieldGate
open SeriesWatch RiskValue PolicyDiary

-- Immutable catalogue per evaluation. The destination is a reserved
-- command cell. It may never alias any granted observation key.
structure Permit where
  destination : Nat
  writable : List Nat
  last : Nat

def decode (c : Case) (a : Permit) (f : Input) : Option Label :=
  match f.change, f.facts with
  | .stay, [(k,some v)] =>
    if k ∈ a.writable ∧ a.destination ∉ c.terms.grant ∧ f.time ≤ a.last then
      if k = a.destination then
        if v ∈ c.terms.ids then some (.request v (c.command v)) else none
      else if k ∈ c.terms.grant ∧ k ∈ c.terms.up ∧ v ≤ 1 then
        some (.answer (k, v == 1)) else none
    else none
  | _, _ => none

def cell (a : Permit) : Label → Nat × Option Nat
  | .answer (k,b) => (k,some (if b then 1 else 0))
  | .request i _ => (a.destination,some i)

theorem exactFrame (c : Case) (a : Permit) (f : Input) (l : Label)
    (h : decode c a f = some l) :
    f.change = .stay ∧ f.facts = [cell a l] ∧ (cell a l).1 ∈ a.writable ∧
    a.destination ∉ c.terms.grant ∧ f.time ≤ a.last := by
  unfold decode at h
  split at h
  · rename_i k v e facts
    split at h
    · rename_i authorized
      obtain ⟨w,sep,time⟩ := authorized
      split at h
      · rename_i eq
        split at h
        · cases h
          subst k
          exact ⟨e,facts,w,sep,time⟩
        · contradiction
      · split at h
        · rename_i bounds
          cases h
          have one : v = 0 ∨ v = 1 := by omega
          rcases one with rfl|rfl <;> exact ⟨e,facts,w,sep,time⟩
        · contradiction
    · contradiction
  · contradiction

-- Every prefix has only its authorized writes. The state at each step
-- includes the independent time-based consumption of active alarms.
def applyCells (a : Permit) : Watch19.Env → List Label → Watch19.Env
  | s, [] => s
  | s, l::ls => applyCells a (written [cell a l] s) ls

inductive Bound (a : Permit) : List Input → List Label → Prop where
  | nil : Bound a [] []
  | cons {f l fs ls} (same : f.change = .stay) (data : f.facts = [cell a l])
      (key : (cell a l).1 ∈ a.writable) (time : f.time ≤ a.last)
      (rest : Bound a fs ls) : Bound a (f::fs) (l::ls)

theorem completeLog (c : Case) (a : Permit) (fs : List Input) (ls : List Label)
    (ok : fs.mapM (decode c a) = some ls) : Bound a fs ls := by
  induction fs generalizing ls with
  | nil => simp at ok; subst ls; exact .nil
  | cons f fs ih =>
    cases e : decode c a f with
    | none => simp [List.mapM_cons,e] at ok
    | some l =>
      obtain ⟨s,t,k,_,time⟩ := exactFrame c a f l e
      cases h : fs.mapM (decode c a) with
      | none => simp [List.mapM_cons,e,h] at ok
      | some xs =>
        simp [List.mapM_cons,e,h] at ok
        subst ls
        exact .cons s t k time (ih _ h)

def unchanged (a : Permit) (s t : Watch19.Env) :=
  ∀ i, i ∉ a.writable → t i = s i

theorem preserves (a : Permit) (fs : List Input) (ls : List Label)
    (b : Bound a fs ls) (s : Watch19.Env) : unchanged a s (applyCells a s ls) := by
  induction b generalizing s with
  | nil => exact fun _ _ => rfl
  | @cons f l _ _ _ _ key _ _ ih =>
    intro i out
    have ne : i ≠ (cell a l).1 := fun eq => out (eq.symm ▸ key)
    rw [applyCells,ih _ i out]
    cases eq : cell a l with
    | mk k v =>
      simp only [eq] at ne
      have dif : (i == k) = false := by simp [ne]
      simp [written,List.lookup_cons,dif]

theorem applied (d : Domain) (a : Permit) (x : Running) (fs : List Input) (ls : List Label)
    (b : Bound a fs ls)
    (all : ∀ n ∈ (drive (incremental d) x fs).1, n.advanced = true) :
    (drive (incremental d) x fs).2.base.facts = applyCells a x.base.facts ls := by
  induction b generalizing x with
  | nil => rfl
  | @cons f l fs ls _ data _ _ _ ih =>
    let z := incremental d x f
    have on : z.2.advanced = true := all _ List.mem_cons_self
    have h := (clock d x f).2.1.mp on
    have next : z.1.base.facts = written [cell a l] x.base.facts := by
      simp only [z,incremental,if_neg (Nat.not_lt.mpr h),residual,intake,data]
    have good : ∀ n ∈ (drive (incremental d) z.1 fs).1, n.advanced = true :=
      fun n m => all n (List.mem_cons_of_mem _ m)
    exact (ih z.1 good).trans (congrArg (fun s => applyCells a s ls) next)

theorem sealedRun (d : Domain) (s : Source) (c : Case) (e : Encoder) (a : Permit)
    (p : LawfulTree.Plan) (depth : Nat) (h : p ∈ release d s c e (decode c a) depth)
    (ws : List Frontier17.World) (m : ws ∈ groups c) :
    p ∈ offer c depth ∧ risk c p ws ≤ c.limit ∧
    Frontier17.verify c.edges c.facts c.stage c.terms.ids ws (acts p ws) = true ∧
    ∀ w ∈ ws, ∃ r, LawfulTree.execute c.terms w p = some r ∧
      order (c.route r.1 w) = c.command r.1 ∧
      let fs := entries c e r
      let t := (drive (incremental d) (openAt d s) fs).2.base
      matched d s fs ∧ Bound a fs (labels c r) ∧
      t.facts = applyCells a s.facts (labels c r) ∧ unchanged a s.facts t.facts := by
  obtain ⟨win,riskOk,v,cert⟩ := certified d s c e _ p depth h ws m
  refine ⟨win,riskOk,v,?_⟩
  intro w mw
  obtain ⟨r,exec,orderEq,_,agree,log,all,_⟩ := cert w mw
  have logged : (notes d s c e r).map Note.frame = entries c e r := agree.1
  rw [logged] at log
  have b := completeLog _ _ _ _ log
  have eq := applied d a (openAt d s) _ _ b all
  refine ⟨_,exec,orderEq,agree,b,eq,?_⟩
  rw [eq]
  exact preserves a _ _ b s.facts

-- Inspect state even before the last input. A later restoration would
-- not repair a forbidden transient update.
theorem everyPrefix (d : Domain) (a : Permit) (x : Running) (fs : List Input)
    (ls : List Label) (b : Bound a fs ls) (n : Nat) :
    unchanged a x.base.facts (drive (incremental d) x (fs.take n)).2.base.facts := by
  induction b generalizing x n with
  | nil => cases n <;> exact fun _ _ => rfl
  | @cons f l fs ls _ data key _ _ ih =>
    cases n with
    | zero => exact fun _ _ => rfl
    | succ n =>
      intro i out
      have ne : i ≠ (cell a l).1 := fun eq => out (eq.symm ▸ key)
      refine (ih (incremental d x f).1 n i out).trans ?_
      unfold incremental
      split
      · rfl
      · cases eq : cell a l with
        | mk k v =>
          simp only [eq] at ne data
          have dif : (i == k) = false := by simp [ne]
          simp [residual,intake,data,written,List.lookup_cons,dif]

open ObserveValue

theorem extraWrite :
    let d : Domain := ⟨[0],by decide,1,2,.atomic,fun _ => none,fun _ => none⟩
    let s : Source := ⟨fun _ => none,fun _ => none,0⟩
    let e : Encoder := ⟨fun a => ⟨7,[(0,some (if a.2 then 1 else 0))],by simp,.stay⟩,
      fun i _ => ⟨8,[(9,some i)],by simp,.stay⟩⟩
    let extra : Encoder := {e with submit := fun i _ =>
      ⟨8,[(9,some i),(25,some 88)],by simp,.stay⟩}
    let a : Permit := ⟨9,[0,9],8⟩
    let read := decode exampleCase a
    release d s exampleCase e read 1 = [informed] ∧
    release d s exampleCase extra read 1 = [] ∧
    release d s exampleCase e (decode exampleCase {a with writable := [9]}) 1 = [] ∧
    read ⟨8,[(9,some 1)],by simp,.externalSheet 1⟩ = none ∧
    read ⟨8,[(0,some 2)],by simp,.stay⟩ = none := by
  decide +kernel

end FieldGate
