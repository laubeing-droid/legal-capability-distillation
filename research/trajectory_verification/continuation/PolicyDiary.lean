import ObserveValue
import AuditTrace

namespace PolicyDiary
open SeriesWatch RiskValue

-- The message encoder has no world or alternate-policy argument.
-- It records the requested key and reply or the order authorized by
-- the catalogue. Its output is a proposed input, never proof of effect.
structure Encoder where
  response : Nat × Bool → Input
  submit : Nat → Order → Input

def entries (c : Case) (e : Encoder) (r : Nat × LawfulTree.Log) :=
  r.2.map e.response ++ [e.submit r.1 (c.command r.1)]

def lift (c : Case) (e : Encoder) : LawfulTree.Plan → SeriesWatch.Plan
  | .finish i => .post (e.submit i (c.command i)) .stop
  | .ask k y z => .split (.post (e.response (k,false)) (lift c e z))
      (.post (e.response (k,true)) (lift c e y))

theorem selects (c : Case) (e : Encoder) (p : LawfulTree.Plan) (w : Frontier17.World) :
    let r := LawfulTree.run w p
    route (lift c e p) (r.2.map Prod.snd) = some (entries c e r) := by
  induction p with
  | finish => rfl
  | ask k y z iy iz =>
    cases b : w k <;> simp [lift,LawfulTree.run,b,route,iz,iy,entries]

-- The first journal is constructed, not externally asserted.
def matched (d : Domain) (s : Source) (fs : List Input) :=
  let x := drive (incremental d) (openAt d s) fs
  let y := drive (fullStep d) s fs
  x.1.map Note.frame = fs ∧ paired fs x.1 y.1 ∧ Inv d x.2 y.2 ∧
  (ticks x.1).Pairwise (· < ·) ∧
  AuditTrace.Walk d (AuditTrace.journal d s (AuditTrace.start d s) fs) x.1

theorem chosen (d : Domain) (s : Source) (p : SeriesWatch.Plan)
    (bs : List Bool) (fs : List Input) (h : route p bs = some fs) : matched d s fs := by
  have r := allPaths d s p bs
  rw [h,selectedRun _ _ _ _ _ h,selectedRun _ _ _ _ _ h] at r
  refine ⟨(pathLength _ _ _ r.1).2.2.1,r.1,r.2,(chronology d (openAt d s) fs).2.1,?_⟩
  exact AuditTrace.chain d s _ _ ⟨fun _ _ => rfl,ReadSupport.subscriptions _ _⟩
    (initialized d s) fs

theorem joined (d : Domain) (s : Source) (c : Case) (e : Encoder)
    (p : LawfulTree.Plan) (depth : Nat) (win : p ∈ offer c depth)
    (ws : List Frontier17.World) (m : ws ∈ groups c) :
    ws ≠ [] ∧ risk c p ws ≤ c.limit ∧
    Frontier17.verify c.edges c.facts c.stage c.terms.ids ws (acts p ws) = true ∧
    (∀ q, Allowed c depth q → ∃ vs ∈ groups c, score c q vs ≤ score c p ws) ∧
    ∀ w ∈ ws, ∃ r, LawfulTree.execute c.terms w p = some r ∧
      (∀ v : Frontier17.World, (∀ b ∈ r.2, v b.1 = b.2) →
        LawfulTree.execute c.terms v p = some r) ∧
      order (c.route r.1 w) = c.command r.1 ∧
      Choice20.charge (c.route r.1 w) + LawfulTree.bill c.terms.fee r.2 ≤ c.budget ∧
      (c.route r.1 w).delay + LawfulTree.bill c.terms.delay r.2 ≤ c.time ∧
      route (lift c e p) (r.2.map Prod.snd) = some (entries c e r) ∧
      matched d s (entries c e r) := by
  obtain ⟨ne,riskOk,verified,best,exec⟩ := ObserveValue.joint c depth p win ws m
  refine ⟨ne,riskOk,verified,best,?_⟩
  intro w a
  obtain ⟨real,same,cmd,_,cost,time,_⟩ := exec w a
  have path := selects c e p w
  exact ⟨_,real,same,cmd,cost,time,path,chosen d s _ _ _ path⟩

-- Compare actual recorded frames with the observations and the complete
-- proposed command. The decoder is separately fixed by the reader.
set_option synthInstance.maxSize 1024 in
inductive Label where
  | answer (a : Nat × Bool)
  | request (i : Nat) (cmd : Order)
  deriving DecidableEq

def labels (c : Case) (r : Nat × LawfulTree.Log) :=
  r.2.map Label.answer ++ [Label.request r.1 (c.command r.1)]

abbrev Decoder := Input → Option Label

def notes (d : Domain) (s : Source) (c : Case) (e : Encoder) (r : Nat × LawfulTree.Log) :=
  (drive (incremental d) (openAt d s) (entries c e r)).1

def checked (d : Domain) (s : Source) (c : Case) (e : Encoder) (read : Decoder)
    (r : Nat × LawfulTree.Log) :=
  let ns := notes d s c e r
  ns.all Note.advanced && decide ((ns.map Note.frame).mapM read = some (labels c r))

theorem recover (d : Domain) (s : Source) (c : Case) (e : Encoder) (read : Decoder)
    (r : Nat × LawfulTree.Log) (pass : checked d s c e read r = true) :
    ((notes d s c e r).map Note.frame).mapM read = some (labels c r) ∧
    (∀ n ∈ notes d s c e r, n.advanced = true) ∧
    ((notes d s c e r).map fun n => n.frame.time).Pairwise (· < ·) := by
  obtain ⟨good,eq⟩ := Bool.and_eq_true_iff.mp pass
  have all := List.all_eq_true.mp good
  refine ⟨of_decide_eq_true eq,all,?_⟩
  have times := (chronology d (openAt d s) (entries c e r)).2.1
  change (ticks (notes d s c e r)).Pairwise (· < ·) at times
  rwa [ticks,List.filter_eq_self.mpr all] at times

private theorem injective (c : Case) (x y : Nat × LawfulTree.Log)
    (same : labels c x = labels c y) : x = y := by
  have pick : ∀ t, (labels c t).getLast? = some (Label.request t.1 (c.command t.1)) :=
    fun t => by simp [labels]
  have eq := congrArg List.getLast? same
  rw [pick,pick] at eq
  have id := (Label.request.inj (Option.some.inj eq)).1
  simp only [labels,id,List.append_cancel_right_eq] at same
  let un : Label → Nat × Bool
    | .answer z => z
    | .request .. => (0,false)
  have back := congrArg (List.map un) same
  exact Prod.ext id (by simpa [List.map_map,Function.comp_def,un] using back)

theorem noCollision (d : Domain) (s : Source) (c : Case) (e : Encoder) (read : Decoder)
    (x y : Nat × LawfulTree.Log) (a : checked d s c e read x = true)
    (b : checked d s c e read y = true)
    (eq : (notes d s c e x).map Note.frame = (notes d s c e y).map Note.frame) : x = y := by
  have l := (recover d s c e read x a).1
  rw [eq,(recover d s c e read y b).1] at l
  exact injective c x y (Option.some.inj l.symm)

def release (d : Domain) (s : Source) (c : Case) (e : Encoder) (read : Decoder) (depth : Nat) :=
  (offer c depth).filter fun p => (groups c).all fun ws =>
    ws.all fun w => checked d s c e read (LawfulTree.run w p)

theorem certified (d : Domain) (s : Source) (c : Case) (e : Encoder) (read : Decoder)
    (p : LawfulTree.Plan) (depth : Nat) (h : p ∈ release d s c e read depth)
    (ws : List Frontier17.World) (m : ws ∈ groups c) :
    p ∈ offer c depth ∧ risk c p ws ≤ c.limit ∧
    Frontier17.verify c.edges c.facts c.stage c.terms.ids ws (acts p ws) = true ∧
    ∀ w ∈ ws, ∃ r, LawfulTree.execute c.terms w p = some r ∧
      order (c.route r.1 w) = c.command r.1 ∧
      (∀ u ∈ (c.route r.1 w).work, Repair78.budget c.retryMax c.backMax u ∧
        ∃ pre a, Repair78.calls u = pre ++ [a] ∧ a.status = .ok ∧ ∀ y ∈ pre, y.status ≠ .ok) ∧
      matched d s (entries c e r) ∧
      ((notes d s c e r).map Note.frame).mapM read = some (labels c r) ∧
      (∀ n ∈ notes d s c e r, n.advanced = true) ∧
      ((notes d s c e r).map fun n => n.frame.time).Pairwise (· < ·) := by
  obtain ⟨win,rows⟩ := List.mem_filter.mp h
  obtain ⟨_,a,b,_,j⟩ := joined d s c e p depth win ws m
  refine ⟨win,a,b,?_⟩
  intro w k
  have safe := (optimum _ _ _).mp win
  have ch := List.all_eq_true.mp (List.all_eq_true.mp rows ws m) w k
  obtain ⟨r,ex,_,eq,_,_,_,mat⟩ := j w k
  have id := Option.some.inj ((LawfulTree.replay _ _ _ safe.1.1 w).1.symm.trans ex)
  subst r
  exact ⟨_,ex,eq,episodes _ _ _ safe.1 ws m w k,mat,recover d s c e read _ ch⟩

end PolicyDiary
