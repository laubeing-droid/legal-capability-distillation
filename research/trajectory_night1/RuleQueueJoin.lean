import RuleGate28
import RuleEdges29
import LocalQueue27

namespace RuleQueueJoin

open SignedQueue26

variable {p r : Nat}

def compiledRows (b : RuleGate28.Book p r) :
    RuleEdges29.Rows (RuleGate28.pins p r).length :=
  ⟨(RuleGate28.graph b).need, RuleGate28.inputs b⟩

def compiledNet (b : RuleGate28.Book p r) := RuleEdges29.net (compiledRows b)

-- The book-to-input-row stage is the original reference. Only transpose
-- construction and queue execution are being replaced by the real scatter.
theorem book_tag_equivalence (b : RuleGate28.Book p r) (z : RuleGate28.Pin p r) :
    solve (compiledNet b) (RuleGate28.addr z) = 0 ↔ RuleGate28.Proof b z := by
  have same : solve (compiledNet b) (RuleGate28.addr z) = 0 ↔
      solve (RuleGate28.graph b) (RuleGate28.addr z) = 0 :=
    RuleEdges29.sameTags (compiledRows b) (RuleGate28.graph b) rfl
      (fun i j => RuleGate28.incidence (RuleGate28.inputs b) i j)
      (RuleGate28.addr z)
  exact same.trans (RuleGate28.equivalent b z)

theorem book_transpose_bill (b : RuleGate28.Book p r) :
    (RuleEdges29.assemble (compiledRows b)).2 =
      (RuleGate28.pins p r).length + RuleEdges29.total (compiledRows b) ∧
    edges (compiledNet b) = RuleEdges29.total (compiledRows b) ∧
    (eval (compiledNet b)).2 ≤
      (RuleGate28.pins p r).length + RuleEdges29.total (compiledRows b) :=
  RuleEdges29.bill (compiledRows b)

theorem book_update_equivalence (a b : RuleGate28.Book p r)
    (drop : RuleGate28.Addr p r → Bool) (z : RuleGate28.Pin p r) :
    solve (reset (compiledNet b)
      (RuleEdges29.keep (compiledRows a) (compiledRows b) drop)
      (solve (compiledNet a))) (RuleGate28.addr z) = 0 ↔ RuleGate28.Proof b z :=
  (RuleEdges29.afterEdit (compiledRows a) (compiledRows b) drop (RuleGate28.addr z)).trans
    (book_tag_equivalence b z)

theorem book_cycle_never_auto_false (s : Bool) :
    solve (compiledNet RuleGate28.loopBook) (RuleGate28.addr (.soft 0,s)) ≠ 0 := by
  intro h
  have proof := (book_tag_equivalence RuleGate28.loopBook (.soft 0,s)).mp h
  apply RuleGate28.unknown s
  exact (RuleGate28.equivalent RuleGate28.loopBook (.soft 0,s)).mpr proof

end RuleQueueJoin
