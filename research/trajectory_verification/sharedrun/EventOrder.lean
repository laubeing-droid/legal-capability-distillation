import WorkUnion
import ActionBank

namespace EventOrder
open ActionBank
open WorkUnion (Clean merge accounts bill repeated)

-- Replica arrival order need not be serial order. last is an independently
-- fixed exclusive watermark, not the greatest number seen by one replica.
def le (a b : Event) := decide (a.serial ≤ b.serial)
def close (last : Nat) (a b : List Event) : Option (List Event) := do
  let es ← merge Event.serial a b
  let out := es.mergeSort le
  if out.map Event.serial = List.range last then some out else none

def Covers (last : Nat) (a b : List Event) :=
  ∀ i, i < last ↔ ∃ e, (e ∈ a ∨ e ∈ b) ∧ e.serial = i

private theorem sorted (es : List Event) :
    ((es.mergeSort le).map Event.serial).Pairwise (· ≤ ·) := by
  rw [List.pairwise_map]
  have tr : ∀ a b c, le a b = true → le b c = true → le a c = true := by
    simp only [le,decide_eq_true_eq]
    exact fun _ _ _ => Nat.le_trans
  have all : ∀ a b, (le a b || le b a) = true := by
    simp only [le,Bool.or_eq_true,decide_eq_true_eq]
    exact fun _ _ => Nat.le_total _ _
  simpa only [le,decide_eq_true_eq] using List.pairwise_mergeSort tr all es

theorem criterion (last : Nat) (a b : List Event) :
    (∃ out, close last a b = some out) ↔ Clean Event.serial (a++b) ∧ Covers last a b := by
  have ca := WorkUnion.criterion Event.serial a b
  cases h : merge Event.serial a b with
  | none =>
    rw [h] at ca
    simp [close,h,← ca]
  | some es =>
    obtain ⟨ok,_,seen,nd,_⟩ := accounts _ Event.overhead _ _ _ h
    have sort := List.mergeSort_perm es le
    let xs := (es.mergeSort le).map Event.serial
    have mem (i : Nat) : i ∈ xs ↔ ∃ e, (e ∈ a ∨ e ∈ b) ∧ e.serial = i := by
      simp only [xs,List.mem_map,sort.mem_iff,seen]
    have test : xs = List.range last ↔ Covers last a b := by
      constructor
      · intro eq i
        rw [← mem,eq,List.mem_range]
      · intro cover
        have unique : xs.Nodup := (sort.map Event.serial).nodup_iff.mpr nd
        have eq : xs.Perm (List.range last) := by
          rw [List.perm_iff_count]
          intro i
          rw [unique.count,List.nodup_range.count]
          have z : i ∈ xs ↔ i ∈ List.range last := by rw [mem,List.mem_range,cover i]
          simp only [z]
        exact eq.eq_of_pairwise (fun _ _ _ _ => Nat.le_antisymm) (sorted es)
          (List.pairwise_lt_range.imp (fun h => Nat.le_of_lt h))
    simp [close,h,ok,← test,xs]

private theorem permBill (f : Event → Nat) {a b : List Event} (h : a.Perm b) :
    bill f a = bill f b := by
  induction h with
  | nil => rfl
  | cons a h ih => simp only [bill,List.map_cons,List.sum_cons] at *; omega
  | swap => simp [bill]; omega
  | trans _ _ h t => exact h.trans t

theorem ledger (last : Nat) (a b xs : List Event) (ok : close last a b = some xs)
    (fee : Event → Nat) :
    xs.map Event.serial = List.range last ∧ (xs.map Event.serial).Nodup ∧
    (∀ e, e ∈ xs ↔ e ∈ a ∨ e ∈ b) ∧
    bill fee a + bill fee b = bill fee xs + bill fee (repeated Event.serial (a++b)) := by
  cases h : merge Event.serial a b with
  | none => simp [close,h] at ok
  | some es =>
    have r : (es.mergeSort le).map Event.serial = List.range last ∧ es.mergeSort le = xs := by
      simpa [close,h] using ok
    obtain ⟨eq,rfl⟩ := r
    obtain ⟨_,_,seen,_,cost⟩ := accounts _ fee _ _ _ h
    have sort := List.mergeSort_perm es le
    exact ⟨eq,by rw [eq]; exact List.nodup_range,fun e => sort.mem_iff.trans (seen e),
      by rw [permBill fee sort,cost]⟩

private theorem identity (a b : List Event) (same : a.map Event.serial = b.map Event.serial)
    (agree : ∀ x ∈ a, ∀ y ∈ b, x.serial = y.serial → x = y) : a = b := by
  induction a generalizing b with
  | nil => simpa using same.symm
  | cons x xs ih =>
    cases b with
    | nil => simp at same
    | cons y ys =>
      obtain ⟨head,tail⟩ := List.cons.inj same
      rw [agree x List.mem_cons_self y List.mem_cons_self head,
          ih ys tail (fun u m v n => agree u (.tail _ m) v (.tail _ n))]

-- Intersection consistency, not just increasing watermark.
theorem stable (n m : Nat) (a b c d x y : List Event)
    (left : close n a b = some x) (right : close m c d = some y) (h : n ≤ m) :
    List.IsPrefix x y ↔
      ∀ e ∈ a++b, ∀ f ∈ c++d, e.serial = f.serial → e = f := by
  obtain ⟨u,_,seen,_⟩ := ledger _ _ _ _ left Event.overhead
  obtain ⟨v,_,more,_⟩ := ledger _ _ _ _ right Event.overhead
  have ok := ((criterion m c d).mp ⟨_,right⟩).1
  have hx (e) : e ∈ x ↔ e ∈ a++b := by rw [seen,List.mem_append]
  have hy (e) : e ∈ y ↔ e ∈ c++d := by rw [more,List.mem_append]
  constructor
  · intro sub e i f j
    exact ok e ((hy _).mp (sub.subset ((hx _).mpr i))) f j
  · intro agree
    rw [List.prefix_iff_eq_take]
    have ln : x.length = n := by simpa using congrArg List.length u
    apply identity
    · rw [u,List.map_take,v,List.take_range,ln,Nat.min_eq_left h]
    · exact fun e i f j => agree e ((hx _).mp i) f ((hy _).mp (List.mem_of_mem_take j))

theorem resume (n m : Nat) (a b c d x y : List Event)
    (left : close n a b = some x) (right : close m c d = some y) (h : n ≤ m)
    (agree : ∀ e ∈ a++b, ∀ f ∈ c++d, e.serial = f.serial → e = f) :
    ∃ zs, y = x ++ zs ∧ ∀ k r,
      stop k {} y = stop k (stop k {} x) zs ∧
      picks k r {} y = picks k r {} x ++ picks k r (stop k {} x) zs := by
  obtain ⟨zs,rfl⟩ := (stable _ _ _ _ _ _ _ _ left right h).mpr agree
  exact ⟨zs,rfl,fun k r => ActionBank.append _ _ _ _ _⟩

end EventOrder
