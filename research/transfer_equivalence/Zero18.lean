import Slice18

namespace Zero18
open Cell18 Graph18

def flag : Code → Bool
  | .constant z => decide (z = 0)
  | _ => false

def product : Code → Bool
  | .product _ => true
  | _ => false

-- Only outputs of earlier instructions are tracked. Input slots are unknown.
def foldNode (ks : List Bool) (n : Node Code) : Node Code :=
  if product n.op then
    if ks[n.lhs]? = some true then ⟨n.lhs,n.lhs,.constant 0⟩
    else if ks[n.rhs]? = some true then ⟨n.rhs,n.rhs,.constant 0⟩
    else n
  else n

def sweep (ks : List Bool) : List (Node Code) → List (Node Code)
  | [] => []
  | n::l =>
    let u := foldNode ks n
    u :: sweep (flag u.op :: ks) l

def shrink (l : List (Node Code)) := sweep [] l

def Known (ks : List Bool) (xs : List Int) :=
  ∀ i : Nat, ks[i]? = some true → xs[i]? = some 0

theorem advance (ks : List Bool) (xs : List Int) (ok : Known ks xs)
    (c : Code) (a b : Int) : Known (flag c :: ks) (run a b c :: xs) := by
  intro i h
  cases i with
  | zero =>
    have t : flag c = true := by simpa using h
    cases c <;> simp [flag] at t
    simp [run,t]
  | succ i => simpa using ok i (by simpa using h)

theorem zeroProduct (c : Code) (a b : Int) (mul : product c = true) (z : a*b = 0) :
    run a b c = 0 := by
  cases c with
  | product d =>
    have e := Interval.exactScale (den d) 0 (by unfold den; omega)
    simpa only [run,z,Int.mul_zero] using e
  | _ => simp [product] at mul

theorem foldStep (ks : List Bool) (xs : List Int) (known : Known ks xs)
    (n : Node Code) (a b : Int) (x : xs[n.lhs]? = some a) (y : xs[n.rhs]? = some b) :
    ∃ u v, xs[(foldNode ks n).lhs]? = some u ∧ xs[(foldNode ks n).rhs]? = some v ∧
      run u v (foldNode ks n).op = run a b n.op := by
  by_cases p : product n.op = true
  · by_cases l : ks[n.lhs]? = some true
    · have e : a = 0 := Option.some.inj (x.symm.trans (known _ l))
      simp only [foldNode,if_pos p,if_pos l]
      exact ⟨a,a,x,x,(zeroProduct n.op a b p (by simp [e])).symm⟩
    · by_cases r : ks[n.rhs]? = some true
      · have e : b = 0 := Option.some.inj (y.symm.trans (known _ r))
        simp only [foldNode,if_pos p,if_neg l,if_pos r]
        exact ⟨b,b,y,y,(zeroProduct n.op a b p (by simp [e])).symm⟩
      · simp only [foldNode,if_pos p,if_neg l,if_neg r]
        exact ⟨a,b,x,y,rfl⟩
  · simp only [foldNode,if_neg p]
    exact ⟨a,b,x,y,rfl⟩

theorem forward (l : List (Node Code)) (ks : List Bool) (xs ys : List Int)
    (h : Known ks xs) (ok : play l xs = some ys) : play (sweep ks l) xs = some ys := by
  induction l generalizing ks xs with
  | nil => exact ok
  | cons n l ih =>
    cases x : xs[n.lhs]? with
    | none => simp [play,eval,x] at ok
    | some a =>
      cases y : xs[n.rhs]? with
      | none => simp [play,eval,x,y] at ok
      | some b =>
        obtain ⟨u,v,i,j,e⟩ := foldStep ks xs h n a b x y
        have next := advance ks xs h (foldNode ks n).op u v
        rw [e] at next
        simp only [play,eval,x,y] at ok
        simp only [play,sweep,eval,i,j,e]
        exact ih _ _ next ok

theorem preserve (l : List (Node Code)) (xs ys : List Int) (ok : play l xs = some ys) :
    play (shrink l) xs = some ys := by
  exact forward l [] xs ys (by intro i h; simp at h) ok

theorem size (l : List (Node Code)) : (shrink l).length = l.length := by
  have aux (ks : List Bool) : (sweep ks l).length = l.length := by
    induction l generalizing ks with
    | nil => rfl
    | cons n l ih => simp only [sweep,List.length_cons,ih]
  exact aux []

end Zero18
