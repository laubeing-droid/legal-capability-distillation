import Init

namespace Sub8

-- Independent input ports, explicit read coefficients and one output row.
def dot : List Int → List Int → Int
  | a::as, x::xs => a*x + dot as xs
  | _, _ => 0

structure Cell where
  a : List Int
  b : List Int
  bias : Int
  write : Int

def silent (c : List Int) := c.all (· == 0)
def isolates (s : Cell) := silent s.a || silent s.b
def unit (s : Cell) (x y : List Int) :=
  s.write * max 0 (dot s.a x + dot s.b y + s.bias)

def eval (ss : List Cell) (x y : List Int) := (ss.map (fun s => unit s x y)).sum

-- Bias-only cells belong to the first branch exactly once.
def splitNet (ss : List Cell) : Option (List Cell × List Cell) :=
  if ss.all isolates then some (ss.filter (fun s => silent s.b),ss.filter (fun s => !silent s.b))
  else none

theorem zeroRead (a x : List Int) (h : silent a = true) : dot a x = 0 := by
  induction a generalizing x with
  | nil => rfl
  | cons b a ih =>
    simp [silent] at h
    cases x with
    | nil => rfl
    | cons c cs => simp [dot,h.1,ih cs (by simpa [silent] using h.2)]

private theorem separated (ss : List Cell) (x y u v : List Int) (h : ss.all isolates = true) :
    eval ss x y = eval (ss.filter (fun s => silent s.b)) x v +
                  eval (ss.filter (fun s => !silent s.b)) u y := by
  induction ss with
  | nil => simp [eval]
  | cons s ss ih =>
    simp only [List.all_cons,Bool.and_eq_true] at h
    have e := ih h.2
    by_cases b : silent s.b = true
    · have eq : unit s x y = unit s x v := by
        simp [unit,zeroRead s.b y b,zeroRead s.b v b]
      simp [eval,b,eq] at e ⊢
      omega
    · have a : silent s.a = true := by
        have t := h.1
        simpa [isolates,b] using t
      have eq : unit s x y = unit s u y := by
        simp [unit,zeroRead s.a x a,zeroRead s.a u a]
      simp [eval,b,eq] at e ⊢
      omega

theorem compose (ss left right : List Cell) (h : splitNet ss = some (left,right))
    (x y u v : List Int) :
    eval ss x y = eval left x v + eval right u y := by
  unfold splitNet at h
  split at h
  · simp at h
    rw [← h.1, ← h.2]
    apply separated
    assumption
  · contradiction

-- These mixed reads cannot be recovered from tests on either axis alone.
def cross : List Cell := [⟨[1],[-1],0,1⟩,⟨[-1],[1],0,1⟩]

theorem axes :
    eval cross [1] [0] = 1 ∧ eval cross [0] [1] = 1 ∧
    eval cross [1] [1] = 0 ∧ splitNet cross = none := by
  refine ⟨by decide,by decide,by decide,?_⟩
  rfl

-- Sufficient support test is intentionally conservative.
theorem cancellation (x y : List Int) :
    let ss : List Cell := [⟨[1],[1],0,1⟩,⟨[1],[1],0,-1⟩]
    splitNet ss = none ∧ eval ss x y = 0 := by
  refine ⟨rfl,?_⟩
  simp [eval,unit]
  omega

-- For one grayscale pixel with three affine encodings. Summing this
-- identity over a non-padded receptive field yields the folded kernel.
structure Channel where
  wt : Rat
  slope : Rat
  shift : Rat

def color (z : Rat) (c : Channel) := c.wt * (c.slope * z + c.shift)
def fold (cs : List Channel) :=
  ((cs.map (fun c => c.wt*c.slope)).sum,(cs.map (fun c => c.wt*c.shift)).sum)

theorem gray (cs : List Channel) (z : Rat) :
    (cs.map (color z)).sum = (fold cs).1 * z + (fold cs).2 := by
  induction cs with
  | nil => simp [fold] <;> grind
  | cons c cs ih =>
    simp only [fold,List.map_cons,List.sum_cons] at ih ⊢
    rw [ih]
    unfold color
    grind

end Sub8
