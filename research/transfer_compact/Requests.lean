import Bridge

namespace Requests
open Clocked Bridge
variable {f : Origin.Image} {J : Type} (d : Rig f J) (a : Slice f)

theorem unambiguous (r : Nat) (l u : List Int)
    (hl : ∀ x ∈ l, zig x < r) (hu : ∀ x ∈ u, zig x < r)
    (h : digits r l = digits r u) : l = u := by
  induction l generalizing u with
  | nil => cases u <;> simp [digits] at * <;> omega
  | cons x l ih =>
    cases u with
    | nil => simp [digits] at h
    | cons y u =>
      rw [digits,digits] at h
      have hx := hl x (by simp)
      have hy := hu y (by simp)
      have e : digits r l = digits r u := by
        rcases Nat.lt_trichotomy (digits r l) (digits r u) with a | a | a
        · have t := Nat.mul_le_mul_left r (show digits r l + 1 ≤ digits r u from a)
          rw [Nat.mul_succ] at t
          omega
        · exact a
        · have t := Nat.mul_le_mul_left r (show digits r u + 1 ≤ digits r l from a)
          rw [Nat.mul_succ] at t
          omega
      rw [e] at h
      have eq : zig x = zig y := by omega
      have xy : x = y := by
        unfold zig at eq
        split at eq <;> split at eq <;> omega
      rw [xy,ih u (fun z m => hl z (List.mem_cons_of_mem _ m))
        (fun z m => hu z (List.mem_cons_of_mem _ m)) e]

def asked (j : Nat) (i : Reg f) :=
  (∃ t ∈ (Surface.sweep a.c a.c.fuel 0).2, (j=t ∨ j=t+1) ∧ i=a.c.marker) ∨
  j ∈ 0 :: (Surface.sweep a.c a.c.fuel 0).1

theorem range {j i} (h : asked a j i) : j ≤ a.c.n := by
  have k := Surface.traceBound a.c a.c.fuel 0
  rcases h with ⟨t,m,w,_⟩ | m
  · have lt := (k.2.2.2 t m).2
    omega
  · rcases List.mem_cons.mp m with e | m
    · omega
    · exact (k.2.2.1 j m).2

def fetch (j : Nat) (i : Reg f) :=
  (a.readings.find? (fun z => z.1 == j && z.2.1 == i)).map Prod.snd |>.map Prod.snd

def recall (j : Nat) (i : Reg f) := (fetch a j i).getD 0

def bits := Tariff.listBits (fun z : Nat × Reg f × Int =>
  Tariff.natBits z.1 + Tariff.natBits z.2.1.val + Tariff.sint z.2.2) a.readings

def precision := Tariff.sint d.scale + Tariff.sint d.format.minStep +
  d.format.fraction + d.format.span + 1

def extra :=
  (Surface.cap a.c + 1)*(bits a + 1) +
  8*(a.c.heads.length+1)*(a.c.fuel+2)*(a.c.width + Tariff.natBits f.code.length + 1) + a.auditWork +
  (a.c.n+1)*(d.ceiling.work*2 + Binary.fee (precision d + d.width + a.coordinate + a.c.width))

variable [DecidableEq J]

structure Docket (B : Int) : Prop where
  axis : ∀ j, j ≤ a.c.n → pos a (a.axis j) = j
  live : ∀ j, j ≤ a.c.n → ∀ i, Local d B (a.axis j) i
  uniqueKeys : (a.readings.map (fun r => (r.1,r.2.1))).Nodup
  auth : ∀ j i, asked a j i →
    a.allowed (a.axis j) i ∧ fetch a j i = some (a.c.sample j i)
  tariff : 0 < a.c.probeFee
  checks : 0 < a.auditWork

def Verified (B : Int) :=
  (∀ j i, asked a j i →
    j ≤ a.c.n ∧ a.allowed (a.axis j) i ∧ fetch a j i = some (a.c.sample j i) ∧
    Interval.prepared d.scale d.format (expr d (a.axis j) i) ∧ Result d B (a.axis j) i) ∧
  (∀ j k, j ≤ a.c.n → k ≤ a.c.n → a.axis j = a.axis k → j = k) ∧
  ∀ i, Surface.extract a.c i = Surface.extract (Surface.replaceSample a.c (recall a)) i

theorem confirm {B : Int} (ok : Check d) (h : Docket d a B) : Verified d a B := by
  have got (j i) (m : asked a j i) : a.c.sample j i = recall a j i := by
    rw [recall,(h.auth j i m).2]
    rfl
  refine ⟨?_,?_,?_⟩
  · intro j i m
    have r := range a m
    have u := h.live j r i
    exact ⟨r,(h.auth j i m).1,(h.auth j i m).2,u.valid,certified d ok _ _ u⟩
  · intro j k hj hk e
    exact (h.axis j hj).symm.trans ((congrArg (pos a) e).trans (h.axis k hk))
  · intro i
    apply Surface.replay
    constructor
    · intro j m
      exact ⟨got j _ (Or.inl ⟨j,m,Or.inl rfl,rfl⟩),
        got (j+1) _ (Or.inl ⟨j,m,Or.inr rfl,rfl⟩)⟩
    · exact fun j m l => got j l (Or.inr m)

end Requests
