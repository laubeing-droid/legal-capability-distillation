import Guard17
import Costs17
import Swap17
import Schema17

namespace Signed
open Repair Guard17 Flow EndToEnd Interfaces Journeys
variable {X Z I O K : Type} [DecidableEq I] [DecidableEq O]
variable (f : Finite.Data X I O K) (q : Job X Z I O K)
variable (w : Evolution.Policy X) (u : Interfaces.Task X K) (x : X)
variable (b : Board X I) (e : Edit I) (r : Receipt I)

def safe : Prop :=
  let π := Guard17.result f b e r w.fuel
  (adopt f b e r w.fuel = false → π = old f) ∧
  (adopt f b e r w.fuel = true →
    r.stamp = b.fixed ∧ r.signed = true ∧ r.active = true ∧ r.head = e.head ∧
    r.bias = e.bias ∧ r.toll ≤ b.allowance ∧ b.primary ∈ b.metrics ∧
    losses b π b.primary < losses b (old f) b.primary ∧
    (∀ j ∈ b.metrics, (b.items j).isEmpty = false ∧ losses b π j ≤ losses b (old f) j) ∧
    ∃ z ∈ b.items b.primary, π z.1 ≠ old f z.1) ∧
  (∀ s, mutableAt f b.mandate e s = false → π s = old f s) ∧
  (∃ t l z, (t,l,z) ∈ traces f π w.fuel f.initial x) ∧
  ∀ t l z, (t,l,z) ∈ traces f π w.fuel f.initial x →
    Done q w.fuel q.start x t (Finite.view l) z ∧ met u z ∧
    (∀ k, u.required x k → u.holds z k) ∧
    Regression.fees q x t ≤ w.fuel*q.ceiling

theorem certify (h : Regression.Archive f q w u x) : safe f q w u x b e r := by
  obtain ⟨live,seen,fail,frame,_⟩ := h.review b.mandate e (review f b e r)
  refine ⟨fail,?_,frame,live,?_⟩
  · intro yes
    obtain ⟨stamp,active,sign,head,bias,cost,inSet,_,gain,ret⟩ := accepted f b e r w.fuel yes
    exact ⟨stamp,sign,active,head,bias,cost,inSet,gain,ret,changedOnHoldout f b e r w.fuel yes⟩
  · intro t l z member
    obtain ⟨s,mem,eq⟩ := seen t l z member
    obtain ⟨_,met,kept,len,fee⟩ := h.verified t s z mem
    exact ⟨(h.exactPaths t _ z).mp ⟨s,mem,eq⟩,met,kept,
      Nat.le_trans fee (Nat.mul_le_mul_right _ len)⟩

end Signed
