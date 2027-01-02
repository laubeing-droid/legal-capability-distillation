import WireGraph28

namespace WireDepthRank
open WireGraph28
variable {n : Nat}
abbrev Rank (n : Nat) := Fin n→Nat

def maxList : List Nat→Nat
  | []=>0
  | x::xs=>max x (maxList xs)

theorem mem_le_max (xs : List Nat) (i : Nat) (h : i∈xs) : i≤maxList xs := by
  induction xs with
  | nil=>simp at h
  | cons x xs ih=>
    rcases List.mem_cons.mp h with rfl|hm
    · exact Nat.le_max_left _ _
    · exact Nat.le_trans (ih hm) (Nat.le_max_right _ _)

def nodeLevel (r : Rank n) (v : Node n) : Nat :=
  1+maxList ((takeIds v).map r)

theorem input_lower_level (r : Rank n) (v : Node n) (i : Fin n) (h : i∈takeIds v) :
    r i<nodeLevel r v := by
  have hm : r i∈(takeIds v).map r := List.mem_map.mpr ⟨i,h,rfl⟩
  have hh := mem_le_max _ _ hm
  unfold nodeLevel
  omega

def update (r : Rank n) (v : Node n) : Rank n :=
  fun i=>if i∈v.give then nodeLevel r v else r i

def finalRank (r : Rank n) : Graph n→Rank n
  | []=>r
  | v::vs=>finalRank (update r v) vs

def levelTrace (r : Rank n) : Graph n→List Nat
  | []=>[]
  | v::vs=>nodeLevel r v::levelTrace (update r v) vs

def Fresh (published : Stock n) (g : Graph n) : Prop :=
  (published++g.flatMap Node.give).Nodup

theorem fresh_tail (published : Stock n) (v : Node n) (vs : Graph n)
    (h : Fresh published (v::vs)) : Fresh (v.give++published) vs := by
  unfold Fresh at *
  have hp : (published++v.give++vs.flatMap Node.give).Perm
      (v.give++published++vs.flatMap Node.give) :=
    (List.perm_append_comm (l₁:=published) (l₂:=v.give)).append_right _
  exact hp.nodup (by simpa [List.flatMap_cons,List.append_assoc] using h)

theorem published_not_new (published : Stock n) (v : Node n) (vs : Graph n)
    (h : Fresh published (v::vs)) (i : Fin n) (hi : i∈published) : i∉v.give := by
  unfold Fresh at h
  simp only [List.flatMap_cons,List.nodup_append] at h
  intro hm
  exact h.2.2 i hi i (List.mem_append_left _ hm) rfl

theorem gives_fresh (published : Stock n) (v : Node n) (vs : Graph n)
    (h : Fresh published (v::vs)) :
    v.give.Nodup ∧ ∀ i∈v.give,i∉published := by
  unfold Fresh at h
  simp only [List.flatMap_cons,List.nodup_append] at h
  exact ⟨h.2.1.1,fun i hi hp=>h.2.2 i hp i (List.mem_append_left _ hi) rfl⟩

theorem preserve_rank (r : Rank n) (published : Stock n) (g : Graph n) (h : Fresh published g) :
    ∀ i∈published,finalRank r g i=r i := by
  induction g generalizing r published with
  | nil=>intro i hi; rfl
  | cons v vs ih=>
    intro i hi
    rw [finalRank, ih _ _ (fresh_tail published v vs h) i (List.mem_append_right _ hi)]
    simp [update,published_not_new published v vs h i hi]

theorem level_agree (r q : Rank n) (v : Node n)
    (h : ∀ i∈takeIds v,r i=q i) : nodeLevel r v=nodeLevel q v := by
  unfold nodeLevel
  rw [List.map_congr_left h]

/-- Explicit depth trace is computed on the topological graph. Its maximum
is the longest-predecessor level; every wire's final assigned rank agrees
with its birth node's level. Initial ranks can be all zero. -/
theorem computed_rank_valid (r : Rank n) (published : Stock n) (g : Graph n) (d : Nat)
    (ht : Top published g) (hf : Fresh published g)
    (hd : ∀ l∈levelTrace r g,l≤d) :
    ∀ v∈g,nodeLevel (finalRank r g) v≤d ∧
      ∀ i∈v.give,finalRank r g i=nodeLevel (finalRank r g) v := by
  induction g generalizing r published with
  | nil=>simp
  | cons v vs ih=>
    intro u hu
    obtain ⟨ht1,ht2⟩ := ht
    have hh : nodeLevel (finalRank r (v::vs)) v=nodeLevel r v :=
      level_agree _ _ v (fun i hi=>preserve_rank r published (v::vs) hf i (ht1 i hi))
    rcases List.mem_cons.mp hu with he|hu
    · subst u
      refine ⟨hh ▸ hd _ (by simp [levelTrace]),?_⟩
      intro i hi
      rw [hh,finalRank,preserve_rank (update r v) (v.give++published) vs
        (fresh_tail published v vs hf) i (List.mem_append_left _ hi)]
      simp [update,hi]
    · exact ih (update r v) (v.give++published) ht2 (fresh_tail published v vs hf)
        (fun l hl=>hd l (by simp [levelTrace,hl])) u hu

theorem initial_rank_zero (published : Stock n) (g : Graph n) (hf : Fresh published g) :
    ∀ i∈published,finalRank (fun _=>0) g i=0 :=
  preserve_rank _ _ _ hf

end WireDepthRank
