import Bridge

namespace Validate
open Interval Bridge Clocked
variable {J : Type}

-- Reflect the old proof fields, including the exact storage sites.
private def finish (m : Format) (x r : Int) (p : Prop) [Decidable p] :
    Decidable (rounded m x r p).safe := by
  simp only [rounded]
  infer_instance

private def stores (m : Format) (x : Delta.Vec J) (l : List J) :=
  l.all fun j => @decide _ (finish m (x j) 0 True)

private theorem writesOK (m : Format) (x : Delta.Vec J) (l : List J) :
    stores m x l = true ↔ writes m x l := by
  simp only [stores,writes,List.all_eq_true,decide_eq_true_eq]

private def cache (m : Format) (js : List J) (q : Int) (p : Delta.Query J) :
    (ss : List (Delta.Step J)) → (x y : Delta.Vec J) → (r : Int) →
    Decidable (runStored m js q p ss x y r).safe
  | [], x, y, r => by
    simp only [runStored, Delta.ready, Delta.within]
    infer_instance
  | s::ss, x, y, r => by
    let c := refineStep js q s y r
    let u := Delta.update js (fineStep q s) true x
    letI : Decidable (writes m u js) := decidable_of_iff _ (writesOK m u js)
    letI := cache m js q p ss (nextValue m u ss)
      (Delta.update js s true y) (nextCost m u js c.radius ss)
    letI : Decidable (Delta.valid js c (Delta.scale q y) r) := by
      simp only [Delta.valid,Delta.contraction,Delta.within]
      infer_instance
    simp only [runStored]
    infer_instance

def proofCheck (m : Format) (q : Int) :
    (e : Mixed.Expr J) → Decidable (prepared q m e)
  | .fixed x => by
    simp only [prepared, simulate]
    apply finish
  | .cache p => by
    letI : Decidable (cacheStored q m p).safe :=
      cache m p.sites q p.query p.steps (Delta.scale q (p.initial true)) (p.initial true) 0
    simp only [prepared, simulate]
    apply finish
  | .lookup g u => by
    letI : Decidable (simulate q m u).safe := proofCheck m q u
    simp only [prepared, simulate]
    apply finish
  | .cast a b u => by
    letI : Decidable (simulate q m u).safe := proofCheck m q u
    simp only [prepared, simulate]
    apply finish
  | .weight b u => by
    letI : Decidable (simulate q m u).safe := proofCheck m q u
    simp only [prepared, simulate]
    apply finish
  | .add u v => by
    letI : Decidable (simulate q m u).safe := proofCheck m q u
    letI : Decidable (simulate q m v).safe := proofCheck m q v
    simp only [prepared, simulate]
    apply finish
  | .product a b u v => by
    letI : Decidable (simulate q m u).safe := proofCheck m q u
    letI : Decidable (simulate q m v).safe := proofCheck m q v
    simp only [prepared, simulate]
    apply finish
  | .relu u => by
    letI : Decidable (simulate q m u).safe := proofCheck m q u
    simp only [prepared, simulate]
    apply finish

variable {f : Origin.Image} (d : Rig f J) (B : Int) (z : Input f) (i : Reg f)

def fits :=
  decide ((limit d z i).work ≤ d.ceiling.work ∧ (limit d z i).space ≤ d.ceiling.space)

variable [DecidableEq J]
def check :=
  (execute d z i false).isSome && (execute d z i true).isSome && fits d z i &&
    @decide _ (proofCheck d.format d.scale (expr d z i)) &&
    decide (fradius d.scale d.format (expr d z i) ≤ B)

theorem reflects : check d B z i = true ↔ Local d B z i := by
  simp only [check,fits,Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨⟨⟨l,r⟩,k⟩,p⟩,w⟩
    exact ⟨fun b => by cases b <;> assumption,k,p,w⟩
  · intro h
    exact ⟨⟨⟨⟨h.live false,h.live true⟩,h.room⟩,h.valid⟩,h.budget⟩

end Validate
