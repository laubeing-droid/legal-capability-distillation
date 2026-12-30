import Engine
import Origin

namespace Tariff

-- Prefix-coded lengths include arbitrarily large addresses, literals
-- and tags even when their branch is not taken.
def natBits (n : Nat) := 2 * (Nat.log2 n + 1) + 1
def sint (x : Int) := 1 + natBits x.natAbs
def tag (t : Origin.Tag) :=
  natBits t.version + natBits t.layer + natBits t.head + natBits t.tick + natBits t.site
def addr : Origin.Addr → Nat
  | .material n | .weight n | .receipt n | .present n => 4 + natBits n
  | .prior n t => 4 + natBits n + tag t
  | _ => 4
def node (n : Origin.Node) := tag n.tag + 3 + addr n.left + addr n.right

def listBits {α : Type} (u : α → Nat) (l : List α) :=
  natBits l.length + (l.map u).sum

def source (f : Origin.Image) (p : Origin.Packet) :=
  natBits f.width + natBits f.version + listBits sint f.weights +
  listBits node f.code + listBits sint p.raw + listBits sint p.seen

def tables (book : Engine.Tables) :=
  listBits (fun e : Engine.Path × Engine.Table =>
    natBits e.1.length + e.1.length +
    listBits (fun r : Int × Int × Int => sint r.1 + sint r.2.1 + sint r.2.2) e.2) book

-- Include physical witnesses and reader, not a prospective code number.
structure Files where
  reader : Assets.Bits
  proofs : Assets.Bits
  extra : Assets.Manifest
  checks : List Nat

def evidence (a : Files) :=
  (Assets.pack (a.reader :: a.proofs :: Assets.fields a.extra)).length +
  listBits natBits a.checks

theorem manifest (a : Files) :
    evidence a = 2*(a.reader.length + (a.proofs.length + Assets.payload (Assets.fields a.extra))) +
    2*((Assets.fields a.extra).length + 2) + 1 + listBits natBits a.checks := by
  unfold evidence
  rw [Assets.wireSize]
  simp only [List.length_cons,Assets.payload] <;> omega

variable {I J : Type}

def tokenBits (n : Nat) (indices : List J) (t : Heads.Token I J) :=
  let pin := fun x : Heads.Pin I => natBits n + natBits x.stride
  pin t.write + pin t.decay +
    listBits (fun j => pin (t.key j) + pin (t.value j) + sint (t.force j) + sint (t.radius j)) indices

def cacheBits (n : Nat) (g : Heads.Head I J) :=
  sint g.U + sint g.H + sint g.T + sint g.norm + sint g.den +
  listBits (fun j => 2 * natBits g.sites.length + natBits n +
    natBits (g.query j).stride + sint (g.error j)) g.sites +
  listBits (tokenBits n g.sites) g.tokens

def plan (s : Heads.Bundle I J) (n : Nat) : Frozen.Plan I → Nat
  | .input _ => 4 + natBits n
  | .weight k => 4 + sint k
  | .cache j _ =>
    let g := Engine.group s j
    4 + natBits j + natBits (s.route j).1 + natBits g.sites.length + cacheBits n g
  | .unary g _ u => 4 + sint g.lo + sint g.hi + sint g.slope + sint g.localError + plan s n u
  | .cast d r l h _ u => 4 + sint d + sint r + sint l + sint h + plan s n u
  | .linear k u => 4 + sint k + plan s n u
  | .relu u => 4 + plan s n u
  | .add u v => 4 + plan s n u + plan s n v
  | .product a b u v => 4 + natBits a + natBits b + plan s n u + plan s n v

structure Bill where
  work : Nat
  space : Nat

def below (a b : Bill) := a.work ≤ b.work ∧ a.space ≤ b.space

-- First component accounts for all reads and arithmetic. Second component
-- reserves both cache generations, one stack and a materialized tape.
structure Rate where
  setup : Nat
  front : Nat
  visit : Nat
  fixed : Nat
  cell : Nat

def invoice (r : Rate) (writes steps : Nat) : Bill :=
  ⟨r.setup + writes*r.front + steps*r.visit, r.fixed + (writes+3*steps)*r.cell⟩

theorem monotone (r : Rate) {u v m n : Nat} (a : u ≤ v) (b : m ≤ n) :
    below (invoice r u m) (invoice r v n) := by
  exact ⟨Nat.add_le_add (Nat.add_le_add_left (Nat.mul_le_mul_right r.front a) r.setup)
    (Nat.mul_le_mul_right r.visit b),Nat.add_le_add_left
      (Nat.mul_le_mul_right r.cell (show u+3*m ≤ v+3*n by omega)) r.fixed⟩

variable (f : Origin.Image) (p : Origin.Packet) (s : Heads.Bundle I J)
  (book : Engine.Tables) (w : Nat) (i : I) (a : Files)

def rate : Rate :=
  let n := f.code.length
  let steps := Engine.cap s book [] (s.plans i)
  let payload := source f p + tables book + evidence a + plan s n (s.plans i) +
    natBits n + natBits s.w + natBits w
  let size := payload + n + steps + 1
  let cell := Binary.frameBits f.width + Binary.frameBits w + 8 * natBits size + payload
  let scan := 64 * size * cell
  let stack := 16 * (w + f.width + 8) * cell
  ⟨3*payload + a.checks.sum + 2*scan, scan + Binary.fee f.width,
   scan + Binary.fee w, payload + stack + 2*scan, cell⟩

def limit := invoice (rate f p s book w i a) f.code.length (Engine.cap s book [] (s.plans i))

theorem bounded {t : Origin.Bank} {steps : Nat}
    (read : Origin.load f p f.code = some t)
    (le : steps ≤ Engine.cap s book [] (s.plans i)) :
    below (invoice (rate f p s book w i a) t.length steps) (limit f p s book w i a) := by
  have length := (Origin.checked read).2.2.2
  exact monotone _ (Nat.le_of_eq length) le

variable [DecidableEq J]

theorem receipt (x : I → Int) (b : Bool) {t : Origin.Bank} {out : Int × Nat}
    (read : Origin.load f p f.code = some t)
    (env : Heads.envelope s.w x) (full : Engine.full book [] (s.plans i))
    (run : Engine.drive s book w x b [] (s.plans i) = some out) :
    out.1 = Mixed.eval b (Engine.signals s x (s.plans i)) ∧
    below (invoice (rate f p s book w i a) t.length out.2) (limit f p s book w i a) := by
  obtain ⟨eq,le⟩ := Engine.simulate s book w x b env [] _ full out run
  exact ⟨eq,bounded f p s book w i a read le⟩

def fromBank (f : Origin.Image) (t : Origin.Bank) (j : Fin f.code.length) :=
  ((t[j.val]?).map Prod.snd).getD 0

theorem loaded (model : Heads.Bundle (Fin f.code.length) J) (j : Fin f.code.length)
    (b : Bool) {t : Origin.Bank} {out : Int × Nat}
    (read : Origin.load f p f.code = some t)
    (env : Heads.envelope model.w (fromBank f t))
    (full : Engine.full book [] (model.plans j))
    (run : Engine.drive model book w (fromBank f t) b [] (model.plans j) = some out) :
    Origin.Trace f p f.code [] t ∧
    out.1 = Mixed.eval b (Engine.signals model (fromBank f t) (model.plans j)) ∧
    below (invoice (rate f p model book w j a) t.length out.2) (limit f p model book w j a) :=
  ⟨(Origin.checked read).2.2.1,
    receipt f p model book w j a (fromBank f t) b read env full run⟩

theorem buffers (g : Heads.Head I J) (c : J) (x : I → Int) (b : Bool) (m w : Nat)
    (old : Batch.Vec J) (tok : Heads.Token I J) {out : Batch.Vec J × Nat}
    (env : Heads.envelope m x) (bound : old.length ≤ g.sites.length)
    (ok : Shared.tick g c x b w old tok = some out) :
    out.1.length = g.sites.length ∧ old.length + out.1.length ≤ 2*g.sites.length ∧
    out.2 ≤ Shared.tickCap g.sites.length := by
  obtain ⟨eq,le⟩ := Shared.tickEq g c x b m w env tok old ok
  have size : out.1.length = g.sites.length := by simp [eq,Batch.freeze]
  exact ⟨size,by omega,le⟩

-- Release a workspace between independent calls. Do not release evidence
-- needed later; the caller separately reserves that persistent archive.
def series : List Bill → Bill
  | [] => ⟨0,0⟩
  | b::bs =>
    let tail := series bs
    ⟨b.work+tail.work,max b.space tail.space⟩

theorem sequential (l : List Bill) (cap : Bill) (each : ∀ z, z ∈ l → below z cap) :
    (series l).work ≤ l.length * cap.work ∧ (series l).space ≤ cap.space := by
  induction l with
  | nil => simp [series]
  | cons z l ih =>
    have h := each z (by simp)
    have t := ih (fun y hy => each y (by simp [hy]))
    unfold below at h
    simp only [series,List.length_cons,Nat.succ_mul]
    omega

theorem replay (l r : List Bill) :
    (series (l++r)).work = (series l).work + (series r).work ∧
    (series (l++r)).space = max (series l).space (series r).space := by
  induction l with
  | nil => simp [series]
  | cons z l ih =>
    simp only [List.cons_append,series,ih.1,ih.2]
    omega

theorem tree (paths : List (List Bill)) (l : List Bill) (h : l ∈ paths) :
    below (series l) (series (paths.map series)) := by
  induction paths with
  | nil => simp at h
  | cons v vs ih =>
    simp only [List.map_cons,series]
    rw [List.mem_cons] at h
    cases h with
    | inl eq =>
      subst v
      unfold below
      omega
    | inr mem =>
      have q := ih mem
      unfold below at *
      omega

theorem retention (p : List Bill) (again : Bill)
    (fits : again.space ≤ (series p).space) :
    (series (p ++ [again])).work = (series p).work + again.work ∧
    (series (p ++ [again])).space = (series p).space := by
  obtain ⟨cost,peak⟩ := replay p [again]
  simp only [series] at cost peak
  omega

end Tariff
