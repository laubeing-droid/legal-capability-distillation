import Std

namespace Route4Currency211

inductive Currency where
  | cny | hkd | usd | eur | other (code : Nat)
  deriving DecidableEq, Repr

inductive Channel where
  | mainland | hongkong | other (code : Nat)
  deriving DecidableEq, Repr

-- A common denominator supplied for the finite approved rational quotes.
-- rateNum / scale is an exact rational conversion, never a float.
structure Quote where
  id : Nat
  currency : Currency
  rateNum : Nat
  sourceFee : Nat
  baseFee : Nat
  deriving DecidableEq, Repr

structure Payment where
  eventId : Nat
  channel : Channel
  reservationId : Nat
  gross : Nat
  quote : Quote
  deriving DecidableEq, Repr

def valid (scale : Nat) (approved : List Quote) (p : Payment) : Prop :=
  0 < scale ∧ 0 < p.quote.rateNum ∧
  p.quote ∈ approved ∧ p.quote.sourceFee ≤ p.gross ∧
  p.quote.baseFee * scale ≤ (p.gross - p.quote.sourceFee) * p.quote.rateNum
instance (scale : Nat) (approved : List Quote) (p : Payment) : Decidable (valid scale approved p) :=
  by unfold valid; infer_instance

def localNet (p : Payment) : Nat := p.gross - p.quote.sourceFee
def exactScaled (scale : Nat) (p : Payment) : Nat :=
  localNet p * p.quote.rateNum - p.quote.baseFee * scale
def roundedMinor (scale : Nat) (p : Payment) : Nat := exactScaled scale p / scale
def residualScaled (scale : Nat) (p : Payment) : Nat := exactScaled scale p % scale

theorem gross_source_fee_balance (scale : Nat) (approved : List Quote) (p : Payment)
    (h : valid scale approved p) :
    p.gross = localNet p + p.quote.sourceFee := by
  have a := h.2.2.2.1
  unfold localNet; omega

theorem converted_before_basefee (scale : Nat) (approved : List Quote) (p : Payment)
    (h : valid scale approved p) :
    localNet p * p.quote.rateNum = exactScaled scale p + p.quote.baseFee * scale := by
  have a := h.2.2.2.2
  unfold localNet at *; unfold exactScaled localNet; omega

theorem receipt_quote_bound (scale : Nat) (approved : List Quote) (p : Payment)
    (h : valid scale approved p) : p.quote ∈ approved := h.2.2.1

theorem unapproved_currency_not_valid (scale : Nat) (approved : List Quote) (p : Payment)
    (h : ∀ q ∈ approved, q.currency ≠ p.quote.currency) : ¬ valid scale approved p := by
  intro v; exact h p.quote (receipt_quote_bound scale approved p v) rfl

theorem floor_and_residual_exact (scale : Nat) (p : Payment) :
    exactScaled scale p = roundedMinor scale p * scale + residualScaled scale p := by
  unfold roundedMinor residualScaled
  rw [Nat.mul_comm, Nat.add_comm]
  exact (Nat.mod_add_div _ _).symm

theorem residual_lt_scale (scale : Nat) (p : Payment) (h : 0 < scale) :
    residualScaled scale p < scale := Nat.mod_lt _ h

def exactTotal (scale : Nat) (ps : List Payment) : Nat :=
  (ps.map (exactScaled scale)).sum

def roundedTotal (scale : Nat) (ps : List Payment) : Nat :=
  (ps.map (roundedMinor scale)).sum

def residualTotal (scale : Nat) (ps : List Payment) : Nat :=
  (ps.map (residualScaled scale)).sum

theorem full_rounding_account (scale : Nat) (ps : List Payment) :
    exactTotal scale ps = roundedTotal scale ps * scale + residualTotal scale ps := by
  induction ps with
  | nil => simp [exactTotal,roundedTotal,residualTotal]
  | cons p ps ih =>
    simp only [exactTotal,roundedTotal,residualTotal,List.map_cons,List.sum_cons,Nat.add_mul] at *
    have eq := floor_and_residual_exact scale p
    omega

def channelRows (c : Channel) (ps : List Payment) : List Payment := ps.filter (fun p => p.channel == c)

theorem channel_row_iff (c : Channel) (ps : List Payment) (p : Payment) :
    p ∈ channelRows c ps ↔ p ∈ ps ∧ p.channel = c := by simp [channelRows]

theorem channel_split (scale : Nat) (c : Channel) (ps : List Payment) :
    exactTotal scale ps =
      exactTotal scale (channelRows c ps) +
      exactTotal scale (ps.filter (fun p => !(p.channel == c))) := by
  induction ps with
  | nil => simp [exactTotal,channelRows]
  | cons p ps ih =>
    by_cases h : p.channel = c <;> simp [channelRows,exactTotal,h] at * <;> omega

def remaining (scale cap pending : Nat) (ps : List Payment) : Nat :=
  cap * scale - exactTotal scale ps - pending

def mayReserve (scale cap pending requested : Nat) (ps : List Payment) : Prop :=
  exactTotal scale ps + pending + requested * scale ≤ cap * scale

theorem next_uses_actual_exact (scale cap pending requested : Nat) (ps : List Payment) :
    mayReserve scale cap pending requested ps ↔
      exactTotal scale ps + pending ≤ cap * scale ∧
      requested * scale ≤ remaining scale cap pending ps := by unfold mayReserve remaining; omega

theorem over_cap_no_reserve (scale cap pending requested : Nat) (ps : List Payment)
    (h : cap * scale < exactTotal scale ps + pending) :
    ¬ mayReserve scale cap pending requested ps := by unfold mayReserve; omega

instance (scale cap pending requested : Nat) (ps : List Payment) : Decidable (mayReserve scale cap pending requested ps) := by unfold mayReserve; infer_instance

def qHK : Quote := ⟨1,.hkd,9,1,1⟩
def qCN : Quote := ⟨2,.cny,10,0,0⟩
def pHK : Payment := ⟨1,.hongkong,10,14,qHK⟩
def pCN : Payment := ⟨2,.mainland,11,2,qCN⟩

theorem example_currency_exact :
    valid 10 [qHK,qCN] pHK ∧ valid 10 [qHK,qCN] pCN ∧
    exactScaled 10 pHK = 107 ∧ roundedMinor 10 pHK = 10 ∧ residualScaled 10 pHK = 7 ∧
    exactTotal 10 [pHK,pCN] = 127 ∧ roundedTotal 10 [pHK,pCN] = 12 ∧
    residualTotal 10 [pHK,pCN] = 7 ∧
    ¬ mayReserve 10 12 0 0 [pHK,pCN] := by decide

end Route4Currency211
