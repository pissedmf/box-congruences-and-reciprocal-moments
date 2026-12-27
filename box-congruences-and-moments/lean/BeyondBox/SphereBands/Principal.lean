module

public import BeyondBox.SphereBands.Units
public import BeyondBox.SphereBands.Sites

/-!
# From regular spherical frames to local divisor metrics
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereBands

variable {d k t : ℕ} {gap hF C : ℝ}

/-- Multiplicative normal-crossing coordinates before taking logarithms.
The functions represented by U and V are bounded above and below in the
chosen local frames. The finite-place remainder is expressed independently. -/
structure PrincipalMetrics (d k t : ℕ) (gap hF C : ℝ) where
  n : ℕ
  e : Fin n → ℕ
  f : Fin n → ℕ
  radius : Fin n → ℝ
  positive : ∀ i, 0 < radius i
  small : ∀ i, radius i ≤ 1
  raw : ∀ i, e i ≠ 0 → ∃ (R K : Type) (_ : CommRing R) (_ : IsDomain R)
    (_ : Field K) (o : ℕ) (L : LocalFrame R K o),
    Nonempty (LocalFrame.Sites L k (t-1) (e i) (f i))
  U : ℝ
  V : ℝ
  unitE : Real.exp (-C) ≤ U ∧ U ≤ Real.exp C
  unitF : Real.exp (-C) ≤ V ∧ V ≤ Real.exp C
  places : ℕ
  tower : Fin places → Tower d
  weight : Fin places → ℝ
  good : ∀ i, 0 ≤ weight i
  incidence : gap = U * ∏ i, radius i ^ e i
  discrepancy :
    hF = -Real.log (V * ∏ i, radius i ^ f i) +
      ∑ p, ((tower p).order : ℝ) * weight p

def PrincipalMetrics.metrics (D : PrincipalMetrics d k t gap hF C) :
    LocalMetrics d (k*(t-1)) gap hF C where
  n := D.n
  e := D.e
  f := D.f
  β i := -Real.log (D.radius i)
  positive i := neg_nonneg.mpr (Real.log_nonpos (D.positive i).le (D.small i))
  jac := by
    intro i hi
    obtain ⟨R, K, _, _, _, o, L, ⟨W⟩⟩ := D.raw i hi
    exact W.spherical.witness
  places := D.places
  tower := D.tower
  weight := D.weight
  good := D.good
  incidence := by
    have hp := (Real.exp_pos _).trans_le D.unitE.1
    rw (occs := .pos [1]) [D.incidence]
    rw [local_expansion hp _ _ D.positive, add_sub_cancel_right]
    exact bounded_unit D.unitE
  discrepancy := by
    have hp := (Real.exp_pos _).trans_le D.unitF.1
    rw (occs := .pos [1]) [D.discrepancy]
    rw [local_expansion hp _ _ D.positive, add_assoc, add_sub_cancel_right]
    exact bounded_unit D.unitF

end BeyondBox.SphereBands
