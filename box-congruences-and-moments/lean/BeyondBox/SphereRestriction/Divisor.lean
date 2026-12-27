module

public import BeyondBox.SphereRestriction.Discrepancy
public import BeyondBox.SphereBands.Units

/-!
# Local metrics for polynomial measurements
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open SphereBands

/-- Divisorial presentation of one coordinate frame at a real base point. -/
def MorseChartData (b t e f : ℕ) : Prop :=
  ∃ (R K : Type) (_ : CommRing R) (_ : IsDomain R) (_ : IsDiscreteValuationRing R)
    (_ : Field K) (n : ℕ)
    (L : LocalFrame R K n) (M : MorseFrame L e f), M.sites.card = t ∧ M.degree = b

theorem MorseChartData.differential {b t e f : ℕ} (h : MorseChartData b t e f) :
    DifferentialWitness (1*(t-1)) e f := by
  obtain ⟨R, K, _, _, _, _, n, L, M, rfl, _⟩ := h
  rw [one_mul]
  exact ⟨R, K, inferInstance, inferInstance, inferInstance, n, L, ⟨M.chart⟩⟩


variable {b t : ℕ} {gap hF C : ℝ}

/-- A local monomial factorization for the incidence and discrepancy metrics
on a lift. The Jacobian is supplied only in the original regular coordinates.
The unit factors have fixed upper and lower bounds. -/
structure MorseMetrics (b t : ℕ) (gap hF C : ℝ) where
  n : ℕ
  e : Fin n → ℕ
  f : Fin n → ℕ
  radius : Fin n → ℝ
  positive : ∀ i, 0 < radius i
  small : ∀ i, radius i ≤ 1
  frames : ∀ i, e i ≠ 0 → MorseChartData b t (e i) (f i)
  unitE : ℝ
  unitF : ℝ
  boundsE : Real.exp (-C) ≤ unitE ∧ unitE ≤ Real.exp C
  boundsF : Real.exp (-C) ≤ unitF ∧ unitF ≤ Real.exp C
  places : ℕ
  tower : Fin places → Tower 3
  weight : Fin places → ℝ
  good : ∀ i, 0 ≤ weight i
  incidence : gap = unitE * ∏ i, radius i ^ e i
  discrepancy : hF = -Real.log (unitF * ∏ i, radius i ^ f i) +
    ∑ p, ((tower p).order : ℝ) * weight p

def MorseMetrics.normalized (D : MorseMetrics b t gap hF C) :
    LocalMetrics 3 (1*(t-1)) gap hF C where
  n := D.n
  e := D.e
  f := D.f
  β i := -Real.log (D.radius i)
  positive i := neg_nonneg.mpr (Real.log_nonpos (D.positive i).le (D.small i))
  jac i hi := (D.frames i hi).differential
  places := D.places
  tower := D.tower
  weight := D.weight
  good := D.good
  incidence := by
    have hu := (Real.exp_pos _).trans_le D.boundsE.1
    rw (occs := .pos [1]) [D.incidence]
    rw [local_expansion hu _ _ D.positive, add_sub_cancel_right]
    exact bounded_unit D.boundsE
  discrepancy := by
    have hu := (Real.exp_pos _).trans_le D.boundsF.1
    rw (occs := .pos [1]) [D.discrepancy]
    rw [local_expansion hu _ _ D.positive, add_assoc, add_sub_cancel_right]
    exact bounded_unit D.boundsF

theorem MorseMetrics.lower (D : MorseMetrics b t gap hF C) :
    ((t-2 : ℕ) : ℝ) * (-Real.log gap) ≤ hF + (((t-2 : ℕ) : ℝ) + 1) * C := by
  simpa only [one_mul, Nat.sub_sub] using D.normalized.lower rfl

end BeyondBox.SphereRestriction
