module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FunProp

/-!
# Logarithmic scale and the one-point density polynomial
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- The natural scale for a quartic with `ℓ` rational irreducible factors. -/
def mainScale (ℓ : ℕ) (X : ℝ) : ℝ := Real.sqrt X * Real.log X ^ ℓ

/-- The clipped simplex polynomial of D06. -/
def poly (ℓ j : ℕ) (L : ℝ) : ℝ :=
  (L ^ ℓ - (4 * (j : ℝ) / 3) * (max (3 * L / 4 - 1 / 8) 0) ^ ℓ) / (ℓ.factorial : ℝ)

theorem mainScale_pos (ℓ : ℕ) {X : ℝ} (hX : 1 < X) : 0 < mainScale ℓ X :=
  mul_pos (Real.sqrt_pos.2 (by linarith)) (pow_pos (Real.log_pos hX) _)

theorem eventually_mainScale_pos (ℓ : ℕ) :
    ∀ᶠ X : ℝ in atTop, 0 < mainScale ℓ X :=
  (eventually_gt_atTop (1 : ℝ)).mono fun _ h => mainScale_pos ℓ h

theorem mainScale_succ (ℓ : ℕ) (X : ℝ) :
    mainScale (ℓ + 1) X = mainScale ℓ X * Real.log X := by
  simp only [mainScale, pow_succ, mul_assoc]

theorem continuous_poly (ℓ j : ℕ) : Continuous (poly ℓ j) := by
  unfold poly
  fun_prop

theorem poly_small {ℓ : ℕ} (hℓ : 0 < ℓ) (j : ℕ) {L : ℝ} (hL : L ≤ 1 / 6) :
    poly ℓ j L = L ^ ℓ / (ℓ.factorial : ℝ) := by
  have h : 3 * L / 4 - 1 / 8 ≤ 0 := by linarith
  rw [poly, max_eq_right h, zero_pow hℓ.ne', mul_zero, sub_zero]

theorem poly_small_pos {ℓ : ℕ} (hℓ : 0 < ℓ) (j : ℕ) {L : ℝ}
    (hL : 0 < L) (h : L ≤ 1 / 6) : 0 < poly ℓ j L := by
  rw [poly_small hℓ j h]
  exact div_pos (pow_pos hL _) (by exact_mod_cast Nat.factorial_pos ℓ)

end BeyondBox.TwistAsymptotic
