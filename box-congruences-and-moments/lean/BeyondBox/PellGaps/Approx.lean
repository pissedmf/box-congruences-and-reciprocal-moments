module

public import BeyondBox.PellGaps.Orbit

/-!
# Approximating either root of an integral quadratic polynomial
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

namespace Quad
variable (Q : Quad)

theorem exists_orbit : ∃ P : Orbit, P.d = Q.D := by
  obtain ⟨u,hx,hy⟩ := Pell.Solution₁.exists_pos_of_not_isSquare Q.D_pos Q.D_nonsquare
  exact ⟨⟨Q.D,u,hx,hy⟩,rfl⟩

theorem S_orbit {P : Orbit} (hd : P.d = Q.D) : Q.S = P.s := by rw [S, Orbit.s, hd]

theorem pell_error {P : Orbit} (hd : P.d = Q.D) (n : ℕ) :
    ∃ p : ℤ, |Q.α * (↑(2 * Q.A * P.Y n : ℤ) : ℝ) - p| = (P.E ^ n)⁻¹ := by
  have hi := P.inverse n
  have hpos := (inv_pos.mpr (pow_pos P.E_pos n)).le
  have he := Q.S_eq.symm.trans (Q.S_orbit hd)
  rcases le_total 0 (2 * (Q.A : ℝ) * Q.α + Q.B) with h|h
  · rw [abs_of_nonneg h] at he
    refine ⟨P.X n - Q.B * P.Y n, ?_⟩
    push_cast
    rw [show Q.α * (2 * Q.A * P.Y n) - (P.X n - (Q.B : ℝ) * P.Y n) = -(P.E ^ n)⁻¹ by
        rw [hi]
        linear_combination (P.Y n : ℝ) * he, abs_neg, abs_of_nonneg hpos]
  · rw [abs_of_nonpos h] at he
    refine ⟨-P.X n - Q.B * P.Y n, ?_⟩
    push_cast
    rw [show Q.α * (2 * Q.A * P.Y n) - (-(P.X n : ℝ) - (Q.B : ℝ) * P.Y n) = (P.E ^ n)⁻¹ by
        rw [hi]
        linear_combination -(P.Y n : ℝ) * he, abs_of_nonneg hpos]

theorem double_error {P : Orbit} (hd : P.d = Q.D) (k : ℕ) :
    ∃ p : ℤ, |Q.α * (↑(4 * Q.A * P.X k * P.Y k : ℤ) : ℝ) - p| = (P.E ^ (2*k))⁻¹ := by
  rw [show 4 * Q.A * P.X k * P.Y k = 2 * Q.A * P.Y (2*k) by rw [P.Y_double]; ring]
  exact Q.pell_error hd _

end Quad

namespace Orbit
variable (P : Orbit)

/-- Uniform product bound. The discarded term is a positive inverse power. -/
theorem product_error (k : ℕ) :
    4 * (P.X k : ℝ) * P.Y k * (P.E ^ (2*k))⁻¹ ≤ 1 / P.s := by
  rw [le_div_iff₀ P.s_pos, ← div_eq_mul_inv, div_mul_eq_mul_div,
    div_le_iff₀ (pow_pos P.E_pos _)]
  linarith [P.product k, inv_pos.mpr (pow_pos P.E_pos (2*k))]

end Orbit
end BeyondBox.PellGaps
