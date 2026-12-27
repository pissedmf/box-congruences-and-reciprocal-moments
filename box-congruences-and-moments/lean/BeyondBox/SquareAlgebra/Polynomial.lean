module

public import BeyondBox.SquareAlgebra.Example
public import BeyondBox.Icosahedron.Discriminants

/-!
# Polynomial discriminant after clearing denominators
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareAlgebra.Example

open Icosahedron Polynomial

private theorem derivative_scale (p : ℚ[X]) (d : ℚ) :
    (p.scaleRoots d).derivative = p.derivative.scaleRoots d := by
  ext i
  rw [coeff_derivative, coeff_scaleRoots, coeff_scaleRoots, coeff_derivative, natDegree_derivative,
    show p.natDegree - (i + 1) = p.natDegree - 1 - i by omega]
  ring

theorem scaled_resultant (d u v : ℚ) (hd : d ≠ 0) :
    let p := (fPoly (u/d) (v/d^3)).scaleRoots d
    p.resultant p.derivative 5 4 = (d * R d u v)^2 := by
  let f := fPoly (u/d) (v/d^3)
  have h := resultant_scaleRoots f f.derivative d
  rw [← derivative_scale, natDegree_derivative, natDegree_scaleRoots, natDegree_derivative,
    show f.natDegree = 5 from fPoly_deg _ _] at h
  dsimp only
  unfold f at h
  rw [show 5 - 1 = 4 by decide, resultant_f] at h
  rw [h, R_eq _ _ _ hd]
  ring

theorem G_scale :
    G.map (algebraMap ℤ ℚ) = (fPoly ((19:ℚ)/7) (-13193/7^3)).scaleRoots 7 := by
  apply Polynomial.funext
  intro x
  have h := scaleRoots_eval_mul (fPoly ((19:ℚ)/7) (-13193/7^3)) (x/7) 7
  rw [mul_div_cancel₀ _ (by norm_num : (7:ℚ) ≠ 0), fPoly_deg, eval_fPoly,
    ← scaled_eq _ _ _ _ (by norm_num : (7:ℚ) ≠ 0), ← g_scaled] at h
  rw [h]
  simp [G, g]

/-- The determinant computed from the scaled family agrees with the integral
polynomial discriminant. -/
theorem polynomial_discriminant : G.discr = (7 * 11^2 * (n : ℤ))^2 := by
  have h := resultant_deriv (natDegree_pos_iff_degree_pos.mp
    (show 0 < G.natDegree by rw [G_degree]; decide))
  rw [G_degree, G_monic.leadingCoeff] at h
  norm_num at h
  rw [← h]
  apply FaithfulSMul.algebraMap_injective ℤ ℚ
  rw [← resultant_map_map, ← derivative_map, G_scale]
  have hd := scaled_resultant 7 19 (-13193) (by norm_num)
  dsimp only at hd
  rw [hd]
  norm_num [R, n]

end BeyondBox.SquareAlgebra.Example
