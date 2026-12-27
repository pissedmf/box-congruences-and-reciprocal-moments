module

public import BeyondBox.Icosahedron.Discriminants
public import BeyondBox.Icosahedron.Sign
public import BeyondBox.Icosahedron.Twist

/-!
# The sign of the root action after twisting
-/

@[expose] public section

noncomputable section

open Polynomial Equiv
open scoped Classical

namespace BeyondBox.Icosahedron

variable {K : Type*} [Field K] [CharZero K]

private theorem derivative_scale (p : K[X]) (z : K) :
    (p.scaleRoots z).derivative = p.derivative.scaleRoots z := by
  ext n
  rw [coeff_derivative, coeff_scaleRoots, coeff_scaleRoots, coeff_derivative, natDegree_derivative,
    show p.natDegree - (n + 1) = p.natDegree - 1 - n by omega]
  ring

private theorem res_disc (p : K[X]) (hm : p.Monic) (hd : p.natDegree = 5) :
    p.resultant p.derivative = p.discr := by
  rw [natDegree_derivative, resultant_deriv (natDegree_pos_iff_degree_pos.mp (show 0 < p.natDegree by omega)),
    hm.leadingCoeff, hd]
  norm_num

theorem twistPoly_eq (α u v : K) (hα : α ≠ 0) :
    twistPoly (α ^ 2) u v =
      (taylor (3 / 2) (fPoly (-15 / 2 + α * u) (-90 + α * v))).scaleRoots α⁻¹ := by
  let : Infinite K := Infinite.of_injective (Nat.cast : ℕ → K) Nat.cast_injective
  apply Polynomial.funext
  intro x
  rw [eval_twistPoly _ _ _ _ hα]
  have h := scaleRoots_eval_mul
    (taylor (3 / 2) (fPoly (-15 / 2 + α * u) (-90 + α * v))) (α*x) α⁻¹
  rw [inv_mul_cancel_left₀ hα, natDegree_taylor, fPoly_deg, taylor_eval, eval_fPoly,
    add_comm (α * x)] at h
  exact h.symm

theorem twistPoly_monic (α u v : K) (hα : α ≠ 0) : (twistPoly (α ^ 2) u v).Monic := by
  rw [twistPoly_eq α u v hα, Monic, leadingCoeff_scaleRoots, leadingCoeff_taylor]
  exact (fPoly_monic _ _).leadingCoeff

theorem twistPoly_deg (α u v : K) (hα : α ≠ 0) : (twistPoly (α ^ 2) u v).natDegree = 5 := by
  rw [twistPoly_eq α u v hα, natDegree_scaleRoots, natDegree_taylor, fPoly_deg]

theorem twistPoly_discr (α u v : K) (hα : α ≠ 0) :
    (twistPoly (α ^ 2) u v).discr =
      α ^ 2 * (twistBranch (α ^ 2) u v / (4 * (α ^ 2) ^ 5)) ^ 2 := by
  let p := fPoly (-15 / 2 + α * u) (-90 + α * v)
  have h₁ := resultant_taylor p p.derivative (3 / 2)
  rw [taylor_derivative, res_disc p (fPoly_monic _ _) (fPoly_deg _ _)] at h₁
  have h₂ := resultant_scaleRoots (taylor (3 / 2) p) (taylor (3 / 2) p).derivative α⁻¹
  rw [← derivative_scale, h₁] at h₂
  change (twistPoly (α ^ 2) u v).discr = _
  rw [← res_disc _ (twistPoly_monic α u v hα) (twistPoly_deg α u v hα),
    twistPoly_eq α u v hα, h₂, natDegree_derivative, natDegree_taylor, fPoly_deg]
  unfold p
  rw [discr_f, show F (-15 / 2 + α * u) (-90 + α * v) = α * twistBranch (α ^ 2) u v / 4 by
    apply (eq_div_iff (by norm_num : (4 : K) ≠ 0)).mpr
    rw [mul_comm]; exact F_descent α u v]
  norm_num
  field_simp

/-- The sign of each root permutation equals the action on the chosen square
root. This statement works over any ambient field containing all five roots. -/
theorem twist_character (α u v : K) (hα : α ≠ 0) (hF : twistBranch (α ^ 2) u v ≠ 0)
    (r : Fin 5 → K) (he : twistPoly (α ^ 2) u v = ∏ i, (X - C (r i)))
    (σ : K →+* K) (π : Perm (Fin 5)) (h : ∀ i, σ (r i) = r (π i))
    (hd : σ (α ^ 2) = α ^ 2) (hu : σ u = u) (hv : σ v = v) :
    σ α = (π.sign : ℤ) * α := by
  apply root_sign (twistPoly_monic α u v hα) (twistPoly_deg α u v hα) r he σ π h
    (twistPoly_discr α u v hα)
  · exact div_ne_zero hF (mul_ne_zero (by norm_num) (pow_ne_zero _ (pow_ne_zero _ hα)))
  · generalize α ^ 2 = d at hd ⊢
    simp [twistBranch, hd, hu, hv, map_ofNat]

end BeyondBox.Icosahedron
