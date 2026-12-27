module

public import BeyondBox.TwistDirections.Conclusion
public import BeyondBox.TwistDirections.Modular

/-!
# The directional count for small quadratic twists
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped Topology
open BeyondBox.TwistAsymptotic

variable {n : ℕ} {J : Finset (Fin (n+1))} {w : ℕ} {K α : ℝ} {A : ℝ → ℝ}

/-- The limiting constant is positive from the zeta residues and real volume. -/
theorem DirectionalData.positive (D : DirectionalData J w K α A) : 0 < K := by
  have hp := mul_pos D.area_pos D.T.main.base.constant_pos
  rw [D.normal] at hp
  exact pos_of_mul_pos_right hp (by positivity)

/-- Directional limit with the exact polytope and the factor of two for signs.
The branch selector in the hypotheses permits either the short square-divisor
sieve or the stronger square-part estimate from the height inequality. -/
theorem directional_limit (hα : 0 < α) (hα' : α ≤ 1/8)
    (data : DirectionalData J w K α A) :
    Tendsto (fun X => A X / mainScale (n+1) X) atTop
      (𝓝 ((w : ℝ) * K * poly (n+1) J.card (4*α))) := by
  have hL : 0 < 4*α := by positivity
  have hL' : 4*α ≤ 1/2 := by linarith
  have h1 : Tendsto data.approximantLimit (𝓝[>] 0)
      (𝓝 (volume.real (realDomain data.Q) * (data.T.ca * poly (n+1) J.card (4*α)))) :=
    (area_limit data.continuous data.finite).mul
      ((inner_vol_limit J hL hL').const_mul data.T.ca)
  have h2 := (Profiles.boundary_vanishes J data.T.cb hL hL').const_mul (archCost data.C)
  rw [mul_zero] at h2
  have h : Tendsto (fun X => 2 * A X / mainScale (n+1) X) atTop
      (𝓝 (volume.real (realDomain data.Q) * (data.T.ca * poly (n+1) J.card (4*α)))) := by
    refine two_limits (g := data.approximant) (r := data.remainder) h1 h2 ?_
    filter_upwards [data.normalized hα hα', Ioo_mem_nhdsGT (show (0:ℝ) < 1 by norm_num)]
      with η hh hη
    exact ⟨(data.fixed η hη.1 hη.2).1,(data.fixed η hη.1 hη.2).2,hh⟩
  rw [← mul_assoc, data.normal] at h
  convert h.div_const 2 using 1
  · ext X
    ring
  · congr 1
    ring

end BeyondBox.TwistDirections
