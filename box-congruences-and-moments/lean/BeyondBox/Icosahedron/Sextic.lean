module

public import BeyondBox.Icosahedron.SexticCertificate
public import BeyondBox.Icosahedron.Pole
public import Mathlib.Tactic.LinearCombination

/-!
# The derivative numerator and the critical sextic discriminant
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron

open Certificate

variable {K : Type*} [CommRing K]

section Critical

open WCertificate

/-- Numerator of the derivative of P/Q. -/
def WPoly (u : K) : K[X] := p0 u

theorem WPoly_eq (u : K) :
    WPoly u = (PPoly u).derivative * QPoly - PPoly u * (QPoly : K[X]).derivative := by
  simp [WPoly, p0, vec6, PPoly, P, QPoly, Q, map_ofNat, derivative_pow]
  ring

theorem WPoly_derivative (u : K) : (WPoly u).derivative = p1 u := by
  simp only [WPoly, p0, p1, vec6, vec5, derivative_add, derivative_mul, derivative_C,
    derivative_X_pow, derivative_X]
  norm_num [map_ofNat]
  ring

theorem WPoly_deg (u : K) (h3 : (3 : K) ≠ 0) : (WPoly u).natDegree = 6 := by
  unfold WPoly p0
  exact natDegree_eq_of_le_of_coeff_ne_zero (vec6_deg _ _ _ _ _ _ _) (by simpa using h3)

theorem WPoly_lead (u : K) (h3 : (3 : K) ≠ 0) : (WPoly u).leadingCoeff = 3 := by
  rw [leadingCoeff, WPoly_deg u h3]
  exact vec6_lead _ _ _ _ _ _ _

theorem map_WPoly {L : Type*} [CommRing L] (φ : K →+* L) (u : K) :
    (WPoly u).map φ = WPoly (φ u) := by
  simp [WPoly, p0, vec6, map_ofNat]

theorem resultant_W (u : K) :
    (WPoly u).resultant (WPoly u).derivative 6 5 = 786432 * A₀ u ^ 6 * B₀ u ^ 4 := by
  let φ := eval₂RingHom (Int.castRingHom K) u
  have e := certificate X (evalRingHom (0 : ℤ)) (by simp)
  rw [← WPoly_derivative] at e
  change (WPoly X).resultant (WPoly X).derivative 6 5 = _ at e
  have h := congrArg φ e
  rw [← resultant_map_map, ← derivative_map, map_WPoly] at h
  have hx : φ X = u := eval₂_X _ _
  rw [hx] at h
  simpa [hx, A₀, B₀, map_ofNat] using h

theorem discr_W [IsDomain K] (u : K) (h3 : (3 : K) ≠ 0) :
    (WPoly u).discr = -2 ^ 18 * A₀ u ^ 6 * B₀ u ^ 4 := by
  have h := resultant_deriv (natDegree_pos_iff_degree_pos.mp
    (show 0 < (WPoly u).natDegree by rw [WPoly_deg u h3]; decide))
  rw [WPoly_deg u h3, WPoly_lead u h3, show 6 - 1 = 5 by decide, resultant_W] at h
  apply mul_left_cancel₀ h3
  norm_num at h
  linear_combination h

end Critical

end BeyondBox.Icosahedron
