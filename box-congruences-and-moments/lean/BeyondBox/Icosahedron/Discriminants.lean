module

public import BeyondBox.Icosahedron.QuinticCertificate

/-!
# The discriminant of the quintic after arbitrary specialization
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron

open Certificate

variable {K : Type*} [CommRing K]

section Quintic

open fCertificate

theorem fPoly_vec (u v : K) : fPoly u v = p0 u v := by
  simp [fPoly, f, p0, vec5, map_ofNat]
  ring

theorem fPoly_derivative (u v : K) : (fPoly u v).derivative = p1 u v := by
  rw [fPoly_vec]
  simp only [p0, p1, vec5, vec4, derivative_add, derivative_mul, derivative_C,
    derivative_X_pow, derivative_X]
  norm_num [map_ofNat]
  ring

theorem fPoly_monic (u v : K) : (fPoly u v).Monic := by
  rw [fPoly_vec, p0]
  exact monic_of_natDegree_le_of_coeff_eq_one 5 (vec5_deg _ _ _ _ _ _) (by simp)

theorem fPoly_deg [Nontrivial K] (u v : K) : (fPoly u v).natDegree = 5 := by
  rw [fPoly_vec, p0]
  exact natDegree_eq_of_le_of_coeff_ne_zero (vec5_deg _ _ _ _ _ _) (by simp)

theorem map_fPoly {L : Type*} [CommRing L] (φ : K →+* L) (u v : K) :
    (fPoly u v).map φ = fPoly (φ u) (φ v) := by
  simp [fPoly, f]

theorem map_F {L : Type*} [CommRing L] (φ : K →+* L) (u v : K) :
    φ (F u v) = F (φ u) (φ v) := by
  simp [F, F₀, F₁, F₂, map_ofNat]

/-- Specializing after cancellation in ℤ[u,v] keeps every fibre, including
those for which a leading coefficient in the certificate vanishes. -/
theorem resultant_f (u v : K) :
    (fPoly u v).resultant (fPoly u v).derivative 5 4 = F u v ^ 2 := by
  let η := (evalRingHom (0 : ℤ)).comp (evalRingHom (0 : ℤ[X]))
  let φ := eval₂RingHom (eval₂RingHom (Int.castRingHom K) u) v
  have e := certificate (C X) X η (by simp [η]) (by simp [η])
  rw [← fPoly_derivative, ← fPoly_vec] at e
  have h := congrArg φ e
  rw [← resultant_map_map, ← derivative_map, map_fPoly, map_pow, map_F] at h
  have hx : φ X = v := eval₂_X _ _
  have hu : φ (C X) = u := (eval₂_C _ _).trans (eval₂_X _ _)
  rw [hx, hu] at h
  exact h

theorem discr_f [Nontrivial K] (u v : K) : (fPoly u v).discr = F u v ^ 2 := by
  have h := resultant_deriv (natDegree_pos_iff_degree_pos.mp
    (show 0 < (fPoly u v).natDegree by rw [fPoly_deg]; decide))
  rw [fPoly_deg, (fPoly_monic u v).leadingCoeff, show 5 - 1 = 4 by decide, resultant_f] at h
  norm_num at h
  exact h.symm

end Quintic

end BeyondBox.Icosahedron
