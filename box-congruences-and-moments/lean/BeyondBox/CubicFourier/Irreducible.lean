module

public import BeyondBox.CubicFourier.Infinity
public import Mathlib.RingTheory.Polynomial.RationalRoot
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Algebra.Polynomial.Degree.SmallDegree
public import Mathlib.RingTheory.Polynomial.GaussLemma

/-!
# Absolute irreducibility over the rational function field
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CubicFourier

open Icosahedron Polynomial

theorem cubic_eq {A : Type*} [CommRing A] (u : A) :
    FPoly u = C (-27 : A) * X ^ 3 + C (F₂ u) * X ^ 2 + C (F₁ u) * X + C (F₀ u) := by
  simp only [FPoly, F, F₀, F₁, F₂, map_add, map_sub, map_neg, map_pow, map_mul, map_ofNat]
  ring

variable {k K : Type*} [Field k] [Field K] [Algebra k[X] K] [IsFractionRing k[X] K]

/-- Over the fraction field of any k[u] of characteristic different from two and
three the cubic is irreducible. In particular k may already be algebraically closed. -/
theorem generic_irreducible (h2 : (2 : k) ≠ 0) (h3 : (3 : k) ≠ 0) :
    Irreducible (FPoly (algebraMap k[X] K X)) := by
  have h27 : (-27 : k) ≠ 0 := by
    rw [show (-27 : k) = -(3 ^ 3) by ring]
    exact neg_ne_zero.mpr (pow_ne_zero _ h3)
  have hu : IsUnit (-27 : k[X]) := by
    simpa only [map_neg, map_ofNat] using (isUnit_iff_ne_zero.mpr h27).map (C : k →+* k[X])
  have hK : (-27 : K) ≠ 0 := by
    simpa only [map_neg, map_ofNat] using (hu.map (algebraMap k[X] K)).ne_zero
  apply Polynomial.irreducible_of_degree_le_three_of_not_isRoot
  · rw [cubic_eq, natDegree_cubic hK]
    simp
  intro v hv
  rw [IsRoot, eval_FPoly] at hv
  have he : aeval v (FPoly (X : k[X])) = 0 := by
    simpa [FPoly, F, F₀, F₁, F₂, map_ofNat] using hv
  have hlead : IsUnit (FPoly (X : k[X])).leadingCoeff := by
    rw [cubic_eq, leadingCoeff_cubic hu.ne_zero]
    exact hu
  obtain ⟨w,hw⟩ := IsFractionRing.isInteger_of_isUnit_den (A := k[X])
    (isUnit_of_dvd_unit (den_dvd_of_is_root he) hlead)
  change algebraMap k[X] K w = v at hw
  apply no_polynomial_root h2 h3 w
  apply IsFractionRing.injective k[X] K
  rw [← hw] at hv
  simpa [F, F₀, F₁, F₂, map_ofNat] using hv

end BeyondBox.CubicFourier
