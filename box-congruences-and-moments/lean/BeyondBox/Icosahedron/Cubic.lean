module

public import BeyondBox.Icosahedron.Branch
public import BeyondBox.Icosahedron.Remainder
public import Mathlib.RingTheory.Coprime.Lemmas

/-!
# Discriminants in v and the coprimality check over the coefficient line
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.Icosahedron

open Certificate

variable {K : Type*} [CommRing K]

theorem FPoly_vec (u : K) :
    FPoly u = vec3 (-27) (F₂ u) (F₁ u) (F₀ u) := by
  rw [FPoly_cubic]
  simp [vec3, map_ofNat]
  ring

theorem FPoly_derivative (u : K) :
    (FPoly u).derivative = vec2 (-81) (2 * F₂ u) (F₁ u) := by
  rw [FPoly_vec]
  simp only [vec3, vec2, derivative_add, derivative_mul, derivative_C, derivative_X_pow, derivative_X]
  norm_num [map_ofNat]
  ring

theorem FPoly_deg [IsDomain K] (u : K) (h3 : (3 : K) ≠ 0) : (FPoly u).natDegree = 3 := by
  rw [FPoly_vec]
  apply natDegree_eq_of_le_of_coeff_ne_zero (vec3_deg _ _ _ _)
  rw [vec3_lead, show (-27 : K) = -(3 ^ 3) by ring]
  exact neg_ne_zero.mpr (pow_ne_zero _ h3)

theorem discr_F [IsDomain K] (u : K) (h3 : (3 : K) ≠ 0) :
    (FPoly u).discr = 2 ^ 12 * A₀ u ^ 5 * B₀ u ^ 3 := by
  have hd : (FPoly u).degree = 3 := by
    simpa only [Nat.cast_ofNat] using
      (degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 3)).mpr (FPoly_deg u h3)
  rw [discr_of_degree_eq_three hd, ← cubicDisc_F, FPoly_vec]
  simp only [vec3, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num [cubicDisc]

def derivativeDisc (u : K) : K := 4 * (F₂ u ^ 2 + 81 * F₁ u)

theorem discr_derivative_F [IsDomain K] (u : K) (h3 : (3 : K) ≠ 0) :
    (FPoly u).derivative.discr = derivativeDisc u := by
  rw [FPoly_derivative]
  have hn : (vec2 (-81) (2 * F₂ u) (F₁ u)).natDegree = 2 := by
    apply natDegree_eq_of_le_of_coeff_ne_zero (vec2_deg _ _ _)
    rw [vec2_lead, show (-81 : K) = -(3 ^ 4) by ring]
    exact neg_ne_zero.mpr (pow_ne_zero _ h3)
  have hd : (vec2 (-81) (2 * F₂ u) (F₁ u)).degree = 2 := by
    simpa only [Nat.cast_ofNat] using
      (degree_eq_iff_natDegree_eq_of_pos (by decide : 0 < 2)).mpr hn
  rw [discr_of_degree_eq_two hd]
  simp only [vec2, coeff_add, coeff_C, coeff_C_mul_X, coeff_C_mul_X_pow]
  norm_num [derivativeDisc]
  ring

private theorem coprime_residue {p f : ℚ[X]} (q : ℚ[X]) (c : ℚ) (hc : c ≠ 0)
    (e : f = p * q + C c) : IsCoprime p f := by
  refine ⟨-C (c⁻¹) * q, C (c⁻¹), ?_⟩
  rw [e]
  calc
    _ = C (c⁻¹) * C c := by ring
    _ = 1 := by rw [← map_mul, inv_mul_cancel₀ hc, map_one]

/-- The two remainders are 51200000 and -442368. -/
theorem coprime_discriminants (u : ℚ[X]) :
    IsCoprime (FPoly u).discr (FPoly u).derivative.discr := by
  have h3 : (3 : ℚ[X]) ≠ 0 := by norm_num
  rw [discr_F u h3, discr_derivative_F u h3]
  have hA : IsCoprime (A₀ u) (derivativeDisc u) := by
    apply coprime_residue
      (64*u^4 + 1920*u^3 + 65216*u^2 + 762240*u + 4302400) 51200000 (by norm_num)
    simp only [derivativeDisc, F₁, F₂, A₀, map_ofNat]
    ring
  have hB : IsCoprime (B₀ u) (derivativeDisc u) := by
    apply coprime_residue
      (64*u^4 + 1920*u^3 + 63168*u^2 + 731520*u + 2793024) (-442368) (by norm_num)
    simp only [derivativeDisc, F₁, F₂, B₀, map_neg, map_ofNat]
    ring
  have h2 : IsCoprime (2 : ℚ[X]) (derivativeDisc u) :=
    (coprime_residue 0 2 (by norm_num) (by simp [map_ofNat])).symm
  exact (h2.pow_left.mul_left hA.pow_left).mul_left hB.pow_left

end BeyondBox.Icosahedron
