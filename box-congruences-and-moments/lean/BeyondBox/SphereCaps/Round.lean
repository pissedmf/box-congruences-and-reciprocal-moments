module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic

/-!
# Uniform curve estimates for round spheres
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial
open scoped Classical

namespace BeyondBox.SphereCaps

/-- A finite-set form of the auxiliary curve estimate. The containing cube
may be translated arbitrarily. The properness witness is geometric. -/
def ComplexCurveBound : Prop :=
  ∀ D : ℕ, ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 < C ∧
    ∀ (u : ℚ) (r : ℝ) (z : Fin 3 → ℝ) (G : MvPolynomial (Fin 3) ℚ)
      (A : Finset (Fin 3 → ℤ)), 0 < u → 0 ≤ r → G.totalDegree ≤ D →
      (∃ x : Fin 3 → ℂ, (∑ i, x i ^ 2) = (u : ℂ) ∧ aeval x G ≠ 0) →
      (∀ x ∈ A, (∑ i, (x i : ℚ) ^ 2) = u ∧ (∀ i, |(x i : ℝ) - z i| ≤ r) ∧
        aeval (fun i => (x i : ℚ)) G = 0) →
      (A.card : ℝ) ≤ C * (1 + r) ^ θ

/-- The corresponding real formulation for the one-band application. -/
def RoundCurveBound : Prop :=
  ∀ D : ℕ, ∀ θ : ℝ, 0 < θ → ∃ C : ℝ, 0 < C ∧
    ∀ (u : ℚ) (r : ℝ) (z : Fin 3 → ℝ) (G : MvPolynomial (Fin 3) ℚ)
      (A : Finset (Fin 3 → ℤ)), 0 < u → 0 ≤ r → G.totalDegree ≤ D →
      (∃ x : Fin 3 → ℝ, (∑ i, x i ^ 2) = (u : ℝ) ∧ aeval x G ≠ 0) →
      (∀ x ∈ A, (∑ i, (x i : ℝ) ^ 2) = (u : ℝ) ∧ (∀ i, |(x i : ℝ) - z i| ≤ r) ∧
        aeval (fun i => (x i : ℚ)) G = 0) →
      (A.card : ℝ) ≤ C * (1 + r) ^ θ

theorem ComplexCurveBound.real (h : ComplexCurveBound) : RoundCurveBound := by
  intro D θ hθ
  obtain ⟨C,hC,h⟩ := h D θ hθ
  refine ⟨C,hC,?_⟩
  rintro u r z G A hu hr hD ⟨x,hx,hg⟩ ha
  apply h u r z G A hu hr hD
  · refine ⟨fun i => (x i : ℂ), ?_, ?_⟩
    · simpa only [Complex.ofReal_sum, Complex.ofReal_pow, Complex.ofReal_ratCast] using
        congrArg Complex.ofReal hx
    have he : aeval (fun i => (x i : ℂ)) G = (aeval x G : ℝ) := by
      have hmap : (aeval (fun i => (x i : ℂ)) : MvPolynomial (Fin 3) ℚ →ₐ[ℚ] ℂ) =
          (IsScalarTower.toAlgHom ℚ ℝ ℂ).comp (aeval x) := by
        ext i
        simp
      rw [hmap]
      rfl
    rw [he]
    exact_mod_cast hg
  intro x hx
  obtain ⟨he,hz,hg⟩ := ha x hx
  exact ⟨by exact_mod_cast he,hz,hg⟩

end BeyondBox.SphereCaps
