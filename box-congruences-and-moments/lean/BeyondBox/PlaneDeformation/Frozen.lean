module

public import BoxMoments.Dimension.Family
public import Mathlib.Basic.Real.Basic

/-!
# The family left after freezing the initial Laurent coefficients
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation


open MvPolynomial

/-- Each contact label includes its copy of the moving map. The
pre-dilation table is linear in the remaining digit coordinates. -/
structure Frozen (k : Type) [Field k] (I : Type) [Fintype I] [DecidableEq I]
    (γ : I → ℝ) (δ : ℝ) where
  C : Type
  [finite : Fintype C]
  m : C → ℕ
  l : C → ℕ
  b : C → ℕ
  pos : ∀ c, 0 < m c
  start : ∀ c, l c ≤ m c
  d : I → ℕ
  A : Dimension.Family k
  n : ℕ
  localDimension : (n : ℕ∞) ≤ A.dimension
  lower : (A.count : ℝ) + δ * ∑ c, (m c : ℝ) < n
  digits : ∀ i, Fin (d i) → MvPolynomial (Fin A.vars) k
  origin : ∀ i a, eval A.origin (digits i a) = 0
  finiteZero : {z ∈ A.locus | ∀ i a, eval z (digits i a) = 0}.Finite
  table : ∀ _ : C, ∀ i, ℕ → (Fin (d i) → k) →ₗ[k] k
  rank : ∀ i x, (∀ c a, l c ≤ a → (a : ℝ) < γ i * m c → table c i a x = 0) → x = 0

attribute [instance] Frozen.finite

end BeyondBox.PlaneDeformation
