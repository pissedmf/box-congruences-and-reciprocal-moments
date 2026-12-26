module

public import BeyondBox.Contact.Frobenius

/-!
# What has to spread to the geometric special fibres

A fixed curve is specified by the main degree L and the maximal slopes μ.
The data below concern ordinary reductions and affine charts of Hom.
They include no assertion that a motion has small dimension.
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments Clustered
open scoped Classical

namespace BeyondBox.Contact

variable {ι J : Type*} [Fintype ι] [DecidableEq ι] [Fintype J]
  {Λ : Finset (ι → ℕ)} {K N r : ℕ} {ρ : ℚ} {θ μ : J → ℝ} {b : ι → J}
  {n : J → ℕ} {δ L : ℝ}

structure Parameters (Λ : Finset (ι → ℕ)) (b : ι → J) (θ : J → ℝ)
    (K N : ℕ) (ρ : ℚ) (δ : ℝ) where
  window : Path.Window Λ
  degree : 0 < Cluster.degree Λ
  length : 0 < K
  margin : 0 < ρ
  precise : Cluster.Precision Λ K ρ N
  positive : ∀ j, 0 ≤ θ j
  strict : ∀ e : Λ, Cluster.weight e.val (θ ∘ b) < 1 - ρ
  rate : Cluster.rate K ≤ δ

structure Fibre (Λ : Finset (ι → ℕ)) (b : ι → J) (θ : J → ℝ)
    (K N r : ℕ) (n : J → ℕ) (δ L q : ℝ) (ν : J → ℝ) (C : ℝ) (s : ℕ) where
  k : Type
  F : Type
  α : Type
  [field : Field k]
  [functionField : Field F]
  [algebra : Algebra k F]
  [closed : IsAlgClosed k]
  S : Fin r → Site k F α Λ K N
  T : Motion S b θ ν
  K₀ : ℝ
  D₀ : ℝ
  B₀ : ℝ
  F₀ : ℝ
  main : K₀ + D₀ + 2*B₀ + (1 + r*(Fintype.card ι:ℝ)*δ)*F₀ = q*L
  H : HomData T n K₀ D₀ B₀ F₀ C s

theorem Fibre.bound {q : ℝ} {ν : J → ℝ} {C : ℝ} {s : ℕ}
    (B : Fibre Λ b θ K N r n δ L q ν C s) (P : Parameters Λ b θ K N ρ δ) :
    -overhead r (Fintype.card ι) s n C ≤ q*L + cost r n ν := by
  let := B.field
  let := B.functionField
  let := B.algebra
  let := B.closed
  rw [← B.main]
  exact B.H.comparison P.window P.degree P.length P.margin P.precise P.positive
    P.strict P.rate

/-- Spreading out and preservation of semistability of the factors. The
constant for one Frobenius is uniform in the characteristic. The bounded
dimension error and number of points may depend on the reduction. -/
def Spread (Λ : Finset (ι → ℕ)) (b : ι → J) (θ : J → ℝ)
    (K N r : ℕ) (n : J → ℕ) (δ L : ℝ) (μ : J → ℝ) :=
  ∃ D : ℝ, 0 ≤ D ∧ ∃ᶠ ℓ : ℕ in atTop,
    ∃ u : J → ℕ → ℝ, (∀ j, u j 0 = μ j) ∧ (∀ j, Step ℓ (u j) D) ∧
      ∃ (C : ℝ) (s : ℕ), ∃ᶠ t : ℕ in atTop,
        Nonempty (Fibre Λ b θ K N r n δ L ((ℓ:ℝ)^t) (fun j => u j t) C s)

end BeyondBox.Contact
