module

public import BeyondBox.Contact.Family

/-!
# Dimension cost of the ordinary marks and of the clustered tests
-/

@[expose] public section

noncomputable section

open Finset MvPolynomial BoxMoments Clustered Dimension Normalization
open scoped Classical

namespace BeyondBox.Contact

variable {k : Type} [Field k] [IsAlgClosed k]
  {F α ι J : Type*} [Field F] [Algebra k F] [Fintype ι] [DecidableEq ι]
  {Λ : Finset (ι → ℕ)} {K N r : ℕ} {ρ : ℚ} {θ μ : J → ℝ} {b : ι → J}
  {S : Fin r → Site k F α Λ K N}

variable [Fintype J]

def cost (r : ℕ) (n : J → ℕ) (μ : J → ℝ) : ℝ :=
  r * ∑ j, (n j : ℝ) * max 0 (μ j)

theorem mark_cost (r : ℕ) (n : J → ℕ) (μ : J → ℝ) :
    (r:ℝ) * ∑ j, (n j : ℝ) * marks (μ j) ≤ cost r n μ + r * ∑ j, (n j:ℝ) := by
  rw [cost,← mul_add,← sum_add_distrib]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg _)
  simpa [mul_add] using mul_le_mul_of_nonneg_left (above (μ j)) (Nat.cast_nonneg (α := ℝ) (n j))

/-- The numerical data before imposing clustered conditions. The tangent
lower bound and the costs for fixing base, boundary, contact and ordinary
marks are separate. Degrees refer to the map under consideration. -/
structure HomData (T : Motion S b θ μ) (n : J → ℕ)
    (K₀ D₀ B₀ F₀ C : ℝ) (s : ℕ) where
  d : ℕ
  tangent : -K₀ - C ≤ d
  localDimension : (d : ℕ∞) ≤ T.D.dimension
  equations : (T.D.count:ℝ) ≤ 2*B₀ + D₀ + F₀ + C +
    r * ∑ j, (n j : ℝ) * marks (μ j)
  support : ∀ j, (S j).s ≤ s
  total : ∀ j, (S j).data.total = F₀

variable {T : Motion S b θ μ} {n : J → ℕ} {K₀ D₀ B₀ F₀ C δ : ℝ} {s : ℕ}

def overhead (r m s : ℕ) (n : J → ℕ) (C : ℝ) : ℝ :=
  2*C + r * ∑ j, (n j:ℝ) + r*m*(s:ℝ)

theorem HomData.comparison (H : HomData T n K₀ D₀ B₀ F₀ C s) (hΛ : Path.Window Λ)
    (hd : 0 < Cluster.degree Λ) (hk : 0 < K) (hr : 0 < ρ)
    (P : Cluster.Precision Λ K ρ N) (hp : ∀ j, 0 ≤ θ j)
    (hu : ∀ e : Λ, Cluster.weight e.val (θ ∘ b) < 1 - ρ) (hrate : Cluster.rate K ≤ δ) :
    -overhead r (Fintype.card ι) s n C ≤
      K₀ + D₀ + 2*B₀ + (1 + r*(Fintype.card ι:ℝ)*δ)*F₀ + cost r n μ := by
  have hd' := T.bound hΛ hd hk hr P hp hu hrate H.total H.support H.localDimension
  unfold overhead
  linarith only [hd',H.tangent,H.equations,mark_cost r n μ]

end BeyondBox.Contact
