module

public import BeyondBox.GranvilleCount.Laws

/-!
# Exact square-part masses of a binary form
-/

@[expose] public section

noncomputable section

open Polynomial
open scoped Classical

namespace BeyondBox.RankStrata


/-- A positive finite distribution on the exact square part. Its divisibility
probabilities are the primitive plane densities of the given form. -/
structure Mass (f : ℤ[X]) (n : ℕ) where
  mass : ℕ → ℝ
  cap : ℝ
  cap_pos : 0 < cap
  zero : mass 0 = 0
  nonneg : ∀ t, 0 ≤ mass t
  support : ∃ t, 0 < mass t
  density : ∀ t : ℕ, 0 < t → mass t ≤ cap * (t:ℝ)^(-31/16:ℝ)
  distribution : ∀ m k : ℕ, m*k ≠ 0 →
    HasSum (fun t => if m*k ∣ t then mass t else 0) (GranvilleCount.planeDensity .all f n m k)

end BeyondBox.RankStrata
