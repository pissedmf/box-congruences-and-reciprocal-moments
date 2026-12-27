module

public import BeyondBox.PlaneEstimate.Estimate
public import BeyondBox.ExpansionReduction.Main

/-!
# Expansion from the strict proper-box input
-/

@[expose] public section

noncomputable section

open Finset BeyondBox.ExpansionReduction
open scoped Classical

namespace BeyondBox.PlaneEstimate

/-- The uniform bound for a multivariate map uses the same plane inputs.
The expansion constant has no dependence on the number of variables. -/
theorem expansion (hA : Additive) (h : ∀ r e : ℕ, 0 < e → StrictBoxes (Rank r) e)
    (d k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ c : ℝ, 0 < c ∧ ∀ (p m n : ℕ) [Fact p.Prime], 2 ≤ m →
      ∀ (F : MvPolynomial (Fin m) (ZMod p)) (S : Fin m → Finset (ZMod p)),
      F.totalDegree ≤ d → ¬ OneForm (MvPolynomial.map (up p) F) →
      (∀ i, (S i).card = n) → (∀ i, Small (S i) k) →
      c * (n:ℝ)^(-ε) * min ((n:ℝ)^2) p ≤ ((values S F).card : ℝ) :=
  expansion_of_plane (plane_input hA h) d k hε

end BeyondBox.PlaneEstimate
