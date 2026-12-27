module

public import BeyondBox.BranchFactors.Measured
public import BeyondBox.BranchFactors.Places

/-!
# Good-prime regularity on the primitive domain
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Real
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p : ℕ} [hp : Fact p.Prime] [MeasurableSpace ℤ_[p]] [BorelSpace ℤ_[p]]
    {ι : Type*} [Fintype ι] {roots : ι → ℕ} {m : ℕ}
    {μ : Measure (ℤ_[p] × ℤ_[p])} [IsProbabilityMeasure μ] [Measure.IsAddLeftInvariant μ]

namespace LocalForm

variable (A : LocalForm p)

theorem regular (hf : Measurable A.F) {v d : ℤ_[p] × ℤ_[p] → ℕ}
    (hv : Measurable v) (hd : Measurable d) (hl : ∀ x, v x ≤ m * (A.F x).valuation)
    {c : ι → Pattern m} {D : LiftLines p ι roots}
    (h : Depths (D.towers μ) c v d) (ω : ℝ) :
    (A.model μ m hf v d hv hd hl).Regular ω c roots := by
  have hμ : (μ.restrict (primitive p)).real Set.univ = 1 - (p:ℝ)^(-2:ℝ) := by
    rw [measureReal_restrict_apply_univ,primitive_volume]
  exact ⟨h.strata ω hμ⟩

/-- The explicit good-prime series for additive Haar measure restricted
to primitive vectors. The exceptional locus may be filled in arbitrarily
subject to the supplied depth labels. -/
theorem integral_eq (hf : Measurable A.F) {v d : ℤ_[p] × ℤ_[p] → ℕ}
    (hv : Measurable v) (hd : Measurable d) (hl : ∀ x, v x ≤ m * (A.F x).valuation)
    {c : ι → Pattern m} {D : LiftLines p ι roots}
    (h : Depths (D.towers μ) c v d) {ω : ℝ} (hw : 0 ≤ ω) (hθ : ω * m < 1) :
    (∫ x in primitive p, localWeight (p:ℝ) ω v d x ∂μ) =
      goodIntegral (p:ℝ) ω c roots :=
  (A.model μ m hf v d hv hd hl).factor_eq hw hθ (A.regular hf hv hd hl h ω)

end LocalForm

end BeyondBox.BranchFactors
