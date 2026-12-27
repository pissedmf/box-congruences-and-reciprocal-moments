module

public import BeyondBox.PowerJets.Power
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# The jet criterion as a named input for arbitrary rational hypersurfaces
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory
open scoped Classical

namespace BeyondBox.PowerJets

variable {ι η : Type} [Fintype ι] [Fintype η]

/-- The analytic formulation of log canonicity over the complex numbers.
Only used for nonzero polynomials. -/
def LogCanonical (H : Form ι) : Prop :=
  ∀ s : ℝ, 0 < s → s < 1 →
    LocallyIntegrable (fun z : ι → ℂ => ‖MvPolynomial.aeval z H‖ ^ (-2*s)) volume

/-- External input from the jet criterion for thresholds and its analytic
interpretation. A length-`m` jet is numbered `m-1` in the dimension formula. -/
def JetCriterion (ι : Type) [Fintype ι] : Prop :=
  ∀ H : Form ι, H ≠ 0 →
    (∀ m, 0 < m → Codim (vanishing ℂ m H) m) → LogCanonical H

theorem product_lc (criterion : JetCriterion ι) {F : η → Form ι}
    (hf : FlatJets ℂ F) (hn : ∏ j, F j ≠ 0) : LogCanonical (∏ j, F j) :=
  criterion _ hn (product_codim hf)

end BeyondBox.PowerJets
