module

public import BeyondBox.TwistLogTest.Canonical
public import BeyondBox.TwistLogTest.Exponent
public import BeyondBox.TwistLogTest.EulerMean
public import BeyondBox.TwistLogTest.Lower
public import Mathlib.Analysis.Asymptotics.AsymptoticEquivalent

/-!
# The split-cubic test with the duplication-limit height
-/

@[expose] public section

noncomputable section

open Filter Topology
open scoped Classical

namespace BeyondBox.TwistLogTest


/-- The split-cubic lower bound at every fixed positive moving threshold.
The only external estimate in this statement is the off-line quartic bound. -/
theorem corrected_lower {α : ℝ} (ha : 0 < α) (hs : ∃ K, 0 < K ∧ SalbergerQuartic K) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ X : ℝ in atTop,
      c * (Real.sqrt X * Real.log X ^ (cubicExponent+1)) ≤ splitCount α X := by
  rw [exponent_three]
  exact split_lower ha splitHeight_comparison hs

theorem cubic_ratio_diverges {α : ℝ} (ha : 0 < α) (hs : ∃ K, 0 < K ∧ SalbergerQuartic K) :
    Tendsto (fun X => splitCount α X / (Real.sqrt X * Real.log X ^ cubicExponent))
      atTop atTop := by
  rw [exponent_three]
  exact split_diverges ha splitHeight_comparison hs

/-- No fixed leading constant gives the cubic-factor asymptotic in this family. -/
theorem no_cubic_asymptotic {α : ℝ} (ha : 0 < α)
    (hs : ∃ K, 0 < K ∧ SalbergerQuartic K) (c : ℝ) :
    ¬ Asymptotics.IsEquivalent atTop (splitCount α)
      (fun X => c * (Real.sqrt X * Real.log X ^ cubicExponent)) := by
  rw [exponent_three]
  intro he
  obtain ⟨φ,hφ,heq⟩ := he.exists_eq_mul
  have h := hφ.mul_const c
  rw [one_mul] at h
  apply no_finite_limit ha splitHeight_comparison hs c
  refine h.congr' ?_
  filter_upwards [heq,TwistAsymptotic.eventually_mainScale_pos 3] with X hx hg
  change 0 < Real.sqrt X * Real.log X ^ 3 at hg
  change splitCount α X = φ X * (c * (Real.sqrt X * Real.log X ^ 3)) at hx
  change φ X * c = splitCount α X / (Real.sqrt X * Real.log X ^ 3)
  rw [hx,← mul_assoc,mul_div_cancel_right₀ _ hg.ne']

/-- A witness in the open interval of Theorem 1 in arXiv:2004.02500v3, p. 3. -/
theorem split_counterexample (hs : ∃ K, 0 < K ∧ SalbergerQuartic K) :
    ∃ α : ℝ, 0 < α ∧ α < 1/120 ∧ ∀ c : ℝ,
      ¬ Asymptotics.IsEquivalent atTop (splitCount α)
        (fun X => c * (Real.sqrt X * Real.log X ^ cubicExponent)) :=
  ⟨1/240,by norm_num,by norm_num,no_cubic_asymptotic (by norm_num) hs⟩

end BeyondBox.TwistLogTest
