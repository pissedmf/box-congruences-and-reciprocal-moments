module

public import BeyondBox.DigitPath.Standard
public import BeyondBox.DigitPath.Plain
public import BeyondBox.DigitPath.Statistic
public import BeyondBox.CommonFrequency.Center

/-!
# A computable bounded-digit family with power saving at the prescribed centre
-/

@[expose] public section

open MeasureTheory

namespace BeyondBox.DigitPath

theorem exact_test : CommonFrequency.DigitTest exactList := by
  rw [exactList_eq]
  exact CommonFrequency.digit_test

/-- The family and the deterministic coefficient are independent of the radius parameter.
The computable rationals have an explicit modulus of convergence. -/
theorem centre_zero :
    0.91 < exponent32 ∧ ENNReal.ofReal exponent32 ≤ dimH (family32 exactList) ∧
    value centreDigits ∈ family32 exactList ∧
    (∀ m : ℕ, |value centreDigits - (centreCoefficient m:ℝ)| ≤ (1/2:ℝ)^m) ∧
    ∀ α ∈ family32 exactList, Irrational α ∧ Standard32 α ∧ CentreLaw α := by
  obtain ⟨hd,hm,hr⟩ := family_result exact_test
  exact ⟨exponent32_lower,hd,hm,centreCoefficient_error,
    fun α h => ⟨(hr α h).1.1,family32_standard h,(hr α h).2⟩⟩

theorem selected_law : Irrational (value centreDigits) ∧
    Standard32 (value centreDigits) ∧ CentreLaw (value centreDigits) :=
  centre_zero.2.2.2.2 _ centreDigits_mem

end BeyondBox.DigitPath
