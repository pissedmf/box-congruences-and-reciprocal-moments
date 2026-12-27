module

public import BeyondBox.DigitPath.Family
public import BeyondBox.DigitPath.RationalFlags

/-!
# An executable continued-fraction rule using exact variance comparisons
-/

@[expose] public section

namespace BeyondBox.DigitPath

def centreDigits : ℕ → ℕ := selected32 exactList

def centreCoefficient (m : ℕ) : ℚ := law32.evaluate (test32 exactList) trunc32 m

theorem centreCoefficient_error (m : ℕ) :
    |value centreDigits - (centreCoefficient m:ℝ)| ≤ (1/2:ℝ)^m :=
  law32.evaluate_bound _ _ m

theorem centreDigits_mem : value centreDigits ∈ family32 exactList :=
  selected32_mem _

end BeyondBox.DigitPath
