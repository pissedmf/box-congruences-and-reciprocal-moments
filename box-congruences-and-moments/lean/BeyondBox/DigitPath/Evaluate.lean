module

public import BeyondBox.DigitPath.Count

/-!
# The selection algorithm as a rational-valued function
-/

@[expose] public section

open Finset

namespace BeyondBox.DigitPath

namespace Law

variable {ι : Type*}

/-- The input consists of an alphabet law, finite rational tests, and a truncation function. -/
def evaluate (A : Law) (T : ι → Ticket) (trunc : ℕ → Finset ι) (m : ℕ) : ℚ :=
  rat (A.select T trunc) (m+1)

theorem evaluate_bound (A : Law) (T : ι → Ticket) (trunc : ℕ → Finset ι) (m : ℕ) :
    |value (A.select T trunc) - (A.evaluate T trunc m:ℝ)| ≤ (1/2:ℝ)^m :=
  (A.select_valid T trunc).precision m

end Law

end BeyondBox.DigitPath
