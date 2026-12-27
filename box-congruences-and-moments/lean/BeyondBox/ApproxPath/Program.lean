module

public import BeyondBox.ApproxPath.Machine
public import BeyondBox.ApproxPath.Family

/-!
# Agreement of the executable algorithms with the selected paths
-/

@[expose] public section

open Finset BeyondBox.DigitPath

namespace BeyondBox.ApproxPath.Program

/-- Supply a digit ceiling with its proofs of admissibility. The shortcut at
a singleton alphabet avoids evaluating a large deterministic search there. -/
def digits (b : Ceiling) (n : ℕ) : ℕ :=
  if b.B n = 1 then 1 else
    rule b.law (fun i => coefficientCost (b.cost i.unpair.1) (i.unpair.2+4))
      (fun i => 4*(i.unpair.1+4)) allTests n

/-- A rational number approximating the variable-alphabet coefficient. -/
def approx (b : Ceiling) (m : ℕ) : ℚ := rat (digits b) (m+1)

theorem digits_eq (b : Ceiling) :
    digits b = b.law.select (fullData b).ticket (fullData b).trunc := by
  funext n
  rw [digits]
  split
  · rename_i h
    obtain ⟨hl,hu⟩ := mem_Icc.mp
      (b.law.select_valid (fullData b).ticket (fullData b).trunc n)
    exact le_antisymm hl (hu.trans ((min_le_left (b.B n) (n+4)).trans_eq h))
  · rfl

theorem digits4_eq :
    digits4 = Four.law.select fixedData.ticket fixedData.trunc := rfl

theorem error (b : Ceiling) (m : ℕ) :
    |value (digits b)-(approx b m:ℝ)| ≤ (1/2:ℝ)^m := by
  rw [approx,digits_eq]
  exact (b.law.select_valid (fullData b).ticket (fullData b).trunc).precision m

theorem error4 (m : ℕ) : |value digits4-(approx4 m:ℝ)| ≤ (1/2:ℝ)^m :=
  (Four.law.select_valid fixedData.ticket fixedData.trunc).precision m

end BeyondBox.ApproxPath.Program
