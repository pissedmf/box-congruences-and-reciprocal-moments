module

public import BeyondBox.PellGaps.Third
public import BeyondBox.PellGaps.Path
public import BeyondBox.PellGaps.Balanced

/-!
# Least circular gaps for real quadratic irrationals
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Real

/-- One difference of squares, with both the unrestricted and the congruence-refined
lower constants. The minimizer count is the cardinality over all positive ordered indices. -/
theorem one_difference (Q : Quad) :
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      c ≤ scaled Q.α N ∧ scaled Q.α N ≤ C) ∧
    (Q.m : ℝ) / Q.S ≤ spacingLiminf Q.α ∧
    (Q.minimum true : ℝ) / Q.S ≤ spacingLiminf Q.α ∧
    spacingLiminf Q.α ≤ (Q.A : ℝ) / Q.S ∧
    (Q.m = Q.A → spacingLiminf Q.α = (Q.A : ℝ) / Q.S ∧
      LargeMultiplicity Q.α ((Q.A : ℝ) / Q.S)) :=
  ⟨Q.all_scales,Q.lower_liminf false,Q.circle⟩

theorem sqrt_two : spacingLiminf (√2) = 1 / (2 * √2) := by
  let Q := surd twoOrbit (by decide : (0 : ℤ) < 1)
  have hA : Q.A = 1 := by simp [Q,surd]
  have hα : Q.α = √2 := by simp [Q,surd,twoOrbit_s]
  have hs : Q.S = 2 * √2 := by
    unfold Q
    rw [twoOrbit.surd_S, Int.cast_one, mul_one, twoOrbit_s]
  simpa only [hα,hs] using (Q.monic hA).1

/-- The residue condition changes the quadratic minimum already at this parameter. -/
theorem third_root_two :
    thirdRootTwo.m = 1 ∧ thirdRootTwo.minimum true = 2 ∧
      2 / √72 ≤ spacingLiminf (√2 / 3) :=
  ⟨third_m,third_restricted,thirdRootTwo_bound⟩

end BeyondBox.PellGaps
