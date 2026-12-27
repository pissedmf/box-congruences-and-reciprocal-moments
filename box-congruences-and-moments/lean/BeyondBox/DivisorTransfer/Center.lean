module

public import BeyondBox.DivisorTransfer.Kernel

/-!
# The two factors in the unit-adjusted centering term
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

def units (x : ZMod q) (X : ℕ) : ℝ :=
  ∑ i ∈ range X, if IsUnit (x+(i:ZMod q)) then 1 else 0

def count (a x y : ZMod q) (X Y : ℕ) : ℝ :=
  rect (fun z => if z = a then 1 else 0) x y X Y

theorem centered (a x y : ZMod q) (X Y : ℕ) :
    rect (weight a) x y X Y = count a x y X Y - units x X * units y Y / q.totient := by
  let u (z : ZMod q) : ℝ := if IsUnit z then 1 else 0
  have hu (z w : ZMod q) : u (z*w) = u z * u w := by
    unfold u
    by_cases hz : IsUnit z <;> simp [IsUnit.mul_iff,hz]
  have hw (z w : ZMod q) : weight a (z*w) =
      (if z*w = a then 1 else 0) - u z * u w / q.totient := by
    rw [← hu]
    rfl
  unfold count rect
  simp_rw [hw, sum_sub_distrib]
  apply congrArg (_ - ·)
  simp_rw [← sum_div, ← mul_sum, ← sum_mul]
  rfl

end BeyondBox.DivisorTransfer
