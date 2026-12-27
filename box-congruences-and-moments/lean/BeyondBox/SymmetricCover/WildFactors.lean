module

public import BeyondBox.SymmetricCover.WildSeries

/-!
# The closed expressions for I₂ and I₃
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SymmetricCover

def rawTwo : ℝ :=
  3 / 8 + 2 ^ (6 / 7 : ℝ) / 8 +
    ∑' n : ℕ, weighted 2 (n + 3) (4 * (n + 3) - indexThree (n + 3))

def rawThree : ℝ :=
  4 / 9 + 8 / 9 * (weighted 3 1 0 + weighted 3 2 6 +
    average 3 3 / 2 + weighted 3 4 16 + weighted 3 5 20 +
    (∑' n : ℕ, deepJ 3 (n + 6)) + (∑' n : ℕ, largeK 3 (n + 4)))

def smallTwo (x : ℝ) : ℝ := 3 / 8 + (x ^ 6)⁻¹ / 8 + blockThree x

def smallThree (z : ℝ) : ℝ :=
  4 / 9 + 8 / 9 * (z ^ 7 + z ^ 8 + z ^ 9 * fZero z / 2 + z ^ 12 + z ^ 15 +
    jBlock z + kBlock z)

theorem smallTwo_eq : rawTwo = smallTwo (localX 2) := by
  have e : (2 : ℝ) ^ (6 / 7 : ℝ) = (localX 2 ^ 6)⁻¹ := by
    rw [localX, ← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  rw [rawTwo, smallTwo, e, (dyadic_tail (by norm_num : (1 : ℝ) < 2)).tsum_eq]

theorem smallThree_eq : rawThree = smallThree (localX 3) := by
  have h : (1 : ℝ) < 3 := by norm_num
  have e₁ : weighted 3 1 0 = localX 3 ^ 7 := by
    apply depth_weight (by norm_num); norm_num
  have e₂ : weighted 3 2 6 = localX 3 ^ 8 := by
    apply depth_weight (by norm_num); norm_num
  have e₃ : weighted 3 4 16 = localX 3 ^ 12 := by
    apply depth_weight (by norm_num); norm_num
  have e₄ : weighted 3 5 20 = localX 3 ^ 15 := by
    apply depth_weight (by norm_num); norm_num
  rw [rawThree, smallThree, e₁, e₂, e₃, e₄, average_eq (lt_trans zero_lt_one h),
    (j_progression h).tsum_eq, (k_progression h).tsum_eq]

theorem rawTwo_pos : 0 < rawTwo := by
  unfold rawTwo
  have hs : 0 ≤ ∑' n : ℕ, weighted 2 (n + 3) (4 * (n + 3) - indexThree (n + 3)) :=
    tsum_nonneg fun _ => by unfold weighted; positivity
  positivity

theorem rawThree_pos : 0 < rawThree := by
  have hj : 0 ≤ ∑' n : ℕ, deepJ 3 (n + 6) :=
    tsum_nonneg fun _ => by unfold deepJ weighted; positivity
  have hk : 0 ≤ ∑' n : ℕ, largeK 3 (n + 4) :=
    tsum_nonneg fun _ => by unfold largeK average weighted; split <;> positivity
  unfold rawThree average weighted
  positivity

end BeyondBox.SymmetricCover
