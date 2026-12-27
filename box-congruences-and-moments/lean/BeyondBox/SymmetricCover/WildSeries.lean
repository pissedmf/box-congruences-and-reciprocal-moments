module

public import BeyondBox.SymmetricCover.Good

/-!
# Summing the wild place tables, with their actual depth weights
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SymmetricCover

/-- The weight including the depth probability but before the leading local mass. -/
def weighted (p : ℝ) (k l : ℕ) : ℝ :=
  p ^ (-(k : ℝ)) * p ^ ((1 / 7 : ℝ) * l)

def fZero (x : ℝ) : ℝ := (2 * (x ^ 2)⁻¹ + (x ^ 6)⁻¹) / 3

/-- Averaging the two ordinary lifts and the one exceptional lift. -/
def average (p : ℝ) (k : ℕ) : ℝ :=
  (2 * weighted p k (4 * k + 2) + weighted p k (4 * k + 6)) / 3

def largeK (p : ℝ) (k : ℕ) : ℝ :=
  if k % 3 = 0 then average p k else weighted p k (4 * k - 2)

def deepJ (p : ℝ) (j : ℕ) : ℝ := weighted p j (12 + 6 * (j / 2))

def jBlock (x : ℝ) := (x ^ 12 + x ^ 19) / (1 - x ^ 8)

def kBlock (x : ℝ) := (x ^ 14 + x ^ 17 + x ^ 18 * fZero x) / (1 - x ^ 9)

variable {p : ℝ}

theorem average_eq (hp : 0 < p) (k : ℕ) :
    average p k = localX p ^ (3 * k) * fZero (localX p) := by
  have hw (n : ℕ) : weighted p k (4 * k + n) =
      localX p ^ (3 * k) * (localX p ^ n)⁻¹ := by
    rw [weighted, localX, ← Real.rpow_mul_natCast hp.le,
      ← Real.rpow_mul_natCast hp.le, ← Real.rpow_neg hp.le, ← Real.rpow_add hp,
      ← Real.rpow_add hp]
    congr 1
    push_cast
    ring
  rw [average, hw, hw, fZero]
  ring

theorem dyadic_tail (hp : 1 < p) :
    HasSum (fun n : ℕ => weighted p (n + 3) (4 * (n + 3) - indexThree (n + 3)))
      (blockThree (localX p)) := by
  have h := lt_trans zero_lt_one hp
  convert three_progression (localX_pos h).le (localX_lt_one hp) using 1
  funext n
  apply depth_weight h
  have he : expThree (n + 3) + (4 * (n + 3) - indexThree (n + 3)) = 7 * (n + 3) := by
    unfold expThree indexThree
    split <;> omega
  rw [eq_sub_iff_add_eq]
  exact_mod_cast he

theorem j_progression (hp : 1 < p) :
    HasSum (fun n : ℕ => deepJ p (n + 6)) (jBlock (localX p)) := by
  have h := lt_trans zero_lt_one hp
  have hx := (localX_pos h).le
  have hlt := localX_lt_one hp
  rw [jBlock, add_div]
  apply HasSum.even_add_odd
  · convert hasSum_progression hx hlt 12 8 (by decide) using 1
    funext n
    apply depth_weight h
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show 12 + 8 * n + (12 + 6 * ((2 * n + 6) / 2)) = 7 * (2 * n + 6) by omega)
  · convert hasSum_progression hx hlt 19 8 (by decide) using 1
    funext n
    apply depth_weight h
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show 19 + 8 * n + (12 + 6 * ((2 * n + 1 + 6) / 2)) =
      7 * (2 * n + 1 + 6) by omega)

theorem k_progression (hp : 1 < p) :
    HasSum (fun n : ℕ => largeK p (n + 4)) (kBlock (localX p)) := by
  have h := lt_trans zero_lt_one hp
  have hx := (localX_pos h).le
  have hlt := localX_lt_one hp
  rw [kBlock, add_div, add_div]
  apply hasSum_three
  · intro n
    unfold largeK average weighted
    split <;> positivity
  · convert hasSum_progression hx hlt 14 9 (by decide) using 1
    funext n
    rw [largeK, ite_eq_right (by omega : (n * 3 + 4) % 3 ≠ 0)]
    apply depth_weight h
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show 14 + 9 * n + (4 * (n * 3 + 4) - 2) = 7 * (n * 3 + 4) by omega)
  · convert hasSum_progression hx hlt 17 9 (by decide) using 1
    funext n
    rw [largeK, ite_eq_right (by omega : (n * 3 + 1 + 4) % 3 ≠ 0)]
    apply depth_weight h
    rw [eq_sub_iff_add_eq]
    exact_mod_cast (show 17 + 9 * n + (4 * (n * 3 + 1 + 4) - 2) =
      7 * (n * 3 + 1 + 4) by omega)
  · rw [mul_div_right_comm]
    convert (hasSum_progression hx hlt 18 9 (by decide)).mul_right (fZero (localX p)) using 1
    funext n
    rw [largeK, ite_eq_left (by omega : (n * 3 + 2 + 4) % 3 = 0), average_eq h,
      show 3 * (n * 3 + 2 + 4) = 18 + 9 * n by omega]

end BeyondBox.SymmetricCover
