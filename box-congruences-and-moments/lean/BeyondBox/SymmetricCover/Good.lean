module

public import BeyondBox.SymmetricCover.Progressions

/-!
# The good-prime correction series
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SymmetricCover

def indexTwo (k : ℕ) : ℕ := 3 * (k % 2)
def indexThree (k : ℕ) : ℕ := if k % 3 = 0 then 0 else 4

def expTwo (k : ℕ) : ℕ := 4 * k + indexTwo k
def expThree (k : ℕ) : ℕ := 3 * k + indexThree k

def blockThree (x : ℝ) : ℝ := x ^ 9 * (1 + x ^ 7 + x ^ 10) / (1 - x ^ 9)
def uTwo (x : ℝ) : ℝ := x ^ 8 * (1 + x ^ 7) / (1 - x ^ 8) - x ^ 14 / (1 - x ^ 7)
def uThree (x : ℝ) : ℝ := x ^ 10 + blockThree x - x ^ 14 / (1 - x ^ 7)
def good (s x : ℝ) : ℝ :=
  1 - x ^ 14 + (1 - x ^ 7) ^ 2 * (2 * uThree x + (1 + s) * uTwo x)

variable {x p : ℝ}

theorem two_progression (hx : 0 ≤ x) (hlt : x < 1) :
    HasSum (fun n : ℕ => x ^ expTwo (n + 2)) (x ^ 8 * (1 + x ^ 7) / (1 - x ^ 8)) := by
  rw [show x ^ 8 * (1 + x ^ 7) / (1 - x ^ 8) =
      x ^ 8 / (1 - x ^ 8) + x ^ 15 / (1 - x ^ 8) by ring]
  apply HasSum.even_add_odd
  · apply hasSum_powers hx hlt 8 8 (by decide)
    intro n
    unfold expTwo indexTwo
    omega
  · apply hasSum_powers hx hlt 15 8 (by decide)
    intro n
    unfold expTwo indexTwo
    omega

theorem three_progression (hx : 0 ≤ x) (hlt : x < 1) :
    HasSum (fun n : ℕ => x ^ expThree (n + 3)) (blockThree x) := by
  rw [show blockThree x = x ^ 9 / (1 - x ^ 9) + x ^ 16 / (1 - x ^ 9) +
    x ^ 19 / (1 - x ^ 9) by unfold blockThree; ring]
  apply hasSum_three (fun _ => pow_nonneg hx _)
  · apply hasSum_powers hx hlt 9 9 (by decide)
    intro n
    unfold expThree indexThree
    split <;> omega
  · apply hasSum_powers hx hlt 16 9 (by decide)
    intro n
    unfold expThree indexThree
    split <;> omega
  · apply hasSum_powers hx hlt 19 9 (by decide)
    intro n
    unfold expThree indexThree
    split <;> omega

theorem three_progression_full (hx : 0 ≤ x) (hlt : x < 1) :
    HasSum (fun n : ℕ => x ^ expThree (n + 2)) (x ^ 10 + blockThree x) := by
  rw [add_comm, ← show ∑ i ∈ range 1, x ^ expThree (i + 2) = x ^ 10 by
    rw [sum_range_one]; rfl]
  exact (hasSum_nat_add_iff (f := fun n : ℕ => x ^ expThree (n + 2)) 1).mp
    (three_progression hx hlt)

/-- A depth-k term of the branch-factor formula, indexed from k=2. -/
def correction (p : ℝ) (a : ℕ) (d : ℕ → ℕ) (n : ℕ) : ℝ :=
  p ^ (-(↑(n + 2 : ℕ) : ℝ)) *
    (p ^ ((1 / 7 : ℝ) * ((a : ℝ) * ↑(n + 2 : ℕ) - ↑(d (n + 2)))) - 1)

theorem baseline (hx : 0 ≤ x) (hlt : x < 1) :
    HasSum (fun n : ℕ => x ^ (7 * (n + 2))) (x ^ 14 / (1 - x ^ 7)) := by
  apply hasSum_powers hx hlt 14 7 (by decide)
  intro n
  omega

theorem two_correction (hp : 1 < p) :
    HasSum (correction p 3 indexTwo) (uTwo (localX p)) := by
  have h := lt_trans zero_lt_one hp
  have hx := (localX_pos h).le
  have hlt := localX_lt_one hp
  have e : correction p 3 indexTwo =
      fun n => localX p ^ expTwo (n + 2) - localX p ^ (7 * (n + 2)) := by
    funext n
    rw [correction, mul_sub, mul_one, ← depth_base h]
    congr 1
    apply depth_weight h
    unfold expTwo
    push_cast
    ring
  rw [e]
  exact (two_progression hx hlt).sub (baseline hx hlt)

theorem three_correction (hp : 1 < p) :
    HasSum (correction p 4 indexThree) (uThree (localX p)) := by
  have h := lt_trans zero_lt_one hp
  have hx := (localX_pos h).le
  have hlt := localX_lt_one hp
  have e : correction p 4 indexThree =
      fun n => localX p ^ expThree (n + 2) - localX p ^ (7 * (n + 2)) := by
    funext n
    rw [correction, mul_sub, mul_one, ← depth_base h]
    congr 1
    apply depth_weight h
    unfold expThree
    push_cast
    ring
  rw [e]
  exact (three_progression_full hx hlt).sub (baseline hx hlt)

theorem good_factor (hp : 1 < p) (s : ℝ) :
    1 - p⁻¹ ^ 2 + (1 - p⁻¹) ^ 2 *
      (2 * (∑' n : ℕ, correction p 4 indexThree n) +
        (1 + s) * (∑' n : ℕ, correction p 3 indexTwo n)) = good s (localX p) := by
  rw [(three_correction hp).tsum_eq, (two_correction hp).tsum_eq, good,
    ← localX_seven (lt_trans zero_lt_one hp), ← pow_mul]

end BeyondBox.SymmetricCover
