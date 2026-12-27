module

public import BeyondBox.TwistParameters.Integer

/-!
# Primitive binary forms, with both sign conventions
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.TwistParameters

namespace Binary

/-- Coefficients in ascending degree of the first coordinate. -/
def evaluate (n : ℕ) (a : ℕ → ℤ) (v : Plane.Pair) : ℤ :=
  ∑ i ∈ range (n+1), a i * v.1 ^ i * v.2 ^ (n-i)

def height (v : Plane.Pair) := max |(v.1 : ℝ)| |(v.2 : ℝ)|

def cost (n : ℕ) (a : ℕ → ℤ) : ℝ := 1 + ∑ i ∈ range (n+1), |(a i : ℝ)|

lemma one_le_cost (n : ℕ) (a : ℕ → ℤ) : 1 ≤ cost n a :=
  le_add_of_nonneg_right (sum_nonneg fun _ _ => abs_nonneg _)

lemma one_le_height {v : Plane.Pair} (hv : Plane.content v = 1) : 1 ≤ height v := by
  have h : (1 : ℝ) ≤ max (v.1.natAbs : ℝ) (v.2.natAbs : ℝ) := by
    by_cases h0 : v.1.natAbs = 0
    · have he : v.2.natAbs = 1 := by simpa [Plane.content, h0] using hv
      exact le_trans (by simp [he]) (le_max_right _ _)
    · exact le_trans (by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h0) (le_max_left _ _)
  simpa [height] using h

lemma bound (n : ℕ) (a : ℕ → ℤ) (v : Plane.Pair) :
    |(evaluate n a v : ℝ)| ≤ cost n a * height v ^ n := by
  have hp : 0 ≤ height v := (abs_nonneg _).trans (le_max_left _ _)
  have hh : ∑ i ∈ range (n+1), |(a i : ℝ)| ≤ cost n a :=
    le_add_of_nonneg_left zero_le_one
  unfold evaluate
  push_cast
  refine (abs_sum_le_sum_abs _ _).trans
    (le_trans ?_ (mul_le_mul_of_nonneg_right hh (pow_nonneg hp _)))
  rw [sum_mul]
  refine sum_le_sum fun i hi => ?_
  rw [abs_mul, abs_mul, abs_pow, abs_pow]
  calc
    _ ≤ |(a i : ℝ)| * height v ^ i * height v ^ (n-i) := by
      have hx : |(v.1 : ℝ)| ≤ height v := le_max_left _ _
      have hy : |(v.2 : ℝ)| ≤ height v := le_max_right _ _
      gcongr
    _ = _ := by
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le (Nat.le_of_lt_succ (mem_range.mp hi))]

/-- Signed count when positive is false, and the positive count otherwise.
The subtype retains the two primitive representatives of a projective point. -/
abbrev Domain (n : ℕ) (a : ℕ → ℤ) (positive : Bool) :=
  {v : Plane.Pair // Plane.content v = 1 ∧ evaluate n a v ≠ 0 ∧
    (positive = true → 0 < evaluate n a v)}

variable {n : ℕ} {a : ℕ → ℤ} {positive : Bool}

def H (v : Domain n a positive) := height v.val
def F (v : Domain n a positive) := (evaluate n a v.val).natAbs

def growth (n : ℕ) (a : ℕ → ℤ) (positive : Bool) :
    RadicalBound.Growth (H (n := n) (a := a) (positive := positive)) F n where
  one_le := fun v => one_le_height v.property.1
  pos := fun v => Int.natAbs_pos.mpr v.property.2.1
  cost := log (cost n a)
  nonneg := log_nonneg (one_le_cost _ _)
  upper := by
    intro v
    have hc := zero_lt_one.trans_le (one_le_cost n a)
    have hh := zero_lt_one.trans_le (one_le_height v.property.1)
    have hp : 0 < (F v : ℝ) := by
      exact_mod_cast Int.natAbs_pos.mpr v.property.2.1
    have ht : (F v : ℝ) ≤ cost n a * height v.val ^ n := by
      simpa [F] using bound n a v.val
    have h := log_le_log hp ht
    rw [Real.log_mul hc.ne' (pow_ne_zero _ hh.ne'), Real.log_pow, add_comm] at h
    exact h

def arithmetic (hn : 6 ≤ n)
    (h : RadicalBound.Density (H (n := n) (a := a) (positive := positive)) F n 2) :
    Arithmetic (Domain n a positive) where
  n := n
  degree := hn
  eval := fun v => evaluate n a v.val
  height := H
  size := growth n a positive
  density := h

end Binary

end BeyondBox.TwistParameters
