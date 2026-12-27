module

public import BeyondBox.Variance.Mean
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Aligned increments and dyadic prefixes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

open Pairs.Variance

/-- Increment on the aligned block `(k * 2^i, (k+1) * 2^i]`. -/
def inc (F : ℕ → ℝ → ℝ) (i k : ℕ) (y : ℝ) : ℝ :=
  F ((k+1)*2^i) y - F (k*2^i) y

/-- Table restricted to the difference on one cell on its second axis. -/
def cell (D : ℕ → ℕ → ℝ → ℝ) (j l n : ℕ) (y : ℝ) : ℝ :=
  D n ((l+1)*2^j) y - D n (l*2^j) y

/-- Mixed increment on the product of two aligned blocks. -/
def rect (D : ℕ → ℕ → ℝ → ℝ) (i k j l : ℕ) : ℝ → ℝ :=
  inc (cell D j l) i k

/-- Rightmost multiple of `2^i` at or before `n`. -/
def cut (n i : ℕ) : ℕ := n / 2^i * 2^i

theorem cut_succ (n i : ℕ) :
    cut n (i+1) = (n / 2^i / 2 * 2) * 2^i := by
  rw [cut, pow_succ, ← Nat.div_div_eq_div_mul, Nat.mul_assoc, Nat.mul_comm 2 (2^i)]

/-- Neighboring truncations are either equal or differ by one aligned block. -/
theorem cut_step {n a i : ℕ} (hn : n ≤ 2^a) (hi : i ≤ a) :
    cut n i = cut n (i+1) ∨
      ∃ k < 2^(a-i), cut n i = (k+1)*2^i ∧ cut n (i+1) = k*2^i := by
  rw [cut_succ, cut]
  let d := n / 2^i
  have hd : d ≤ 2^(a-i) := by
    apply Nat.le_of_mul_le_mul_right _ (show 0 < 2^i by positivity)
    rw [pow_sub_mul_pow 2 hi]
    exact (Nat.div_mul_le_self n _).trans hn
  by_cases he : d = d / 2 * 2
  · exact Or.inl (congrArg (· * 2^i) he)
  · have ho : d = d / 2 * 2 + 1 := by omega
    exact Or.inr ⟨d / 2 * 2, by omega, congrArg (· * 2^i) ho, rfl⟩

variable {F : ℕ → ℝ → ℝ} {a n : ℕ}

/-- Telescoping the binary truncations uses at most one increment per scale.
The top scale is included to cover the full prefix. -/
theorem prefix_sq (h0 : ∀ y, F 0 y = 0) (hn : n ≤ 2^a) (y : ℝ) :
    (F n y)^2 ≤ (a+1 : ℝ) * ∑ i ∈ range (a+1),
        ∑ k ∈ range (2^(a-i)), (inc F i k y)^2 := by
  let f (i : ℕ) := F (cut n i) y
  have hsum : (∑ i ∈ range (a+1), (f i - f (i+1))) = F n y := by
    rw [sum_range_sub']
    have hlt : n < 2^(a+1) :=
      hn.trans_lt (pow_lt_pow_right₀ (by decide) (Nat.lt_succ_self a))
    simp [f, cut, Nat.div_eq_of_lt hlt, h0]
  calc
    _ = (∑ i ∈ range (a+1), (f i - f (i+1)))^2 := by rw [hsum]
    _ ≤ ((range (a+1)).card : ℝ) * ∑ i ∈ range (a+1), (f i - f (i+1))^2 :=
      sq_sum_le_card_mul_sum_sq
    _ ≤ _ := by
      rw [card_range, Nat.cast_add, Nat.cast_one]
      refine mul_le_mul_of_nonneg_left (sum_le_sum fun i hi => ?_) (by positivity)
      rcases cut_step hn (Nat.le_of_lt_succ (mem_range.mp hi)) with he | ⟨k,hk,h₁,h₂⟩
      · simp only [f, he, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow]
        exact sum_nonneg fun _ _ => sq_nonneg _
      · simp only [f, h₁, h₂]
        exact single_le_sum (f := fun k => (inc F i k y)^2)
          (fun _ _ => sq_nonneg _) (mem_range.mpr hk)

end BeyondBox.DyadicMax
