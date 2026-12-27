module

public import BeyondBox.RadicalBound.Base

/-!
# Scores for a value written as a kernel times a square
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Real UniqueFactorizationMonoid

/-- Every prime of a nonzero `k m²` divides `k m`. -/
theorem radical_le_kernel_mul {k m : ℕ} (hk : 0 < k) (hm : 0 < m) :
    radical (k * m ^ 2) ≤ k * m := by
  apply Nat.le_of_dvd (Nat.mul_pos hk hm)
  rw [Nat.radical_dvd_iff (Nat.mul_pos hk hm).ne',
    Nat.primeFactors_mul hk.ne' (pow_ne_zero _ hm.ne'),
    Nat.primeFactors_pow _ (by decide : (2 : ℕ) ≠ 0), Nat.primeFactors_mul hk.ne' hm.ne']

variable {A : Type*} {height : A → ℝ} {F kernel m : A → ℕ} {n j : ℕ}

namespace Growth

theorem factors_pos (g : Growth height F n) (hf : ∀ x, F x = kernel x * m x ^ 2) (x : A) :
    0 < kernel x ∧ 0 < m x := by
  have hx := g.pos x
  rw [hf] at hx
  constructor
  · by_contra! hk
    simp [Nat.eq_zero_of_le_zero hk] at hx
  · by_contra! hm
    simp [Nat.eq_zero_of_le_zero hm] at hx

/-- Keep both logarithmic comparisons. A lower estimate for the value
of the form is unnecessary even close to a real zero. -/
theorem square_logs (g : Growth height F n) (hf : ∀ x, F x = kernel x * m x ^ 2) (x : A) :
    log (radical (F x) : ℕ) ≤ log (kernel x) + log (m x) ∧
    log (F x) = log (kernel x) + 2 * log (m x) := by
  obtain ⟨hk, hm⟩ := g.factors_pos hf x
  have hk' : 0 < (kernel x : ℝ) := by exact_mod_cast hk
  have hm' : 0 < (m x : ℝ) := by exact_mod_cast hm
  rw [hf]
  constructor
  · rw [← log_mul hk'.ne' hm'.ne']
    apply Real.log_le_log (by exact_mod_cast Nat.radical_pos _)
    exact_mod_cast radical_le_kernel_mul hk hm
  rw [Nat.cast_mul, Nat.cast_pow, log_mul hk'.ne' (pow_pos hm' _).ne', log_pow]
  norm_num

theorem score_square (g : Growth height F n) (hf : ∀ x, F x = kernel x * m x ^ 2) (x : A) :
    score height F n j x ≤ (j : ℝ) * log (height x) - log (m x) + g.cost := by
  obtain ⟨hr, he⟩ := g.square_logs hf x
  unfold score
  linarith only [hr, he, g.upper x]

theorem score_kernel (g : Growth height F n) (hf : ∀ x, F x = kernel x * m x ^ 2) (x : A) :
    score height F n j x ≤ log (kernel x) / 2 -
      ((n : ℝ) / 2 - j) * log (height x) + g.cost / 2 := by
  obtain ⟨hr, he⟩ := g.square_logs hf x
  unfold score
  linarith only [hr, he, g.upper x]

/-- A pointwise advantage of `1/4` in the exponent suffices for every
integral degree strictly larger than twice the dimension. -/
theorem log_height_cutoff (g : Growth height F n) (hf : ∀ x, F x = kernel x * m x ^ 2)
    (hn : 2 * j < n) (hp : Pointwise height F n j) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ x, log (height x) ≤ D + 2 * log (kernel x) := by
  obtain ⟨B, hb, hB⟩ := hp (1/4) (by norm_num)
  refine ⟨4 * B + 2 * g.cost, by have := g.nonneg; positivity, fun x => ?_⟩
  have hn' : (2 : ℝ) * j + 1 ≤ n := by exact_mod_cast (Nat.succ_le_of_lt hn)
  linarith only [hB x, g.score_kernel (j := j) hf x,
    mul_le_mul_of_nonneg_right hn' (g.log_nonneg x)]

end Growth

end BeyondBox.RadicalBound
