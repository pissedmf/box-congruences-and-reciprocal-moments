module

public import BeyondBox.MarkedComparison.Transform

/-!
# Order-preserving additive codes for products of marked primes
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

variable {ι : Type*} [Fintype ι]

/-- Rounding is performed on each prime separately, retaining multiplicativity. -/
def scale (k X : ℕ) := (k + 1) * X
def period (k X : ℕ) := scale k X * X + 1
def digit (k X p : ℕ) := ⌊(scale k X : ℝ) * log p⌋₊
def code (X : ℕ) (p : ι → ℕ) := ∑ i, digit (Fintype.card ι) X (p i)
def cutoff (k X b : ℕ) := if b = 0 then 0 else digit k X b + 1

theorem cutoff_le {k X b : ℕ} (hb : b ≤ X) : cutoff k X b ≤ period k X := by
  unfold cutoff
  split_ifs with h
  · exact Nat.zero_le _
  · apply Nat.succ_le_succ
    have hb' : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero h
    have hbX : (b : ℝ) ≤ X := by exact_mod_cast hb
    have hl : log b ≤ X := by linarith [log_le_sub_one_of_pos hb']
    unfold digit
    exact Nat.floor_le_of_le (by rw [Nat.cast_mul]; exact mul_le_mul_of_nonneg_left hl (by positivity))

private theorem code_bounds {p : ι → ℕ} (hp : ∀ i, 0 < p i) (X : ℕ) :
    (code X p : ℝ) ≤ scale (Fintype.card ι) X * log ↑(∏ i, p i) ∧
    scale (Fintype.card ι) X * log ↑(∏ i, p i) ≤ (code X p : ℝ) + Fintype.card ι := by
  rw [Nat.cast_prod, log_prod (fun i _ => by exact_mod_cast (hp i).ne'), mul_sum]
  unfold code digit
  rw [Nat.cast_sum]
  constructor
  · refine sum_le_sum fun i _ => Nat.floor_le (mul_nonneg (by positivity) (log_nonneg ?_))
    exact_mod_cast hp i
  · rw [show (Fintype.card ι : ℝ) = ∑ _ : ι, (1 : ℝ) by simp, ← sum_add_distrib]
    exact sum_le_sum fun _ _ => (Nat.lt_floor_add_one _).le

private theorem log_gap {k X m b : ℕ} (hb : 0 < b) (h : b < m) (hm : m ≤ X) :
    (scale k X : ℝ) * log b + k < (scale k X : ℝ) * log m := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have hm' : (0 : ℝ) < m := by exact_mod_cast lt_trans hb h
  have hbm : (b : ℝ) + 1 ≤ m := by exact_mod_cast h
  have hX : (m : ℝ) ≤ X := by exact_mod_cast hm
  have hh := log_le_sub_one_of_pos (div_pos hb' hm')
  rw [log_div hb'.ne' hm'.ne', le_sub_iff_add_le, le_div_iff₀ hm'] at hh
  have hg : 1 ≤ (m : ℝ) * (log m - log b) := by linarith
  have hs : ((k : ℝ) + 1) * m ≤ scale k X := by
    simp only [scale, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
    exact mul_le_mul_of_nonneg_left hX (by positivity)
  have hpos : 0 ≤ log m - log b := sub_nonneg.mpr (log_le_log hb' (by linarith))
  nlinarith [mul_le_mul_of_nonneg_right hs hpos,
    mul_le_mul_of_nonneg_left hg (show 0 ≤ (k : ℝ) + 1 by positivity)]

theorem code_lt_cutoff {p : ι → ℕ} {X b : ℕ} (hp : ∀ i, 0 < p i)
    (hX : ∏ i, p i ≤ X) :
    code X p < cutoff (Fintype.card ι) X b ↔ ∏ i, p i ≤ b := by
  have hm : 0 < ∏ i, p i := prod_pos fun i _ => hp i
  have hmr : (0 : ℝ) < ↑(∏ i, p i) := by exact_mod_cast hm
  unfold cutoff digit
  split_ifs with h
  · simp [h, hm.not_ge]
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.pos_of_ne_zero h
  constructor
  · intro hc
    by_contra! h'
    have he := log_gap (k := Fintype.card ι) (Nat.pos_of_ne_zero h) h' hX
    have hu := Nat.floor_le (mul_nonneg (Nat.cast_nonneg (scale (Fintype.card ι) X))
      (log_nonneg (show (1 : ℝ) ≤ b by exact_mod_cast Nat.pos_of_ne_zero h)))
    have hv : (code X p : ℝ) ≤ ↑⌊(scale (Fintype.card ι) X : ℝ) * log b⌋₊ :=
      by exact_mod_cast (Nat.le_of_lt_succ hc)
    linarith [(code_bounds hp X).2]
  · intro he
    apply Nat.lt_succ_of_le
    apply Nat.le_floor
    exact (code_bounds hp X).1.trans (mul_le_mul_of_nonneg_left
      (log_le_log hmr (by exact_mod_cast he)) (by positivity))

theorem period_log (k X : ℕ) : log (period k X) ≤ log ((k : ℝ) + 1) + 2 * log ((X : ℝ) + 1) := by
  have hp : (0 : ℝ) < period k X := by unfold period; positivity
  rw [show (2:ℝ) = ↑(2:ℕ) by norm_num, ← Real.log_pow (n := 2), ← log_mul (by positivity) (by positivity)]
  apply log_le_log hp
  simp only [period, scale, Nat.cast_mul, Nat.cast_add, Nat.cast_one]
  nlinarith [Nat.cast_nonneg (α := ℝ) k, Nat.cast_nonneg (α := ℝ) X]

end BeyondBox.MarkedComparison
