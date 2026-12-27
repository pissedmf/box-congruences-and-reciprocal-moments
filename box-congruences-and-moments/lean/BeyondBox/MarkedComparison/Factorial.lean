module

public import BeyondBox.MarkedComparison.Budget

/-!
# Removing the first omitted elementary symmetric sum
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

open Real

private theorem density_le_log {q : ℕ} (hq : q.Prime) :
    density q ≤ 2 * log ((q : ℝ) / (q - 1 : ℝ)) := by
  have h : (2:ℝ) ≤ q := by exact_mod_cast hq.two_le
  have hq' : 0 < (q : ℝ) := by linarith
  have hr : 0 < (q:ℝ) - 1 := by linarith
  have hv := log_le_sub_one_of_pos (div_pos hr hq')
  rw [log_div hr.ne' hq'.ne'] at hv
  rw [log_div hq'.ne' hr.ne']
  have he : (q - 1 : ℝ) / q = 1 - (q : ℝ)⁻¹ := by field_simp
  rw [he] at hv
  have hd : density q ≤ 2 * (q:ℝ)⁻¹ := by
    unfold density
    field_simp
    linarith
  linarith

private theorem cramer_pos (w : ℕ) : 0 < cramer (small w) := by
  refine prod_pos fun q hq => ?_
  have h : (1:ℝ) < q := by exact_mod_cast (small_prime q hq).one_lt
  exact div_pos (by linarith) (by linarith)

theorem total_density (w : ℕ) :
    ∑ q ∈ small w, density q ≤ 2 * log (cramer (small w)) := by
  unfold cramer
  rw [log_prod, mul_sum]
  · exact sum_le_sum fun q hq => density_le_log (small_prime q hq)
  · intro q hq
    have h : (1:ℝ) < q := by exact_mod_cast (small_prime q hq).one_lt
    exact (div_pos (by linarith : (0:ℝ) < q) (by linarith : (0:ℝ) < q - 1)).ne'

/-- A convenient finite choice with geometric saving in the order j.
The extra fourth power of the Mertens product is harmless. -/
theorem truncation_le (w j : ℕ) :
    truncation w j ≤ cramer (small w) ^ 4 / 2^j := by
  let a := ∑ q ∈ small w, density q
  have h : 0 ≤ a := sum_nonneg fun q hq => (density_mem (small_prime q hq)).1
  have he : 2 * a ≤ 4 * log (cramer (small w)) := by unfold a; linarith [total_density w]
  have hl := Real.pow_div_factorial_le_exp (2*a) (by positivity) j
  rw [le_div_iff₀ (by positivity)]
  calc
    _ = (2*a)^j / (j.factorial : ℝ) := by
      unfold truncation a
      rw [mul_pow]
      ring
    _ ≤ exp (4 * log (cramer (small w))) := hl.trans (exp_le_exp.mpr he)
    _ = _ := by
      rw [show (4 : ℝ) = ↑(4 : ℕ) by norm_num, ← log_pow, exp_log (pow_pos (cramer_pos w) _)]

end BeyondBox.MarkedComparison
