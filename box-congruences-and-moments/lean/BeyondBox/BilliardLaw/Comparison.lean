module

public import BeyondBox.BilliardLaw.Basic

/-!
# Comparison of the bin count with the dyadic index
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

def kernel (x y : ℝ) : ℝ := x ^ (-c) * y ^ (-(3 / 2 : ℝ))

theorem kernel_pos {x y : ℝ} (hx : 0 < x) (hy : 0 < y) : 0 < kernel x y := by
  unfold kernel
  positivity

theorem kernel_le {x y X Y a b : ℝ} (hx : 0 < x) (hy : 0 < y) (ha : 0 < a) (hb : 0 < b)
    (hX : a * x ≤ X) (hY : b * y ≤ Y) :
    kernel X Y ≤ kernel a b * kernel x y := by
  have h₁ := rpow_le_rpow_of_nonpos (mul_pos ha hx) hX (neg_nonpos.mpr c_pos.le)
  have h₂ := rpow_le_rpow_of_nonpos (mul_pos hb hy) hY (by norm_num : -(3/2:ℝ) ≤ 0)
  have hX' := lt_of_lt_of_le (mul_pos ha hx) hX
  have h := mul_le_mul_of_nonneg h₁ h₂ (by positivity) (by positivity)
  rw [mul_rpow ha.le hx.le, mul_rpow hb.le hy.le, mul_mul_mul_comm] at h
  exact h

theorem bin_kernel (m : ℕ) :
    kernel (X m) ((m : ℝ) + 1) = (2 : ℝ) ^ (-c * m) / ((m : ℝ) + 1) ^ (3 / 2 : ℝ) := by
  unfold kernel X
  rw [mul_comm (-c), rpow_natCast_mul (by norm_num), rpow_neg (by positivity) (3/2 : ℝ),
    div_eq_mul_inv _ (((m : ℝ) + 1) ^ (3 / 2 : ℝ))]

private lemma logs_compare (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
    ∀ᶠ i : ℕ in atTop, ∀ m : ℕ, a * X m ≤ (i : ℝ) → b * (i : ℝ) ≤ X m →
      ((1 / 4 : ℝ) * ((m : ℝ) + 1) ≤ log i ∧ (1 / 2 : ℝ) * log i ≤ (m : ℝ) + 1) := by
  have ht : Tendsto (fun i : ℕ => log i) atTop atTop :=
    tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop (1 - log a), ht.eventually_ge_atTop (-2 * log b),
    eventually_ge_atTop 2] with i h₁ h₂ hi
  have hi' : (0 : ℝ) < i := by positivity
  intro m hm hn
  have hu := log_le_log (mul_pos ha (X_pos m)) hm
  have hv := log_le_log (mul_pos hb hi') hn
  rw [log_mul ha.ne' (X_pos m).ne', X_log] at hu
  rw [log_mul hb.ne' hi'.ne', X_log] at hv
  constructor
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
      (show 0 ≤ log 2 - 1 / 2 by linarith [log_two_gt_d9])]
  · nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) m)
      (show 0 ≤ 1 - log 2 by linarith [log_two_lt_d9])]

theorem density_comparison (T ξ : ℝ) (hT : 0 < T) (hξ : 0 < ξ) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ i in atTop, ∀ m : ℕ,
      binScale T m ≤ ξ * log (X i) → ξ * log (X i) < binScale T (m + 1) →
      density i ≤ K * ((2 : ℝ) ^ (-c * m) / ((m : ℝ) + 1) ^ (3 / 2 : ℝ)) ∧
      ((2 : ℝ) ^ (-c * m) / ((m : ℝ) + 1) ^ (3 / 2 : ℝ)) ≤ K * density i := by
  let a := T / (ξ * log 2)
  let b := ξ * log 2 / (2 * T)
  have ha : 0 < a := by unfold a; positivity
  have hb : 0 < b := by unfold b; positivity
  refine ⟨max (kernel a (1/4)) (kernel b (1/2)),
    lt_of_lt_of_le (kernel_pos ha (by norm_num)) (le_max_left _ _), ?_⟩
  filter_upwards [logs_compare a b ha hb, eventually_ge_atTop 2] with i hc hi
  have hi' : 1 < (i : ℝ) := by exact_mod_cast (show 1 < i by omega)
  have hi₀ : (0 : ℝ) < i := by linarith
  intro m h₁ h₂
  rw [X_log] at h₁ h₂
  rw [binScale_succ] at h₂
  change T * X m ≤ _ at h₁
  change _ < 2 * (T * X m) at h₂
  have hm : a * X m ≤ (i : ℝ) := by
    unfold a
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  have hn : b * (i : ℝ) ≤ X m := by
    unfold b
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    linarith
  obtain ⟨hm', hn'⟩ := hc m hm hn
  rw [← bin_kernel]
  exact ⟨(kernel_le (X_pos m) (by positivity) ha (by norm_num) hm hm').trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (kernel_pos (X_pos m) (by positivity)).le),
    (kernel_le hi₀ (log_pos hi') hb (by norm_num) hn hn').trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (density_pos hi).le)⟩

end BeyondBox.BilliardLaw
