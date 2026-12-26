module

public import BeyondBox.Pairs.Quadrature

/-!
# The large-frequency tail, with the constant independent of the shift
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter MeasureTheory
open scoped Topology

namespace Fourier

variable {g : ℝ → ℂ} {C Q : ℝ} {k : ℕ}

theorem shell (hC : 0 ≤ C) (hk : 0 < k)
    (h : ∀ t, 1 ≤ t → ‖g t‖ ≤ C/t^(k+1)) {a : ℝ} (ha : 1 ≤ a) :
    ‖∫ t in a..(a*2), g t‖ ≤ 2*C/a^k - 2*C/(a*2)^k := by
  have ha' : 0 < a := by linarith
  have h₁ : ∀ t ∈ Set.uIoc a (a*2), ‖g t‖ ≤ C / a^(k+1) := by
    rw [Set.uIoc_of_le (by linarith)]
    intro t ht
    exact (h _ (ha.trans ht.1.le)).trans
      (div_le_div_of_nonneg_left hC (by positivity) (pow_le_pow_left₀ ha'.le ht.1.le _))
  have h₂ := intervalIntegral.norm_integral_le_of_norm_le_const h₁
  rw [show a*2-a = a by ring,abs_of_pos ha'] at h₂
  refine h₂.trans ?_
  have hl : 2*C/(a*2)^k ≤ 2*C/(a^k*2) := by
    rw [mul_pow]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity)
      (mul_le_mul_of_nonneg_left (le_self_pow₀ (by norm_num) hk.ne') (by positivity))
  refine le_trans ?_ (sub_le_sub_left hl _)
  rw [pow_succ]
  field_simp
  linarith

theorem cut (hg : Continuous g) (hC : 0 ≤ C) (hk : 0 < k)
    (h : ∀ t, 1 ≤ t → ‖g t‖ ≤ C/t^(k+1)) {z : ℂ}
    (lim : Tendsto (fun a => ∫ t in (0:ℝ)..a, g t) atTop (𝓝 z))
    (hq : 1 ≤ Q) : ‖z - ∫ t in (0:ℝ)..Q, g t‖ ≤ 2*C / Q^k := by
  let a (i : ℕ) := Q * 2^i
  have hp : 0 < Q := by linarith
  have ht : Tendsto a atTop atTop :=
    (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)).const_mul_atTop hp
  refine le_of_tendsto ((lim.comp ht).sub_const _).norm (Eventually.of_forall fun n => ?_)
  have hb (i : ℕ) : 1 ≤ a i := one_le_mul_of_one_le_of_one_le hq (one_le_pow₀ (by norm_num))
  have hd (i : ℕ) (_hi : i ∈ Finset.range n) :
      ‖∫ t in a i..a (i+1), g t‖ ≤ 2*C/(a i)^k - 2*C/(a (i+1))^k := by
    rw [show a (i+1) = a i*2 by simp [a,pow_succ,mul_assoc]]
    exact shell hC hk h (hb i)
  have hs := (norm_sum_le _ _).trans (sum_le_sum hd)
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun _ _ => hg.intervalIntegrable _ _),
    sum_range_sub' (fun i => 2*C/(a i)^k),show a 0 = Q by simp [a]] at hs
  change ‖(∫ t in (0:ℝ)..a n, g t) - ∫ t in (0:ℝ)..Q, g t‖ ≤ _
  rw [intervalIntegral.integral_interval_sub_left (hg.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _)]
  have := hb n
  exact hs.trans (sub_le_self _ (by positivity))

end Fourier

end BeyondBox.Pairs
