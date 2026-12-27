module

public import BeyondBox.PowerProbability.Dyadic

/-!
# Interpolation through a full dyadic interval
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter Real BeyondBox.UniformLittlewood
open scoped Classical

namespace BeyondBox.PowerProbability

theorem dyadic_transfer {P : ℝ → Prop}
    (h : ∀ᶠ l : ℕ in atTop, ∀ Q : ℝ, 2^l ≤ Q → Q < 2 * 2^l → P Q) :
    ∀ᶠ Q : ℝ in atTop, P Q := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp h
  filter_upwards [eventually_ge_atTop ((2 : ℝ)^N)] with Q hQ
  obtain ⟨l, hl, hl'⟩ := exists_nat_pow_near ((one_le_pow₀ (by norm_num)).trans hQ)
    (by norm_num : (1:ℝ) < 2)
  have hNl := (pow_lt_pow_iff_right₀ (by norm_num : (1:ℝ) < 2)).mp (hQ.trans_lt hl')
  exact hN l (by omega) Q hl (by rwa [← pow_succ'])

private theorem log_compare {A : ℝ} (hA : 0 < A) :
    ∀ᶠ l : ℕ in atTop, ∀ Q : ℝ, 2^l ≤ Q → Q < 2 * 2^l →
      width A l ≤ (4 * A) * (log (log Q) / log Q) := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  filter_upwards [ht.eventually (eventually_gt_atTop 1),
    (tendsto_log_atTop.comp ht).eventually (eventually_ge_atTop (-2 * log (log 2)))]
    with l hl hll
  intro Q hQ hQ'
  change 1 < (l : ℝ) at hl
  change -2 * log (log 2) ≤ log l at hll
  have hl' := zero_lt_one.trans hl
  have hl₂ : 0 < log 2 := log_pos (by norm_num)
  have hp := lt_of_lt_of_le (by positivity : 0 < (2 : ℝ)^l) hQ
  have hm := log_le_log (by positivity) hQ
  rw [log_pow] at hm
  have hlog := (mul_pos hl' hl₂).trans_le hm
  have hn := log_le_log (mul_pos hl' hl₂) hm
  rw [log_mul hl'.ne' hl₂.ne'] at hn
  have h₁ : log l ≤ 2 * log (log Q) := by linarith
  have h₂ : log Q ≤ 2 * (l : ℝ) := by
    have h := log_lt_log hp hQ'
    rw [log_mul (by norm_num) (by positivity), log_pow] at h
    have hu : log 2 ≤ 1 := by linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
    nlinarith
  rw [width, ← mul_div_assoc, div_le_div_iff₀ hl' hlog]
  have hh := mul_le_mul h₁ h₂ hlog.le (by linarith [log_pos hl])
  linarith [mul_le_mul_of_nonneg_left hh hA.le]

theorem metric {s : Finset ℕ} {r : ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (hs' : s.Nonempty) (hr : Nat.Prime r) (hr' : r ∉ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x : ℝ, ∀ᶠ Q in atTop,
      supportedWorst (insert r s : Finset ℕ) Q x ≤
        C * (log (log Q) / log Q)^s.card := by
  obtain ⟨A, hA, h⟩ := dyadic_ae hs hs' hr hr'
  have hrp := hr.pos
  refine ⟨4 * r * (4 * A)^s.card, by positivity, ?_⟩
  filter_upwards [h] with x hx
  apply dyadic_transfer
  filter_upwards [hx, width_range hA, log_compare hA] with l hl h₁ h₂
  intro Q hQ hQ'
  have hp := h₁.1
  have hw := (show 0 < 1 / (l:ℝ) by positivity).trans_le h₁.2.1
  refine (from_window hl (by positivity) (one_le_pow₀ (by norm_num)) hQ hQ').trans ?_
  have ht := pow_le_pow_left₀ hw.le (h₂ Q hQ hQ') s.card
  rw [mul_pow] at ht
  linarith [mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg (α := ℝ) r)]

theorem metric_all {s : Finset ℕ} {r : ℕ}
    (hs : ∀ p ∈ s, Nat.Prime p) (hs' : s.Nonempty) (hr : Nat.Prime r) (hr' : r ∉ s) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ x : ℝ, ∀ᶠ Q in atTop,
      Worst (insert r s : Finset ℕ) Q x ≤ C * (log (log Q) / log Q)^s.card := by
  obtain ⟨C,hC,h⟩ := metric hs hs' hr hr'
  refine ⟨C,hC,?_⟩
  filter_upwards [h] with x hx
  filter_upwards [hx, eventually_ge_atTop 1] with Q hQ hQ'
  exact (worst_le_supported _ hQ' _).trans hQ

end BeyondBox.PowerProbability
