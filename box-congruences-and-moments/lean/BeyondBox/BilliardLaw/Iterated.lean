module

public import BeyondBox.BilliardLaw.Power

/-!
# Simultaneous metric refinements
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

open MeasureTheory
open BeyondBox.DoublePell

theorem smallGapIO_congr {ψ φ : ℕ → ℝ} (he : ψ =ᶠ[atTop] φ) (α : ℝ) :
    smallGapIO ψ α ↔ smallGapIO φ α := by
  unfold smallGapIO
  constructor
  · intro h
    exact (h.and_eventually he).mono fun _ h' => by rw [← h'.2]; exact h'.1
  · intro h
    exact (h.and_eventually he).mono fun _ h' => by rw [h'.2]; exact h'.1

theorem logarithmic_test (hF : FordUpper) (hT : Tables) {p : ℝ} (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∀ᵐ α : ℝ, 0 < α → (smallGapIO (logGauge p) α ↔ p = 0) := by
  obtain ⟨ψ,hψ,he,h⟩ := logGauge_extend hp hp'
  filter_upwards [criterion hF hT hψ] with α hα ha
  rw [← smallGapIO_congr he α, (hα ha).1, ← summable_criterion, h]
  exact ⟨fun h' => le_antisymm (le_of_not_gt h') hp,fun h' => by simp [h']⟩

theorem all_powers (hF : FordUpper) (hT : Tables) :
    ∀ᵐ α : ℝ, 0 < α → smallGapIO (logGauge 0) α ∧
      ∀ p : ℝ, 0 < p → ¬ smallGapIO (logGauge p) α := by
  have hp (k : ℕ) : 0 < 1 / ((k : ℝ) + 1) := by positivity
  have h (k : ℕ) := logarithmic_test hF hT (hp k).le
    (by rw [div_le_iff₀ (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) k])
  filter_upwards [logarithmic_test hF hT le_rfl zero_le_one, ae_all_iff.mpr h] with α h₀ h' hα
  refine ⟨(h₀ hα).mpr rfl, ?_⟩
  intro p hp' hio
  obtain ⟨k,hk⟩ := exists_nat_gt (1 / p)
  have hkp : 1 / ((k : ℝ) + 1) ≤ p := by
    rw [div_lt_iff₀ hp'] at hk
    rw [div_le_iff₀ (by positivity)]
    linarith
  refine (hp k).ne' ((h' k hα).mp ?_)
  unfold smallGapIO at hio ⊢
  refine (hio.and_eventually (nat_loglog_tendsto.eventually_ge_atTop 1)).mono ?_
  intro n hn
  have hpos : 0 ≤ (log n) ^ (1 - 2*c) := rpow_nonneg (log_natCast_nonneg n) _
  exact hn.1.trans (div_le_div_of_nonneg_right (div_le_div_of_nonneg_right
    (rpow_le_rpow_of_exponent_le hn.2 (by linarith)) hpos) (Nat.cast_nonneg _))

def logRatio (α : ℝ) (N : ℕ) := log (N * δ α N) / log (log N)

theorem logGauge_formula {p : ℝ} {N : ℕ} (hN : 1 < log N) :
    log (logGauge p N) =
      (2-p) * log (log (log N)) - (1 - 2*c) * log (log N) := by
  have hl := log_pos hN
  have hN' : 0 < log N := by linarith
  rw [logGauge, log_div (by positivity) (by positivity),log_rpow hl,log_rpow hN']

theorem ratio_upper {α : ℝ} (ha : 0 < α) (hi : Irrational α)
    (h : smallGapIO (logGauge 0) α) {ε : ℝ} (hε : 0 < ε) :
    ∃ᶠ N in atTop, logRatio α N ≤ 2*c - 1 + ε := by
  have hl : ∀ᶠ N : ℕ in atTop, 2 * log (log (log N)) ≤ ε * log (log N) := by
    filter_upwards [nat_loglog_tendsto.eventually
      (isLittleO_log_id_atTop.bound (half_pos hε)), nat_loglog_tendsto.eventually_ge_atTop 1]
      with n h₁ h₂
    simp only [id_eq, Real.norm_eq_abs, abs_of_nonneg (log_nonneg h₂),
      abs_of_nonneg (zero_le_one.trans h₂)] at h₁
    linarith
  unfold smallGapIO at h
  refine (h.and_eventually (hl.and ((nat_log_tendsto.eventually_gt_atTop 1).and
    (eventually_ge_atTop 2)))).mono ?_
  rintro N ⟨hδ,h₁,hN,hN'⟩
  have hd := (le_div_iff₀ (by positivity : 0 < (N : ℝ))).mp hδ
  rw [mul_comm (δ α N)] at hd
  have hh := log_le_log (mul_pos (by positivity) (δ_pos ha hi hN')) hd
  rw [logGauge_formula hN] at hh
  rw [logRatio,div_le_iff₀ (log_pos hN)]
  linarith

end BeyondBox.BilliardLaw
