module

public import BeyondBox.CrossDistribution.Approx

/-!
# Explicit exponents in the quadratic Weyl and Erdős–Turán bounds
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CrossDistribution

variable {t N : ℝ}

private theorem radical {q M : ℝ} (h : Sizes t N)
    (hM : t^40 ≤ M) (hn : N/2 ≤ M) (hq : t^40 < q) (hu : q ≤ N^2 / t^40) :
    Real.sqrt (1/q + 1/M + q/M^2) ≤ 3 / t^20 := by
  have ht := h.pos
  have hp := (pow_pos ht 40).trans_le hM
  have h₁ := one_div_le_one_div_of_le (pow_pos ht 40) hq.le
  have h₂ := one_div_le_one_div_of_le (pow_pos ht 40) hM
  have h₃ : q / M^2 ≤ 4 / t^40 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnn : 0 < N := by linarith [h.two]
    have hs : N^2 ≤ (2*M)^2 :=
      pow_le_pow_left₀ hnn.le (by linarith) _
    linarith [(le_div_iff₀ (by positivity : 0 < t^40)).mp hu]
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  rw [div_pow, ← pow_mul, show 20*2 = 40 by decide]
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
  rw [← add_div,← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem weyl_loss (h : Sizes t N) {q C X : ℝ} (hq : t^40 < q) (hu : q ≤ N^2/t^40)
    (hc : C ≤ t)
    (hx : X ≤ C * ((block N).card:ℝ) * ((block N).card:ℝ)^(1/1000:ℝ) *
      Real.sqrt (1/q + 1/((block N).card:ℝ) + q/((block N).card:ℝ)^2)) :
    X ≤ 3 * ((block N).card:ℝ) / t^18 := by
  have ht := h.pos
  have hs := radical h h.lower h.lo hq hu
  refine hx.trans (le_trans (b := t * ((block N).card:ℝ) * t * (3/t^20)) ?_ ?_)
  · exact mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_right hc (by positivity))
      h.rpow_bound (by positivity) (by positivity)) hs (Real.sqrt_nonneg _) (by positivity)
  exact le_of_eq (by field_simp)

private theorem harmonic_cost (h : Sizes t N) :
    ∑ k ∈ Icc 1 ⌊t^18⌋₊, (k:ℝ)⁻¹ ≤ 19*t := by
  have ht := h.pos
  have hm : 0 < (⌊t^18⌋₊:ℝ) := by exact_mod_cast h.cutoff
  have hl := Real.log_le_log hm (Nat.floor_le (by positivity : 0 ≤ t^18))
  rw [Real.log_pow] at hl
  push_cast at hl
  have hh := harmonic_le_one_add_log ⌊t^18⌋₊
  simp only [harmonic_eq_sum_Icc,Rat.cast_sum,Rat.cast_inv,Rat.cast_natCast] at hh
  linarith [Real.log_le_sub_one_of_pos ht]

theorem et_loss (h : Sizes t N) {C X : ℝ} (hc : C ≤ t) (F : ℕ → ℝ)
    (hf : ∀ k ∈ Icc 1 ⌊t^18⌋₊, F k ≤ 3 * ((block N).card:ℝ) / t^18)
    (hn : ∀ k, 0 ≤ F k)
    (hx : X ≤ C * (((block N).card:ℝ)/⌊t^18⌋₊ +
      ∑ k ∈ Icc 1 ⌊t^18⌋₊, (k:ℝ)⁻¹ * F k)) : X ≤ 120 * N / t^16 := by
  have ht := h.pos
  have hm := h.length
  let M := ((block N).card:ℝ)
  have hp : 0 < M := by unfold M; exact_mod_cast hm
  have hj : 0 < (⌊t^18⌋₊:ℝ) := by exact_mod_cast h.cutoff
  have h₁ : M/⌊t^18⌋₊ ≤ 2*M/t^18 := by
    rw [div_le_div_iff₀ hj (by positivity)]
    linarith [mul_le_mul_of_nonneg_left h.cutoff_low hp.le]
  have h₂ : ∑ k ∈ Icc 1 ⌊t^18⌋₊, (k:ℝ)⁻¹ * F k ≤ 19*t * (3*M/t^18) := by
    refine (sum_le_sum fun k hk =>
      mul_le_mul_of_nonneg_left (hf k hk) (inv_nonneg.mpr (Nat.cast_nonneg _))).trans ?_
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (harmonic_cost h) (by positivity)
  refine hx.trans ((mul_le_mul hc (add_le_add h₁ h₂) ?_ ht.le).trans ?_)
  · exact add_nonneg (by positivity) (sum_nonneg fun k _ => mul_nonneg (by positivity) (hn k))
  calc
    _ = (2 + 57*t) * M / t^17 := by field_simp; ring
    _ ≤ (60*t) * (2*N) / t^17 := by
      apply div_le_div_of_nonneg_right _ (by positivity)
      exact mul_le_mul (by linarith [h.large]) h.hi hp.le (by positivity)
    _ = _ := by field_simp; ring

end BeyondBox.CrossDistribution
