module

public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Finset.Max
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.FieldSimp

/-!
# A quantitative separation lemma for logarithmic combinations
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Real

def kernel (z : ℝ) (e : ℕ) := log (1 - z^e) - log (1 + z^e)

theorem kernel_bounds {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1/2)
    {e : ℕ} (he : 0 < e) : z^e ≤ |kernel z e| ∧ |kernel z e| ≤ 4 * z^e := by
  have hp := pow_pos hz e
  have hb : z^e ≤ 1/2 :=
    (pow_le_of_le_one hz.le (by linarith) he.ne').trans hz'
  have hl : 0 < 1 - z^e := by linarith
  have h₁ := log_le_sub_one_of_pos hl
  have h₂ := log_nonneg (show 1 ≤ 1 + z^e by linarith)
  have h₃ := log_le_sub_one_of_pos (show 0 < 1 + z^e by positivity)
  have h₄ := log_le_sub_one_of_pos (inv_pos.mpr hl)
  rw [log_inv] at h₄
  have hi : (1 - z^e)⁻¹ ≤ 1 + 2 * z^e := by
    rw [inv_le_iff_one_le_mul₀ hl]
    nlinarith
  unfold kernel
  rw [abs_of_nonpos (by linarith : log (1-z^e) - log (1+z^e) ≤ 0)]
  constructor <;> linarith

theorem bounded_sum {ι : Type*} {s : Finset ι} {f : ι → ℝ} {b : ℝ}
    (h : ∀ i ∈ s, |f i| ≤ b) : |∑ i ∈ s, f i| ≤ (s.card : ℝ) * b := by
  refine (abs_sum_le_sum_abs _ _).trans ?_
  simpa using (sum_le_sum h)

variable {D : Finset ℕ} {z : ℝ}

theorem kernel_sum_bound (hD : ∀ e ∈ D, 0 < e)
    (hz : 0 < z) (hz' : z ≤ 1/2) {c : ℕ → ℤ} (hc : ∀ e ∈ D, |c e| ≤ D.card) :
    |∑ e ∈ D, (c e : ℝ) * kernel z e| ≤ 4 * (D.card : ℝ)^2 * z := by
  rw [show 4 * (D.card : ℝ)^2 * z = D.card * ((D.card : ℝ) * (4*z)) by ring]
  refine bounded_sum fun e he ↦ ?_
  rw [abs_mul, ← Int.cast_abs]
  have hpow : z ^ e ≤ z := pow_le_of_le_one hz.le (by linarith) (hD e he).ne'
  exact mul_le_mul (by exact_mod_cast hc e he)
    ((kernel_bounds hz hz' (hD e he)).2.trans (by linarith)) (abs_nonneg _) (by positivity)

/-- The smallest changed exponent determines a nonzero signed sum. -/
theorem kernel_sum_ne (hD : ∀ e ∈ D, 0 < e)
    (hz : 0 < z) (hz' : z ≤ 1/2) (hsmall : 8 * (D.card : ℝ)^2 * z < 1)
    {c : ℕ → ℤ} (hc : ∀ e ∈ D, |c e| ≤ 2 * (D.card : ℤ))
    (hne : ∃ e ∈ D, c e ≠ 0) :
    (∑ e ∈ D, (c e : ℝ) * kernel z e) ≠ 0 := by
  let S := D.filter fun e ↦ c e ≠ 0
  obtain ⟨j,hj,hmin⟩ := S.exists_min_image id (by obtain ⟨e,he,hc'⟩ := hne; exact ⟨e,mem_filter.mpr ⟨he,hc'⟩⟩)
  obtain ⟨hjD,hj0⟩ := mem_filter.mp hj
  have hlead : z^j ≤ |(c j : ℝ) * kernel z j| := by
    rw [abs_mul]
    have hu : (1 : ℝ) ≤ |(c j : ℝ)| := by exact_mod_cast Int.one_le_abs hj0
    exact (kernel_bounds hz hz' (hD j hjD)).1.trans
      (le_mul_of_one_le_left (abs_nonneg _) hu)
  have htail : |∑ e ∈ D.erase j, (c e : ℝ) * kernel z e| ≤
      ((D.erase j).card : ℝ) * (2 * D.card * (4 * z^(j+1))) := by
    refine bounded_sum fun e he ↦ ?_
    obtain ⟨hej,heD⟩ := mem_erase.mp he
    by_cases hce : c e = 0
    · rw [hce, Int.cast_zero, zero_mul, abs_zero]
      positivity
    have hje : j < e := lt_of_le_of_ne (hmin _ (mem_filter.mpr ⟨heD,hce⟩)) hej.symm
    have hpow : z^e ≤ z^(j+1) := pow_le_pow_of_le_one hz.le (by linarith : z ≤ 1) hje
    rw [abs_mul]
    exact mul_le_mul (by exact_mod_cast hc e heD)
      ((kernel_bounds hz hz' (hD e heD)).2.trans (by linarith)) (abs_nonneg _) (by positivity)
  intro heq
  rw [← add_sum_erase _ _ hjD, add_eq_zero_iff_eq_neg] at heq
  rw [heq, abs_neg] at hlead
  have hcard : ((D.erase j).card : ℝ) ≤ D.card := by exact_mod_cast card_erase_le
  have hb := hlead.trans (htail.trans (mul_le_mul_of_nonneg_right hcard (by positivity)))
  rw [pow_succ] at hb
  linarith [mul_lt_mul_of_pos_right hsmall (pow_pos hz j)]

end BeyondBox.PellGaps
