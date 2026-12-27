module

public import BeyondBox.TwistAsymptotic.Dirichlet
public import BeyondBox.TwistAsymptotic.Resonance
public import Mathlib.NumberTheory.Harmonic.Bounds
public import Mathlib.Tactic.Ring

/-!
# From the quadratic Weyl bound to a uniform discrepancy estimate
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- Each nonexceptional Dirichlet approximant saves t^20 in the
quadratic Weyl square root, where t = H^(1/1000). -/
theorem weyl_sqrt {t N q : ℝ} (ht : 0 < t) (hn : t ^ 40 ≤ N)
    (hq : t ^ 40 ≤ q) (hq' : q * t ^ 40 ≤ N ^ 2) :
    Real.sqrt (1 / q + 1 / N + q / N ^ 2) ≤ 2 / t ^ 20 := by
  have hp := (pow_pos ht 40).trans_le hn
  apply (Real.sqrt_le_left (by positivity)).mpr
  have h₁ := one_div_le_one_div_of_le (pow_pos ht 40) hq
  have h₂ := one_div_le_one_div_of_le (pow_pos ht 40) hn
  have h₃ : q / N ^ 2 ≤ 1 / t ^ 40 := by
    rw [div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    exact hq'
  refine (add_le_add (add_le_add h₁ h₂) h₃).trans ?_
  rw [div_pow, ← pow_mul, ← add_div, ← add_div]
  exact div_le_div_of_nonneg_right (by norm_num) (by positivity)

theorem frequency_sum {t : ℝ} (ht : 20 ≤ t) :
    ∑ k ∈ Icc 1 ⌊t ^ 18⌋₊, ((k : ℝ)⁻¹) ≤ t ^ 2 := by
  have ht' : 1 ≤ t := by linarith
  have h := harmonic_floor_le_one_add_log (t ^ 18) (one_le_pow₀ ht')
  rw [Real.log_pow] at h
  simp only [harmonic_eq_sum_Icc, Rat.cast_sum, Rat.cast_inv, Rat.cast_natCast] at h
  push_cast at h
  nlinarith [Real.log_le_sub_one_of_pos (show 0 < t by linarith)]

/-- Erdős–Turán and Weyl are named numerical inputs. E k is the
absolute value of the kth exponential sum. The argument controls all
frequencies at once with a power to spare for endpoint rounding. -/
theorem discrepancy_bound {t N C D : ℝ} {E : ℕ → ℝ}
    (ht : 20 ≤ t) (hn : t ^ 40 ≤ N) (hc : 0 ≤ C)
    (hET : |D| ≤ C * (N / t ^ 18 + ∑ k ∈ Icc 1 ⌊t ^ 18⌋₊, E k * (k : ℝ)⁻¹))
    (hWeyl : ∀ k ∈ Icc 1 ⌊t ^ 18⌋₊, ∃ q : ℝ, t ^ 40 ≤ q ∧ q * t ^ 40 ≤ N ^ 2 ∧
      E k ≤ C * N * t ^ 2 * Real.sqrt (1 / q + 1 / N + q / N ^ 2)) :
    |D| ≤ C * (1 + 2 * C) * N / t ^ 16 := by
  have ht' : 0 < t := by linarith
  have hn' := (pow_pos ht' 40).trans_le hn
  have he (k : ℕ) (hk : k ∈ Icc 1 ⌊t ^ 18⌋₊) : E k ≤ 2 * C * N / t ^ 18 := by
    obtain ⟨q, hq, hq', hw⟩ := hWeyl k hk
    refine hw.trans ?_
    calc
      _ ≤ C * N * t ^ 2 * (2 / t ^ 20) :=
        mul_le_mul_of_nonneg_left (weyl_sqrt ht' hn hq hq') (by positivity)
      _ = _ := by
        rw [← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity)]
        ring
  have hsum : (∑ k ∈ Icc 1 ⌊t ^ 18⌋₊, E k * (k : ℝ)⁻¹) ≤ 2 * C * N / t ^ 18 * t ^ 2 := by
    calc
      _ ≤ ∑ k ∈ Icc 1 ⌊t ^ 18⌋₊, 2 * C * N / t ^ 18 * (k : ℝ)⁻¹ :=
        sum_le_sum fun k hk => mul_le_mul_of_nonneg_right (he k hk) (by positivity)
      _ ≤ _ := by
        rw [← mul_sum]
        exact mul_le_mul_of_nonneg_left (frequency_sum ht) (by positivity)
  have he' : N / t ^ 18 ≤ N / t ^ 16 :=
    div_le_div_of_nonneg_left hn'.le (by positivity)
      (pow_le_pow_right₀ (by linarith : 1 ≤ t) (by decide))
  refine hET.trans ((mul_le_mul_of_nonneg_left (add_le_add he' hsum) hc).trans_eq ?_)
  field_simp

/-- Clearing a hypothetical resonance forces a forbidden small cubic
value. The phase relation allows arbitrary lifts and inverses. -/
theorem minor_from_balanced {t N ξ : ℝ} {A B θ θ' q n r r' U : ℤ}
    (hθ : q ^ 2 ∣ binary A B θ 1) (hbal : Balanced A B θ q U)
    (hn : q ^ 2 ∣ n ^ 2) (hl : q ^ 2 ∣ θ' - θ) (hi : q ^ 2 ∣ r * r' - 1)
    (hsmall : (1 + |A| + |B|) * U ^ 3 < q ^ 2)
    (hwidth : |(r : ℝ)| * (n : ℝ) ^ 2 * (t ^ 40 / N ^ 2) ≤ U)
    (hphase : ∀ d : ℕ, 0 < d → (d : ℝ) ≤ t ^ 40 →
      ∃ y : ℤ, 0 < y ∧ y ≤ U ∧ (θ' : ℝ) * y * r' = (n : ℝ) ^ 2 * ((d : ℝ) * ξ)) :
    ¬ resonant t N ξ := by
  rintro ⟨d, hd, hd', z, hz⟩
  obtain ⟨y, hy, hy', he⟩ := hphase d hd hd'
  have hbig := no_resonance hθ hbal hn hl hi hy hy' hsmall z
  have hcast : (U : ℝ) < |(r : ℝ) * ((θ' : ℝ) * y * r' - z * (n : ℝ) ^ 2)| := by
    exact_mod_cast hbig
  have hx : (r : ℝ) * ((θ' : ℝ) * y * r' - z * (n : ℝ) ^ 2) =
      (r : ℝ) * (n : ℝ) ^ 2 * ((d : ℝ) * ξ - z) := by rw [he]; ring
  rw [hx, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (n : ℝ))] at hcast
  exact (not_lt_of_ge ((mul_le_mul_of_nonneg_left hz (by positivity)).trans hwidth)) hcast

/-- With the exceptional alternative ruled out for every frequency, the
input inequalities alone imply the required discrepancy saving. -/
theorem nonresonant_discrepancy {t N C D ξ : ℝ} {E : ℕ → ℝ}
    (ht : 20 ≤ t) (hn : t ^ 40 ≤ N) (hc : 0 ≤ C)
    (hET : |D| ≤ C * (N / t ^ 18 + ∑ k ∈ Icc 1 ⌊t ^ 18⌋₊, E k * (k : ℝ)⁻¹))
    (hWeyl : ∀ k ∈ Icc 1 ⌊t ^ 18⌋₊, ∀ p : ℚ, |(k : ℝ) * ξ - p| ≤ 1 / (p.den : ℝ) ^ 2 →
      E k ≤ C * N * t ^ 2 * Real.sqrt (1 / (p.den : ℝ) + 1 / N + p.den / N ^ 2))
    (hminor : ∀ k ∈ Icc 1 ⌊t ^ 18⌋₊, ¬ resonant t N ((k : ℝ) * ξ)) :
    |D| ≤ C * (1 + 2 * C) * N / t ^ 16 := by
  refine discrepancy_bound ht hn hc hET ?_
  intro k hk
  obtain ⟨p, hlo, hhi, happrox⟩ := minor_approximation (by linarith) hn (hminor k hk)
  exact ⟨p.den, hlo, hhi, hWeyl k hk p happrox⟩

end BeyondBox.TwistAsymptotic
