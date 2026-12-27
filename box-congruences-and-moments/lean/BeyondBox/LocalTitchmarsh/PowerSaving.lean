module

public import BeyondBox.LocalTitchmarsh.Powers
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# The square-root exponent for the contribution of higher powers
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.LocalTitchmarsh

open Real Filter
open scoped ArithmeticFunction.vonMangoldt

theorem log_polynomial (d : ℕ) :
    ∀ᶠ x : ℝ in atTop, (1 + log x) ^ d ≤ x := by
  have hp : 0 < (2 : ℝ) ^ d := by positivity
  have h := (isLittleO_pow_log_id_atTop (n := d)).bound (inv_pos.mpr hp)
  filter_upwards [h, tendsto_log_atTop.eventually_ge_atTop 1,
    eventually_ge_atTop (0 : ℝ)] with x hh hl hx
  change ‖(log x) ^ d‖ ≤ ((2 : ℝ) ^ d)⁻¹ * ‖x‖ at hh
  rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans hl) _), Real.norm_of_nonneg hx] at hh
  calc
    _ ≤ (2 * log x) ^ d := pow_le_pow_left₀ (by linarith) (by linarith) _
    _ = (2 : ℝ) ^ d * (log x) ^ d := mul_pow _ _ _
    _ ≤ (2 : ℝ) ^ d * (((2 : ℝ) ^ d)⁻¹ * x) := mul_le_mul_of_nonneg_left hh hp.le
    _ = x := mul_inv_cancel_left₀ hp.ne' _

theorem multiplicity_saving (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℕ, ∀ᶠ X : ℕ in atTop, multiplicityBudget k t X * (2 * √(X : ℝ) * log X) ≤
      (X : ℝ) ^ ((1:ℝ)/2 + ε) := by
  obtain ⟨t, ht⟩ := pow_unbounded_of_one_lt (4 / ε) (show (1:ℝ) < 2 by norm_num)
  let c := (((2 ^ t : ℕ) : ℝ)⁻¹)
  have hc : 0 < c := by unfold c; positivity
  have hsmall : 2 * c ≤ ε / 2 := by
    have hh : (4:ℝ) < (2:ℝ)^t * ε := (div_lt_iff₀ hε).mp ht
    unfold c
    push_cast
    rw [← div_eq_mul_inv, div_le_iff₀ (by positivity)]
    linarith
  have hlog := (isLittleO_log_rpow_atTop (show 0 < ε / 2 by linarith)).bound
    (show (0 : ℝ) < 1/2 by norm_num)
  have hcast : Tendsto (fun X : ℕ => (X : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  refine ⟨t, ?_⟩
  filter_upwards [hcast.eventually hlog, hcast.eventually (log_polynomial (k ^ (2 ^ t : ℕ))),
    hcast.eventually_ge_atTop 1] with X hl hd hx
  have hx' := zero_lt_one.trans_le hx
  have hn := log_natCast_nonneg X
  change ‖log X‖ ≤ 1 / 2 * ‖(X : ℝ) ^ (ε / 2)‖ at hl
  rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg (rpow_nonneg hx'.le _)] at hl
  have hm : multiplicityBudget k t X ≤ (X : ℝ) ^ (2 * c) := by
    calc
      _ ≤ ((X : ℝ) * X) ^ c :=
        rpow_le_rpow (mul_nonneg hx'.le (pow_nonneg (by linarith) _))
          (mul_le_mul_of_nonneg_left hd hx'.le) hc.le
      _ = _ := by rw [mul_rpow hx'.le hx'.le, ← rpow_add hx', two_mul]
  have hr : 2 * √(X : ℝ) * log X ≤ (X : ℝ) ^ ((1:ℝ)/2) * (X : ℝ) ^ (ε / 2) := by
    rw [sqrt_eq_rpow, mul_comm 2, mul_assoc]
    exact mul_le_mul_of_nonneg_left (by linarith only [hl]) (by positivity)
  refine (mul_le_mul hm hr (by positivity) (by positivity)).trans ?_
  rw [← rpow_add hx', ← rpow_add hx']
  exact rpow_le_rpow_of_exponent_le hx (by linarith only [hsmall])

/-- The threshold is independent of the box, shift, interval endpoints and prime partition. -/
theorem higher_prime_powers_eventually (κ : Type*) [Fintype κ] {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ X : ℕ in atTop, ∀ (s : ℤ) (Ω : Finset (κ → ℕ)),
      (∀ x ∈ Ω, (∏ i, x i) ∈ Ioc 0 X) → (∀ x ∈ Ω, shiftedValue s x ∈ Ioc 0 X) →
      (∑ x ∈ Ω, |Λ (shiftedValue s x) - primeLog (shiftedValue s x)|) ≤
        (X : ℝ) ^ ((1:ℝ)/2 + ε) := by
  obtain ⟨t, ht⟩ := multiplicity_saving (Fintype.card κ) hε
  filter_upwards [ht, eventually_gt_atTop 0] with X h hX
  intro s Ω hn hy
  exact (higher_prime_powers Ω t hX hn hy).trans h

end BeyondBox.LocalTitchmarsh
