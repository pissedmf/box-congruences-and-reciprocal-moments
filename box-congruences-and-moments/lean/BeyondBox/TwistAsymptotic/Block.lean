module

public import BeyondBox.TwistAsymptotic.Late
public import Mathlib.Algebra.BigOperators.Group.Finset.Sigma

/-!
# A positive fraction survives in each block
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistAsymptotic

/-- Data for a single pair of dyadic scales H,J. The logarithmic
exponent n is one less than the number of cubic factors. The fixed
positive μ may be decreased to cover all lower-bound constants. -/
structure Block (T Ω ι κ : Type*) (X μ : ℝ) (n : ℕ) where
  t : ℝ
  J : ℝ
  W : ℝ
  R : ℝ
  R₂ : ℝ
  D : ℝ
  C : ℝ
  scales : Scales t W R R₂
  cost : 0 ≤ C
  start : 4 * C ≤ t
  large : 24 ≤ μ ^ 2 * t ^ 4
  proportional : μ ^ 2 * X ≤ D
  denominator : W ^ 2 * J = t ^ 1000
  modulus : R ^ 2 * D = (t ^ 1000) ^ 3 * J
  choices : Moduli T (μ * J * R * Real.log X ^ n)
  count : T → RegularCensus Ω ι t W C
  expectation : ∀ z ∈ choices.selected, μ * t ^ 1000 * W / R ^ 2 ≤ (count z).T
  late : LateLoss (Σ _z : T, Ω) κ t W R R₂

namespace Block

variable {T Ω ι κ : Type*} {X μ : ℝ} {n : ℕ} (b : Block T Ω ι κ X μ n)

def regular : Finset (Σ _z : T, Ω) :=
  b.choices.selected.sigma (fun z => (b.count z).survives)

def productive : Finset (Σ _z : T, Ω) :=
  letI : DecidableEq (Σ _z : T, Ω) := fun a c => Classical.propDecidable (a = c)
  b.regular \ b.late.rejected

theorem scale (hx : 0 < X) (hμ : 0 < μ) :
    μ * Real.sqrt X ≤ target b.t b.W b.R ∧
      b.J * b.W * b.t ^ 1000 / b.R = target b.t b.W b.R := by
  have hD := lt_of_lt_of_le (show 0 < μ ^ 2 * X by positivity) b.proportional
  have ht := one_pos.trans_le b.scales.start
  have hr := (pow_pos ht 500).trans_le b.scales.r
  obtain ⟨he₁, he₂⟩ := block_scale hD b.scales.w hr b.denominator b.modulus
  change target b.t b.W b.R = Real.sqrt b.D at he₂
  rw [he₂]
  refine ⟨?_, he₁⟩
  have h := Real.sqrt_le_sqrt b.proportional
  rwa [Real.sqrt_mul (sq_nonneg μ), Real.sqrt_sq hμ.le] at h

theorem regular_mass (hx : 0 < X) (hμ : 0 < μ) :
    μ ^ 2 / 2 * target b.t b.W b.R * Real.log X ^ n ≤ (b.regular.card : ℝ) := by
  have ht := one_pos.trans_le b.scales.start
  have hr := (pow_pos ht 500).trans_le b.scales.r
  have hw := b.scales.w
  let T₀ := μ * b.t ^ 1000 * b.W / b.R ^ 2
  have ht₀ : 0 ≤ T₀ := by unfold T₀; positivity
  rw [regular, card_sigma, Nat.cast_sum]
  calc
    _ = (μ * b.J * b.R * Real.log X ^ n) * (T₀ / 2) := by
      rw [← (b.scale hx hμ).2]
      unfold T₀
      field_simp
    _ ≤ (b.choices.selected.card : ℝ) * (T₀ / 2) :=
      mul_le_mul_of_nonneg_right b.choices.mass (by positivity)
    _ = ∑ _z ∈ b.choices.selected, T₀ / 2 := by rw [sum_const, nsmul_eq_mul]
    _ ≤ _ := by
      apply sum_le_sum
      intro z hz
      refine le_trans ?_ ((b.count z).retained b.scales.start b.cost b.start hw.le)
      exact div_le_div_of_nonneg_right (b.expectation z hz) (by norm_num)

theorem mass (hx : 0 < X) (hμ : 0 < μ) (hl : 1 ≤ Real.log X) :
    μ ^ 3 / 4 * mainScale n X ≤ (b.productive.card : ℝ) := by
  have ht := one_pos.trans_le b.scales.start
  have hr := (pow_pos ht 500).trans_le b.scales.r
  have hw := b.scales.w
  have hs : 0 ≤ target b.t b.W b.R := by unfold target; positivity
  have hp : 1 ≤ Real.log X ^ n := one_le_pow₀ hl
  have hlate : (b.late.rejected.card : ℝ) ≤ μ ^ 2 / 4 * target b.t b.W b.R * Real.log X ^ n := by
    refine (b.late.total b.scales).trans ?_
    refine le_trans ?_ (le_mul_of_one_le_right (by positivity) hp)
    rw [mul_div_right_comm]
    have h : 6 / b.t ^ 4 ≤ μ ^ 2 / 4 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [b.large]
    exact mul_le_mul_of_nonneg_right h hs
  have hmain := b.regular_mass hx hμ
  rw [productive]
  refine le_trans ?_ (discard_le b.regular b.late.rejected)
  calc
    _ = μ ^ 2 / 4 * (μ * Real.sqrt X) * Real.log X ^ n := by unfold mainScale; ring
    _ ≤ μ ^ 2 / 4 * target b.t b.W b.R * Real.log X ^ n :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (b.scale hx hμ).1 (by positivity)) (one_pos.le.trans hp)
    _ ≤ (b.regular.card : ℝ) - b.late.rejected.card := by linarith

end Block
end BeyondBox.TwistAsymptotic
