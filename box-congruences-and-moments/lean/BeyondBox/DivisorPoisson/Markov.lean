module

public import BeyondBox.DivisorPoisson.BandMoment

/-!
# From an even moment to a uniform probability bound
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open DivisorProfile MeasureTheory Filter

theorem norm_band_trivial (k : ℕ) {F : ℝ → ℂ} (h : ∀ t, ‖F t‖ ≤ 1) (x : ℝ) :
    ‖band k F x‖ ≤ 2 * 2^(k+1) := by
  have hfin : volume (lowSet (k+1)) < ⊤ := isCompact_Icc.measure_lt_top
  refine (norm_setIntegral_le_of_norm_le_const
    ((measure_mono (bandSet_sub k)).trans_lt hfin) (C := 1)
    (f := fun t => F t * phase (t*x)) ?_).trans ?_
  · intro t _
    rw [norm_mul, norm_phase, mul_one]
    exact h t
  · rw [one_mul]
    exact (measureReal_mono (bandSet_sub k) hfin.ne).trans (lowSet_volume _).le

variable {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsFiniteMeasure μ] {m k : ℕ} {f : Ω → ℝ → ℂ}

theorem one_point_error (hm : 0 < m) (h : ∀ ω t, ‖f ω t‖ ≤ 1)
    (hf : Measurable (Function.uncurry f))
    {x : ℝ} (hx : (∫ ω, ‖band k (f ω) x‖^m ∂μ) ≤ (((2:ℝ)^k)^12)⁻¹) :
    μ.real {ω | margin m^k < ‖band k (f ω) x‖} ≤ (((2:ℝ)^k)^11)⁻¹ := by
  have hb : Measurable (fun ω => band k (f ω) x) := by
    have ht : Measurable (fun p : Ω × ℝ => f p.1 p.2 * phase (p.2*x)) :=
      hf.mul (continuous_phase.measurable.comp (measurable_snd.mul measurable_const))
    exact ht.stronglyMeasurable.integral_prod_right'.measurable
  have hi : Integrable (fun ω => ‖band k (f ω) x‖ ^ m) μ := by
    refine Integrable.of_bound (hb.norm.pow_const m).aestronglyMeasurable
      ((2 * 2^(k+1))^m) (Eventually.of_forall ?_)
    intro ω
    rw [Real.norm_of_nonneg (by positivity)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_band_trivial k (h ω) _) _
  have hh := (mul_meas_ge_le_integral_of_nonneg (Eventually.of_forall fun _ =>
    pow_nonneg (norm_nonneg _) _) hi ((margin m ^ k)^m)).trans hx
  have hin : {ω | margin m^k < ‖band k (f ω) x‖} ⊆
      {ω | (margin m^k)^m ≤ ‖band k (f ω) x‖^m} := by
    exact fun _ hω => pow_le_pow_left₀ (pow_pos (margin_pos m) _).le (le_of_lt hω) _
  refine (measureReal_mono hin).trans ?_
  apply le_of_mul_le_mul_left _ (pow_pos (pow_pos (margin_pos m) k) m)
  exact hh.trans (by rw [margin_pow hm, ← mul_inv, ← pow_succ'])

def gridBad (m k : ℕ) (f : Ω → ℝ → ℂ) : Set Ω :=
  ⋃ i ∈ range (gridSize k), {ω | margin m ^ k < ‖band k (f ω) (grid k i)‖}

theorem grid_error (hm : 0 < m) (h : ∀ ω t, ‖f ω t‖ ≤ 1)
    (hf : Measurable (Function.uncurry f))
    (hx : ∀ x : ℝ, (∫ ω, ‖band k (f ω) x‖^m ∂μ) ≤ (((2:ℝ)^k)^12)⁻¹) :
    μ.real (gridBad m k f) ≤ 3 * (((2:ℝ)^k)^2)⁻¹ := by
  refine (measureReal_biUnion_finset_le _ _).trans ?_
  refine (sum_le_sum (fun i _ => one_point_error hm h hf (hx (grid k i)))).trans ?_
  rw [sum_const, nsmul_eq_mul, card_range]
  refine (mul_le_mul_of_nonneg_right (grid_card k) (by positivity)).trans ?_
  let R := (2:ℝ)^k
  have hR : 1 ≤ R := one_le_pow₀ (by norm_num)
  have hp : 0 < R := by positivity
  change 3 * R^4 * (R^11)⁻¹ ≤ 3 * (R^2)⁻¹
  field_simp
  exact one_le_pow₀ hR

end BeyondBox.DivisorPoisson
