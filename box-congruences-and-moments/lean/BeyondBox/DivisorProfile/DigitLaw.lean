module

public import BeyondBox.DivisorProfile.Law
public import BeyondBox.DivisorPoisson.Divisors
public import BeyondBox.DivisorPoisson.Phase
public import Mathlib.Probability.ProductMeasure
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Constructions.Polish.Basic
public import BeyondBox.DivisorProfile.Sorted

/-!
# Independent digits and their infinite weighted sum
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

section

open DivisorPoisson

def oneDigit (r : ℕ) : Measure (Fin (r+1)) :=
  (↑(r+1:ℕ) : ENNReal)⁻¹ • Measure.count

instance oneDigit_prob (r : ℕ) : IsProbabilityMeasure (oneDigit r) := by
  constructor
  rw [oneDigit, smul_apply, smul_eq_mul]
  rw [← coe_univ, Measure.count_apply_finset, card_univ, Fintype.card_fin]
  exact ENNReal.inv_mul_cancel (by positivity) (by finiteness)

def digits (r : ℕ) : Measure (ℕ → Fin (r+1)) :=
  Measure.infinitePi (fun _ : ℕ => oneDigit r)

instance digits_prob (r : ℕ) : IsProbabilityMeasure (digits r) := by
  unfold digits
  infer_instance

def series (r : ℕ) (V : ℕ → ℝ) (ξ : ℕ → Fin (r+1)) : ℝ :=
  ∑' i : ℕ, digit r (ξ i) * V i

def digitPrefix (r : ℕ) (W : ℕ → ℝ) (k : ℕ) (ξ : ℕ → Fin (r+1)) : ℝ :=
  ∑ i ∈ range k, digit r (ξ i) * W i

def digitLaw (r : ℕ) (V : ℕ → ℝ) := (digits r).map (series r V)

@[fun_prop] theorem measurable_digitPrefix (r : ℕ) (W : ℕ → ℝ) (k : ℕ) :
    Measurable (digitPrefix r W k) := by
  have hd : Measurable (digit r) := measurable_of_finite _
  exact Finset.measurable_fun_sum _ fun i _ =>
    (hd.comp (measurable_pi_apply i)).mul_const _

@[fun_prop] theorem measurable_series (r : ℕ) (V : ℕ → ℝ) : Measurable (series r V) := by
  have hd : Measurable (digit r) := measurable_of_finite _
  exact Measurable.tsum fun i => (hd.comp (measurable_pi_apply i)).mul_const _

instance digitLaw_prob (r : ℕ) (V : ℕ → ℝ) : IsProbabilityMeasure (digitLaw r V) :=
  (Measure.isProbabilityMeasure_map_iff (measurable_series r V).aemeasurable).mpr inferInstance

theorem transform_digitLaw (r : ℕ) (V : ℕ → ℝ) (t : ℝ) :
    transform (digitLaw r V) t = ∫ ξ, phase (-t * series r V ξ) ∂digits r := by
  rw [transform, digitLaw, integral_map (measurable_series _ _).aemeasurable]
  exact (show Continuous fun x => phase (-t*x) by fun_prop).aestronglyMeasurable

theorem oneDigit_integral (r : ℕ) (f : Fin (r+1) → ℂ) :
    ∫ i, f i ∂oneDigit r = (↑(r+1:ℕ) : ℂ)⁻¹ * ∑ i, f i := by
  rw [oneDigit, integral_smul_measure, integral_count, Complex.real_smul, ENNReal.toReal_inv,
    ENNReal.toReal_natCast, Complex.ofReal_inv, Complex.ofReal_natCast]

theorem prefix_integral (r : ℕ) (W : ℕ → ℝ) (k : ℕ) (t : ℝ) :
    (∫ ξ, phase (-t * digitPrefix r W k ξ) ∂digits r) =
      ∏ i ∈ range k, letter r (W i) t := by
  let f (j : ↥(range k)) (v : Fin (r+1)) := phase (-t * (digit r v * W j))
  let F (z : ↥(range k) → Fin (r+1)) := ∏ j, f j (z j)
  have hf : AEStronglyMeasurable F (Measure.pi fun _ => oneDigit r) :=
    (measurable_of_finite _).aestronglyMeasurable
  calc
    _ = ∫ ξ, F ((range k).restrict ξ) ∂digits r := by
      apply integral_congr_ae
      filter_upwards with ξ
      rw [digitPrefix, mul_sum, phase_sum]
      exact (prod_attach (range k) (fun j => phase (-t * (digit r (ξ j) * W j)))).symm
    _ = ∫ z, F z ∂Measure.pi (fun _ => oneDigit r) :=
      integral_restrict_infinitePi (fun _ : ℕ => oneDigit r) hf
    _ = ∏ j, ∫ i, f j i ∂oneDigit r := integral_fintype_prod_eq_prod f
    _ = _ := by
      simp_rw [oneDigit_integral]
      exact prod_attach (range k) (fun j => letter r (W j) t)

end

/-! ## Digit coupling and the deterministic prefix error -/

section

open DivisorPoisson

variable {V W : ℕ → ℝ}

theorem series_summable (r : ℕ) (hv : ∀ i, 0 ≤ V i) (hs : HasSum V 1)
    (ξ : ℕ → Fin (r+1)) : Summable (fun i => digit r (ξ i) * V i) := by
  refine (hs.summable.mul_left ((r:ℝ)/2)).of_norm_bounded ?_
  intro i
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hv _)]
  exact mul_le_mul_of_nonneg_right (abs_digit _ _) (hv _)

theorem digitPrefix_bound (r : ℕ) (W : ℕ → ℝ) (s : Finset ℕ) (ξ : ℕ → Fin (r+1)) :
    |∑ i ∈ s, digit r (ξ i) * W i| ≤ r/2 * ∑ i ∈ s, |W i| := by
  rw [mul_sum]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_right (abs_digit _ _) (abs_nonneg _)

theorem digitPrefix_error (r : ℕ) (hv : ∀ i, 0 ≤ V i) (hs : HasSum V 1)
    (k : ℕ) (ξ : ℕ → Fin (r+1)) :
    |series r V ξ - digitPrefix r V k ξ| ≤
      r / 2 * (1 - ∑ i ∈ range k, V i) := by
  have hl : Tendsto (fun m => digitPrefix r V m ξ) atTop (𝓝 (series r V ξ)) :=
    (series_summable r hv hs ξ).hasSum.tendsto_sum_nat
  apply le_of_tendsto (hl.sub_const _).abs
  filter_upwards [eventually_ge_atTop k] with m hm
  unfold digitPrefix
  rw [← sum_Ico_eq_sub _ hm]
  refine (digitPrefix_bound r _ _ ξ).trans ?_
  simp_rw [abs_of_nonneg (hv _)]
  rw [sum_Ico_eq_sub _ hm]
  have h : (∑ i ∈ range m, V i) ≤ 1 := by
    rw [← hs.tsum_eq]
    exact hs.summable.sum_le_tsum _ (fun _ _ => hv _)
  gcongr

theorem series_support (r : ℕ) (hv : ∀ i, 0 ≤ V i) (hs : HasSum V 1)
    (ξ : ℕ → Fin (r+1)) : |series r V ξ| ≤ r / 2 := by
  simpa [digitPrefix] using digitPrefix_error r hv hs 0 ξ

theorem digitLaw_support (r : ℕ) (hv : ∀ i, 0 ≤ V i) (hs : HasSum V 1) :
    ∀ᵐ x ∂digitLaw r V, |x| ≤ (r:ℝ) / 2 := by
  rw [digitLaw, ae_map_iff (measurable_series _ _).aemeasurable
    (measurableSet_le continuous_abs.measurable measurable_const)]
  exact Eventually.of_forall (series_support r hv hs)

theorem compare_series (r : ℕ) (hv : ∀ i, 0 ≤ V i) (hs : HasSum V 1)
    {k : ℕ} {e z : ℝ} (he : 1 - ∑ i ∈ range k, V i ≤ e) (hz : PrefixError W V z)
    (ξ : ℕ → Fin (r+1)) :
    |digitPrefix r W k ξ - series r V ξ| ≤ r / 2 * (z+e) := by
  have hd : |digitPrefix r W k ξ - digitPrefix r V k ξ| ≤ r / 2 * z := by
    unfold digitPrefix
    rw [← sum_sub_distrib]
    simp_rw [← mul_sub]
    exact (digitPrefix_bound r (fun i => W i - V i) _ ξ).trans
      (mul_le_mul_of_nonneg_left (hz k) (by positivity))
  have ht := (digitPrefix_error r hv hs k ξ).trans (mul_le_mul_of_nonneg_left he (by positivity))
  rw [abs_sub_comm] at ht
  rw [mul_add]
  exact (abs_sub_le _ (digitPrefix r V k ξ) _).trans (add_le_add hd ht)

theorem compare_letter_product (r : ℕ) (hv : ∀ i, 0 ≤ V i) (hs : HasSum V 1)
    {k : ℕ} {e z : ℝ} (he : 1 - ∑ i ∈ range k, V i ≤ e) (hz : PrefixError W V z)
    (t : ℝ) :
    ‖(∏ i ∈ range k, letter r (W i) t) - transform (digitLaw r V) t‖ ≤
      2 * Real.pi * (|t| * (r / 2 * (z+e))) := by
  have hi (Y : (ℕ → Fin (r+1)) → ℝ) (hY : Measurable Y) :
      Integrable (fun ξ => phase (-t * Y ξ)) (digits r) :=
    Integrable.of_bound (continuous_phase.measurable.comp (hY.const_mul _)).aestronglyMeasurable
      1 (Eventually.of_forall fun _ => (norm_phase _).le)
  rw [← prefix_integral, transform_digitLaw, ← integral_sub
    (hi _ (measurable_digitPrefix _ _ _)) (hi _ (measurable_series _ _))]
  refine (norm_integral_le_of_norm_le_const (C := 2 * Real.pi * (|t| * (r / 2 * (z+e))))
    ?_).trans (by rw [probReal_univ, mul_one])
  filter_upwards with ξ
  refine (norm_phase_sub_le _ _).trans ?_
  rw [← mul_sub, abs_mul, abs_neg]
  exact mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (compare_series r hv hs he hz ξ) (abs_nonneg t)) (by positivity)

end

end BeyondBox.DivisorProfile
