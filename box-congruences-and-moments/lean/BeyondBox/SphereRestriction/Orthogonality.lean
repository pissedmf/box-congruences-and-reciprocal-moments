module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Algebra.Order.Chebyshev

/-!
# Orthogonality and frequency multiplicity on the unit interval
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open Real
open scoped ComplexConjugate

/-- The additive character of period one. -/
def wave (t : ℝ) : ℂ := Complex.exp ((t : ℂ) * (2 * π * Complex.I))

@[fun_prop]
lemma continuous_wave : Continuous wave := by
  unfold wave
  fun_prop

@[simp]
lemma norm_wave (t : ℝ) : ‖wave t‖ = 1 := by
  rw [wave, Complex.norm_exp]
  simp

lemma wave_add (s t : ℝ) : wave (s+t) = wave s * wave t := by
  simp [wave, add_mul, Complex.exp_add]

lemma wave_mul_conj (s t : ℝ) : wave s * conj (wave t) = wave (s-t) := by
  unfold wave
  rw [← Complex.exp_conj, ← Complex.exp_add]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I, map_ofNat, Complex.ofReal_sub]
  ring

lemma wave_orthogonal (k l : ℤ) :
    (∫ t : ℝ in 0..1, wave (k*t) * conj (wave (l*t))) = if k = l then 1 else 0 := by
  simp_rw [wave_mul_conj, ← sub_mul, ← Int.cast_sub]
  by_cases h : k = l
  · simp [h, wave]
  let z : ℂ := ((k-l : ℤ) : ℂ) * (2 * π * Complex.I)
  have hz : z ≠ 0 := by
    have hk : ((k-l : ℤ) : ℂ) ≠ 0 := by exact_mod_cast sub_ne_zero.mpr h
    unfold z
    exact mul_ne_zero hk (mul_ne_zero (by positivity) Complex.I_ne_zero)
  have hw (t : ℝ) : wave (((k-l : ℤ) : ℝ)*t) = Complex.exp (z * t) := by
    unfold z wave
    congr 1
    push_cast
    ring
  simp_rw [hw]
  rw [integral_exp_mul_complex hz, ite_eq_right h]
  have he : Complex.exp z = 1 := Complex.exp_int_mul_two_pi_mul_I (k-l)
  simp [he]

private lemma cross (k l : ℤ) (a b : ℂ) :
    (∫ t : ℝ in 0..1, (a * wave (k*t)) * conj (b * wave (l*t))) =
      if k = l then a * conj b else 0 := by
  have he (t : ℝ) : (a * wave (k*t)) * conj (b * wave (l*t)) =
      (a * conj b) * (wave (k*t) * conj (wave (l*t))) := by rw [map_mul]; ring
  simp_rw [he]
  rw [intervalIntegral.integral_const_mul, wave_orthogonal]
  split <;> simp

/-- Parseval for an arbitrary finite set of integer frequencies. -/
theorem unit_parseval (S : Finset ℤ) (z : ℤ → ℂ) :
    (∫ t : ℝ in 0..1, ‖∑ k ∈ S, z k * wave (k*t)‖ ^ 2) = ∑ k ∈ S, ‖z k‖ ^ 2 := by
  apply Complex.ofReal_inj.mp
  rw [← intervalIntegral.integral_ofReal, Complex.ofReal_sum]
  simp_rw [Complex.sq_norm, ← Complex.mul_conj, map_sum, Finset.sum_mul, Finset.mul_sum]
  rw [intervalIntegral.integral_finsetSum]
  · refine sum_congr rfl fun k hk => ?_
    rw [intervalIntegral.integral_finsetSum]
    · simp_rw [cross]
      simp [hk]
    · intro l _
      exact Continuous.intervalIntegrable (by fun_prop) _ _
  · intro k _
    exact Continuous.intervalIntegrable (by fun_prop) _ _

variable {ι : Type*}

/-- A Fourier polynomial with repeated frequencies. -/
def series (A : Finset ι) (k : ι → ℤ) (z : ι → ℂ) (t : ℝ) : ℂ :=
  ∑ i ∈ A, z i * wave (k i * t)

/-- Arbitrary frequency multiplicities cost at most their maximum in squared norm. -/
theorem series_energy (A : Finset ι) (k : ι → ℤ) (z : ι → ℂ) {B : ℝ}
    (hB : ∀ j : ℤ, ((A.filter (fun i => k i = j)).card : ℝ) ≤ B) :
    (∫ t : ℝ in 0..1, ‖series A k z t‖ ^ 2) ≤ B * ∑ i ∈ A, ‖z i‖ ^ 2 := by
  let W (j : ℤ) := A.filter (fun i => k i = j)
  let w (j : ℤ) := ∑ i ∈ W j, z i
  have hm : ∀ i ∈ A, k i ∈ A.image k := fun i hi => mem_image_of_mem k hi
  have he (t : ℝ) : series A k z t = ∑ j ∈ A.image k, w j * wave (j*t) := by
    unfold series
    rw [← sum_fiberwise_of_maps_to hm]
    refine sum_congr rfl fun j _ => ?_
    unfold w W
    rw [Finset.sum_mul]
    exact sum_congr rfl fun i hi => by rw [(mem_filter.mp hi).2]
  simp_rw [he]
  rw [unit_parseval, ← sum_fiberwise_of_maps_to hm (fun i => ‖z i‖ ^ 2), Finset.mul_sum]
  refine sum_le_sum fun j _ => ?_
  calc
    ‖w j‖ ^ 2 ≤ (∑ i ∈ W j, ‖z i‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) _
    _ ≤ ((W j).card : ℝ) * ∑ i ∈ W j, ‖z i‖ ^ 2 := sq_sum_le_card_mul_sum_sq
    _ ≤ B * ∑ i ∈ W j, ‖z i‖ ^ 2 := mul_le_mul_of_nonneg_right (hB j) (by positivity)

end BeyondBox.SphereRestriction
