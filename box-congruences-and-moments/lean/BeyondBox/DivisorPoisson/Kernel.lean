module

public import BeyondBox.DivisorPoisson.Phase
public import BeyondBox.DivisorProfile.Bands
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Pointwise oscillation and off-support decay of the dyadic band
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open DivisorProfile MeasureTheory

theorem bandSet_eq_sdiff (k : ℕ) : bandSet k = lowSet (k+1) \ lowSet k := by
  ext t
  simp [bandSet, mem_lowSet, and_comm]

theorem lowSet_mono (k : ℕ) : lowSet k ⊆ lowSet (k+1) := by
  intro t ht
  exact (mem_lowSet _).mpr (((mem_lowSet _).mp ht).trans
    (pow_le_pow_right₀ (by norm_num) k.le_succ))

theorem norm_cut_one (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ‖cut k (fun _ => 1) x‖ ≤ 2 / |x| := by
  let c := (2 * (Real.pi : ℂ) * Complex.I * (x : ℂ))
  have hc : c ≠ 0 := by
    unfold c
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne')) Complex.I_ne_zero)
      (Complex.ofReal_ne_zero.mpr hx)
  have he (t : ℝ) : phase (t*x) = Complex.exp (c * t) := by
    unfold phase c
    push_cast
    ring_nf
  have hnorm : |x| ≤ ‖c‖ := by
    simp only [c, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos Real.pi_pos, Complex.norm_I, mul_one]
    exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])
  have ha : -(2:ℝ)^k ≤ 2^k := neg_le_self (by positivity)
  simp only [cut, lowSet, one_mul, he]
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le ha,
    integral_exp_mul_complex hc, norm_div, ← he, ← he]
  apply div_le_div₀ (by norm_num) _ (abs_pos.mpr hx) hnorm
  exact (norm_sub_le _ _).trans (by simp only [norm_phase]; norm_num)

theorem norm_band_one (k : ℕ) {x : ℝ} (hx : x ≠ 0) :
    ‖band k (fun _ => 1) x‖ ≤ 4 / |x| := by
  have hi : IntegrableOn (fun t => (1:ℂ) * phase (t*x)) (lowSet (k+1)) :=
    (show Continuous (fun t : ℝ => (1:ℂ) * phase (t*x)) by fun_prop).integrableOn_Icc
  rw [band, bandSet_eq_sdiff,
    setIntegral_sdiff (show MeasurableSet (lowSet k) from measurableSet_Icc) hi (lowSet_mono k)]
  exact (norm_sub_le _ _).trans ((add_le_add (norm_cut_one (k+1) hx)
    (norm_cut_one k hx)).trans (by rw [← add_div]; norm_num))

theorem norm_band_move (k : ℕ) {F : ℝ → ℂ} (h : Continuous F)
    (h1 : ∀ t, ‖F t‖ ≤ 1) (x y : ℝ) :
    ‖band k F x - band k F y‖ ≤ 16 * Real.pi * (2 ^ k : ℝ)^2 * |x-y| := by
  have he (z : ℝ) : band k F z = band k (fun t => F t * phase (t*z)) 0 := by
    simp [band, phase]
  rw [he x, he y]
  have hh (t : ℝ) (ht : |t| ≤ 2 ^ (k+1)) :
      ‖F t * phase (t*x) - F t * phase (t*y)‖ ≤ 2 * Real.pi * (2^(k+1) * |x-y|) := by
    rw [← mul_sub, norm_mul]
    refine (mul_le_of_le_one_left (norm_nonneg _) (h1 t)).trans
      ((norm_phase_sub_le _ _).trans ?_)
    rw [← mul_sub, abs_mul]
    gcongr
  exact (norm_band_sub_le k (by fun_prop) (by fun_prop) hh 0).trans
    (by rw [pow_succ]; exact le_of_eq (by ring))

end BeyondBox.DivisorPoisson
