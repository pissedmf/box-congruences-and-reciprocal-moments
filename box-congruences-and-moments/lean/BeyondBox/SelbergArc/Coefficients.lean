module

public import BeyondBox.SelbergArc.Harmonics
public import BeyondBox.Vendor.Interval
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Coefficients and exact expansions of the two interval approximants
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SelbergArc

open Pairs Pairs.Size Pairs.Variance MeasureTheory
open Cslib.ForMathlib.Analysis.BeurlingSelbergVaaler

open Real

/-- Weight of the sawtooth difference. -/
def sawWeight (M h : ℕ) : ℝ :=
  vaalerJHat ((h:ℝ)/(M+1)) / (π*h)

/-- Weight of the sum of the two endpoint kernels. -/
def endWeight (M h : ℕ) : ℝ := 1 / ((M:ℝ)+1) * (1 - (h:ℝ)/(M+1))

/-- The coefficient of the real mode of order `h`, for the upper (`σ=1`) or
lower (`σ=-1`) polynomial. Its zero frequency is handled separately. -/
def coeff (M : ℕ) (σ u p : ℝ) (h : ℕ) : ℂ :=
  (-Complex.I * (sawWeight M h : ℂ)) * (e (-(h*u)) - e (-(h*(u+p)))) +
    ((σ * endWeight M h : ℝ) : ℂ) * (e (-(h*u)) + e (-(h*(u+p))))

theorem chord (h u p : ℝ) :
    ‖e (-(h*u)) - e (-(h*(u+p)))‖ = 2 * |sin (π*h*p)| := by
  have he : e (-(h*u)) = e (-(h*(u+p))) * e (h*p) := by
    rw [← e_add, show -(h*(u+p)) + h*p = -(h*u) by ring]
  rw [he, ← mul_sub_one, norm_mul, norm_e, one_mul, e, Real.fourierChar_apply,
    mul_comm (↑(2*π*(h*p)) : ℂ), Complex.norm_exp_I_mul_ofReal_sub_one, Real.norm_eq_abs,
    abs_mul, abs_of_pos two_pos, show 2*π*(h*p)/2 = π*h*p by ring]

theorem saw_le (M : ℕ) {h : ℕ} (hh : 0 < h) {p : ℝ} (hp : 0 ≤ p) :
    sawWeight M h * |sin (π*h*p)| ≤ min p (1/(h:ℝ)) := by
  have hd : 0 < π * (h:ℝ) := by positivity
  have hv : sawWeight M h ≤ 1 / (π*h) :=
    div_le_div_of_nonneg_right (vaalerJHat_le_one _) hd.le
  refine (mul_le_mul_of_nonneg_right hv (abs_nonneg _)).trans (le_min ?_ ?_)
  · have hs : |sin (π*h*p)| ≤ π*h*p :=
      Real.abs_sin_le_abs.trans_eq (abs_of_nonneg (by positivity))
    exact (mul_le_mul_of_nonneg_left hs (by positivity : 0 ≤ 1/(π*h))).trans_eq
      (by rw [one_div, inv_mul_cancel_left₀ hd.ne'])
  exact (mul_le_of_le_one_right (by positivity) (Real.abs_sin_le_one _)).trans
    (one_div_le_one_div_of_le (by positivity) (le_mul_of_one_le_left
      (by positivity) (one_le_two.trans Real.two_le_pi)))

theorem endWeight_bounds {M h : ℕ} (hh : h ∈ segmentN M) :
    0 ≤ endWeight M h ∧ endWeight M h ≤ 1/((M:ℝ)+1) := by
  have he : (h:ℝ) ≤ M := by exact_mod_cast (seg.mp hh).2
  have hu : (h:ℝ)/(M+1) ≤ 1 :=
    (div_le_one (by positivity)).mpr (by linarith)
  unfold endWeight
  exact ⟨mul_nonneg (by positivity) (sub_nonneg.mpr hu),
    mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))⟩

theorem norm_coeff_le {M h : ℕ} (hh : h ∈ segmentN M) {σ : ℝ} (hs : |σ| = 1)
    (u : ℝ) {p : ℝ} (hp : 0 ≤ p) :
    ‖coeff M σ u p h‖ ≤ 2 * (min p (1/(h:ℝ)) + 1/((M:ℝ)+1)) := by
  have hsaw : 0 ≤ sawWeight M h := div_nonneg (vaalerJHat_nonneg _) (by positivity)
  have hend := endWeight_bounds hh
  unfold coeff
  refine (norm_add_le _ _).trans ?_
  rw [norm_mul, norm_mul, norm_neg, Complex.norm_I, one_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_nonneg hsaw, chord, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_mul, hs, one_mul, abs_of_nonneg hend.1, mul_add 2 (min p (1/(h:ℝ))) _]
  refine add_le_add ?_ ?_
  · rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (saw_le M (seg.mp hh).1 hp) two_pos.le
  rw [mul_comm 2]
  exact mul_le_mul hend.2 ((norm_add_le _ _).trans_eq (by rw [norm_e, norm_e, one_add_one_eq_two]))
    (norm_nonneg _) (by positivity)

theorem norm_coeff_short {M h : ℕ} (hh : h ∈ segmentN M) {σ : ℝ} (hs : |σ| = 1)
    (u : ℝ) {p : ℝ} (hp : 1/(M:ℝ) ≤ p) :
    ‖coeff M σ u p h‖ ≤ 4 * min p (1/(h:ℝ)) := by
  obtain ⟨h₀, h₁⟩ := seg.mp hh
  have hm : 0 < M := h₀.trans_le h₁
  have he : 1 / ((M:ℝ)+1) ≤ min p (1/(h:ℝ)) := by
    refine (one_div_le_one_div_of_le (by positivity : 0 < (M:ℝ))
      (le_add_of_nonneg_right zero_le_one)).trans (le_min hp ?_)
    exact one_div_le_one_div_of_le (by positivity) (by exact_mod_cast h₁)
  exact (norm_coeff_le hh hs u ((by positivity : 0 ≤ 1/(M:ℝ)).trans hp)).trans (by linarith)

theorem shift_character (h x u : ℝ) :
    e (-(h*u)) * e (h*x) = e (h*(x-u)) := by
  rw [← e_add, show -(h*u)+h*x = h*(x-u) by ring]

theorem e_re (h x : ℝ) : (e (h*x)).re = cos (2*π*h*x) := by
  rw [e, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_re, ← mul_assoc]

theorem e_im (h x : ℝ) : (e (h*x)).im = sin (2*π*h*x) := by
  rw [e, Real.fourierChar_apply, Complex.exp_ofReal_mul_I_im, ← mul_assoc]

theorem tone_coeff (M h : ℕ) (σ u p x : ℝ) :
    tone h (coeff M σ u p h) x =
      sawWeight M h * (sin (2*π*h*(x-u)) - sin (2*π*h*(x-(u+p)))) +
      σ * endWeight M h * (cos (2*π*h*(x-u)) + cos (2*π*h*(x-(u+p)))) := by
  rw [tone, coeff, add_mul, mul_assoc, sub_mul, mul_assoc _ (_+_) (e _), add_mul,
    shift_character, shift_character]
  simp only [Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.add_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re, Complex.neg_im,
    Complex.I_re, Complex.I_im, e_re, e_im]
  ring

def approximant (M : ℕ) (σ u p x : ℝ) :=
  σ / ((M:ℝ)+1) + ∑ h ∈ segmentN M, tone h (coeff M σ u p h) x

private theorem sum_fin_segment (M : ℕ) (f : ℕ → ℝ) :
    ∑ k : Fin M, f (k.val + 1) = ∑ h ∈ segmentN M, f h := by
  rw [Fin.sum_univ_eq_sum_range (fun k => f (k+1)), show segmentN M = Ico 1 (M+1) from rfl,
    sum_Ico_eq_sum_range, Nat.add_sub_cancel]
  exact sum_congr rfl (fun k _ => congrArg f (Nat.add_comm k 1))

private theorem saw_expansion (M : ℕ) (x : ℝ) :
    (vaalerSawtoothPoly M).eval x =
      -∑ h ∈ segmentN M, sawWeight M h * sin (2*π*h*x) := by
  rw [vaalerSawtoothPoly_eval, ← sum_fin_segment]
  simp only [sawWeight, Nat.cast_add, Nat.cast_one]

private theorem fejer_expansion (M : ℕ) (x : ℝ) :
    periodicFejerKernel M x =
      1 + 2 * ∑ h ∈ segmentN M, (1 - (h:ℝ)/(M+1)) * cos (2*π*h*x) := by
  rw [periodicFejerKernel_eq_sum_cos, ← sum_fin_segment]
  simp only [Nat.cast_add, Nat.cast_one]

theorem approx_expansion (M : ℕ) (σ u p x : ℝ) :
    approximant M σ u p x = (vaalerSawtoothPoly M).eval (x-(u+p)) -
      (vaalerSawtoothPoly M).eval (x-u) +
      σ / (2*(M:ℝ)+2) * (periodicFejerKernel M (x-u) + periodicFejerKernel M (x-(u+p))) := by
  have ht (h : ℕ) : σ * endWeight M h *
        (cos (2*π*h*(x-u)) + cos (2*π*h*(x-(u+p)))) =
      σ / ((M:ℝ)+1) * ((1 - (h:ℝ)/(M+1)) * cos (2*π*h*(x-u)) +
        (1 - (h:ℝ)/(M+1)) * cos (2*π*h*(x-(u+p)))) := by
    unfold endWeight
    ring
  simp only [approximant, tone_coeff, ht]
  simp only [sum_add_distrib, mul_sub, sum_sub_distrib,
    ← mul_sum, saw_expansion, fejer_expansion]
  rw [show σ / (2*(M:ℝ)+2) = (σ / (M+1))/2 by field_simp]
  ring

theorem approx_upper (M : ℕ) (u p x : ℝ) :
    (intervalMajorant M u (u+p)).eval x - p = approximant M 1 u p x := by
  rw [approx_expansion, intervalMajorant_eval, sawtoothMajorant_eval,
    sawtoothMajorant_eval, ← neg_sub x u, vaalerSawtoothPoly_neg, periodicFejerKernel_neg]
  ring

theorem approx_lower (M : ℕ) (u p x : ℝ) :
    (intervalMinorant M u (u+p)).eval x - p = approximant M (-1) u p x := by
  rw [approx_expansion, intervalMinorant_eval, sawtoothMajorant_eval,
    sawtoothMajorant_eval, ← neg_sub x (u+p), vaalerSawtoothPoly_neg, periodicFejerKernel_neg]
  ring

end BeyondBox.SelbergArc
