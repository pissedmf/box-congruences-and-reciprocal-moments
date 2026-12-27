module

public import BeyondBox.SelbergArc.Base
public import Mathlib.Analysis.Complex.Circle

/-!
# Real Fourier modes and orthogonality on the unit interval
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SelbergArc

open Pairs Pairs.Size Pairs.Variance MeasureTheory
open scoped ComplexConjugate

def e (x : ℝ) : ℂ := Real.fourierChar x

@[simp] theorem norm_e (x : ℝ) : ‖e x‖ = 1 := Circle.norm_coe _

theorem e_add (a b : ℝ) : e (a+b) = e a * e b := by
  rw [e, e, e, AddChar.map_add_eq_mul, Circle.coe_mul]

theorem e_neg (a : ℝ) : e (-a) = conj (e a) := by
  rw [e, e, AddChar.map_neg_eq_inv, Circle.coe_inv_eq_conj]

theorem e_sub (a b : ℝ) : e (a-b) = e a * conj (e b) := by
  rw [sub_eq_add_neg, e_add, e_neg]

@[simp] theorem e_nat (n : ℕ) : e n = 1 := by
  rw [e, Real.fourierChar_apply,
    show (↑(2 * Real.pi * (n:ℝ)) : ℂ) * Complex.I = n * (2 * Real.pi * Complex.I) by
      push_cast; ring, Complex.exp_natCast_mul, Complex.exp_two_pi_mul_I, one_pow]

@[simp] theorem e_zero : e 0 = 1 := by simpa using e_nat 0

theorem e_half : e (1/2) = -1 := by
  rw [e, Real.fourierChar_apply, show 2 * Real.pi * (1/2) = Real.pi by ring,
    Complex.exp_pi_mul_I]

theorem continuous_e : Continuous e :=
  continuous_subtypeVal.comp Real.continuous_fourierChar

/-- Real Fourier mode, with phase absorbed in the complex coefficient. -/
def tone (a : ℝ) (z : ℂ) (y : ℝ) : ℝ := (z * e (a*y)).re

theorem abs_tone_le (a : ℝ) (z : ℂ) (y : ℝ) : |tone a z y| ≤ ‖z‖ := by
  simpa only [norm_mul, norm_e, mul_one, tone] using Complex.abs_re_le_norm (z * e (a*y))

theorem good_tone (a : ℝ) (z : ℂ) : Good (tone a z) :=
  ⟨(Complex.continuous_re.comp (continuous_const.mul
    (continuous_e.comp (continuous_const.mul continuous_id)))).measurable,
    ‖z‖, abs_tone_le a z⟩

theorem avg_tone {a : ℝ} (ha : a ≠ 0) (hper : e a = 1) (z : ℂ) : avg (tone a z) = 0 := by
  have hp : Function.Periodic (tone a z) 1 := fun x => by
    rw [tone, tone, mul_add, mul_one, e_add, hper, mul_one]
  have h := avg_shift hp ((1/2)/a)
  have he (x : ℝ) : tone a z (x + (1/2)/a) = -tone a z x := by
    rw [tone, tone, mul_add, mul_div_cancel₀ _ ha, e_add, e_half]
    simp
  simp_rw [he] at h
  unfold avg at h ⊢
  rw [integral_neg] at h
  linarith

theorem tone_product (a b : ℝ) (z w : ℂ) (y : ℝ) :
    tone a z y * tone b w y =
      (1/2) * (tone (a+b) (z*w) y + tone (a-b) (z*conj w) y) := by
  have h (r t : ℂ) : r.re*t.re = (1/2) * ((r*t).re + (r*conj t).re) := by
    simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  simp only [tone, add_mul, sub_mul, e_add, e_sub]
  rw [h, map_mul, mul_mul_mul_comm z _ w, mul_mul_mul_comm z _ (conj w)]

theorem good_add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) :
    Good (fun y => f y + g y) := by
  obtain ⟨hf, a, ha⟩ := hf
  obtain ⟨hg, b, hb⟩ := hg
  exact ⟨hf.add hg, a+b, fun y => (abs_add_le _ _).trans (add_le_add (ha y) (hb y))⟩

theorem avg_add {f g : ℝ → ℝ} (hf : Good f) (hg : Good g) :
    avg (fun y => f y + g y) = avg f + avg g := integral_add hf.int hg.int

theorem avg_tone_product {h k : ℕ} (hh : 0 < h) (hk : 0 < k) (z w : ℂ) :
    avg (fun y => tone (-h) z y * tone (-k) w y) =
      if h = k then (1/2) * (z*conj w).re else 0 := by
  simp_rw [tone_product]
  rw [avg_mul, avg_add (good_tone ..) (good_tone ..),
    avg_tone (show -(h:ℝ) + -(k:ℝ) ≠ 0 by exact ne_of_lt (by
      have : 0 < (h:ℝ) := by exact_mod_cast hh
      have : 0 < (k:ℝ) := by exact_mod_cast hk
      linarith)) (by simp [e_add, e_neg]), zero_add]
  split_ifs with he
  · subst k
    rw [sub_self, show tone 0 (z * conj w) = fun _ => (z*conj w).re by
      ext x; simp [tone], avg_const]
  rw [avg_tone (show -(h:ℝ) - -(k:ℝ) ≠ 0 by
    rw [Ne, sub_eq_zero, neg_inj, Nat.cast_inj]
    exact he)
    (by rw [e_sub]; simp [e_neg]), mul_zero]

end BeyondBox.SelbergArc
