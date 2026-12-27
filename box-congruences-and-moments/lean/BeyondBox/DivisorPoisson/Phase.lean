module

public import BeyondBox.DivisorProfile.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# A Lipschitz bound for the Fourier phase
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open DivisorProfile

theorem phase_mul_add (x y : ℝ) : phase (x+y) = phase x * phase y := by
  simp [phase, mul_add, Complex.exp_add]

theorem phase_real (x : ℝ) :
    phase x = Complex.exp (Complex.I * ((2 * Real.pi * x : ℝ) : ℂ)) := by
  unfold phase
  push_cast
  ring_nf

theorem norm_phase_sub_le (x y : ℝ) : ‖phase x - phase y‖ ≤ 2 * Real.pi * |x-y| := by
  have h : phase x - phase y = (phase (x-y) - 1) * phase y := by
    rw [sub_mul, one_mul, ← phase_mul_add, sub_add_cancel]
  have h' : ‖phase y‖ = 1 := by
    rw [phase_real, mul_comm, Complex.norm_exp_ofReal_mul_I]
  rw [h, norm_mul, h', mul_one, phase_real]
  simpa only [Real.norm_eq_abs, abs_mul, abs_of_pos Real.pi_pos, abs_of_pos (by norm_num : (0:ℝ) < 2)]
    using (Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi * (x-y)))

end BeyondBox.DivisorPoisson
