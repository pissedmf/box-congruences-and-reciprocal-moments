module

public import BeyondBox.HyperCompletion.Progression

/-!
# Two-dimensional Parseval for the conductor expansion
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.HyperTranslate

open Pairs.Targets (char addition)
open HyperCompletion

variable {q : ℕ} [NeZero q]

def wave (b : ZMod q → ℂ) (x : ZMod q) : ℂ := ∑ r, b r * char (r*x)

theorem wave_parseval (b : ZMod q → ℂ) :
    (∑ x, ‖wave b x‖^2) = (q:ℝ) * ∑ r, ‖b r‖^2 :=
  BoxMoments.parseval b

def plane (b : ZMod q → ZMod q → ℂ) (x y : ZMod q) : ℂ :=
  ∑ r, ∑ s, b r s * char (r*x+s*y)

theorem plane_wave (b : ZMod q → ZMod q → ℂ) (x y : ZMod q) :
    plane b x y = wave (fun s => wave (fun r => b r s) x) y := by
  unfold plane wave
  rw [sum_comm]
  simp only [sum_mul, mul_assoc, addition]

theorem plane_parseval (b : ZMod q → ZMod q → ℂ) :
    (∑ x, ∑ y, ‖plane b x y‖^2) = (q:ℝ)^2 * ∑ r, ∑ s, ‖b r s‖^2 := by
  simp_rw [plane_wave, wave_parseval]
  rw [← mul_sum, sum_comm]
  simp_rw [wave_parseval]
  rw [← mul_sum, ← mul_assoc, ← sq, sum_comm]

end BeyondBox.HyperTranslate
