module

public import BeyondBox.DigitPath.Length
public import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The thirty-two-digit law and its exact Hausdorff exponent
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs.Endpoint.Examples
open scoped Classical

namespace BeyondBox.DigitPath


def law32 := lengthLaw (fun _ => 32) (fun _ => by norm_num)

def exponent32 : ℝ := 1 - Real.logb 2 (17/16)

theorem exponent32_lower : 0.91 < exponent32 := by
  have hh : Real.logb 2 (17/16) < 0.09 := by
    rw [Real.logb_lt_iff_lt_rpow (by norm_num) (by norm_num)]
    by_contra! hn
    have hu := pow_le_pow_left₀ (by positivity) hn 100
    rw [← Real.rpow_mul_natCast (by norm_num),
      show (0.09:ℝ) * ((100:ℕ):ℝ) = ((9:ℕ):ℝ) by norm_num,Real.rpow_natCast] at hu
    norm_num at hu
  unfold exponent32
  linarith

theorem exponent32_pos : 0 < exponent32 := by linarith [exponent32_lower]

theorem exponent32_upper : exponent32 ≤ 1 :=
  sub_le_self _ (Real.logb_nonneg (by norm_num) (by norm_num))

theorem density32 : law32.Density exponent32 6 := by
  have h : 0 ≤ Real.logb 2 (17/16) := Real.logb_nonneg (by norm_num) (by norm_num)
  have hu : Real.logb 2 (17/16) ≤ 1 := by
    have he := exponent32_pos
    unfold exponent32 at he
    linarith
  unfold exponent32 law32
  rw [show (6:ℝ) = 2*3^(0+1:ℕ) by norm_num]
  refine length_density h hu ?_
  intro n _
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by norm_num)]
  norm_num

theorem badly_approximable {f : ℕ → ℕ} (h : law32.Valid f) {d : ℕ} (hd : 0 < d)
    (b : ℤ) : 1 ≤ 132 * d * |(d:ℝ) * value f - b| := by
  have hh : 1 ≤ (d:ℝ) := by exact_mod_cast hd
  obtain ⟨n,hl,hu⟩ := h.first (X:=2*d) (by linarith)
  have hv := h.avoid hd b (n:=n+1) (by exact_mod_cast hu)
  have h₁ : ((rat f (n+1)).den:ℝ) ≤ 33 * (rat f n).den := by
    exact_mod_cast (show (rat f (n+1)).den ≤ 33*(rat f n).den from h.den_upper n)
  have h₂ : ((rat f (n+1)).den:ℝ) ≤ 66*d := by linarith
  exact hv.trans ((mul_le_mul_of_nonneg_left h₂ (by positivity)).trans (le_of_eq (by ring)))

end BeyondBox.DigitPath
