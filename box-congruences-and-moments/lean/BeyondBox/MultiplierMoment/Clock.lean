module

public import BeyondBox.MultiplierMoment.Spikes

/-!
# Real phases and distances of sampled frequencies from one
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MultiplierMoment


open BeyondBox.Pairs.Targets Real
open scoped ComplexConjugate

def phase (x : ℝ) : ℂ := Complex.exp (((2 * (π * x) : ℝ) : ℂ) * Complex.I)

theorem phase_add (x y : ℝ) : phase (x + y) = phase x * phase y := by
  unfold phase
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

@[simp] theorem phase_zero : phase 0 = 1 := by simp [phase]

@[simp] theorem phase_norm (x : ℝ) : ‖phase x‖ = 1 := by
  rw [phase, Complex.norm_exp_ofReal_mul_I]

theorem conj_phase (x : ℝ) : conj (phase x) = phase (-x) := by
  have h1 : phase x ≠ 0 := Complex.exp_ne_zero _
  apply mul_left_cancel₀ h1
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, phase_norm, ← phase_add, add_neg_cancel]
  simp

variable {U k : ℕ} [NeZero U]

theorem phase_char (k : ℕ) :
    phase ((k : ℝ) / U) = char (k : ZMod U) := by
  rw [phase, char, ZMod.stdAddChar_apply, ZMod.toCircle_natCast]
  push_cast
  ring_nf

theorem phase_product (k j : ℕ) :
    phase ((k : ℝ) * ((j : ℝ) / U)) = char ((k : ZMod U) * (j : ZMod U)) := by
  rw [← mul_div_assoc, ← Nat.cast_mul, phase_char, Nat.cast_mul]

theorem phase_chord (x : ℝ) :
    ‖phase x - 1‖ ^ 2 = 4 * Real.sin (π * x) ^ 2 := by
  rw [phase, Complex.sq_norm, Complex.normSq_apply, Complex.sub_re, Complex.sub_im,
    Complex.one_re, Complex.one_im, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hc : cos (2 * (π * x)) = 1 - 2 * sin (π * x)^2 := by
    nlinarith [Real.cos_two_mul (π * x), Real.sin_sq_add_cos_sq (π * x)]
  nlinarith [Real.sin_sq_add_cos_sq (2 * (π * x))]

private theorem half_chord {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ 1 / 2) :
    2 * x ≤ sin (π * x) := by
  have h1 : π * x ≤ π / 2 := by nlinarith [Real.pi_pos]
  convert Real.mul_le_sin (by positivity) h1 using 1
  field_simp

private theorem phase_near {x : ℝ} (hx : 0 ≤ x) (hl : x ≤ 1) :
    2 * min x (1 - x) ≤ ‖phase x - 1‖ := by
  have h1 : 2 * min x (1 - x) ≤ sin (π * x) := by
    rcases le_total x (1 - x) with h | h
    · rw [min_eq_left h]
      exact half_chord hx (by linarith)
    rw [min_eq_right h, ← Real.sin_pi_sub, show π - π * x = π * (1 - x) by ring]
    exact half_chord (by linarith) (by linarith)
  refine h1.trans ?_
  apply le_of_sq_le_sq _ (norm_nonneg _)
  rw [phase_chord]
  linarith [sq_nonneg (sin (π * x))]

theorem phase_far {x δ : ℝ} (hx : δ ≤ |x|) (hl : |x| ≤ 1 - δ) (hd : 0 < δ) :
    2 * δ ≤ ‖phase x - 1‖ := by
  have he : ‖phase |x| - 1‖ = ‖phase x - 1‖ := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, ← conj_phase, ← map_one (starRingEnd ℂ), ← map_sub,
      Complex.norm_conj, map_one]
  rw [← he]
  exact le_trans (mul_le_mul_of_nonneg_left (le_min hx (by linarith)) (by norm_num : (0 : ℝ) ≤ 2))
    (phase_near (abs_nonneg _) (by linarith))

theorem frequency_chord (hk : k ∈ Ico 1 U) :
    (short U k : ℝ) / U ≤ ‖char (k : ZMod U) - 1‖ := by
  have hU := NeZero.pos U
  have hp : 0 < (U : ℝ) := by positivity
  have h1 := mem_Ico.mp hk
  have h2 : (k : ℝ) < U := Nat.cast_lt.mpr h1.2
  rw [← phase_char]
  refine le_trans ?_ (phase_near (by positivity) ((div_le_one hp).mpr h2.le))
  have h3 : (short U k : ℝ) / U ≤ min ((k : ℝ) / U) (1 - k / (U : ℝ)) := by
    refine le_min (div_le_div_of_nonneg_right (Nat.cast_le.mpr (min_le_left _ _)) hp.le) ?_
    have h4 : (short U k : ℝ) ≤ (U : ℝ) - k := by
      rw [← Nat.cast_sub h1.2.le]
      exact Nat.cast_le.mpr (min_le_right _ _)
    exact (div_le_div_of_nonneg_right h4 hp.le).trans_eq (by rw [sub_div, div_self hp.ne'])
  linarith [show (0 : ℝ) ≤ (short U k : ℝ) / U by positivity]

end BeyondBox.MultiplierMoment
