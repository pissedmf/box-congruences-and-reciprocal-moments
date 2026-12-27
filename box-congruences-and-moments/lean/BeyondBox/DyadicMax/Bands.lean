module

public import BeyondBox.DyadicMax.Interpolate
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Dyadic length bands and mesh geometry
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

/-- Dyadic list scale. -/
def scale (m : ℕ) : ℝ := 2^m

/-- Number of bisections used to reach relative precision `X^(-β)`. -/
def depth (β : ℝ) (m : ℕ) : ℕ := ⌈β * m⌉₊

/-- Top length of the d-th band, starting with `1/2`. -/
def band (d : ℕ) : ℝ := 1 / 2^(d+1)

/-- Test all bands meeting the intended range. -/
def bands (c t : ℝ) (m : ℕ) : Finset ℕ :=
  (range (2*m+1)).filter (fun d => c * scale m ^ (-t) ≤ band d)

variable {c t β P : ℝ} {m d : ℕ}

theorem scale_pos (m : ℕ) : 0 < scale m := by unfold scale; positivity

theorem depth_le (hβ : β ≤ 1) (m : ℕ) : depth β m ≤ m :=
  Nat.ceil_le.mpr (mul_le_of_le_one_left (Nat.cast_nonneg m) hβ)

theorem scale_pow (m : ℕ) (β : ℝ) : scale m ^ β = (2:ℝ) ^ (β * m) := by
  rw [scale, mul_comm β, Real.rpow_natCast_mul (by norm_num)]

theorem cells_lower (β : ℝ) (m : ℕ) : scale m ^ β ≤ (2:ℝ) ^ depth β m := by
  rw [scale_pow, ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (Nat.le_ceil _)

theorem cells_upper (hβ : 0 ≤ β) (m : ℕ) : (2:ℝ)^depth β m ≤ 2 * scale m ^ β := by
  rw [scale_pow, mul_comm (2:ℝ), ← Real.rpow_add_one (by norm_num : (2:ℝ) ≠ 0),
    ← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    (Nat.ceil_lt_add_one (show 0 ≤ β * (m:ℝ) by positivity)).le

theorem mesh_le (β : ℝ) (m : ℕ) :
    1 / ((2 ^ depth β m : ℕ) : ℝ) ≤ scale m ^ (-β) := by
  rw [Nat.cast_pow, Nat.cast_ofNat, one_div, Real.rpow_neg (scale_pos m).le]
  exact (inv_le_inv₀ (by positivity) (Real.rpow_pos_of_pos (scale_pos m) _)).mpr (cells_lower β m)

theorem band_pos (d : ℕ) : 0 < band d := by unfold band; positivity

theorem band_le_half (d : ℕ) : band d ≤ 1/2 := by
  unfold band
  exact one_div_le_one_div_of_le (by norm_num) (by
    simpa only [pow_one] using pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (Nat.le_add_left 1 d))

theorem band_succ (d : ℕ) : band (d+1) = band d / 2 := by
  unfold band
  rw [pow_succ (2:ℝ) (d+1), div_mul_eq_div_div]

theorem band_cover (d : ℕ) (h : band d ≤ P) (hP : P ≤ 1/2) :
    ∃ j ≤ d, P ≤ band j ∧ band j ≤ 2*P := by
  induction d with
  | zero =>
    have hb : band 0 = 1/2 := by norm_num [band]
    exact ⟨0,le_rfl, by linarith, by linarith⟩
  | succ d ih =>
    by_cases he : band d ≤ P
    · obtain ⟨j,hj,h₁,h₂⟩ := ih he
      exact ⟨j,hj.trans (Nat.le_succ _),h₁,h₂⟩
    · rw [band_succ] at h
      exact ⟨d,Nat.le_succ _,(not_le.mp he).le,by linarith⟩

theorem card_bands_le (c t : ℝ) (m : ℕ) : (bands c t m).card ≤ 2*m+1 :=
  (card_filter_le _ _).trans_eq (card_range _)

theorem bands_cover (h : c * scale m ^ (-t) ≤ P) (hP : P ≤ 1/2)
    (hmin : 1 / (scale m)^2 ≤ P) :
    ∃ d ∈ bands c t m, P ≤ band d ∧ band d ≤ 2*P := by
  have he : band (2*m) ≤ 1 / (scale m)^2 := by
    rw [band, scale, mul_comm 2 m, pow_succ, pow_mul]
    exact one_div_le_one_div_of_le (by positivity) (by
      have : 0 < ((2:ℝ)^m)^2 := by positivity
      linarith)
  obtain ⟨j,hj,h₁,h₂⟩ := band_cover _ (he.trans hmin) hP
  exact ⟨j,mem_filter.mpr ⟨mem_range.mpr (Nat.lt_succ_of_le hj),h.trans h₁⟩,h₁,h₂⟩

end BeyondBox.DyadicMax
