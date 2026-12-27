module

public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Power comparisons and quantitative cutoffs
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.ApproxPath

/-- Constants times smaller powers are absorbed into larger powers. -/
theorem grow {x y A B : ℝ} (hxy : x < y) (hb : 0 < B) :
    ∀ᶠ n : ℕ in atTop, A*(n:ℝ)^x < B*(n:ℝ)^y := by
  have hlim := (tendsto_rpow_atTop (sub_pos.mpr hxy)).comp tendsto_natCast_atTop_atTop
  filter_upwards [hlim.eventually (eventually_gt_atTop (A/B)),eventually_gt_atTop (0:ℕ)] with n h hn
  have hn' : 0 < (n:ℝ) := by positivity
  change A/B < (n:ℝ)^(y-x) at h
  rw [Real.rpow_sub hn',div_lt_div_iff₀ hb (by positivity)] at h
  rwa [mul_comm B]

theorem decay {x A B : ℝ} (hx : x < 0) (hb : 0 < B) :
    ∀ᶠ n : ℕ in atTop, A*(n:ℝ)^x < B := by
  simpa only [Real.rpow_zero,mul_one] using grow (A:=A) hx hb

theorem log_slow {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, Real.log n ≤ (n:ℝ)^ε := by
  have h := (isLittleO_log_rpow_atTop hε).def zero_lt_one
  filter_upwards [tendsto_natCast_atTop_atTop.eventually h,eventually_gt_atTop (0:ℕ)] with n hh hn
  rw [Real.norm_eq_abs,Real.norm_eq_abs,one_mul,abs_of_nonneg
    (Real.log_nonneg (by exact_mod_cast hn)),abs_of_nonneg (by positivity)] at hh
  exact hh

theorem rpow_pow_frac {x a : ℝ} (hx : 0 ≤ x) {b : ℕ} (hb : 0 < b) :
    (x^(a/b))^b = x^a := by
  rw [← Real.rpow_mul_natCast hx,div_mul_cancel₀ _ (by positivity)]

theorem frac_le {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {b : ℕ} (hb : 0 < b) (a : ℕ) :
    x^((a:ℝ)/b) ≤ y ↔ x^a ≤ y^b := by
  rw [← pow_le_pow_iff_left₀ (by positivity) hy hb.ne',rpow_pow_frac hx hb,Real.rpow_natCast]

theorem le_frac {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) {b : ℕ} (hb : 0 < b) (a : ℕ) :
    x ≤ y^((a:ℝ)/b) ↔ x^b ≤ y^a := by
  rw [← pow_le_pow_iff_left₀ hx (by positivity) hb.ne',rpow_pow_frac hy hb,Real.rpow_natCast]

theorem le_inv_frac {x y : ℝ} (hx : 0 ≤ x) (hy : 0 < y) {b : ℕ} (hb : 0 < b) (a : ℕ) :
    x ≤ y^(-((a:ℝ)/b)) ↔ x^b*y^a ≤ 1 := by
  rw [Real.rpow_neg hy.le,← one_div,le_div_iff₀ (by positivity),
    ← pow_le_pow_iff_left₀ (by positivity) (by positivity) hb.ne',
    mul_pow,one_pow,rpow_pow_frac hy.le hb,Real.rpow_natCast]

theorem power_band {x y a b c : ℝ} (hx : 0 < x) (ha : x^a ≤ y) (hb : y ≤ x^b) (hc : 0 ≤ c) :
    x^(a*c) ≤ y^c ∧ y^c ≤ x^(b*c) := by
  have hy := (Real.rpow_pos_of_pos hx a).trans_le ha
  rw [Real.rpow_mul hx.le,Real.rpow_mul hx.le]
  exact ⟨Real.rpow_le_rpow (by positivity) ha hc,Real.rpow_le_rpow hy.le hb hc⟩

theorem power_band_neg {x y a b c : ℝ} (hx : 0 < x) (ha : x^a ≤ y) (hb : y ≤ x^b)
    (hc : c ≤ 0) : x^(b*c) ≤ y^c ∧ y^c ≤ x^(a*c) := by
  have hy := (Real.rpow_pos_of_pos hx a).trans_le ha
  rw [Real.rpow_mul hx.le,Real.rpow_mul hx.le]
  exact ⟨Real.rpow_le_rpow_of_nonpos hy hb hc,Real.rpow_le_rpow_of_nonpos (by positivity) ha hc⟩

/-- Explicit geometric split of a polynomial tail. -/
def boundary (c d n m : ℕ) := (2^(n+m+2)*(c+1)*d)^d

theorem boundary_pos {d : ℕ} (hd : 0 < d) (c n m : ℕ) : 0 < boundary c d n m := by
  unfold boundary
  positivity

theorem boundary_cost {d : ℕ} (hd : 0 < d) (c n m : ℕ) :
    (c:ℝ) * ((boundary c d n m:ℝ)^(-(1/(d:ℝ))) / (1/(d:ℝ))) ≤
      (1/2:ℝ)^n * (1/2:ℝ)^m / 4 := by
  let z : ℝ := 2^(n+m+2)*((c:ℝ)+1)*d
  have hp : 0 < z := by unfold z; positivity
  have he : (boundary c d n m:ℝ) = z^d := by
    unfold boundary z
    push_cast
    rfl
  rw [he,← Real.rpow_natCast_mul hp.le,
    show (d:ℝ)*(-(1/(d:ℝ))) = -1 by field_simp,Real.rpow_neg_one]
  unfold z
  rw [pow_add,pow_add,div_pow,div_pow]
  field_simp
  simp only [one_pow]
  linarith

end BeyondBox.ApproxPath
