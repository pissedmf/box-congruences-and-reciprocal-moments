module

public import BeyondBox.DoublePell.Integral
public import BeyondBox.DoublePell.Signs
public import BeyondBox.DoublePell.Pairs

/-!
# Balanced factors for odd powers and the even-power companion
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

variable {d h l : ℕ} {u : ℤ√(d : ℤ)} {T : ℝ}

/-- A homogeneous subproduct of degree at most `l`. -/
theorem subproduct_le (hd : 0 < d) (hy : negEmb u ≠ 0) (hxy : |negEmb u| < posEmb u)
    (hT : 1 ≤ T) (hu : |posEmb u| + |negEmb u| ≤ T)
    (hs : 0 < h) {s : Finset ℕ} (hsub : s ⊆ h.divisors) (hdeg : s.sum Nat.totient ≤ l) :
    |((∏ i ∈ s, factor u i : ℤ) : ℝ)| ≤ T^l := by
  rw [Int.cast_prod, Finset.abs_prod]
  calc
    _ ≤ ∏ i ∈ s, T^i.totient := by
      apply Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _)
      intro i hi
      have hpos := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors (hsub hi)) hs
      exact (factor_abs hd hy hxy hpos).trans (pow_le_pow_left₀ (by positivity) hu _)
    _ ≤ _ := by
      rw [prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hT hdeg

/-- The two factors are signed integers. Their magnitudes suffice for the gap construction. -/
theorem balanced_split (hd : 0 < d) (hy : negEmb u ≠ 0) (hxy : |negEmb u| < posEmb u)
    (hT : 1 ≤ T) (hu : |posEmb u| + |negEmb u| ≤ T)
    (hbal : Balanced h) (he : h = 2*l+1) : Split (T^(l+1)) (u^h).im := by
  obtain ⟨s,hs,hdeg⟩ := hbal
  have hpos : 0 < h := by omega
  have hc := sum_sdiff hs (f := Nat.totient)
  rw [Nat.sum_totient] at hc
  change (h.divisors \ s).sum Nat.totient + s.sum Nat.totient = h at hc
  exact ⟨∏ i ∈ h.divisors \ s, factor u i, ∏ i ∈ s, factor u i,
    subproduct_le hd hy hxy hT hu hpos sdiff_subset (by omega),
    subproduct_le hd hy hxy hT hu hpos hs (by omega),
    (prod_sdiff hs).trans (factor_prod hd hy hxy hpos)⟩

theorem im_pow_ne_zero (hxy : |negEmb u| < posEmb u) (hh : 0 < h) :
    (u^h).im ≠ 0 := by
  have hp := real_pow_dom hxy hh
  intro he
  have hx := emb_sub (u^h)
  rw [map_pow,map_pow,he,Int.cast_zero,mul_zero] at hx
  exact (sub_pos.mpr hp).ne' hx

theorem im_sq (z : ℤ√(d : ℤ)) : (z^2).im = 2*z.re*z.im := by
  rw [sq,Zsqrtd.im_mul]
  ring

end BeyondBox.DoublePell
