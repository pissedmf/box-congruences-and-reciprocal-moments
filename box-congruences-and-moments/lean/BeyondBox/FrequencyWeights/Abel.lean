module

public import BeyondBox.Variance.Sums

/-!
# Summation by parts for truncated reciprocal weights
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FrequencyWeights

open BeyondBox.Pairs.Size BeyondBox.Pairs.Variance

private theorem sum_succ (f : ℕ → ℝ) (n : ℕ) :
    ∑ h ∈ segmentN (n+1), f h = ∑ h ∈ segmentN n, f h + f (n+1) :=
  sum_Icc_succ_top (Nat.succ_pos n) f

/-- A finite weighted sum is controlled by uniform bounds for its weighted
prefix masses when the successive drops are bounded by relative size a/(m+1). -/
theorem sum_le_of_drop {f w : ℕ → ℝ} {C a : ℝ} {M : ℕ}
    (ha : 0 ≤ a) (hC : 0 ≤ C) (hf : ∀ h ∈ segmentN M, 0 ≤ f h)
    (hdrop : ∀ m ∈ segmentN M, w m - w (m+1) ≤ a * (1 / ((m:ℝ)+1)) * w m)
    (hb : ∀ m ∈ segmentN M, w m * (∑ h ∈ segmentN m, f h) ≤ C) :
    ∑ h ∈ segmentN M, w h * f h ≤ (1 + a * H M) * C := by
  have upper (m : ℕ) (hm : m ≤ M) : w m * (∑ h ∈ segmentN m, f h) ≤ C := by
    rcases m.eq_zero_or_pos with rfl | hp
    · simpa [segmentN] using hC
    exact hb m (seg.mpr ⟨hp, hm⟩)
  have aux (n : ℕ) (hn : n ≤ M) :
      ∑ h ∈ segmentN n, w h * f h ≤
        w n * (∑ h ∈ segmentN n, f h) + a * H n * C := by
    induction n with
    | zero => simp [segmentN, H]
    | succ n ih =>
      have hn' : n ≤ M := (Nat.le_succ n).trans hn
      have step : (w n - w (n+1)) * (∑ h ∈ segmentN n, f h) ≤
          a * (1 / ((n:ℝ)+1)) * C := by
        rcases n.eq_zero_or_pos with rfl | hp
        · simp only [segmentN, Icc_eq_empty_of_lt (by decide : (0:ℕ) < 1), sum_empty,
            mul_zero]
          positivity
        have hs : 0 ≤ ∑ h ∈ segmentN n, f h := sum_nonneg fun h hh =>
          hf h (seg.mpr ⟨(seg.mp hh).1, (seg.mp hh).2.trans hn'⟩)
        refine (mul_le_mul_of_nonneg_right (hdrop n (seg.mpr ⟨hp, hn'⟩)) hs).trans ?_
        rw [mul_assoc (a * _)]
        exact mul_le_mul_of_nonneg_left (upper n hn') (by positivity)
      have hH : H (n+1) = H n + 1 / ((n:ℝ)+1) := by
        rw [H, sum_succ, H, Nat.cast_add, Nat.cast_one]
      rw [sum_succ, sum_succ f, hH]
      linarith only [step, ih hn']
  calc
    _ ≤ _ := aux M le_rfl
    _ ≤ C + a * H M * C := add_le_add_left (upper M le_rfl) _
    _ = _ := by ring

/-- Bernoulli's inequality bounds the relative drop of a truncated power.
The estimate is valid across the point where the minimum switches branch. -/
theorem min_pow_drop {p x : ℝ} (hp : 0 < p) (hx : 0 < x) (j : ℕ) :
    min p (1/x) ^ j - min p (1/(x+1)) ^ j ≤
      (j:ℝ) * (1/(x+1)) * min p (1/x) ^ j := by
  have hw : 0 ≤ min p (1/x) := by positivity
  have hr : 0 ≤ x/(x+1) := by positivity
  have hle : min p (1/x) * (x/(x+1)) ≤ min p (1/(x+1)) := by
    refine le_min ((mul_le_of_le_one_right hw ((div_le_one (by positivity)).mpr
      (by linarith))).trans (min_le_left _ _)) ?_
    calc
      _ ≤ (1/x) * (x/(x+1)) := mul_le_mul_of_nonneg_right (min_le_right _ _) hr
      _ = 1/(x+1) := by field_simp
  have h₁ := mul_le_mul_of_nonneg_left
    (one_add_mul_sub_le_pow ((neg_nonpos.mpr zero_le_one).trans hr) j) (pow_nonneg hw j)
  rw [← mul_pow] at h₁
  have h₂ := h₁.trans (pow_le_pow_left₀ (mul_nonneg hw hr) hle j)
  have he : x/(x+1) - 1 = -(1/(x+1)) := by field_simp; ring
  rw [he] at h₂
  linarith only [h₂]

end BeyondBox.FrequencyWeights
