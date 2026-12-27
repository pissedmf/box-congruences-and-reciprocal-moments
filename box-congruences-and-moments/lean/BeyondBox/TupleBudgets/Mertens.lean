module

public import BeyondBox.SiftTuples.Main

/-!
# The common Mertens input for all exceptional and model estimates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TupleBudgets

open BeyondBox.SiftTuples Real Filter

/-- Ordinary Mertens product, stated at the logarithm of the prime cutoff. -/
structure ProductInput where
  C : ℝ
  R : ℝ
  T : ℝ
  positive : 0 < C
  nonneg : 0 ≤ R
  input : MertensInput C R T

namespace ProductInput

variable (P : ProductInput)

def threshold := max 1 (max P.T (12 * P.R / P.C))

theorem since {u : ℝ} (h : P.threshold ≤ u) :
    1 ≤ u ∧ P.R / u ≤ P.C / 2 ∧ MertensInput P.C P.R u ∧
      2 * (3 * P.R / P.C) / u ≤ 1/2 := by
  obtain ⟨h₀,h₁,h₂⟩ := (show 1 ≤ u ∧ P.T ≤ u ∧ 12 * P.R / P.C ≤ u by
    simpa only [threshold, max_le_iff] using h)
  have hu := zero_lt_one.trans_le h₀
  have hc := P.positive
  rw [div_le_iff₀ hc] at h₂
  refine ⟨h₀,?_,fun t ht => P.input t (h₁.trans ht),?_⟩
  · rw [div_le_iff₀ hu]
    linarith [P.nonneg]
  · rw [div_le_iff₀ hu,← mul_div_assoc,div_le_iff₀ hc]
    linarith

theorem initial_eq {w : ℕ} (hw : 0 < w) : initial w = logPrimes (log w) := by
  rw [logPrimes,exp_log (by exact_mod_cast hw : (0:ℝ)<w),Nat.floor_natCast]
  rfl

theorem mertens {w : ℕ} (hw : 0 < w) (hu : P.threshold ≤ log w) :
    mertensProduct w ≤ 2 * log w / P.C := by
  obtain ⟨h₀,h₁,hm,_⟩ := P.since hu
  have h := (abs_le.mp (hm _ le_rfl)).1
  rw [← initial_eq hw] at h
  have hx : P.C / 2 ≤ log w * density (initial w) := by unfold density; linarith
  have he : density (initial w) * mertensProduct w = 1 := by
    rw [density,mertensProduct,← prod_mul_distrib]
    refine prod_eq_one fun p hp => ?_
    have ht := prime_gt_one (mem_filter.mp hp).2
    have hz : 0 < (p:ℝ) := by linarith
    have hd : 0 < (p:ℝ) - 1 := by linarith
    rw [goodWeight]
    field_simp
  rw [le_div_iff₀ P.positive]
  have hh := mul_le_mul_of_nonneg_right hx (mertensProduct_pos w).le
  rw [mul_assoc,he] at hh
  linarith

end ProductInput

theorem prefix_bound (N w : ℕ) (s : ℤ) :
    |∏ p ∈ range (w+1), weightFactor N s p| ≤ mertensProduct w := by
  rw [← prefix_filter (f := weightFactor N s) (fun p h => by simp [weightFactor,h]),
    Finset.abs_prod]
  refine prod_le_prod₀ (fun _ _ => abs_nonneg _) ?_
  intro p hp
  have hpr := (mem_filter.mp hp).2
  have h₀ := (goodWeight_pos hpr).le
  have h₁ := unitWeight_nonneg hpr
  have h₂ := sub_nonneg.mp (weight_gap hpr).1
  by_cases hs : (p:ℤ) ∣ s <;> by_cases hn : p ∣ N <;>
    simp [weightFactor,hpr,hs,hn,abs_of_nonneg h₀,abs_of_nonneg h₁,h₀,h₂]

theorem model_bound {N r w : ℕ} {s : ℤ} (hw : 0 < w) (hs : s ≠ 0)
    (hsw : s.natAbs ≤ w) (hn : 0 < N) (hr : N < 2 ^ r) (hc : 4*r+8 ≤ w) :
    model N s ≤ 2 * mertensProduct w := by
  have he : eulerError w r 4 ≤ 1/2 := by
    rw [eulerError,div_le_iff₀ (by positivity : (0:ℝ)<w)]
    linarith [show 4 * (r:ℝ) + 8 ≤ w by exact_mod_cast hc]
  have ht := (weight_tail hw hs hsw hn hr).error he
  have hu := prefix_bound N w s
  have hx := mul_le_mul_of_nonneg_right he
    (abs_nonneg (∏ p ∈ range (w+1), weightFactor N s p))
  unfold model
  linarith [(abs_le.mp ht).2,(abs_le.mp hu).2]

end BeyondBox.TupleBudgets
