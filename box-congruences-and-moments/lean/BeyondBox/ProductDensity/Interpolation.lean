module

public import BeyondBox.ProductDensity.Conditional

/-!
# The sharp geometric-series interpolation estimate
-/

@[expose] public section

noncomputable section

open Filter Finset
open scoped Classical

namespace BeyondBox.ProductDensity

/-- The exponent obtained by balancing the geometric tail with the Lipschitz estimate. -/
def exponent (m : ℕ) : ℝ := (((2 * m + 1 : ℕ) : ℝ))⁻¹

theorem exponent_pos (m : ℕ) : 0 < exponent m := by unfold exponent; positivity

theorem exponent_le_one (m : ℕ) : exponent m ≤ 1 := by
  apply inv_le_one_of_one_le₀
  exact_mod_cast Nat.succ_pos (2 * m)

private theorem ratio_split {m : ℕ} (hm : 0 < m) :
    (ratio m / 4) ^ exponent m = ratio m := by
  have h : ratio m / 4 = ratio m ^ (2*m+1) := by
    rw [pow_succ, Nat.mul_comm, pow_mul, ratio_pow hm]
    ring
  rw [h, exponent, Real.pow_rpow_inv_natCast (ratio_pos m).le (Nat.succ_ne_zero _)]

private theorem choose_split {m : ℕ} (hm : 0 < m) {u : ℝ} (hu : 0 < u) (hu₁ : u ≤ 1) :
    ∃ n : ℕ, 4 ^ n * u ≤ ratio m ^ n ∧ ratio m ^ n ≤ (ratio m)⁻¹ * u ^ exponent m := by
  have hq := ratio_pos m
  have hs : ratio m / 4 < 1 := by linarith [ratio_lt_one hm]
  obtain ⟨n, h₀, h₁⟩ := exists_nat_pow_near_of_lt_one hu hu₁
    (show 0 < ratio m / 4 by positivity) hs
  refine ⟨n, ?_, ?_⟩
  · rw [div_pow, le_div_iff₀ (by positivity), mul_comm u] at h₁
    exact h₁
  · rw [le_inv_mul_iff₀ hq, ← pow_succ', ← ratio_split hm]
    -- The change of variables is used only in the left-hand side.
    rw [← Real.rpow_mul_natCast (by positivity), mul_comm (exponent m),
      Real.rpow_natCast_mul (by positivity)]
    exact Real.rpow_le_rpow (by positivity) h₀.le (exponent_pos m).le

private theorem four_geom (n : ℕ) : ∑ i ∈ Finset.range n, (4 : ℝ)^i ≤ 4 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, pow_succ]
    linarith [show (0 : ℝ) ≤ 4 ^ n by positivity]

private theorem split_bound {m : ℕ} (hm : 0 < m) {u C K : ℝ} (hu : 0 ≤ u)
    (_hC : 0 ≤ C) (hK : 0 ≤ K) (v : ℕ → ℂ)
    (h₁ : ∀ i, ‖v i‖ ≤ C * ratio m ^ i) (h₂ : ∀ i, ‖v i‖ ≤ K * 4 ^ i * u)
    (n : ℕ) :
    ‖∑' i, v i‖ ≤ K * (4 ^ n * u) + C * (1 - ratio m)⁻¹ * ratio m ^ n := by
  have hgeom := hasSum_geometric_of_lt_one (ratio_pos m).le (ratio_lt_one hm)
  have hv : Summable v := Summable.of_norm_bounded (hgeom.summable.mul_left C) h₁
  rw [← hv.sum_add_tsum_nat_add n]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · refine (norm_sum_le _ _).trans ((Finset.sum_le_sum fun i _ ↦ h₂ i).trans ?_)
    rw [← Finset.sum_mul, ← Finset.mul_sum, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (four_geom n) hu) hK
  · rw [mul_right_comm C]
    apply tsum_of_norm_bounded (hgeom.mul_left (C * ratio m ^ n))
    intro i
    rw [mul_assoc, ← pow_add, Nat.add_comm n i]
    exact h₁ _

/-- The two geometric estimates imply the endpoint exponent, without an epsilon loss. -/
theorem holder_tsum {m : ℕ} (hm : 0 < m) {u C K : ℝ} (hu : 0 ≤ u)
    (_hC : 0 ≤ C) (hK : 0 ≤ K) (v : ℕ → ℂ)
    (h₁ : ∀ i, ‖v i‖ ≤ C * ratio m ^ i) (h₂ : ∀ i, ‖v i‖ ≤ K * 4 ^ i * u) :
    ‖∑' i, v i‖ ≤
      ((K + C * (1 - ratio m)⁻¹) * (ratio m)⁻¹) * u ^ exponent m := by
  have hq := ratio_pos m
  have hq' := ratio_lt_one hm
  have hk' : 0 ≤ C * (1 - ratio m)⁻¹ := by
    have : 0 < 1 - ratio m := sub_pos.mpr hq'
    positivity
  rcases hu.eq_or_lt with rfl | hu'
  · have hv : ∀ i, v i = 0 := by
      intro i
      exact norm_le_zero_iff.mp (by simpa using h₂ i)
    simp [hv, Real.zero_rpow (exponent_pos m).ne']
  rw [mul_assoc (K + _)]
  by_cases h : u ≤ 1
  · obtain ⟨n, hn, h'⟩ := choose_split hm hu' h
    refine (split_bound hm hu _hC hK v h₁ h₂ n).trans ?_
    rw [add_mul]
    exact add_le_add (mul_le_mul_of_nonneg_left (hn.trans h') hK)
      (mul_le_mul_of_nonneg_left h' hk')
  · refine (tsum_of_norm_bounded
      ((hasSum_geometric_of_lt_one hq.le hq').mul_left C) h₁).trans ?_
    refine (show C * (1 - ratio m)⁻¹ ≤ C * (1 - ratio m)⁻¹ *
        ((ratio m)⁻¹ * u ^ exponent m) from le_mul_of_one_le_right hk' ?_).trans ?_
    · exact one_le_mul_of_one_le_of_one_le (one_le_inv_iff₀.mpr ⟨hq, hq'.le⟩)
        (Real.one_le_rpow (le_of_not_ge h) (exponent_pos m).le)
    · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hK) (by positivity)

end BeyondBox.ProductDensity
