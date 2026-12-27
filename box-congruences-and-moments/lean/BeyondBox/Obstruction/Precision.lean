module

public import BeyondBox.Obstruction.Transfer

/-!
# Two approximation rates with one power exponent
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

theorem precision_hi (k : ℕ) (ha : a < nu t) :
    ∀ᶠ n : ℕ in atTop, precision t k n < (n:ℝ)^(-a) := by
  have hr := radius_pos t
  have hu := (isLittleO_log_rpow_rpow_atTop ((k:ℝ)/dim t) (sub_pos.mpr ha)).bound
    (by positivity : 0 < 1/(2*radius t))
  filter_upwards [tendsto_natCast_atTop_atTop.eventually hu,eventually_gt_atTop 1] with n hn hN
  have hp : (1:ℝ) < n := by exact_mod_cast hN
  have hl := log_pos hp
  have hp' : 0 < (n:ℝ) := by linarith
  rw [Real.norm_of_nonneg (by positivity),Real.norm_of_nonneg (by positivity),
    rpow_sub hp'] at hn
  rw [precision,rpow_neg hp'.le,rpow_neg hp'.le]
  field_simp at hn ⊢
  linarith [Real.rpow_pos_of_pos hp' (nu t)]

theorem precision_pos (ht : 0 < t) (k : ℕ) :
    ∀ᶠ n in atTop, 0 < precision t k n := by
  filter_upwards [precision_lo ht k,eventually_gt_atTop 0] with n hn hN
  exact lt_of_lt_of_le (by positivity) hn

theorem precision_limit (ht : 0 < t) (ht' : t < 2) (k : ℕ) :
    Tendsto (precision t k) atTop (𝓝 0) := by
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 2)).comp tendsto_natCast_atTop_atTop)
    ((precision_pos ht k).mono fun _ h => h.le)
    ((precision_hi k (nu_gt ht ht')).mono fun _ h => h.le)

theorem precision_type (h : recurs x (precision t k)) : lowerType x (nu t) := by
  intro a ha
  refine (h.and_eventually (precision_hi k ha)).mono ?_
  rintro n ⟨⟨A,hA,hx⟩,hn⟩
  exact ⟨A,hA,hx.trans_lt hn⟩

theorem exact_power (ht : 0 < t) (k : ℕ) (hn : 1 < n) :
    precision t k n ^ dim t = (n:ℝ)⁻¹^2 * ((log n)^k * (radius t)^dim t) := by
  have hp : (1:ℝ) < n := by exact_mod_cast hn
  have hl := log_pos hp
  have hr := radius_pos t
  have hd := dim_pos ht
  have hp' : 0 < (n:ℝ) := by linarith
  rw [precision,mul_rpow (by positivity) (by positivity),
    mul_rpow (by positivity) hr.le,← rpow_mul hp'.le,← rpow_mul hl.le,
    neg_mul,identity ht,div_mul_cancel₀ _ hd.ne',rpow_natCast,rpow_neg hp'.le,rpow_two,inv_pow]

theorem expands (ht : 0 < t) (ht' : t < 2) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop, ((radius t)^dim t/(nu t+1)^k)/(n:ℝ)^2 ≤
      cost (dim t) k (precision t k n) := by
  have hu : 0 < nu t + 1 := by linarith [nu_gt ht ht']
  have hl := (precision_limit ht ht' k).eventually (gt_mem_nhds zero_lt_one)
  filter_upwards [precision_lo ht k,hl,precision_pos ht k,eventually_gt_atTop 1]
    with n hn hr hp hN
  have hn' : (1:ℝ) < n := by exact_mod_cast hN
  have hn0 : 0 < (n:ℝ) := by linarith
  have hv := log_pos hn'
  have hw := neg_pos.mpr (log_neg hp hr)
  have hh := log_le_log (by positivity) hn
  rw [Real.log_rpow hn0,neg_mul] at hh
  have hf : -log (precision t k n) ≤ (nu t+1)*log n := by linarith
  have hrad := radius_pos t
  rw [cost,exact_power ht k hN]
  refine le_trans ?_ (div_le_div_of_nonneg_left (by positivity)
    (by positivity) (pow_le_pow_left₀ hw.le hf k))
  rw [mul_pow]
  exact le_of_eq (by field_simp)

theorem RationalTransfer.precision_mass (h : RationalTransfer)
    (ht : 0 < t) (ht' : t < 2) (k : ℕ) :
    logMass (dim t) k (frequentSet (precision t k)) ≠ 0 := by
  have hr := radius_pos t
  have hn : 0 < nu t+1 := by linarith [nu_gt ht ht']
  exact h _ (dim_pos ht) (dim_lt ht ht') _ _ (precision_limit ht ht' k)
    (precision_pos ht k) _ (by positivity) (expands ht ht' k)

end Spectrum

end BeyondBox.Pairs
