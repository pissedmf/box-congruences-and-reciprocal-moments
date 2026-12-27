module

public import BeyondBox.CommonFrequency.Regime

/-!
# The P-scale with quantitative control of subpower losses
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open Filter Real

def base (q : ℕ) : ℝ := (q:ℝ)^((1:ℝ)/31)

/-- Two-sided power windows. This condition holds eventually at every
positive δ for H = P^(20+o(1)), K = P^(9+o(1)), r = ceil(K/2). -/
structure Scaled (q H K r : ℕ) (δ : ℝ) : Prop where
  hlow : base q ^ ((20:ℝ)-δ) ≤ H
  hhigh : (H:ℝ) ≤ base q ^ ((20:ℝ)+δ)
  klow : base q ^ ((9:ℝ)-δ) ≤ K
  khigh : (K:ℝ) ≤ base q ^ ((9:ℝ)+δ)
  half : K ≤ 2*r
  target : r ≤ K

variable {q H K r : ℕ} {δ : ℝ}

theorem base_one (hq : 1 ≤ q) : 1 ≤ base q :=
  one_le_rpow (by exact_mod_cast hq) (by norm_num)

theorem base_rate (q : ℕ) (δ : ℝ) : base q ^ δ = (q:ℝ)^(δ/31) := by
  rw [base,← rpow_mul (Nat.cast_nonneg _)]
  congr 1
  ring

theorem base_size (q : ℕ) : (q:ℝ) = base q ^ 31 := by
  rw [← rpow_natCast,base_rate]
  norm_num

theorem scale_loss (q : ℕ) (δ : ℝ) :
    (base q ^ δ)^4 = (q:ℝ)^(δ*4/31) := by
  rw [← rpow_natCast,← rpow_mul (show 0 ≤ base q by unfold base; positivity),base_rate]
  norm_num

theorem scaled_regime (hq : 1 ≤ q) (hu : δ ≤ 1/4) (hl : 2064 ≤ base q ^ δ)
    (h : Scaled q H K r δ) : Regime q H K r (base q) (base q ^ δ) := by
  have ho := base_one hq
  have hp := zero_lt_one.trans_le ho
  refine ⟨ho,hl,?_,base_size q,?_,?_,?_,?_,h.half,h.target⟩
  · rw [← rpow_natCast,← rpow_mul hp.le,← rpow_two]
    exact rpow_le_rpow_of_exponent_le ho (by norm_num; linarith)
  · have h' := h.hlow
    rw [rpow_sub hp,div_le_iff₀ (by positivity),mul_comm (H:ℝ)] at h'
    norm_num at h'
    exact h'
  · have h' := h.hhigh
    rw [rpow_add hp,mul_comm] at h'
    norm_num at h'
    exact h'
  · have h' := h.klow
    rw [rpow_sub hp,div_le_iff₀ (by positivity),mul_comm (K:ℝ)] at h'
    norm_num at h'
    exact h'
  · have h' := h.khigh
    rw [rpow_add hp,mul_comm] at h'
    norm_num at h'
    exact h'

theorem scale_eventually (hd : 0 < δ) (hu : δ ≤ 1/4) :
    ∀ᶠ q : ℕ in atTop, Loss q ((base q ^ δ)^4) ∧
      ∀ H K r, Scaled q H K r δ → Regime q H K r (base q) (base q ^ δ) := by
  filter_upwards [eventually_ge_atTop 1, gap (show 0 < δ/31 by positivity) 2064,
    loss_eventually (show 0 < δ*4/31 by positivity)] with q hq hg h
  rw [rpow_zero,mul_one,← base_rate] at hg
  rw [← scale_loss] at h
  exact ⟨h,fun _ _ _ => scaled_regime hq hu hg.le⟩


end BeyondBox.CommonFrequency
