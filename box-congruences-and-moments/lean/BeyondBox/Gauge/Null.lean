module

public import BeyondBox.Gauge.Critical

/-!
# The simultaneous uniform law outside a critical gauge-null set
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

variable {ρ : ℝ≥0∞}

theorem power_test (hρ : 0 < ρ) (hK : 0 < K) (ht : 0 < t) (ht' : t < 2)
    (hg : 1 < γ) (hd : 0 < δ) (hd' : δ ≤ 1) (neg : Bool) :
    Test (content (dim t) ρ) γ δ neg (ranges K γ t) := by
  refine ⟨_,(summable_one_div_nat_pow.mpr (by decide : 1 < 2)).mul_left
    (unitConstant γ δ K (dim t)),?_⟩
  filter_upwards [size_large hg hρ,eventually_gt_atTop 0] with j hh hj
  have h₀ := zero_lt_one.trans hg
  have hr : 0 < ranges K γ t j := by unfold ranges; positivity
  simp only [← cancel hg hK ht]
  refine ⟨mul_nonneg (unit_nn hg hd ..) (mul_nonneg (geometric_pos hg).le (by positivity)),?_⟩
  exact fun m hm _ => mesh_events hg (dim_pos ht).le (dim_lt ht ht').le hd hd'
    hr hj hm (hh m hm).1 (hh m hm).2 neg

theorem power_control (hK : 0 < K) (ht : 0 < t) (ht' : t < 2) :
    ∀ᵐ x ∂critical (dim t), x ∈ Set.Ico (0:ℝ) 1 → Controls x (window K t) := by
  rw [ae_iff]
  refine critical_null fun ρ hρ => ae_iff.mp (test_control fun k neg => ?_)
  have hd : tolerance k ≤ 1 := by
    have h := base_le k
    unfold base at h
    linarith
  exact ⟨_,ranges_fit hK (base_gt k) (base_le k) ht ht',
    power_test hρ hK ht ht' (base_gt k) (tolerance_pos k) hd neg⟩

def Uniform (x t : ℝ) := ∀ K : ℝ, 0 < K → Controls x (window K t)

theorem power (ht : 0 < t) (ht' : t < 2) :
    ∀ᵐ x ∂critical (dim t), x ∈ Set.Ico (0:ℝ) 1 → Uniform x t := by
  have he := ae_all_iff.mpr fun k : ℕ =>
    power_control (by positivity : 0 < (k:ℝ)+1) ht ht'
  filter_upwards [he] with x hx hu K _
  obtain ⟨k,hk⟩ := exists_nat_gt K
  refine (hx k hu).weaken (Eventually.of_forall fun N => ?_)
  exact mul_le_mul_of_nonneg_right (by linarith : K ≤ (k:ℝ)+1) (by positivity)

theorem Uniform.mono (h : Uniform x t) (hle : s ≤ t) : Uniform x s := by
  intro K hK
  refine (h K hK).weaken ?_
  filter_upwards [eventually_ge_atTop 1] with N hn
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow_of_exponent_le
    (by exact_mod_cast hn : 1 ≤ (N:ℝ)) hle) hK.le

end Spectrum

end BeyondBox.Pairs
