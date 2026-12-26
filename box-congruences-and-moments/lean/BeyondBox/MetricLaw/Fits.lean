module

public import BeyondBox.MetricLaw.Series

/-!
# Matching the logarithmic cutoff at every sample size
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

def allowance (e : ℝ) (N : ℕ) := (N:ℝ)^2/(log N)^(2+e)

theorem log_fit (hK : 0 < K) (hg : 1 < γ) (hg' : γ ≤ 2) (hs : 0 < s) :
    Fits γ (fun N => K*allowance (3*s) N) (threshold γ s) := by
  have hp := zero_lt_one.trans hg
  have hx := log_pos hg
  have ht := (tendsto_rpow_atTop hs).comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually (eventually_ge_atTop (8*K/(log γ)^(2+3*s))),
    eventually_gt_atTop 0] with j hj hj' N h₁ h₂
  have hn : 0 < (N:ℝ) := (pow_pos hp j).trans_le h₁
  have ha := log_le_log (by positivity) h₁
  rw [log_pow] at ha
  have hb := rpow_le_rpow (by positivity) ha (by positivity : 0 ≤ 2+3*s)
  rw [mul_rpow (by positivity) hx.le] at hb
  have hc := (div_le_iff₀ (by positivity : 0 < (log γ)^(2+3*s))).mp hj
  have hd : (N:ℝ) ≤ 2*γ^j := by rw [pow_succ'] at h₂; nlinarith [pow_pos hp j]
  unfold allowance threshold
  trans 2*(K*((2*γ^j)^2 / ((j:ℝ)^(2+3*s)*(log γ)^(2+3*s))))
  · gcongr
  rw [show 2+3*s=2+2*s+s by ring,rpow_add (by positivity : 0 < (j:ℝ))]
  field_simp
  rw [show 2*(1+s)+s=2+3*s by ring]
  dsimp at hc
  linarith

theorem log_control (hK : 0 < K) (he : 0 < ε) :
    ∀ᵐ x ∂volume, x ∈ Set.Ico (0:ℝ) 1 →
      Controls x (fun N => K*allowance ε N) := by
  let s := ε/3
  have hs : 0 < s := by unfold s; positivity
  have h : ε = 3*s := by unfold s; ring
  rw [h]
  change ∀ᵐ x ∂(volume : Measure ℝ).toOuterMeasure, _
  refine test_control fun k neg => ?_
  have hd : tolerance k ≤ 1 := by
    have ht := base_le k
    unfold base at ht
    linarith
  exact ⟨_,log_fit hK (base_gt k) (base_le k) hs,
    log_test (base_gt k) (base_le k) (tolerance_pos k) hd hs neg⟩

end Spectrum

end BeyondBox.Pairs
