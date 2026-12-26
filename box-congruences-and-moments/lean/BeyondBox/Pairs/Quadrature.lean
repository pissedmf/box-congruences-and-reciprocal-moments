module

public import BeyondBox.Pairs.Packet
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Simultaneous Riemann sums for finitely many test points
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter MeasureTheory
open scoped Topology

namespace Fourier

variable {g : ℝ → ℂ} {ε Q : ℝ}

def quad (g : ℝ → ℂ) (Q : ℝ) (n : ℕ) :=
  ∑ i ∈ Finset.range n, (Q / n) • g (((i:ℝ)+1)*(Q/n))

theorem cell (hg : Continuous g) {a b d : ℝ} (hd : b - a = d) (hp : 0 < d)
    (hu : ∀ t ∈ Set.Ioc a b, ‖g t - g b‖ ≤ ε) :
    ‖(∫ t in a..b, g t) - d • g b‖ ≤ ε*d := by
  rw [← hd,← intervalIntegral.integral_const,
    ← intervalIntegral.integral_sub (hg.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _)]
  have hh : ∀ t ∈ Set.uIoc a b, ‖g t - g b‖ ≤ ε := by
    rw [Set.uIoc_of_le (by linarith)]
    exact hu
  simpa only [abs_of_pos (show 0 < b-a by linarith)] using
    intervalIntegral.norm_integral_le_of_norm_le_const (f := fun t => g t - g b) hh

theorem partition (hg : Continuous g) (hq : 0 < Q) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ‖(∫ t in (0:ℝ)..Q, g t) - quad g Q n‖ ≤ ε := by
  obtain ⟨δ,hδ,h⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous
      (s := Set.Icc 0 Q) hg.continuousOn) (ε/Q) (by positivity)
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_gt_atTop (Q/δ))]
    with n hn
  have hn' : 0 < (n:ℝ) := lt_trans (by positivity) hn
  let d := Q / n
  have hd : 0 < d := by unfold d; positivity
  have hd' : d < δ := (div_lt_iff₀ hn').mpr (by rwa [mul_comm,← div_lt_iff₀ hδ])
  let a (i : ℕ) := (i:ℝ) * d
  have hi (i : ℕ) : a (i+1) - a i = d := by simp [a,add_mul]
  have ha : a n = Q := mul_div_cancel₀ _ hn'.ne'
  have he' (i) (hit : i ∈ Finset.range n) :
      ‖(∫ t in a i..a (i+1), g t) - d • g (a (i+1))‖ ≤ (ε / Q)*d := by
    refine cell hg (hi i) hd ?_
    intro t ht
    obtain ⟨ht₀,ht₁⟩ := ht
    have hx : 0 ≤ a i := by unfold a; positivity
    have hy : a (i+1) ≤ Q := ha ▸
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (mem_range.mp hit)) hd.le
    have hz : dist t (a (i+1)) < δ := by
      rw [Real.dist_eq,abs_of_nonpos (by linarith)]
      linarith [hi i]
    rw [← dist_eq_norm]
    exact (h _ ⟨by linarith,by linarith⟩ _ ⟨by linarith,hy⟩ hz).le
  have hs := (norm_sum_le _ _).trans (sum_le_sum he')
  rw [sum_sub_distrib,intervalIntegral.sum_integral_adjacent_intervals
    (fun _ _ => hg.intervalIntegrable _ _),ha,sum_const,nsmul_eq_mul,card_range] at hs
  have hh : (n:ℝ) * (ε / Q * d) = ε := by unfold d; field_simp
  rw [hh] at hs
  simpa only [a,d,Nat.cast_zero,zero_mul,Nat.cast_add,Nat.cast_one,quad] using hs

end Fourier

end BeyondBox.Pairs
