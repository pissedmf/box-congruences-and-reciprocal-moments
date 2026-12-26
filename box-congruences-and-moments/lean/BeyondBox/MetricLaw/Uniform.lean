module

public import BeyondBox.MetricLaw.Full

/-!
# Uniform pair correlation down to logarithmic windows at the inverse-square scale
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

def MetricLaw (x : ℝ) := ∀ ε : ℝ, 0 < ε → ∀ a b : ℝ, a < b → ∀ δ : ℝ, 0 < δ →
  ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, (log N)^(2+ε)/(N:ℝ)^2 ≤ p → p ≤ cutoff a b →
    ∀ Q, Limit.ArcTest x (a*p) ((b-a)*p) Q →
      |counted N Q/(P N*p)-(b-a)| < δ

theorem off_one : ∀ᵐ x ∂volume, x ≠ (1:ℝ) := by simp [ae_iff]

theorem metric : ∀ᵐ x ∂volume, x ∈ Set.Icc (0:ℝ) 1 → MetricLaw x := by
  filter_upwards [all_log,off_one] with x hx h1 hu ε he a b hab δ hd
  have h := hx ⟨hu.1,hu.2.lt_of_ne h1⟩ ε he
  filter_upwards [h.arcs hab (by positivity : 0 < δ/8),eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (4*(b-a)/δ))]
    with N hh hn hN p hl hp Q hQ
  have ht : 1 < (N:ℝ) := by exact_mod_cast hn
  have hn' : (0:ℝ) < N := by linarith
  have hv := log_pos ht
  have hu' := lt_of_lt_of_le (by positivity) hl
  have hs : p⁻¹ ≤ allowance ε N := by
    have hi := one_div_le_one_div_of_le (by positivity) hl
    simpa only [one_div,inv_div,allowance] using! hi
  have hj := (div_le_iff₀ hd).mp hN
  exact normalize hn (hj.trans_eq (mul_comm ..)) (sub_nonneg.mpr hab.le) hu' hd
    (hh p hu' hs (small_room hu' hp) Q hQ)

def BelowTwo (x : ℝ) := ∀ t : ℝ, 0 < t → t < 2 → lawAt x t

theorem below_two : ∀ᵐ x ∂volume, x ∈ Set.Icc (0:ℝ) 1 → BelowTwo x := by
  have he (q : ℚ) : ∀ᵐ x ∂volume, x ∈ Set.Ico (0:ℝ) 1 →
      (0:ℝ) < q → (q:ℝ) < 2 → Uniform x q := by
    by_cases h : (0:ℝ) < q ∧ (q:ℝ) < 2
    · have hh : (volume : Measure ℝ) ≤ critical (dim q) := by
        rw [← hausdorffMeasure_real]
        exact comparison (dim_pos h.1) (dim_lt h.1 h.2)
      filter_upwards [ae_mono hh (power h.1 h.2)] with x hx hu _ _
      exact hx hu
    exact Eventually.of_forall fun _ _ ha hb => False.elim (h ⟨ha,hb⟩)
  filter_upwards [ae_all_iff.mpr he,off_one] with x hx h₁ hu t ht hl
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn hl
  exact ((hx q ⟨hu.1,hu.2.lt_of_ne h₁⟩ (ht.trans hq) hq').mono hq.le).law ht

theorem metric_and_ordered :
    ∀ᵐ x ∂volume, x ∈ Set.Icc (0:ℝ) 1 → MetricLaw x ∧
      ∀ t : ℝ, 0 < t → t < 2 → Ordered x t := by
  filter_upwards [metric,below_two] with x hx ht hu
  exact ⟨hx hu,fun _ a b => (ht hu _ a b).ordered⟩

end Spectrum

end BeyondBox.Pairs
