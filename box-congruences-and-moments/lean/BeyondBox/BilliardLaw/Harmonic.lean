module

public import BeyondBox.BilliardLaw.Power

/-!
# The critical harmonic series and its smaller gauges
-/

@[expose] public section

noncomputable section

open Finset Filter Real
open scoped Classical

namespace BeyondBox.BilliardLaw

/-- The termwise comparison with the divergent logarithmic harmonic series
in the synthesis. Constants are independent of the level. -/
theorem critical_harmonic :
    ∃ A B : ℝ, 0 < A ∧ 0 < B ∧ ∀ᶠ i : ℕ in atTop,
      A * (1 / ((i : ℝ) * log i)) ≤ seriesTerm (logGauge 0) i ∧
      seriesTerm (logGauge 0) i ≤ B * (1 / ((i : ℝ) * log i)) := by
  obtain ⟨ψ,hψ,he,_⟩ := logGauge_extend (le_refl (0 : ℝ)) zero_le_one
  have h : Gauge (fun _ => 1) := ⟨fun _ _ => zero_lt_one, fun _ _ => le_rfl⟩
  let A := (log 2) ^ (2*c) * (1 / 2 : ℝ) ^ (3 : ℝ)
  let B := 1 / ((log 2) ^ (1 : ℝ) * (1 / 2 : ℝ) ^ (1 : ℝ))
  have hA : 0 < A := by unfold A; positivity
  refine ⟨A,B,hA,by unfold B; positivity,?_⟩
  have ht : Tendsto (fun i : ℕ => (2 : ℕ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  filter_upwards [nat_log_tendsto.eventually_gt_atTop 1, ht.eventually he,
    ht.eventually (nat_log_tendsto.eventually_gt_atTop 1)] with i hi hi' hi''
  obtain ⟨_,h₁,h₂⟩ := dyadic_squeeze h zero_le_one zero_le_one hi
  obtain ⟨_,h₃,h₄⟩ := dyadic_squeeze hψ (by linarith [c_pos] : 0 ≤ 2*c)
    (by norm_num : (0 : ℝ) ≤ 3) hi
  have hf : fine ψ (2*c) 3 (2^i) = fine (fun _ => 1) 1 1 (2^i) := by
    have h' := logGauge_fine (p := 0) hi''
    rw [add_zero] at h'
    exact (show fine ψ (2*c) 3 (2^i) = fine (logGauge 0) (2*c) 3 (2^i) by
      unfold fine; rw [hi']).trans h'
  have hc : coarse ψ (2*c) 3 i = seriesTerm (logGauge 0) i := by
    rw [coarse,seriesTerm,hi',show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,rpow_natCast]
  have hg : coarse (fun _ => 1) 1 1 i = 1 / ((i : ℝ) * log i) := by
    rw [coarse,rpow_one,rpow_one]
  rw [hf,hc] at h₃ h₄
  rw [hg] at h₁ h₂
  refine ⟨?_,h₃.trans h₂⟩
  have hp : 1 / ((i : ℝ) * log i) ≤ 1 / A * seriesTerm (logGauge 0) i := h₁.trans h₄
  rw [one_div A, le_inv_mul_iff₀ hA] at hp
  exact hp

/-- Reducing the exponent two by any positive real number yields convergence. -/
theorem lowered_converges {p : ℝ} (hp : 0 < p) :
    Summable (fun i => seriesTerm (logGauge p) (i+3)) := by
  have hq := lt_min hp zero_lt_one
  obtain ⟨ψ,hψ,he,hs⟩ := logGauge_extend hq.le (min_le_right _ _)
  have ht : Tendsto (fun i : ℕ => (2 : ℕ)^i) atTop atTop :=
    tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
  rw [← summable_criterion]
  refine eventual_comparison (hs.mpr hq) ?_
  filter_upwards [ht.eventually he, ht.eventually (nat_loglog_tendsto.eventually_ge_atTop 1),
    ht.eventually (nat_log_tendsto.eventually_gt_atTop 1)] with i hi h₁ h₂
  unfold dyadicTerm
  rw [hi]
  refine ⟨mul_nonneg (logGauge_pos h₂).le (sq_nonneg _), ?_⟩
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  exact div_le_div_of_nonneg_right
    (rpow_le_rpow_of_exponent_le h₁ (sub_le_sub_left (min_le_left p 1) _))
    (rpow_nonneg (log_natCast_nonneg _) _)
end BeyondBox.BilliardLaw
