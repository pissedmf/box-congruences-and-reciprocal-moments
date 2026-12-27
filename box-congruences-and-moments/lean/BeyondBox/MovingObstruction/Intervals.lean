module

public import BeyondBox.MovingObstruction.Discrepancy
public import BeyondBox.MovingDimension.Base

/-!
# Failure for the same interval counts used in the dimension estimate
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.MovingDimension
open scoped Classical

namespace BeyondBox.MovingObstruction

open scoped Topology

variable {ι : Type*} {α C t y x p r : ℝ}
variable {S : ℕ → Finset ι} {w : ι → ℤ}

theorem symmetric_iff (hp : 0 < p) :
    (∃ z : ℤ, ∃ u ∈ Set.Icc (-r) r, x - y - z = u * p) ↔ Hits x y (r * p) := by
  constructor
  · rintro ⟨z, u, hu, hz⟩
    refine ⟨z, ?_⟩
    rw [hz, abs_mul, abs_of_pos hp]
    exact mul_le_mul_of_nonneg_right (abs_le.mpr hu) hp.le
  rintro ⟨z, hz⟩
  rw [abs_le] at hz
  refine ⟨z, (x - y - z) / p, ?_, (div_mul_cancel₀ _ hp.ne').symm⟩
  rw [Set.mem_Icc, le_div_iff₀ hp, div_le_iff₀ hp, neg_mul]
  exact hz

theorem symmetric_count (hp : 0 < p) (f : Finset ι) :
    intervalCount f (fun i => α * (w i : ℝ)) y p (Set.Icc (-r) r) =
      ((selected f w α y (r * p)).card : ℝ) := by
  unfold intervalCount selected
  simp_rw [symmetric_iff hp]
  rw [sum_boole]

/-- Failure at exactly the lower endpoint of the permitted scale range. -/
theorem interval_failure (hα : Irrational α) (h : ConverseRange α t) (hC : 0 < C)
    (hw : ∀ᶠ N in atTop, ∀ i ∈ S N, |(w i : ℝ)| ≤ C * (N : ℝ) ^ 2) (y : ℕ → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ¬ Tendsto (fun N : ℕ =>
      intervalCount (S N) (fun i => α * (w i : ℝ)) (y N) ((N : ℝ) ^ (-t)) (Set.Icc (-r) r) /
        ((S N).card * (N : ℝ) ^ (-t))) atTop (𝓝 (2 * r)) := by
  obtain ⟨r, hr, hf⟩ := cloud_failure (S := S) (w := fun _ => w) hα h hC hw y
  refine ⟨r, hr, fun ht => hf (ht.congr' ?_)⟩
  filter_upwards [eventually_gt_atTop 0] with N hN
  rw [statistic, symmetric_count (by positivity)]

theorem not_regular (hα : Irrational α) (h : ConverseRange α t) (hC : 0 < C)
    (hw : ∀ᶠ N in atTop, ∀ i ∈ S N, |(w i : ℝ)| ≤ C * (N : ℝ) ^ 2) (y : ℝ) :
    ¬ Regular S (fun i => α * (w i : ℝ)) t y := by
  obtain ⟨r, hr, hf⟩ := interval_failure hα h hC hw (fun _ => y)
  have ht := ((converseRange_iff hα).mp h).1
  have hp : 0 < cutoff (-r) r := by unfold cutoff; positivity
  have hd := (tendsto_rpow_neg_atTop ht).comp tendsto_natCast_atTop_atTop
  intro hreg
  apply hf
  rw [Metric.tendsto_nhds]
  intro ε hε
  have he := hreg (-r) r (by linarith) (Set.Icc (-r) r) Set.Ioo_subset_Icc_self
    (Set.Subset.refl _) ε hε
  filter_upwards [hd.eventually (ge_mem_nhds hp), he] with N hN hh
  rw [Real.dist_eq, show 2 * r = r - -r by ring]
  exact hh _ le_rfl hN

/-- In the converse range every point of the chosen fundamental domain is exceptional. -/
theorem all_exceptional (hα : Irrational α) (h : ConverseRange α t) (hC : 0 < C)
    (hw : ∀ᶠ N in atTop, ∀ i ∈ S N, |(w i : ℝ)| ≤ C * (N : ℝ) ^ 2) :
    exceptional S (fun i => α * (w i : ℝ)) t = Set.Ico 0 1 := by
  ext y
  exact ⟨fun hy => hy.1, fun hy => ⟨hy, not_regular hα h hC hw y⟩⟩

end BeyondBox.MovingObstruction
