module

public import BeyondBox.RandomOscillation.Decay
public import BeyondBox.RandomOscillation.StrongLaw

/-!
# Good blocks almost surely under the sequence of block products
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real BeyondBox.ProductDensity
open scoped Classical

namespace BeyondBox.RandomOscillation

open scoped Topology

variable {β : Measure ℝ} [IsProbabilityMeasure β] {B δ η : ℝ} {l : ℕ}

variable (κ : Kernel ℝ (Fin l → ℝ)) [IsMarkovKernel κ]

omit [IsMarkovKernel κ] in
/-- The exceptional set includes the finitely many times before the
endpoint products grow large, and the failures of conditional decay. -/
lemma eventually_few_bad {y : ℕ → ℝ} {k : ℕ} {v : ℝ} (hη : 0 < η)
    (hv : v < η/2)
    (hmean : Tendsto (fun n : ℕ => (∑ j ∈ range n, fails κ δ k (y j))/n)
      atTop (𝓝 v))
    (hprod : Tendsto (fun j : ℕ => path y j * exp (B*j)) atTop atTop) :
    ∀ᶠ J : ℕ in atTop, ∃ bad : Finset (Fin J), (bad.card : ℝ) ≤ η * J ∧
      ∀ j ∉ bad, ∀ z : Fin l → ℝ, ∀ i, exp (B*j.val) < |z i| →
        ‖osc (κ (y j.val)) (fun q => path y j.val * z q)‖ ≤ δ := by
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hprod.eventually (eventually_gt_atTop (k:ℝ)))
  filter_upwards [hmean.eventually (gt_mem_nhds hv), eventually_gt_atTop 0,
    tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ((N:ℝ)/(η/2)))]
    with J hJ hJ0 hj
  let s := univ.filter (fun j : Fin J => j.val < N)
  let t := univ.filter (fun j : Fin J => y j.val ∈ failure κ δ k)
  have hs : s.card ≤ N := by
    have hsub : s.image Fin.val ⊆ range N := by
      intro i hi
      obtain ⟨j,hj,rfl⟩ := mem_image.mp hi
      exact mem_range.mpr (mem_filter.mp hj).2
    simpa [card_image_of_injective _ Fin.val_injective] using card_le_card hsub
  have ht : (t.card : ℝ) = ∑ j ∈ range J, fails κ δ k (y j) := by
    rw [← Fin.sum_univ_eq_sum_range]
    simp [fails, Set.indicator, t]
  refine ⟨s ∪ t, ?_, ?_⟩
  · have hdt : (t.card : ℝ) < η/2*J := by
      rw [ht]
      exact (div_lt_iff₀ (show 0 < (J:ℝ) by positivity)).mp hJ
    have hds : (N:ℝ) ≤ η/2*J := (div_le_iff₀' (by positivity)).mp hj
    have hcard : ((s ∪ t).card : ℝ) ≤ (s.card : ℝ) + t.card := by
      exact_mod_cast card_union_le s t
    linarith [show (s.card : ℝ) ≤ N by exact_mod_cast hs]
  · intro j hj z i hi
    have h := not_or.mp (mt mem_union.mpr hj)
    have hN' : N ≤ j.val := le_of_not_gt fun hlt => h.1 (mem_filter.mpr ⟨mem_univ _,hlt⟩)
    have hk := hN _ hN'
    have hlarge : (k:ℝ) < |path y j.val * z i| := by
      rw [abs_mul]
      refine hk.trans_le ?_
      exact mul_le_mul (le_abs_self _) hi.le (exp_pos _).le (abs_nonneg _)
    exact le_of_not_gt fun he => h.2 (mem_filter.mpr
      ⟨mem_univ _, (fun q => path y j.val * z q), i, hlarge, he⟩)

/-- Almost every sequence of block products satisfies both good-block
conditions, with at most `ηJ` exceptions, eventually for all `J`. -/
theorem ae_good_blocks (ha : ∀ᵐ u ∂β, κ u ≪ volume) (hpos : ∀ᵐ u ∂β, 0 < u)
    (hint : Integrable log β) (hB : -B < ∫ u, log u ∂β) (hδ : 0 < δ) (hη : 0 < η) :
    ∀ᵐ y ∂iid β, ∀ᶠ J : ℕ in atTop, ∃ bad : Finset (Fin J), (bad.card : ℝ) ≤ η * J ∧
      ∀ j ∉ bad, ∀ z : Fin l → ℝ, ∀ i, exp (B*j.val) < |z i| →
        ‖osc (κ (y j.val)) (fun q => path y j.val * z q)‖ ≤ δ := by
  obtain ⟨k,hk⟩ := exists_cutoff κ ha hδ (half_pos hη)
  have hf := measurable_fails κ δ k
  have hi : Integrable (fails κ δ k) β :=
    Integrable.of_bound hf.aestronglyMeasurable 1 (ae_of_all _ (norm_fails_le κ δ k))
  filter_upwards [empirical_mean hf hi, path_mul_tendsto hpos hint hB] with y hy hy'
  exact eventually_few_bad κ hη hk hy hy'

end BeyondBox.RandomOscillation
