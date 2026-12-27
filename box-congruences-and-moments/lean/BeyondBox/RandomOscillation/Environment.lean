module

public import BeyondBox.RandomOscillation.GoodBlocks
public import BeyondBox.RandomOscillation.Rebuild
public import BeyondBox.RandomOscillation.Scale

/-!
# Endpoint drift, conditional laws and eventual good blocks
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real BeyondBox.ProductDensity
open scoped Classical

namespace BeyondBox.RandomOscillation

open scoped ProbabilityTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {l : ℕ}

lemma block_fst_prod (x : Fin (l+1) → ℝ) : (block x).1 = ∏ i, x i := by
  rw [block_fst, path, ← Fin.prod_univ_eq_prod_range]
  exact prod_congr rfl fun i _ => dite_eq_left i.isLt

lemma blockLaw_fst (μ : Measure ℝ) (l : ℕ) :
    (blockLaw μ l).fst = (blockInput μ (l+1)).map (fun x => (block x).1) := by
  rw [Measure.fst, blockLaw, Measure.map_map measurable_fst measurable_block]
  rfl

lemma blockLaw_pos (hp : ∀ᵐ u ∂μ, 0 < u) (l : ℕ) :
    ∀ᵐ u ∂(blockLaw μ l).fst, 0 < u := by
  rw [blockLaw_fst, ae_map_iff measurable_block.fst.aemeasurable measurableSet_Ioi]
  filter_upwards [blockInput_pos hp (l+1)] with x hx
  rw [block_fst_prod]
  exact prod_pos fun _ _ => hx _

lemma blockLaw_log (hp : ∀ᵐ u ∂μ, 0 < u) (hint : Integrable log μ) (l : ℕ) :
    Integrable log (blockLaw μ l).fst ∧
      (∫ u, log u ∂(blockLaw μ l).fst) = (l+1 : ℝ) * ∫ u, log u ∂μ := by
  have hlog : (fun x : Fin (l+1) → ℝ => log (block x).1) =ᵐ[blockInput μ (l+1)]
      fun x => ∑ i, log (x i) := by
    filter_upwards [blockInput_pos hp (l+1)] with x hx
    rw [block_fst_prod, Real.log_prod (fun i _ => (hx i).ne')]
  have hi (i : Fin (l+1)) : Integrable (fun x => log (x i)) (blockInput μ (l+1)) :=
    integrable_comp_eval hint
  rw [blockLaw_fst, integrable_map_measure measurable_log.aestronglyMeasurable
    measurable_block.fst.aemeasurable, integral_map measurable_block.fst.aemeasurable
    measurable_log.aestronglyMeasurable]
  constructor
  · exact (integrable_finsetSum _ (fun i _ => hi i)).congr hlog.symm
  · rw [integral_congr_ae hlog, integral_finsetSum _ (fun i _ => hi i)]
    have h (i : Fin (l+1)) : (∫ x, log (x i) ∂blockInput μ (l+1)) = ∫ u, log u ∂μ :=
      integral_comp_eval hint.aestronglyMeasurable
    simp [h]

namespace Rates

variable {m : ℕ} {p h b ρ M Δ χ : ℝ} (r : Rates m p h b ρ M Δ χ)

def Good (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℕ → ℝ) (J : ℕ) : Prop :=
  ∃ bad : Finset (Fin J), (bad.card : ℝ) ≤ r.η * J ∧
    ∀ j ∉ bad, ∀ z : Fin r.l → ℝ, ∀ i, r.cutoff j < |z i| →
      ‖osc ((blockLaw μ r.l).condKernel (y j.val))
        (fun q => path y j.val * z q)‖ ≤ exp (-r.d)

/-- Joint conditional law of all the interior vectors for a fixed endpoint
sequence. The path kernel below is its image under the reconstruction map. -/
abbrev interiors (μ : Measure ℝ) [IsProbabilityMeasure μ] (y : ℕ → ℝ) :=
  Measure.infinitePi (fun j => (blockLaw μ r.l).condKernel (y j))

theorem environment (ha : μ ≪ volume) (hp : ∀ᵐ u ∂μ, 0 < u)
    (hi : Integrable log μ) (hχ : 0 < χ) (he : (∫ u, log u ∂μ) = -χ) :
    ∃ θ : Kernel (ℕ → ℝ) (ℕ → ℝ), IsMarkovKernel θ ∧
      θ ∘ₘ iid (blockLaw μ r.l).fst = (iid μ).map path ∧
      ∀ᵐ y ∂iid (blockLaw μ r.l).fst,
        θ y = (r.interiors μ y).map (rebuild y) ∧
          (∀ᵐ P ∂θ y, Summable P) ∧ ∀ᶠ J in atTop, r.Good μ y J := by
  obtain ⟨θ,hθ,ht,hpath⟩ := path_disintegration μ r.l
  refine ⟨θ,hθ,hpath,?_⟩
  have hs : ∀ᵐ P ∂(θ ∘ₘ iid (blockLaw μ r.l).fst), Summable P := by
    rw [hpath]
    exact ae_summable_path hp hi (by rw [he]; exact neg_neg_of_pos hχ)
  obtain ⟨hint,hmean⟩ := blockLaw_log hp hi r.l
  have hgap : -r.B < ∫ u, log u ∂(blockLaw μ r.l).fst := by
    rw [hmean, he]
    unfold B
    linarith only [mul_lt_mul_of_pos_right r.above (show 0 < (r.l+1:ℝ) by positivity)]
  have hg := ae_good_blocks (blockLaw μ r.l).condKernel (conditional_ac ha hp r.l)
    (blockLaw_pos hp r.l) hint hgap (exp_pos (-r.d)) r.η_pos
  filter_upwards [Measure.ae_ae_of_ae_comp hs, hg] with y hy hy'
  exact ⟨ht y, hy, hy'⟩

end Rates

end BeyondBox.RandomOscillation
