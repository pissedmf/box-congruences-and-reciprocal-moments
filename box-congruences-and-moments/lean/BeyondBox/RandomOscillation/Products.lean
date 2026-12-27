module

public import BeyondBox.RandomOscillation.StrongLaw
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Independent finite prefixes and the conditional tail
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Finset
open scoped Classical

namespace BeyondBox.RandomOscillation

open scoped Topology

variable {V : Type*} [MeasurableSpace V] {κ : ℕ → Measure V}
  [∀ j, IsProbabilityMeasure (κ j)] {f : ℕ → V → ℂ}

lemma integral_prefix_prod (hm : ∀ j, Measurable (f j)) (n : ℕ) :
    (∫ w, ∏ j ∈ range n, f j (w j) ∂Measure.infinitePi κ) =
      ∏ j ∈ range n, ∫ v, f j v ∂κ j := by
  let g := fun w : ℕ → V => fun j : Fin n => w j.val
  let H := fun x : Fin n → V => ∏ j, f j.val (x j)
  have hg : Measurable g := Measurable.of_eval fun _ => measurable_pi_apply _
  have hH : Measurable H := measurable_prod _ fun j _ => (hm j.val).comp (measurable_pi_apply j)
  have he : (Measure.infinitePi κ).map g = Measure.pi (fun j : Fin n => κ j.val) := by
    rw [← Measure.infinitePi_eq_pi]
    exact Measure.map_infinitePi_infinitePi_of_inj Fin.val_injective
  simp_rw [← Fin.prod_univ_eq_prod_range]
  change (∫ w, H (g w) ∂Measure.infinitePi κ) = _
  rw [← integral_map hg.aemeasurable hH.aestronglyMeasurable, he]
  exact integral_fintype_prod_eq_prod (E := fun _ : Fin n => V) (fun j => f j.val)

/-- Approximate the entire Fourier phase by finite block products. Each
extra block has average of modulus at most one. Dominated convergence then
retains the savings from any fixed initial segment. -/
theorem norm_integral_tail {H : (ℕ → V) → ℂ} (hm : ∀ j, Measurable (f j))
    (h1 : ∀ j v, ‖f j v‖ ≤ 1)
    (ht : ∀ᵐ w ∂Measure.infinitePi κ, Tendsto
      (fun n => ∏ j ∈ range n, f j (w j)) atTop (𝓝 (H w))) (J : ℕ) :
    ‖∫ w, H w ∂Measure.infinitePi κ‖ ≤ ∏ j : Fin J, ‖∫ v, f j.val v ∂κ j.val‖ := by
  let F (n : ℕ) (w : ℕ → V) := ∏ j ∈ range n, f j (w j)
  have hF (n : ℕ) : Measurable (F n) :=
    Finset.measurable_prod _ fun j _ => (hm j).comp (measurable_pi_apply _)
  have hu (n : ℕ) (w : ℕ → V) : ‖F n w‖ ≤ 1 := by
    unfold F
    rw [norm_prod]
    exact prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => h1 j _)
  have hlim := tendsto_integral_of_dominated_convergence (F := F) (fun _ => 1)
    (fun n => (hF n).aestronglyMeasurable) (integrable_const _)
    (fun n => ae_of_all _ (hu n)) ht
  apply le_of_tendsto hlim.norm
  filter_upwards [eventually_ge_atTop J] with n hn
  change ‖∫ w, F n w ∂Measure.infinitePi κ‖ ≤ _
  unfold F
  rw [integral_prefix_prod hm, norm_prod, Fin.prod_univ_eq_prod_range
    (f := fun j => ‖∫ v, f j v ∂κ j‖)]
  refine prod_le_prod_of_subset_of_le_one₀ (range_mono hn) (fun _ _ => norm_nonneg _) ?_
  intro j _ _
  simpa using norm_integral_le_of_norm_le_const (μ := κ j)
    (f := f j) (C := 1) (ae_of_all _ (h1 j))

end BeyondBox.RandomOscillation
