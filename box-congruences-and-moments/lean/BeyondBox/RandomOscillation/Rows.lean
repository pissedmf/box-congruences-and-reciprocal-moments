module

public import BeyondBox.RandomOscillation.Expansion

/-!
# Independent rows under a common conditional law
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter
open scoped Classical

namespace BeyondBox.RandomOscillation

variable {Ω D : Type*} [MeasurableSpace Ω] [MeasurableSpace D]
  {m : ℕ} {μ : Measure Ω} {ν : Measure D}

/-- Expand the digit averages with independent rows. The environmental
integral is still complex when the order of integration is changed. -/
theorem G_le_integral_rows [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    {f : Ω → D → ℝ → ℂ} (hf : ∀ t, Measurable fun p : Ω × D => f p.1 p.2 t)
    (h1 : ∀ ω d t, ‖f ω d t‖ ≤ 1) (ξ : Fin m → ℝ) :
    G μ (fun ω t => ∫ d, f ω d t ∂ν) ξ ≤
      ∫ w : Fin m → D, ‖∫ ω, ∏ i, f ω (w i) (ξ i) ∂μ‖ ∂Measure.pi (fun _ => ν) := by
  let H (ω : Ω) (w : Fin m → D) := ∏ i, f ω (w i) (ξ i)
  have hmH : Measurable (Function.uncurry H) := by
    apply Finset.measurable_prod
    intro i _
    exact (hf (ξ i)).comp (measurable_fst.prodMk ((measurable_pi_apply i).comp measurable_snd))
  have hH : Integrable (Function.uncurry H) (μ.prod (Measure.pi (fun _ => ν))) := by
    refine Integrable.of_bound hmH.aestronglyMeasurable 1 (Eventually.of_forall ?_)
    intro p
    apply norm_prod_le_one
    intro i
    exact h1 _ _ _
  have he (ω : Ω) : (∏ i, ∫ d, f ω d (ξ i) ∂ν) =
      ∫ w, H ω w ∂Measure.pi (fun _ => ν) :=
    (integral_fintype_prod_eq_prod (E := fun _ : Fin m => D)
      (fun i d => f ω d (ξ i)) (μ := fun _ => ν)).symm
  unfold G
  simp_rw [he]
  rw [integral_integral_swap hH]
  exact norm_integral_le_integral_norm _

end BeyondBox.RandomOscillation
