module

public import Mathlib.MeasureTheory.Integral.Bochner.Set

/-!
# Integrating finite profile and exceptional covers
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Filter
open scoped Classical

namespace BeyondBox.RandomOscillation

variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- A finite cover estimate with a separate error term. It needs only outer
measures of the regions. In particular, the profile need not be supplied as
a measurable function. -/
lemma integral_le_cover [IsFiniteMeasure μ] (s : Finset ι) (A : ι → Set Ω) (C : ι → ℝ)
    {f : Ω → ℝ} {e B : ℝ} (he : 0 ≤ e) (hf : ∀ x, 0 ≤ f x)
    (hC : ∀ i, 0 ≤ C i) (hh : ∀ i ∈ s, μ.real (A i) * C i ≤ B)
    (h : ∀ᵐ x ∂μ, f x ≤ e ∨ ∃ i ∈ s, x ∈ A i ∧ f x ≤ C i) :
    (∫ x, f x ∂μ) ≤ μ.real Set.univ * e + s.card * B := by
  let g (i : ι) := (toMeasurable μ (A i)).indicator (fun _ => C i)
  have hg (i : ι) : Integrable (g i) μ :=
    (integrable_const _).indicator (measurableSet_toMeasurable _ _)
  have h0 (i : ι) (x : Ω) : 0 ≤ g i x := by
    unfold g
    exact Set.indicator_nonneg (fun _ _ => hC i) _
  have hsum : Integrable (fun x => ∑ i ∈ s, g i x) μ :=
    integrable_finsetSum _ fun i _ => hg i
  have hmajor : f ≤ᵐ[μ] fun x => e + ∑ i ∈ s, g i x := by
    filter_upwards [h] with x hx
    rcases hx with hx | ⟨i,hi,hx,hb⟩
    · exact le_add_of_le_of_nonneg hx (sum_nonneg fun i _ => h0 i x)
    · have heq : g i x = C i :=
        Set.indicator_of_mem (subset_toMeasurable μ _ hx) _
      rw [← heq] at hb
      exact le_add_of_nonneg_of_le he (hb.trans
        (single_le_sum (fun j _ => h0 j x) hi))
  have hpart (i : ι) (hi : i ∈ s) : (∫ x, g i x ∂μ) ≤ B := by
    unfold g
    rw [integral_indicator_const _ (measurableSet_toMeasurable _ _), smul_eq_mul]
    simpa only [Measure.real, measure_toMeasurable] using hh i hi
  refine (integral_mono_of_nonneg (Eventually.of_forall hf)
    ((integrable_const e).add hsum) hmajor).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const e) hsum, integral_const, smul_eq_mul,
    integral_finsetSum _ (fun i _ => hg i)]
  exact add_le_add le_rfl ((sum_le_sum hpart).trans (by simp))

end BeyondBox.RandomOscillation
