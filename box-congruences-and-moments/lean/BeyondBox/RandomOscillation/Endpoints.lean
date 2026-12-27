module

public import BeyondBox.RandomOscillation.Environment
public import Mathlib.Probability.Kernel.CondDistrib

/-!
# Recovery of the conditioning variables and the joint path law
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory BeyondBox.ProductDensity
open scoped Classical

namespace BeyondBox.RandomOscillation

open scoped ProbabilityTheory

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {l : ℕ}

/-- The sequence observed in C08, obtained from the path itself. -/
def endpoints (l : ℕ) (P : ℕ → ℝ) (j : ℕ) : ℝ :=
  P ((l+1)*(j+1)) / P ((l+1)*j)

lemma measurable_endpoints (l : ℕ) : Measurable (endpoints l) :=
  Measurable.of_eval fun _ => (measurable_pi_apply _).div (measurable_pi_apply _)

lemma rebuild_endpoint (y : ℕ → ℝ) (w : ℕ → Fin l → ℝ) (j : ℕ) :
    rebuild y w ((l+1)*j) = path y j := by
  simpa [slot, inside] using rebuild_slot y w j (0 : Fin (l+1))

lemma recover_endpoints {y : ℕ → ℝ} (hy : ∀ j, 0 < y j) (w : ℕ → Fin l → ℝ) :
    endpoints l (rebuild y w) = y := by
  funext j
  have hp : 0 < path y j := prod_pos fun _ _ => hy _
  rw [endpoints, rebuild_endpoint, rebuild_endpoint]
  unfold path at *
  rw [prod_range_succ, mul_div_cancel_left₀ _ hp.ne']

/-- A path kernel that reconstructs independent interiors is a disintegration
over the *actual* block-product observation. The joint identity makes the
conditioning interpretation unambiguous. -/
theorem joint_path_law (hp : ∀ᵐ u ∂μ, 0 < u)
    {θ : Kernel (ℕ → ℝ) (ℕ → ℝ)} [IsMarkovKernel θ]
    (hmix : θ ∘ₘ iid (blockLaw μ l).fst = (iid μ).map path)
    (ht : ∀ᵐ y ∂iid (blockLaw μ l).fst, θ y =
      (Measure.infinitePi (fun j => (blockLaw μ l).condKernel (y j))).map (rebuild y)) :
    iid (blockLaw μ l).fst ⊗ₘ θ =
      ((iid μ).map path).map (fun P => (endpoints l P,P)) := by
  have hobs : Measurable fun P => (endpoints l P,P) :=
    (measurable_endpoints _).prodMk measurable_id
  have hpos : ∀ᵐ y ∂iid (blockLaw μ l).fst, ∀ j, 0 < y j := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => (blockLaw μ l).fst) j
      ).quasiMeasurePreserving.ae (blockLaw_pos hp _)
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply hobs hs, ← hmix,
    Measure.bind_apply (hobs hs) θ.aemeasurable]
  apply lintegral_congr_ae
  filter_upwards [hpos, ht] with y hy hθ
  have hrec : ∀ᵐ P ∂θ y, endpoints l P = y := by
    rw [hθ]
    apply (ae_map_iff measurable_rebuild.of_uncurry_left.aemeasurable
      (measurableSet_eq_fun (measurable_endpoints l) measurable_const)).mpr
    exact ae_of_all _ (recover_endpoints hy)
  apply measure_congr
  filter_upwards [hrec] with P hP
  simp only [Set.mem_preimage, hP]

/-- The endpoint distribution and the associated regular conditional law. -/
abbrev endpointLaw (μ : Measure ℝ) [IsProbabilityMeasure μ] (l : ℕ) :=
  ((iid μ).map path).map (endpoints l)

abbrev endpointKernel (μ : Measure ℝ) [IsProbabilityMeasure μ] (l : ℕ) :=
  condDistrib id (endpoints l) ((iid μ).map path)

lemma endpoint_mix (μ : Measure ℝ) [IsProbabilityMeasure μ] (l : ℕ) :
    endpointKernel μ l ∘ₘ endpointLaw μ l = (iid μ).map path := by
  unfold endpointKernel endpointLaw
  rw [condDistrib_comp_map (measurable_endpoints l).aemeasurable aemeasurable_id, Measure.map_id]

lemma endpoint_identification {θ : Kernel (ℕ → ℝ) (ℕ → ℝ)} [IsMarkovKernel θ]
    (h : iid (blockLaw μ l).fst ⊗ₘ θ =
      ((iid μ).map path).map (fun P => (endpoints l P,P))) :
    endpointLaw μ l = iid (blockLaw μ l).fst ∧
      endpointKernel μ l =ᵐ[endpointLaw μ l] θ := by
  have hfst := congrArg Measure.fst h
  rw [Measure.fst_compProd] at hfst
  have hm : iid (blockLaw μ l).fst = endpointLaw μ l :=
    hfst.trans (Measure.fst_map_prodMk (measurable_endpoints l) measurable_id)
  refine ⟨hm.symm, condDistrib_ae_eq_of_measure_eq_compProd_of_measurable
    (measurable_endpoints l) measurable_id ?_⟩
  exact h.symm.trans (congrArg (fun β => β ⊗ₘ θ) hm)

end BeyondBox.RandomOscillation
