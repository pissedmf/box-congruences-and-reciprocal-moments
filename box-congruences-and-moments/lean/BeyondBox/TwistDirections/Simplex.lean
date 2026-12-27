module
public import BeyondBox.TwistDirections.Geometry

public import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-!
# Interior and exterior cutoffs at the endpoint
-/

@[expose] public section

noncomputable section

open MeasureTheory Finset Filter
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped Topology

open BeyondBox.TwistAsymptotic

variable {n : ℕ} {L η : ℝ}

/-- Slightly tighter total cutoff preserving disjointness up to the endpoint. -/
def inner (J : Finset (Fin n)) (L η : ℝ) := region J (L-2*η) (1/4-η)

def outer (J : Finset (Fin n)) (L η : ℝ) := region J (L+η) (1/4+η)

theorem inner_subset_outer (J : Finset (Fin n)) (hη : 0 ≤ η) :
    inner J L η ⊆ outer J L η := by
  rintro x ⟨⟨hx,ht⟩,hJ⟩
  exact ⟨⟨hx, by linarith⟩, fun i hi => by linarith [hJ i hi]⟩

theorem inner_vol_limit (J : Finset (Fin (n+1))) (hL : 0 < L) (hl : L ≤ 1/2) :
    Tendsto (fun η => volume.real (inner J L η)) (𝓝[>] 0)
      (𝓝 (poly (n+1) J.card L)) := by
  let f := fun η => cutVolume (n+1) J.card (L-2*η) (1/4-η)
  have hf : Continuous f := by unfold f cutVolume; fun_prop
  have he : f 0 = poly (n+1) J.card L := by unfold f cutVolume poly; ring_nf
  rw [← he]
  refine (hf.continuousWithinAt (s := Set.Ioi 0) (x := 0)).congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (show 0 < L/2 by positivity)] with η hη
  exact (volume_region J (show 0 ≤ L-2*η by linarith [hη.2])
    (show L-2*η ≤ 2*(1/4-η) by linarith)).symm

theorem outer_vol_limit (J : Finset (Fin (n+1))) (hL : 0 < L) (hl : L ≤ 1/2) :
    Tendsto (fun η => volume.real (outer J L η)) (𝓝[>] 0)
      (𝓝 (poly (n+1) J.card L)) := by
  let f := fun η => cutVolume (n+1) J.card (L+η) (1/4+η)
  have hf : Continuous f := by unfold f cutVolume; fun_prop
  have he : f 0 = poly (n+1) J.card L := by unfold f cutVolume poly; ring_nf
  rw [← he]
  refine (hf.continuousWithinAt (s := Set.Ioi 0) (x := 0)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with η hη
  change 0 < η at hη
  exact (volume_region J (show 0 ≤ L+η by linarith)
    (show L+η ≤ 2*(1/4+η) by linarith)).symm

end BeyondBox.TwistDirections

/-!
# Convergence of the truncated real regions
-/

open MeasureTheory Filter Set
open scoped Classical

namespace BeyondBox.TwistDirections

open scoped Topology ENNReal

def realDomain (Q : ℝ × ℝ → ℝ) := {x | Q x ∈ Set.Ioc 0 1}

def realWindow (Q : ℝ × ℝ → ℝ) (η : ℝ) :=
  {x | Q x ∈ Set.Ioc (η^2) 1 ∧ η * ‖x‖ ≤ 1}

variable {Q : ℝ × ℝ → ℝ}

theorem measurable_window (hQ : Continuous Q) (η : ℝ) : MeasurableSet (realWindow Q η) :=
  (measurableSet_Ioc.preimage hQ.measurable).inter (measurableSet_le
    (measurable_const.mul measurable_norm) measurable_const)

theorem window_subset (Q : ℝ × ℝ → ℝ) (η : ℝ) :
    realWindow Q η ⊆ realDomain Q := fun _ h =>
  ⟨lt_of_le_of_lt (sq_nonneg η) h.1.1, h.1.2⟩

theorem area_limit (hQ : Continuous Q) (hfinite : volume (realDomain Q) ≠ ∞) :
    Tendsto (fun η => volume.real (realWindow Q η)) (𝓝[>] 0) (𝓝 (volume.real (realDomain Q))) := by
  have hm : MeasurableSet (realDomain Q) := measurableSet_Ioc.preimage hQ.measurable
  let f := (realDomain Q).indicator (fun _ => (1:ℝ))
  let g := fun η => (realWindow Q η).indicator (fun _ => (1:ℝ))
  have hf : Integrable f volume :=
    (integrable_indicator_iff hm).mpr (integrableOn_const hfinite)
  have hlim : ∀ x, Tendsto (fun η => g η x) (𝓝[>] 0) (𝓝 (f x)) := by
    intro x
    apply tendsto_const_nhds.congr'
    by_cases hx : x ∈ realDomain Q
    · have ha : Tendsto (fun t : ℝ => t^2) (𝓝[>] 0) (𝓝 0) := by
        simpa using ((continuous_pow 2 : Continuous (fun x : ℝ => x^2)).continuousWithinAt
          (x := 0) (s := Ioi 0)).tendsto
      have hb : Tendsto (fun t : ℝ => t * ‖x‖) (𝓝[>] 0) (𝓝 0) := by
        have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
        simpa using hh.mul_const ‖x‖
      filter_upwards [ha.eventually (gt_mem_nhds hx.1), hb.eventually (gt_mem_nhds zero_lt_one)]
        with η hη hη'
      have hy : x ∈ realWindow Q η := ⟨⟨hη,hx.2⟩,hη'.le⟩
      simp [f,g,hx,hy]
    · exact Eventually.of_forall fun η => by
        simp [f,g,hx, show x ∉ realWindow Q η from fun h => hx (window_subset Q η h)]
  have hg : ∀ᶠ η in 𝓝[>] 0, AEStronglyMeasurable (g η) volume :=
    Eventually.of_forall fun η => aestronglyMeasurable_const.indicator (measurable_window hQ η)
  have hb : ∀ᶠ η in 𝓝[>] 0, ∀ᵐ x ∂volume, ‖g η x‖ ≤ f x := by
    refine Eventually.of_forall fun η => Eventually.of_forall fun x => ?_
    by_cases hx : x ∈ realWindow Q η
    · simp [g,f,hx,window_subset Q η hx]
    · by_cases h : x ∈ realDomain Q <;> simp [g,f,hx,h]
  have ht := tendsto_integral_filter_of_dominated_convergence f hg hb hf (Eventually.of_forall hlim)
  simpa only [g, f, integral_indicator_const _ hm,
    integral_indicator_const _ (measurable_window hQ _), smul_eq_mul, mul_one] using ht

end BeyondBox.TwistDirections
