module

public import BeyondBox.DivisorProfile.Ranking
public import BeyondBox.DivisorProfile.HK

/-!
# Transport from the canonical Poisson–Dirichlet law
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Topology
open scoped Classical

namespace BeyondBox.DivisorProfile

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {V : Ω → ℕ → ℝ}
    {n : ℝ → Ω → ℕ} {r : ℕ}

/-- Only the distribution of V is prescribed. The uniform sticks need not
be defined on the space carrying the arithmetic coupling. -/
def PDLaw (μ : Measure Ω) (V : Ω → ℕ → ℝ) := MeasurePreserving V μ poissonDirichlet

theorem PDWeights.law (h : PDWeights μ V) : PDLaw μ V := by
  obtain ⟨U,hu,he⟩ := h.weights
  have heq : V =ᵐ[μ] pdProcess ∘ U := by
    filter_upwards [he,h.ranked] with ω hω hr
    obtain ⟨e,hv⟩ := hω
    rw [hv] at hr ⊢
    exact (ordered_eq hr).symm
  refine ⟨Measurable.of_eval h.measurable, ?_⟩
  rw [Measure.map_congr heq, ← Measure.map_map measurable_pdProcess hu.measurable, hu.map_eq]
  rfl

theorem PDLaw.transfer (h : PDLaw μ V) {P : (ℕ → ℝ) → Prop}
    (hp : MeasurableSet {W | P W}) :
    (∀ᵐ ω ∂μ, P (V ω)) ↔ ∀ᵐ U ∂iid unitUniform, P (pdProcess U) := by
  have hv : MeasurePreserving V μ poissonDirichlet := h
  rw [← ae_map_iff hv.measurable.aemeasurable hp, hv.map_eq, poissonDirichlet,
    ae_map_iff measurable_pdProcess.aemeasurable hp]

theorem measurable_simplex :
    MeasurableSet {W : ℕ → ℝ | (∀ i, 0 ≤ W i) ∧ HasSum W 1 ∧ StrictAnti W} := by
  have hr : {W : ℕ → ℝ | StrictAnti W} =
      ⋂ i, ⋂ j, {W : ℕ → ℝ | i < j → W j < W i} := by
    ext W
    simp only [Set.mem_ofPred_eq,Set.mem_iInter]
    exact ⟨fun h _ _ hij => h hij, fun h _ _ hij => h _ _ hij⟩
  have hpos : MeasurableSet {W : ℕ → ℝ | ∀ i, 0 ≤ W i} := by
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  refine hpos.inter (MeasurableSet.inter
    (show MeasurableSet {W : ℕ → ℝ | HasSum W 1} from ?_)
    (show MeasurableSet {W : ℕ → ℝ | StrictAnti W} from ?_))
  · exact measurableSet_tendsto_fun (l := (atTop : Filter (Finset ℕ)))
      (f := fun s (W : ℕ → ℝ) => ∑ i ∈ s, W i)
      (fun s => Finset.measurable_fun_sum _ fun i _ => measurable_pi_apply i)
      (measurable_const (a := (1:ℝ)))
  · rw [hr]
    refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun j => ?_
    by_cases hij : i < j
    · simp only [hij, true_implies]
      exact measurableSet_lt (measurable_pi_apply j) (measurable_pi_apply i)
    · simp [hij]

theorem PDLaw.simplex (h : PDLaw μ V) :
    ∀ᵐ ω ∂μ, (∀ i, 0 ≤ V ω i) ∧ HasSum (V ω) 1 ∧ StrictAnti (V ω) :=
  (h.transfer measurable_simplex).mpr
    (pdProcess_ranked.simplex (pdProcess_order.mono fun _ h' => h'.1.antitone))

theorem PDLaw.coupled (h : PDLaw μ V) (hm : Matched μ n V) : FactorCoupling μ n V :=
  ⟨fun i => (measurable_pi_apply i).comp (show MeasurePreserving V μ poissonDirichlet from h).measurable,
    h.simplex,hm⟩

theorem PDLaw.positive (h : PDLaw μ V) (ha : ∀ᵐ ω ∂μ, admissible 2 (V ω)) :
    ∀ᵐ ω ∂μ, 0 < density 2 (V ω) 0 := by
  have hp : MeasurableSet {W : ℕ → ℝ | 0 < density 2 W 0} :=
    measurableSet_lt measurable_const (measurable_profile 2 0)
  exact (h.transfer hp).mpr
    (pdProcess_ranked.positive ((h.transfer (measurable_admissible 2)).mp ha))

theorem PDLaw.unsorted (h : PDLaw μ V) (ha : ∀ᵐ ω ∂μ, admissible r (V ω)) :
    ∀ᵐ U ∂iid unitUniform, admissible r (stick U) := by
  filter_upwards [(h.transfer (measurable_admissible r)).mp ha,pdProcess_order] with U hu he
  obtain ⟨e,hv⟩ := he.2
  rwa [hv,admissible_reindex] at hu

theorem PDLaw.canonical (h : PDLaw μ V) (ha : ∀ᵐ ω ∂μ, admissible r (V ω)) :
    ∀ᵐ W ∂poissonDirichlet, admissible r W := by
  rw [poissonDirichlet, ae_map_iff measurable_pdProcess.aemeasurable (measurable_admissible r)]
  exact (h.transfer (measurable_admissible r)).mp ha

end BeyondBox.DivisorProfile
