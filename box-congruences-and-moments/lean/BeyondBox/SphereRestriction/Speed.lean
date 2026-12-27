module

public import BeyondBox.SphereRestriction.Arcs
public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
public import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
public import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-!
# A smooth inverse for arclength change of variables
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SphereRestriction

open Metric
open scoped Topology

variable {T : ℝ} {σ : ℝ → ℝ}

/-- Extend a positive speed from an interval while retaining positivity
everywhere. A single smooth cutoff suffices in dimension one. -/
private theorem extend_speed (hT : 0 ≤ T)
    (h : ∀ t ∈ Set.Icc (0:ℝ) T, ContDiffAt ℝ 1 σ t ∧ 0 < σ t) :
    ∃ v : ℝ → ℝ, ContDiff ℝ 1 v ∧ (∀ s, 0 < v s) ∧ Set.EqOn v σ (Set.Icc (0:ℝ) T) := by
  let U := {t | ContDiffAt ℝ 1 σ t ∧ 0 < σ t}
  have hu : IsOpen U := by
    refine isOpen_iff_mem_nhds.mpr ?_
    rintro t ⟨ht,hp⟩
    exact (ht.eventually (by decide)).and (ht.continuousAt.eventually (Ioi_mem_nhds hp))
  obtain ⟨δ, hδ, hsub⟩ := (isCompact_Icc (a := (0:ℝ)) (b := T)).exists_cthickening_subset_open
    hu (fun t ht => h t ht)
  let m := T / 2
  let b : ContDiffBump m := ⟨m+δ/4, m+δ/2, by unfold m; linarith, by linarith⟩
  have hball (t : ℝ) (ht : dist t m ≤ m+δ) : t ∈ U := by
    rw [Real.dist_eq, abs_le] at ht
    unfold m at ht
    by_cases h₀ : t < 0
    · exact hsub (mem_cthickening_of_dist_le _ _ _ _
        (show (0:ℝ) ∈ Set.Icc 0 T from ⟨le_rfl,hT⟩)
        (by rw [Real.dist_eq, abs_le]; constructor <;> linarith))
    by_cases h₁ : T < t
    · exact hsub (mem_cthickening_of_dist_le _ _ _ _
        (show T ∈ Set.Icc (0:ℝ) T from ⟨hT,le_rfl⟩)
        (by rw [Real.dist_eq, abs_le]; constructor <;> linarith))
    exact h _ ⟨not_lt.mp h₀, not_lt.mp h₁⟩
  let v (s : ℝ) := b s * σ s + (1 - b s)
  have hv (s : ℝ) (hs : s ∉ U) : v =ᶠ[𝓝 s] fun _ => 1 := by
    have hd : b.rOut < dist s m := by
      have hlt := lt_of_not_ge (mt (hball s) hs)
      change m+δ/2 < _
      linarith
    have hc : ContinuousAt (fun u => dist u m) s := by fun_prop
    filter_upwards [hc.eventually (Ioi_mem_nhds hd)] with u hu'
    simp [v, b.zero_of_le_dist (show b.rOut < dist u m from hu').le]
  refine ⟨v, contDiff_iff_contDiffAt.mpr ?_, ?_, ?_⟩
  · intro s
    by_cases hs : s ∈ U
    · exact (b.contDiffAt.mul hs.1).add (contDiffAt_const.sub b.contDiffAt)
    · exact contDiffAt_const.congr_of_eventuallyEq (hv s hs)
  · intro s
    by_cases hs : s ∈ U
    · by_cases hzero : b s = 0
      · simp [v, hzero]
      exact add_pos_of_pos_of_nonneg (mul_pos (lt_of_le_of_ne b.nonneg (Ne.symm hzero)) hs.2)
        (sub_nonneg.mpr b.le_one)
    rw [(hv s hs).self_of_nhds]
    exact zero_lt_one
  · intro t ht
    have hin : t ∈ closedBall m b.rIn := by
      rw [mem_closedBall, Real.dist_eq, abs_le]
      change -(m+δ/4) ≤ t-m ∧ t-m ≤ m+δ/4
      unfold m
      constructor <;> linarith [ht.1, ht.2]
    simp [v, b.one_of_mem_closedBall hin]

/-- The arclength map has a C² inverse near every point of its image.
A single inverse function works across the compact parameter interval. -/
theorem arclength_change (hT : 0 ≤ T)
    (h : ∀ t ∈ Set.Icc (0:ℝ) T, ContDiffAt ℝ 1 σ t ∧ 0 < σ t) :
    ∃ τ ρ : ℝ → ℝ, τ 0 = 0 ∧ StrictMono τ ∧ Continuous τ ∧
      (∀ t, ρ (τ t) = t) ∧
      ∀ t ∈ Set.Icc (0:ℝ) T, HasDerivAt τ (σ t) t ∧
        HasDerivAt ρ (σ t)⁻¹ (τ t) ∧ ContDiffAt ℝ 2 ρ (τ t) := by
  obtain ⟨v,hv,hp,he⟩ := extend_speed hT h
  let τ (t : ℝ) := ∫ s in (0:ℝ)..t, v s
  have hd (t : ℝ) : HasStrictDerivAt τ (v t) t := hv.continuous.integral_hasStrictDerivAt _ _
  have hder : deriv τ = v := funext fun t => (hd t).hasDerivAt.deriv
  have hc : ContDiff ℝ 2 τ := by
    refine (contDiff_succ_iff_deriv (n := 1)).mpr ⟨fun t => (hd t).hasDerivAt.differentiableAt,
      fun h => False.elim (by revert h; decide), ?_⟩
    rw [hder]
    exact hv
  have hm : StrictMono τ := strictMono_of_deriv_pos fun t => by rw [hder]; exact hp t
  let ρ := Function.invFun τ
  have hρ : ∀ t, ρ (τ t) = t := Function.leftInverse_invFun hm.injective
  refine ⟨τ, ρ, by simp [τ], hm, hc.continuous, hρ, ?_⟩
  intro t ht
  rw [← he ht]
  refine ⟨(hd t).hasDerivAt, ((hd t).to_local_left_inverse (hp t).ne'
    (Filter.Eventually.of_forall hρ)).hasDerivAt, ?_⟩
  have hloc := hc.contDiffAt.to_localInverse ((hd t).hasDerivAt.hasFDerivAt_equiv (hp t).ne')
    (by decide)
  apply hloc.congr_of_eventuallyEq
  filter_upwards [(hd t).eventually_right_inverse (hp t).ne'] with u hu
  exact (congrArg ρ hu).symm.trans (hρ _)

end BeyondBox.SphereRestriction
