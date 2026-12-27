module

public import BeyondBox.ProductDensity.Bands
public import Mathlib.Probability.StrongLaw
public import Mathlib.Probability.Independence.InfinitePi

/-!
# Strong laws and summability of multiplier paths
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory ProbabilityTheory Real BeyondBox.ProductDensity
open scoped Classical

namespace BeyondBox.RandomOscillation

open scoped Topology

abbrev iid {E : Type*} [MeasurableSpace E] (β : Measure E) [IsProbabilityMeasure β] :=
  Measure.infinitePi (fun _ : ℕ => β)

variable {β : Measure ℝ} [IsProbabilityMeasure β] {B δ η : ℝ} {l : ℕ}

lemma empirical_mean {f : ℝ → ℝ} (hm : Measurable f) (hf : Integrable f β) :
    ∀ᵐ y ∂iid β, Tendsto (fun n : ℕ => (∑ j ∈ range n, f (y j))/n)
      atTop (𝓝 (∫ u, f u ∂β)) := by
  let X := fun i : ℕ => fun y : ℕ → ℝ => f (y i)
  have hh (i : ℕ) : MeasurePreserving (Function.eval i) (iid β) β :=
    measurePreserving_eval_infinitePi _ i
  have hi : iIndepFun X (iid β) := iIndepFun_infinitePi
    (X := fun _ : ℕ => f) (fun _ => hm)
  have hid (i : ℕ) : IdentDistrib (X i) (X 0) (iid β) (iid β) := by
    have he : IdentDistrib (Function.eval i : (ℕ → ℝ) → ℝ) (Function.eval 0) (iid β) (iid β) :=
      ⟨(hh i).measurable.aemeasurable, (hh 0).measurable.aemeasurable,
        (hh i).map_eq.trans (hh 0).map_eq.symm⟩
    exact he.comp hm
  have h := strong_law_ae_real X ((hh 0).integrable_comp_of_integrable hf)
    (fun _ _ hij => hi.indepFun hij) hid
  have heq : (∫ y, X 0 y ∂iid β) = ∫ u, f u ∂β := by
    calc
      _ = ∫ u, f u ∂((iid β).map (Function.eval 0)) :=
        (integral_map (hh 0).measurable.aemeasurable hm.aestronglyMeasurable).symm
      _ = _ := by rw [(hh 0).map_eq]
  rwa [heq] at h

lemma path_mul_tendsto (hpos : ∀ᵐ u ∂β, 0 < u) (hint : Integrable log β)
    (hB : -B < ∫ u, log u ∂β) :
    ∀ᵐ y ∂iid β, Tendsto (fun j : ℕ => path y j * exp (B*j)) atTop atTop := by
  have hy : ∀ᵐ y ∂iid β, ∀ j, 0 < y j := by
    rw [ae_all_iff]
    intro j
    exact (measurePreserving_eval_infinitePi (fun _ : ℕ => β) j).quasiMeasurePreserving.ae hpos
  filter_upwards [hy, empirical_mean measurable_log hint] with y hy hmean
  obtain ⟨s,hs,hs'⟩ := exists_between hB
  have ht := tendsto_exp_atTop.comp
    (tendsto_natCast_atTop_atTop.const_mul_atTop (show 0 < s+B by linarith))
  refine tendsto_atTop_mono' atTop ?_ ht
  filter_upwards [hmean.eventually (lt_mem_nhds hs'), eventually_gt_atTop 0] with j hj hj0
  have hsum := (lt_div_iff₀ (show 0 < (j:ℝ) by positivity)).mp hj
  have hpath : path y j = exp (∑ i ∈ range j, log (y i)) := by
    rw [exp_sum]
    exact prod_congr rfl fun i _ => (exp_log (hy i)).symm
  change exp ((s+B) * j) ≤ path y j * exp (B*j)
  rw [hpath, ← exp_add, exp_le_exp]
  linarith

/-- The summability event on path space contains the measurable event of
eventual geometric decay, which itself has full measure. -/
theorem ae_summable_path {μ : Measure ℝ} [IsProbabilityMeasure μ]
    (hp : ∀ᵐ u ∂μ, 0 < u) (hint : Integrable log μ) (hmean : (∫ u, log u ∂μ) < 0) :
    ∀ᵐ P ∂((iid μ).map path), Summable P := by
  obtain ⟨s,hs,hs0⟩ := exists_between hmean
  let A := {P : ℕ → ℝ | ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ‖P n‖ ≤ exp s ^ n}
  have hA : MeasurableSet A := by
    have heq : A = ⋃ N : ℕ, ⋂ n : ℕ, ⋂ _ : N ≤ n, {P : ℕ → ℝ | ‖P n‖ ≤ exp s ^ n} := by
      ext P
      simp [A]
    rw [heq]
    refine MeasurableSet.iUnion fun N => MeasurableSet.iInter fun n =>
      MeasurableSet.iInter fun _ => ?_
    exact measurableSet_le (show Measurable (fun P : ℕ → ℝ => P n)
      from measurable_pi_apply n).norm measurable_const
  have hpath : Measurable path := Measurable.of_eval fun n =>
    Finset.measurable_prod _ fun _ _ => measurable_pi_apply _
  have he : ∀ᵐ P ∂((iid μ).map path), P ∈ A := by
    apply (ae_map_iff (μ := iid μ) (p := fun P => P ∈ A) hpath.aemeasurable hA).mpr
    have hpos : ∀ᵐ y ∂iid μ, ∀ j, 0 < y j := by
      rw [ae_all_iff]
      intro j
      exact (measurePreserving_eval_infinitePi (fun _ : ℕ => μ) j).quasiMeasurePreserving.ae hp
    filter_upwards [hpos, empirical_mean measurable_log hint] with y hy hm
    apply eventually_atTop.mp
    filter_upwards [hm.eventually (gt_mem_nhds hs), eventually_gt_atTop 0] with n hn hn0
    have hsum := (div_lt_iff₀ (show 0 < (n:ℝ) by positivity)).mp hn
    have hprod : path y n = exp (∑ j ∈ range n, log (y j)) := by
      rw [exp_sum]
      exact prod_congr rfl fun i _ => (exp_log (hy i)).symm
    rw [hprod, Real.norm_eq_abs, abs_of_pos (exp_pos _), ← exp_natCast_mul, exp_le_exp]
    exact hsum.le.trans_eq (mul_comm _ _)
  filter_upwards [he] with P hP
  exact Summable.of_norm_bounded_eventually_nat
    (summable_geometric_of_lt_one (exp_pos s).le (exp_lt_one_iff.mpr hs0))
    (eventually_atTop.mpr hP)

end BeyondBox.RandomOscillation
