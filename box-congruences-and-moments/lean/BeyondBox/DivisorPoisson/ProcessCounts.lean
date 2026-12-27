module

public import BeyondBox.DivisorPoisson.Occupancy
public import BeyondBox.DivisorPoisson.Pattern
public import BeyondBox.DivisorPoisson.UniformBlock

/-!
# Finite-dimensional laws of the marked Poisson model
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open MeasureTheory ProbabilityTheory Real
open scoped NNReal

theorem real_preimage_le {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {μ : Measure Ω} {ν : Measure Ω'} [IsFiniteMeasure ν] {f : Ω → Ω'}
    (hf : MeasurePreserving f μ ν) (s : Set Ω') : μ.real (f ⁻¹' s) ≤ ν.real s := by
  apply ENNReal.toReal_mono (measure_ne_top _ _)
  exact (Measure.le_map_apply hf.measurable.aemeasurable s).trans_eq (by rw [hf.map_eq])

/-- The two prefix laws needed for the Poisson estimate. The count process and
the array of uniform block positions may be coupled arbitrarily. -/
structure ProcessLaw {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) (B : ℝ)
    (N : Ω → ℕ → ℕ) (Y : Ω → ℕ → ℕ → ℝ) : Prop where
  counts : ∀ J : ℕ, MeasurePreserving (fun ω (j : Fin J) => N ω j)
    μ (Measure.pi fun _ => poissonMeasure B.toNNReal)
  marks : ∀ J d : ℕ, MeasurePreserving (fun ω (j : Fin J) (i : Fin d) => Y ω j i)
    μ (Measure.pi fun _ => Measure.pi fun _ => blockLocation B)
  nonnegative : ∀ᵐ ω ∂μ, ∀ j i, 0 ≤ Y ω j i

theorem low_scalar (H : ℝ≥0) (d : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    (poissonMeasure H).real {n | n < d} ≤ Real.exp ((H:ℝ) * (z-1) - d * log z) := by
  let w := fun _ : Unit => H
  have he : (enough (ι := Unit) d)ᶜ = ⋃ n ∈ range d, occupancy n := by
    ext v
    simp [enough, occupancy]
  have hp : Set.PairwiseDisjoint (↑(range d)) (occupancy (ι := Unit)) := by
    intro i _ j _ hij
    exact Set.disjoint_left.mpr fun v hi hj => hij (hi.symm.trans hj)
  have h := low_occupancy w d hz hz'
  rw [he, measureReal_biUnion_finset hp (fun _ _ => (Set.to_countable _).measurableSet)] at h
  simp only [occupancy_mass, w, Fintype.sum_unique, sum_measureReal_singleton] at h
  rw [show {n | n < d} = (↑(range d) : Set ℕ) by ext; simp]
  exact h

namespace Rates

variable {r J : ℕ} {b : ℝ} (p : Rates r b 0)
  {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {N : Ω → ℕ → ℕ} {Y : Ω → ℕ → ℕ → ℝ}

def deficient (J : ℕ) (n : ℕ → ℕ) : Finset (Fin J) :=
  (p.active J).filter (fun j => n j < p.d)

theorem rare_counts (hl : ProcessLaw μ p.B N Y)
    (s : Finset (Fin J)) (h : J ≤ s.card * (p.m + 24)) :
    μ.real {ω | p.deficient J (N ω) = s} ≤ exp (-2 * (J:ℝ)) := by
  let t := exp (-2 * (p.m + 24 : ℝ))
  let W (j : Fin J) : Set ℕ := if j ∈ s then {n | n < p.d} else Set.univ
  have hin : {ω | p.deficient J (N ω) = s} ⊆
      (fun ω (j : Fin J) => N ω j) ⁻¹' (Set.univ.pi W) := by
    intro ω hω j _
    unfold W
    split
    · rename_i hj
      rw [← show p.deficient J (N ω) = s from hω] at hj
      exact (mem_filter.mp hj).2
    · exact Set.mem_univ _
  have hle (j : Fin J) (_ : j ∈ univ) :
      (poissonMeasure p.B.toNNReal).real (W j) ≤ if j ∈ s then t else 1 := by
    unfold W
    split
    · refine (low_scalar _ _ p.hz p.hz').trans (exp_le_exp.mpr ?_)
      rw [Real.coe_toNNReal _ p.hB.le]
      simpa only [sub_zero] using p.low
    · exact measureReal_le_one
  refine (measureReal_mono hin).trans ((real_preimage_le (hl.counts J) _).trans ?_)
  rw [measureReal_def, Measure.pi_pi, ENNReal.toReal_prod]
  refine (prod_le_prod₀ (fun _ _ => measureReal_nonneg) hle).trans ?_
  rw [← prod_filter, filter_mem_eq_inter, univ_inter, prod_const]
  unfold t
  rw [← exp_natCast_mul, exp_le_exp]
  have hh : (J:ℝ) ≤ (s.card:ℝ) * (p.m+24 : ℝ) := by exact_mod_cast h
  linarith

end Rates

end BeyondBox.DivisorPoisson
