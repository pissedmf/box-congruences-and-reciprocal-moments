module

public import BeyondBox.DivisorPoisson.Poisson

/-!
# High and low occupancy in one prime block
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DivisorPoisson

open MeasureTheory ProbabilityTheory Filter
open scoped NNReal Nat

variable {ι : Type*} [Fintype ι]

def enough (d : ℕ) : Set (ι → ℕ) := {v | d ≤ ∑ i, v i}

theorem norm_enough (w : ι → ℝ≥0) (a : ι → ℂ) (d : ℕ) {D : ℝ}
    (h1 : ∀ i, ‖a i‖ ≤ 1) (hD : 0 ≤ D) (hD' : D ≤ 1)
    (ha : ‖∑ i, (w i:ℂ) * a i‖ ≤ (∑ i, (w i:ℝ)) * D) :
    ‖∫ v in enough d, ∏ i, a i ^ v i ∂counts w‖ ≤ D^d := by
  let s (n : ℕ) := occupancy (ι := ι) (d+n)
  have he : enough d = ⋃ n, s n := by
    ext v
    simp only [enough, s, occupancy, Set.mem_ofPred_eq, Set.mem_iUnion]
    exact le_iff_exists_add
  have hm (n : ℕ) : MeasurableSet (s n) := (Set.to_countable _).measurableSet
  have hd : Pairwise (fun i j => Disjoint (s i) (s j)) := by
    intro i j hij
    refine Set.disjoint_left.mpr fun v hvi hvj => ?_
    exact hij (Nat.add_left_cancel (hvi.symm.trans hvj))
  have hi : Integrable (fun v : ι → ℕ => ∏ i, a i ^ v i) (counts w) := by
    refine Integrable.of_bound (measurable_of_countable _).aestronglyMeasurable 1 ?_
    refine Eventually.of_forall fun v => ?_
    rw [norm_prod]
    refine prod_le_one₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
    rw [norm_pow]
    exact pow_le_one₀ (norm_nonneg _) (h1 _)
  rw [he]
  have hc := hasSum_integral_iUnion hm hd
    (integrable_const (μ := counts w) (D^d)).integrableOn
  have hb := hasSum_integral_iUnion hm hd hi.integrableOn
  refine (hb.norm_le_of_bounded hc ?_).trans ?_
  · intro n
    rw [setIntegral_const, smul_eq_mul]
    exact (norm_counts_slice w a (d+n) ha).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one hD hD' (Nat.le_add_right d n)) measureReal_nonneg)
  · rw [setIntegral_const, smul_eq_mul]
    exact mul_le_of_le_one_left (pow_nonneg hD _) measureReal_le_one

theorem low_occupancy (w : ι → ℝ≥0) (d : ℕ) {z : ℝ} (hz : 0 < z) (hz' : z ≤ 1) :
    (counts w).real (enough d)ᶜ ≤
      Real.exp ((∑ i, (w i:ℝ)) * (z-1) - d * Real.log z) := by
  let H := ∑ i, w i
  let q : ℝ≥0 := ⟨(H:ℝ) * z, by positivity⟩
  have he : (enough (ι := ι) d)ᶜ = ⋃ n ∈ range d, occupancy n := by
    ext v
    simp [enough, occupancy]
  let C := Real.exp ((H:ℝ) * (z-1) - d * Real.log z)
  have hc : 0 < C := Real.exp_pos _
  have ht (n : ℕ) (hn : n ∈ range d) :
      (counts w).real (occupancy n) ≤ C * (Real.exp (-q) * q ^ n / ((n)! : ℝ)) := by
    rw [occupancy_mass, poissonMeasure_real_singleton]
    have hzpow := pow_le_pow_of_le_one hz.le hz' (mem_range.mp hn).le
    have hze : (z^d) * C * Real.exp (-(q:ℝ)) = Real.exp (-(H:ℝ)) := by
      unfold C
      rw [show z ^ d = Real.exp (d * Real.log z) by
        rw [Real.exp_natCast_mul, Real.exp_log hz], ← Real.exp_add, ← Real.exp_add]
      congr 1
      change _ + _ + -((H:ℝ) * z) = _
      ring
    change Real.exp (-(H:ℝ)) * (H:ℝ)^n / _ ≤ _
    rw [← hze]
    refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hzpow hc.le)
        (Real.exp_pos _).le) (by positivity)) (by positivity)).trans ?_
    change _ ≤ C * (Real.exp (-(q:ℝ)) * ((H:ℝ)*z)^n / ((n)!:ℝ))
    rw [mul_pow]
    exact le_of_eq (by ring)
  rw [he]
  refine (measureReal_biUnion_finset_le _ occupancy).trans
    ((sum_le_sum ht).trans ?_)
  rw [← mul_sum]
  have hsum := (hasSum_one_poissonMeasure q).summable.sum_le_tsum (range d) (fun _ _ => by positivity)
  rw [(hasSum_one_poissonMeasure q).tsum_eq] at hsum
  simpa [C, H] using (mul_le_mul_of_nonneg_left hsum hc.le)

end BeyondBox.DivisorPoisson
