module

public import BeyondBox.BranchFactors.Euler

/-!
# Mass at exact projective depth and the primitive Haar integral
-/

@[expose] public section

noncomputable section

open Finset Real Filter
open scoped Classical

namespace BeyondBox.BranchFactors

variable {p ω : ℝ} {m : ℕ} {ι : Type*} [Fintype ι]

/-- One simple projective root at depth at least k. -/
def atLeast (p : ℝ) (k : ℕ) := (1-p⁻¹) * p ^ (-(k:ℝ))

def exactDepth (p : ℝ) (k : ℕ) := atLeast p k - atLeast p (k+1)

theorem exactDepth_eq (hp : 2 ≤ p) (k : ℕ) :
    exactDepth p k = (1-p⁻¹)^2 * p ^ (-(k:ℝ)) := by
  have hp' : 0 < p := by linarith
  unfold exactDepth atLeast
  rw [Nat.cast_add,Nat.cast_one,neg_add, rpow_add hp',rpow_neg_one]
  ring

theorem depth_summable (hp : 2 ≤ p) : Summable (fun n : ℕ => exactDepth p (n+2)) := by
  have hp' : 0 < p := by linarith
  have hgeo := summable_geometric_of_lt_one (by positivity)
    (inv_lt_one_of_one_lt₀ (by linarith : 1 < p))
  refine ((hgeo.mul_left ((1-p⁻¹)^2 * p ^ (-(2:ℝ))))).congr ?_
  intro n
  rw [exactDepth_eq hp,Nat.cast_add,Nat.cast_ofNat,neg_add,rpow_add hp',rpow_neg hp'.le (n:ℝ),
    rpow_natCast,inv_pow]
  ring

theorem weighted_sum (hp : 2 ≤ p) (hw : 0 ≤ ω) (hθ : ω*m < 1) (c : Pattern m) :
    (∑' n : ℕ, exactDepth p (n+2) *
      p ^ (ω * ((c.index:ℝ) * ↑(n+2) - c.powerIndex (n+2)))) =
    (∑' n : ℕ, exactDepth p (n+2)) + (1-p⁻¹)^2 *
      ∑' n : ℕ, branchSeries p ω c.index c.powerIndex n := by
  rw [← tsum_mul_left,← (depth_summable hp).tsum_add
    ((c.series hp hw hθ).1.mul_left ((1-p⁻¹)^2))]
  refine tsum_congr fun n => ?_
  rw [exactDepth_eq hp]
  unfold branchSeries excess
  ring

/-- Starting with the primitive mass, isolate only depths at least two.
The lower depths have weight one because the defect vanishes there. -/
theorem good_formula (hp : 2 ≤ p) (hw : 0 ≤ ω) (hθ : ω*m < 1)
    (c : ι → Pattern m) (roots : ι → ℕ) (low : ℝ)
    (hlow : low + (∑ i, (roots i:ℝ) * ∑' n : ℕ, exactDepth p (n+2)) =
      1-p^(-2:ℝ)) :
    low + (∑ i, (roots i:ℝ) * ∑' n : ℕ, exactDepth p (n+2) *
      p ^ (ω * (((c i).index:ℝ) * ↑(n+2) - (c i).powerIndex (n+2)))) =
    goodIntegral p ω c roots := by
  unfold goodIntegral
  rw [← hlow,add_assoc,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [weighted_sum hp hw hθ (c i)]
  ring

end BeyondBox.BranchFactors
