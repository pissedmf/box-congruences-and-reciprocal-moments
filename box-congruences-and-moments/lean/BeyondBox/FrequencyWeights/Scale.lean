module

public import BeyondBox.FrequencyWeights.Integrated

/-!
# Absorbing the finite cutoff in the B08 moment bounds
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FrequencyWeights

open Pairs.Size Pairs.Variance

variable {ι β : Type*} {M : ℕ} {p C D X θ : ℝ}

/-- A quadratic list-size estimate costs at most the linear variance term
when the frequency cutoff is at least X^2 and the interval is wide enough. -/
theorem size_cutoff_le (hM : 0 < M) (hp : 1 / (M:ℝ) ≤ p)
    (hXM : X^2 ≤ (M:ℝ)) (C : ℝ) :
    (C*X^2/M)^2 ≤ C^2 * (X^2*p) := by
  have hm : 0 < (M:ℝ) := by exact_mod_cast hM
  calc
    _ = C^2 * (X^2 * (1/(M:ℝ))) * (X^2/M) := by ring
    _ ≤ C^2 * (X^2 * (1/(M:ℝ))) :=
      mul_le_of_le_one_right (by positivity) ((div_le_one hm).mpr hXM)
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hp (sq_nonneg _)) (sq_nonneg _)

/-- The second-moment estimate for one block length, with the cutoff
absorbed into the same two terms as the nonconstant frequencies. -/
theorem block_avg_of_scale (t : Finset β) (blocks : β → Finset ι) (ξ : ι → ℝ) (u : ℝ)
    (hM : 0 < M) (hp : 1 / (M:ℝ) ≤ p) (hp1 : p ≤ 1)
    (hX : 0 < X) (hXM : X^2 ≤ (M:ℝ)) (hD : 0 ≤ D) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hsize : ∑ b ∈ t, ((blocks b).card:ℝ) ≤ C*X^2)
    (hb : ∀ m ∈ segmentN M, ∑ h ∈ segmentN m, ∑ b ∈ t,
        ‖∑ i ∈ blocks b, (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖^2 ≤
      D*X^2 * ((m:ℝ) + (m:ℝ)^(2-2*θ) * X^(2-4*θ))) :
    ∑ b ∈ t, avg (fun y => (SelbergArc.count (blocks b) ξ y u p - (blocks b).card*p)^2) ≤
      16 * (C^2 + (1 + 2*H M)*D) * (X^2*p + X^(4-4*θ)*p^(2*θ)) := by
  have hpos : 0 < p := lt_of_lt_of_le (by positivity) hp
  have he : X^(4-4*θ) = X^2 * X^(2-4*θ) := by
    rw [show 4-4*θ = 2+(2-4*θ) by ring, Real.rpow_add hX, Real.rpow_two]
  have hb' (m : ℕ) (hm : m ∈ segmentN M) :
      ∑ h ∈ segmentN m, ∑ b ∈ t,
        ‖∑ i ∈ blocks b, (Real.fourierChar ((h:ℝ)*ξ i) : ℂ)‖^2 ≤
      D*X^2*(m:ℝ) + D*X^(4-4*θ)*(m:ℝ)^(2-2*θ) := by
    refine (hb m hm).trans_eq ?_
    rw [he]
    ring
  have hcut : (C*X^2/M)^2 ≤ C^2 * (X^2*p + X^(4-4*θ)*p^(2*θ)) :=
    (size_cutoff_le hM hp hXM C).trans (mul_le_mul_of_nonneg_left
      (le_add_of_nonneg_right (by positivity)) (sq_nonneg _))
  calc
    _ ≤ _ := block_avg_of_size t blocks ξ u hM hp hp1 (by positivity) (by positivity) hθ hθ'
      hsize hb'
    _ ≤ 16 * (C^2 * (X^2*p + X^(4-4*θ)*p^(2*θ)) +
        (1 + 2*H M)*(D*X^2*p + D*X^(4-4*θ)*p^(2*θ))) :=
      mul_le_mul_of_nonneg_left (add_le_add_left hcut _) (by norm_num)
    _ = _ := by ring

end BeyondBox.FrequencyWeights
