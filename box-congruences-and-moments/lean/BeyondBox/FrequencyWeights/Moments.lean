module

public import BeyondBox.FrequencyWeights.Prefix

/-!
# Summing the finite frequency ranges in the fixed and maximal discrepancy estimates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FrequencyWeights

open BeyondBox.Pairs.Size BeyondBox.Pairs.Variance

/-- The moment estimate in the form of B08, equation (centmom), with
θ = 1/κ and an explicit common loss D. The cutoff M is arbitrary. -/
theorem weighted_centmom {f : ℕ → ℝ} {M j : ℕ} {p D N θ : ℝ} (hj : 1 ≤ j)
    (hp : 0 < p) (hD : 0 ≤ D) (hN : 0 < N) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hf : ∀ h ∈ segmentN M, 0 ≤ f h)
    (hb : ∀ m ∈ segmentN M, ∑ h ∈ segmentN m, f h ≤
      D*N^j * ((m:ℝ) + ((m:ℝ)^(1-θ) * N^(1-2*θ))^j)) :
    ∑ h ∈ segmentN M, min p (1/(h:ℝ)) ^ j * f h ≤
      (1 + (j:ℝ)*H M) * D * (N^j*p^(j-1) + N^((2-2*θ)*(j:ℝ))*p^(θ*(j:ℝ))) := by
  have he : N^((2-2*θ)*(j:ℝ)) = N^j * (N^(1-2*θ))^j := by
    rw [show (2-2*θ)*(j:ℝ) = j+(1-2*θ)*(j:ℝ) by ring,
      Real.rpow_add hN, Real.rpow_natCast, Real.rpow_mul_natCast hN.le]
  have hb' (m : ℕ) (hm : m ∈ segmentN M) :
      ∑ h ∈ segmentN m, f h ≤ D*N^j*(m:ℝ) + D*N^((2-2*θ)*(j:ℝ))*(m:ℝ)^((1-θ)*(j:ℝ)) := by
    refine (hb m hm).trans_eq ?_
    rw [he, mul_pow, Real.rpow_mul_natCast (Nat.cast_nonneg m)]
    ring
  refine (weighted_prefix hj hp (by positivity) (by positivity) hθ hθ' hf hb').trans_eq ?_
  ring

/-- An aggregate second moment bound controls the total over a finite
family. No bound for the individual blocks is required. -/
theorem weighted_blocks_of_prefix {ι : Type*} {s : Finset ι} {f : ℕ → ι → ℝ}
    {M : ℕ} {p A B θ : ℝ}
    (hp : 0 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hb : ∀ m ∈ segmentN M, ∑ h ∈ segmentN m, ∑ b ∈ s, (f h b)^2 ≤
      A*(m:ℝ) + B*(m:ℝ)^(2-2*θ)) :
    ∑ b ∈ s, ∑ h ∈ segmentN M, min p (1/(h:ℝ)) ^ 2 * (f h b)^2 ≤
      (1 + 2*H M) * (A*p + B*p^(2*θ)) := by
  rw [sum_comm]
  simp_rw [← mul_sum]
  exact weighted_prefix_two hp hA hB hθ hθ'
    (fun h _ => sum_nonneg fun b _ => sq_nonneg (f h b)) hb

/-- The finite Parseval majorant at one block length, from (blocksum).
The input is ordered by frequency and the output is ordered by block. -/
theorem weighted_blocksum {ι : Type*} {s : Finset ι} {f : ℕ → ι → ℝ}
    {M : ℕ} {p D X θ : ℝ}
    (hp : 0 < p) (hD : 0 ≤ D) (hX : 0 < X) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hb : ∀ m ∈ segmentN M, ∑ h ∈ segmentN m, ∑ b ∈ s, (f h b)^2 ≤
      D*X^2 * ((m:ℝ) + (m:ℝ)^(2-2*θ) * X^(2-4*θ))) :
    ∑ b ∈ s, ∑ h ∈ segmentN M, min p (1/(h:ℝ)) ^ 2 * (f h b)^2 ≤
      (1 + 2*H M) * D * (X^2*p + X^(4-4*θ)*p^(2*θ)) := by
  have he : X^(4-4*θ) = X^2 * X^(2-4*θ) := by
    rw [show 4-4*θ = 2+(2-4*θ) by ring, Real.rpow_add hX, Real.rpow_two]
  have hb' (m : ℕ) (hm : m ∈ segmentN M) :
      ∑ h ∈ segmentN m, ∑ b ∈ s, (f h b)^2 ≤
        D*X^2*(m:ℝ) + D*X^(4-4*θ)*(m:ℝ)^(2-2*θ) := by
    refine (hb m hm).trans_eq ?_
    rw [he]
    ring
  refine (weighted_blocks_of_prefix hp (by positivity) (by positivity) hθ hθ' hb').trans_eq ?_
  ring

/-- Summing all retained squared block majorants incurs exactly the
number of levels as an additional factor. -/
theorem weighted_levels {ι κ : Type*} {levels : Finset ι} {blocks : ι → Finset κ}
    {f : ι → ℕ → κ → ℝ} {M : ℕ} {p D X θ : ℝ}
    (hp : 0 < p) (hD : 0 ≤ D) (hX : 0 < X) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hb : ∀ l ∈ levels, ∀ m ∈ segmentN M,
      ∑ h ∈ segmentN m, ∑ b ∈ blocks l, (f l h b)^2 ≤
        D*X^2 * ((m:ℝ) + (m:ℝ)^(2-2*θ) * X^(2-4*θ))) :
    ∑ l ∈ levels, ∑ b ∈ blocks l, ∑ h ∈ segmentN M,
      min p (1/(h:ℝ)) ^ 2 * (f l h b)^2 ≤
      levels.card * ((1 + 2*H M) * D * (X^2*p + X^(4-4*θ)*p^(2*θ))) := by
  refine (sum_le_sum fun l hl => weighted_blocksum hp hD hX hθ hθ' (hb l hl)).trans_eq ?_
  rw [sum_const, nsmul_eq_mul]

end BeyondBox.FrequencyWeights
