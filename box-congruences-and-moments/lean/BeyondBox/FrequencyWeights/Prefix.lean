module

public import BeyondBox.FrequencyWeights.Abel

/-!
# Weighted frequency bounds from two terms in the prefix estimates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FrequencyWeights

open BeyondBox.Pairs.Size BeyondBox.Pairs.Variance

/-- A linear prefix term and a power prefix term can both be controlled
at every truncation point. The exponent of p for the second term is θj. -/
theorem min_pow_prefix {p x A B θ : ℝ} {j : ℕ} (hj : 1 ≤ j)
    (hp : 0 < p) (hx : 0 < x) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hθ : 0 ≤ θ) (hθ' : θ ≤ 1) :
    min p (1/x) ^ j * (A*x + B*x^((1-θ)*(j:ℝ))) ≤
      A*p^(j-1) + B*p^(θ*(j:ℝ)) := by
  let u := min p (1/x)
  have hu : 0 < u := by unfold u; positivity
  have hup : u ≤ p := min_le_left _ _
  have hux : u*x ≤ 1 := (le_div_iff₀ hx).mp (min_le_right _ _)
  have hlin : u^j * x ≤ p^(j-1) := by
    calc
      _ = u^(j-1) * (u*x) := by rw [← mul_assoc, ← pow_succ, Nat.sub_add_cancel hj]
      _ ≤ u^(j-1) := mul_le_of_le_one_right (by positivity) hux
      _ ≤ _ := pow_le_pow_left₀ hu.le hup _
  have hpow : u^j * x^((1-θ)*(j:ℝ)) ≤ p^(θ*(j:ℝ)) := by
    have he : u^j = u^(θ*(j:ℝ)) * u^((1-θ)*(j:ℝ)) := by
      rw [← Real.rpow_add hu, show θ*(j:ℝ)+(1-θ)*(j:ℝ) = j by ring, Real.rpow_natCast]
    calc
      _ = u^(θ*(j:ℝ)) * (u*x)^((1-θ)*(j:ℝ)) := by
        rw [he, Real.mul_rpow hu.le hx.le, mul_assoc]
      _ ≤ u^(θ*(j:ℝ)) := mul_le_of_le_one_right (by positivity)
        (Real.rpow_le_one (by positivity) hux (mul_nonneg (sub_nonneg.mpr hθ') (by positivity)))
      _ ≤ _ := Real.rpow_le_rpow hu.le hup (by positivity)
  calc
    _ = A*(u^j * x) + B*(u^j * x^((1-θ)*(j:ℝ))) := by unfold u; ring
    _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_left hlin hA) (mul_le_mul_of_nonneg_left hpow hB)

/-- Finite summation of a nonnegative frequency majorant. The two terms
keep their different powers of p and the loss is at most logarithmic. -/
theorem weighted_prefix {f : ℕ → ℝ} {M j : ℕ} {p A B θ : ℝ} (hj : 1 ≤ j)
    (hp : 0 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hf : ∀ h ∈ segmentN M, 0 ≤ f h)
    (hb : ∀ m ∈ segmentN M, ∑ h ∈ segmentN m, f h ≤
      A*(m:ℝ) + B*(m:ℝ)^((1-θ)*(j:ℝ))) :
    ∑ h ∈ segmentN M, min p (1/(h:ℝ)) ^ j * f h ≤
      (1 + (j:ℝ)*H M) * (A*p^(j-1) + B*p^(θ*(j:ℝ))) := by
  refine sum_le_of_drop (by positivity) (by positivity) hf ?_ ?_
  · intro m hm
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (seg.mp hm).1
    simpa only [Nat.cast_add, Nat.cast_one] using min_pow_drop hp hm' j
  · intro m hm
    have hm' : 0 < (m:ℝ) := by exact_mod_cast (seg.mp hm).1
    exact (mul_le_mul_of_nonneg_left (hb m hm) (by positivity)).trans
      (min_pow_prefix hj hp hm' hA hB hθ hθ')

/-- A fully explicit logarithmic form of the summation bound. -/
theorem weighted_prefix_log {f : ℕ → ℝ} {M j : ℕ} {p A B θ : ℝ} (hj : 1 ≤ j)
    (hp : 0 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hf : ∀ h ∈ segmentN M, 0 ≤ f h)
    (hb : ∀ m ∈ segmentN M, ∑ h ∈ segmentN m, f h ≤
      A*(m:ℝ) + B*(m:ℝ)^((1-θ)*(j:ℝ))) :
    ∑ h ∈ segmentN M, min p (1/(h:ℝ)) ^ j * f h ≤
      (1 + (j:ℝ)*(2*Real.log (1+M))) * (A*p^(j-1) + B*p^(θ*(j:ℝ))) := by
  refine (weighted_prefix hj hp hA hB hθ hθ' hf hb).trans ?_
  exact mul_le_mul_of_nonneg_right
    (add_le_add_right (mul_le_mul_of_nonneg_left (H_le M) (by positivity)) _) (by positivity)

/-- The first absolute moment gives a term independent of p and a p^θ term. -/
theorem weighted_prefix_one {f : ℕ → ℝ} {M : ℕ} {p A B θ : ℝ}
    (hp : 0 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hf : ∀ h ∈ segmentN M, 0 ≤ f h)
    (hb : ∀ m ∈ segmentN M, ∑ h ∈ segmentN m, f h ≤
      A*(m:ℝ) + B*(m:ℝ)^(1-θ)) :
    ∑ h ∈ segmentN M, min p (1/(h:ℝ)) * f h ≤
      (1 + H M) * (A + B*p^θ) := by
  simpa using weighted_prefix (j := 1) le_rfl hp hA hB hθ hθ' hf (by simpa using hb)

/-- The second moment, in the form used both for a single list and for
the sum over all blocks of one fixed length. -/
theorem weighted_prefix_two {f : ℕ → ℝ} {M : ℕ} {p A B θ : ℝ}
    (hp : 0 < p) (hA : 0 ≤ A) (hB : 0 ≤ B) (hθ : 0 ≤ θ) (hθ' : θ ≤ 1)
    (hf : ∀ h ∈ segmentN M, 0 ≤ f h)
    (hb : ∀ m ∈ segmentN M, ∑ h ∈ segmentN m, f h ≤
      A*(m:ℝ) + B*(m:ℝ)^(2-2*θ)) :
    ∑ h ∈ segmentN M, min p (1/(h:ℝ)) ^ 2 * f h ≤
      (1 + 2*H M) * (A*p + B*p^(2*θ)) := by
  have he : (1-θ)*2 = 2-2*θ := by ring
  simpa [mul_comm θ 2] using
    weighted_prefix (j := 2) (by decide) hp hA hB hθ hθ' hf (by simpa [he] using hb)

end BeyondBox.FrequencyWeights
