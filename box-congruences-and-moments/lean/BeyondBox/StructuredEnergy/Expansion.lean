module

public import BeyondBox.StructuredEnergy.Collision

/-!
# An explicit image-size bound from a collision bound
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

private theorem image_bound {n p M I E : ℝ} (hn : 0 < n) (hp : 0 < p) (hM : 0 < M)
    (hi : 0 ≤ I) (hc : (n * n) ^ 2 ≤ I * E)
    (h : E ≤ M * n ^ 2 * (1 + n ^ 2 / p)) :
    min (n ^ 2) p / (2 * M) ≤ I := by
  have hm : min (n ^ 2) p * (1 + n ^ 2 / p) ≤ 2 * n ^ 2 := by
    rw [mul_add, mul_one]
    have h₁ : min (n ^ 2) p * (n ^ 2 / p) ≤ p * (n ^ 2 / p) :=
      mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
    rw [mul_div_cancel₀ _ hp.ne'] at h₁
    linarith [min_le_left (n ^ 2) p]
  apply (div_le_iff₀ (by positivity : 0 < 2 * M)).mpr
  apply le_of_mul_le_mul_right _ (by positivity : 0 < (n * n) ^ 2)
  calc
    _ ≤ min (n ^ 2) p * (I * (M * n ^ 2 * (1 + n ^ 2 / p))) :=
      mul_le_mul_of_nonneg_left (hc.trans (mul_le_mul_of_nonneg_left h hi)) (by positivity)
    _ = I * M * n ^ 2 * (min (n ^ 2) p * (1 + n ^ 2 / p)) := by ring
    _ ≤ I * M * n ^ 2 * (2 * n ^ 2) := mul_le_mul_of_nonneg_left hm (by positivity)
    _ = _ := by ring

theorem image_lower {K : Type*} [DecidableEq K] {n p : ℕ} {A B : Finset K}
    {f : K → K → K} {M : ℝ} (ha : A.card = n) (hb : B.card = n) (hn : 0 < n)
    (hp : 0 < p) (hM : 0 < M)
    (h : ((outputs A B f).card : ℝ) ≤ M * (n : ℝ) ^ 2 * (1 + (n : ℝ) ^ 2 / p)) :
    min ((n : ℝ) ^ 2) p / (2 * M) ≤ (((A ×ˢ B).image fun w => f w.1 w.2).card : ℝ) := by
  apply image_bound (by exact_mod_cast hn) (by exact_mod_cast hp) hM (by positivity) _ h
  have hc := collisions_cauchy (A ×ˢ B) (fun w => f w.1 w.2)
  rw [card_product, ha, hb] at hc
  unfold outputs
  exact_mod_cast hc

end BeyondBox.StructuredEnergy
