module

public import BeyondBox.StructuredEnergy.Parseval

/-!
# Energy majorization by character sums, with the principal character separated
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.StructuredEnergy

open scoped Pointwise

variable {p : ℕ} [Fact p.Prime] {D W T : Finset (ZMod p)} {f : ZMod p → ℝ}

private theorem mixed_majorize (hT : 0 ∉ T) (hD : D ⊆ T) (hW : 0 ∉ W)
    (hf : ∀ x ∈ T, 0 ≤ f x) (hd : ∀ x ∈ D, 1 ≤ f x) :
    (p.totient : ℝ) * D.mulEnergy W ≤
      ∑ χ : DirichletCharacter ℂ p, ‖transform T id f χ‖ ^ 2 * ‖∑ w ∈ W, χ w‖ ^ 2 := by
  let v := fun x : ZMod p × ZMod p => x.1 * x.2
  let r := fun x : ZMod p × ZMod p => f x.1
  have hv : ∀ x ∈ T ×ˢ W, v x ≠ 0 := by
    intro x hx
    obtain ⟨hx₁,hx₂⟩ := mem_product.mp hx
    exact mul_ne_zero (fun h => hT (h ▸ hx₁)) (fun h => hW (h ▸ hx₂))
  have ht (χ : DirichletCharacter ℂ p) :
      transform (T ×ˢ W) v r χ = transform T id f χ * ∑ w ∈ W, χ w := by
    simp [transform, sum_mul_sum, sum_product, v, r, map_mul, mul_assoc]
  have he := weighted_parseval r hv
  simp_rw [ht, norm_mul, mul_pow] at he
  rw [he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hs : collisions (D ×ˢ W) v ⊆ collisions (T ×ˢ W) v := by
    unfold collisions
    exact filter_subset_filter _ (product_subset_product
      (product_subset_product hD Subset.rfl) (product_subset_product hD Subset.rfl))
  have heq : (collisions (D ×ˢ W) v).card = D.mulEnergy W := by
    rw [mulEnergy_eq_card_filter]
    apply congrArg Finset.card
    ext
    simp [v,collisions]
  rw [← heq]
  calc
    _ = ∑ _ ∈ collisions (D ×ˢ W) v, (1:ℝ) := by simp
    _ ≤ ∑ x ∈ collisions (D ×ˢ W) v, r x.1 * r x.2 := by
      refine sum_le_sum fun x hx => ?_
      obtain ⟨hx₁,hx₂⟩ := mem_product.mp (mem_filter.mp hx).1
      exact one_le_mul_of_one_le_of_one_le (hd _ (mem_product.mp hx₁).1)
        (hd _ (mem_product.mp hx₂).1)
    _ ≤ _ := by
      refine sum_le_sum_of_subset_of_nonneg hs fun x hx _ => ?_
      obtain ⟨hx₁,hx₂⟩ := mem_product.mp (mem_filter.mp hx).1
      exact mul_nonneg (hf _ (mem_product.mp hx₁).1) (hf _ (mem_product.mp hx₂).1)

/-- A principal coefficient of size M and all other coefficients at most E. -/
theorem energy_majorant {M E : ℝ} (hT : 0 ∉ T) (hD : D ⊆ T) (hW : 0 ∉ W)
    (hf : ∀ x ∈ T, 0 ≤ f x) (hd : ∀ x ∈ D, 1 ≤ f x)
    (hm : ‖transform T id f 1‖ ≤ M)
    (he : ∀ χ : DirichletCharacter ℂ p, χ ≠ 1 → ‖transform T id f χ‖ ≤ E) :
    (p.totient : ℝ) * D.mulEnergy W ≤
      M ^ 2 * (W.card : ℝ) ^ 2 + E ^ 2 * ((p.totient : ℝ) * W.card) := by
  apply (mixed_majorize hT hD hW hf hd).trans
  let r := fun χ : DirichletCharacter ℂ p => ‖∑ w ∈ W, χ w‖ ^ 2
  rw [← add_sum_erase _ _ (mem_univ (1 : DirichletCharacter ℂ p))]
  apply add_le_add
  · gcongr
    exact set_norm W 1
  · calc
      _ ≤ ∑ χ ∈ univ.erase (1 : DirichletCharacter ℂ p), E ^ 2 * r χ := by
        refine sum_le_sum fun χ hχ => ?_
        exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (norm_nonneg _)
          (he χ (mem_erase.mp hχ).1) _) (sq_nonneg _)
      _ ≤ ∑ χ : DirichletCharacter ℂ p, E ^ 2 * r χ :=
        sum_le_sum_of_subset_of_nonneg (erase_subset _ _) fun χ _ _ =>
          mul_nonneg (sq_nonneg _) (sq_nonneg _)
      _ = _ := by rw [← mul_sum, ← set_parseval hW]

end BeyondBox.StructuredEnergy
