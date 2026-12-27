module

public import BeyondBox.MarkedComparison.Tuples
public import BeyondBox.MarkedComparison.Hughes

/-!
# Second moment of the complete cofactor
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.MarkedComparison

variable {ι κ ζ : Type*} [Fintype ι] [Fintype κ]

theorem mult_le_factorizations {Z : Finset ζ} {g : ζ → ℕ} {f : ζ → κ → ℕ}
    (hinj : Set.InjOn f Z) (hf : ∀ z ∈ Z, ∏ i, f z i = g z)
    {h : ℕ} (hh : 0 < h) :
    mult Z g h ≤ (factorizations κ h).card := by
  unfold mult
  apply Nat.cast_le.mpr
  have hi : Set.InjOn f ↑(Z.filter (fun z => g z = h)) := hinj.mono (by
    exact_mod_cast filter_subset (fun z => g z = h) Z)
  rw [← card_image_of_injOn hi]
  refine card_le_card fun y hy => ?_
  obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
  exact (mem_factorizations hh).mpr ((hf z (mem_filter.mp hz).1).trans (mem_filter.mp hz).2)

private theorem single_moment {H : Finset ℕ} {Z : Finset ζ} {g : ζ → ℕ}
    {f : ζ → κ → ℕ} {X m : ℕ} {B : ℝ} {d : ℕ → ℝ}
    (hinj : Set.InjOn f Z) (hf : ∀ z ∈ Z, ∏ i, f z i = g z)
    (hH : ∀ h ∈ H, 0 < h) (hm : 0 < m) (hB : 0 ≤ B)
    (hd : ∀ h ∈ H, |d h| ≤ B) (hX : ∀ h ∈ H, m * h > X → d h = 0) :
    ∑ h ∈ H, mult Z g h ^ 2 * |d h| ≤
      (X : ℝ) * (1 + Real.log X) ^ (Fintype.card κ ^ 2) * B * (m : ℝ)⁻¹ := by
  let G := H.filter fun h => m * h ≤ X
  have hg (h : ℕ) (hh : h ∈ G) := hH h (mem_filter.mp hh).1
  have hw := count_hyperbola (κ × κ) hg hm (fun _ hh => (mem_filter.mp hh).2)
  rw [Fintype.card_prod, ← sq] at hw
  rw [← sum_subset (show G ⊆ H from filter_subset _ _) (by
    intro h hh h'
    have ht : X < m * h := lt_of_not_ge fun e => h' (mem_filter.mpr ⟨hh,e⟩)
    rw [hX h hh ht, abs_zero, mul_zero])]
  calc
    _ ≤ ∑ h ∈ G, ((factorizations (κ × κ) h).card : ℝ) * B := by
      refine sum_le_sum fun h hh => mul_le_mul ?_ (hd h (mem_filter.mp hh).1)
        (abs_nonneg _) (Nat.cast_nonneg _)
      exact (pow_le_pow_left₀ (mult_nonneg _ _ _) (mult_le_factorizations hinj hf (hg h hh)) 2).trans
        (by exact_mod_cast count_square (ι := κ) (hg h hh))
    _ ≤ _ := by
      rw [← sum_mul]
      exact (mul_le_mul_of_nonneg_right hw hB).trans_eq (by rw [div_eq_mul_inv]; ring)

theorem moment_bound {H : Finset ℕ} {Z : Finset ζ} {g : ζ → ℕ}
    {f : ζ → κ → ℕ} {X : ℕ} {B : ℝ} {D : ℕ → (ι → ℕ) → ℝ} {A : Finset (ι → ℕ)}
    (hinj : Set.InjOn f Z) (hf : ∀ z ∈ Z, ∏ i, f z i = g z)
    (hH : ∀ h ∈ H, 0 < h) (hp : ∀ p ∈ A, ∀ i, 0 < p i) (hB : 0 ≤ B)
    (hD : ∀ p ∈ A, ∀ h ∈ H, |D h p| ≤ B)
    (hX : ∀ p ∈ A, ∀ h ∈ H, (∏ i, p i) * h > X → D h p = 0) :
    ∑ h ∈ H, mult Z g h ^ 2 * ∑ p ∈ A, |D h p| ≤
      (X : ℝ) * (1 + Real.log X) ^ (Fintype.card κ ^ 2) * B *
        ∑ p ∈ A, (↑(∏ i, p i) : ℝ)⁻¹ := by
  simp only [mul_sum]
  rw [sum_comm]
  exact sum_le_sum fun p hp' => single_moment hinj hf hH
    (prod_pos (fun i _ => hp p hp' i)) hB (hD p hp') (hX p hp')

theorem reciprocal_factors [DecidableEq ι] (P : ι → Finset ℕ) :
    ∑ p ∈ Fintype.piFinset P, (↑(∏ i, p i) : ℝ)⁻¹ =
      ∏ i, ∑ q ∈ P i, (q : ℝ)⁻¹ := by
  simp only [Nat.cast_prod, ← prod_inv_distrib]
  exact (prod_univ_sum P (fun _ q => (q : ℝ)⁻¹)).symm

end BeyondBox.MarkedComparison
