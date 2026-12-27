module

public import BeyondBox.SiftTuples.Tensor
public import Mathlib.Data.Fintype.BigOperators

/-!
# Weighting and projecting the whole tensor law
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {α β γ : Type*}

/-- Pull a weight and a label back through an intermediate record exactly. -/
theorem push_pull [Fintype β] (A : Finset α) (u : α → β)
    (w : β → ℝ) (f : β → γ) (y : γ) :
    push A (f ∘ u) (w ∘ u) y = push univ f (fun z => w z * push A u (fun _ => 1) z) y := by
  have h := push_sum A univ u (fun _ => 1) (fun z => if f z = y then w z else 0)
    (fun _ _ => mem_univ _)
  unfold push at *
  simpa only [Function.comp_apply, ite_mul, zero_mul, mul_one] using h.symm

/-- Weighting and projection are stable even when the label set is infinite. -/
theorem weighted_projection [Fintype β] (A : Finset α) (B : Finset γ)
    (u : α → β) (f : β → γ) (v : α → ℝ) (w g : β → ℝ)
    {E₁ E₂ M : ℝ} (hM : 0 ≤ M) (hw : ∀ z, |w z| ≤ M)
    (hv : ∑ x ∈ A, |v x - w (u x)| ≤ E₁)
    (hg : ∑ z, |push A u (fun _ => 1) z - g z| ≤ E₂) :
    (∑ y ∈ B, |push A (f ∘ u) v y - push univ f (fun z => w z * g z) y|) ≤
      E₁ + M * E₂ := by
  refine le_trans (sum_le_sum fun y _ => abs_sub_le _
    (push A (f ∘ u) (w ∘ u) y) _) ?_
  rw [sum_add_distrib]
  refine add_le_add ((push_contraction A B (f ∘ u) v (w ∘ u)).trans hv) ?_
  simp_rw [push_pull]
  refine (push_contraction _ _ _ _ _).trans ?_
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hg hM)
  rw [mul_sum]
  refine sum_le_sum fun z _ => ?_
  rw [← mul_sub, abs_mul]
  exact mul_le_mul_of_nonneg_right (hw z) (abs_nonneg _)

/-- Scalar version of the projection triangle inequality. -/
theorem normalized_error [Fintype β] {p q : β → ℝ} (hq : ∀ x, 0 ≤ q x)
    (hQ : ∑ x, q x = 1) {U V E : ℝ} (hu : 0 ≤ U)
    (hpq : ∑ x, |p x - q x| ≤ E) :
    (∑ x, |U * p x - V * q x|) ≤ U * E + |U - V| := by
  calc
    _ ≤ ∑ x, (U * |p x - q x| + |U - V| * q x) := by
      refine sum_le_sum fun x _ => ?_
      refine (abs_sub_le _ (U * q x) _).trans_eq ?_
      rw [← mul_sub, ← sub_mul, abs_mul, abs_mul, abs_of_nonneg hu, abs_of_nonneg (hq x)]
    _ ≤ _ := by
      rw [sum_add_distrib, ← mul_sum, ← mul_sum, hQ, mul_one]
      exact add_le_add (mul_le_mul_of_nonneg_left hpq hu) le_rfl

/-- Marginalise any latent coordinates independent of a label and the weight. -/
theorem push_product [Fintype α] [Fintype β] (f : α → γ) (u : α → ℝ) (v : β → ℝ)
    (y : γ) :
    push univ (fun z : α × β => f z.1) (fun z => u z.1 * v z.2) y =
      push univ f u y * ∑ z, v z := by
  unfold push
  rw [Fintype.sum_prod_type, sum_mul]
  refine sum_congr rfl fun a _ => ?_
  by_cases h : f a = y
  · simp [h, mul_sum]
  · simp [h]

/-- Uniform counting on a Cartesian box factors exactly after projection. -/
theorem push_box {ι : Type*} [Fintype ι] {X Y : ι → Type*}
    (A : ∀ i, Finset (X i)) (u : ∀ i, X i → Y i) (z : ∀ i, Y i) :
    push (Fintype.piFinset A) (fun x i => u i (x i)) (fun _ => 1) z =
      independent (fun i => push (A i) (u i) (fun _ => 1)) z := by
  unfold push independent
  rw [prod_univ_sum]
  refine sum_congr rfl fun x _ => ?_
  by_cases h : (fun i => u i (x i)) = z
  · simp [funext_iff.mp h]
  · rw [ite_eq_right h]
    have hh : ¬∀ i, u i (x i) = z i := fun hs => h (funext hs)
    obtain ⟨i, hi⟩ := not_forall.mp hh
    exact (prod_eq_zero (mem_univ i) (by simp [hi])).symm

end BeyondBox.SiftTuples
