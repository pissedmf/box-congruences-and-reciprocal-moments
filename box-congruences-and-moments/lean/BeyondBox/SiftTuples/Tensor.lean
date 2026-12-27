module

public import BeyondBox.SiftTuples.Mass

/-!
# Tensorisation of finite marginal discrepancies
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, Fintype (X i)]

/-- Product of arbitrary finite marginal weights. -/
def independent (f : ∀ i, X i → ℝ) (x : ∀ i, X i) : ℝ := ∏ i, f i (x i)

theorem independent_total (f : ∀ i, X i → ℝ) :
    ∑ x, independent f x = ∏ i, ∑ y, f i y := by
  unfold independent
  rw [Fintype.prod_sum]

omit [∀ i, Fintype (X i)] in
theorem independent_nonneg {f : ∀ i, X i → ℝ} (h : ∀ i y, 0 ≤ f i y)
    (x : ∀ i, X i) : 0 ≤ independent f x := prod_nonneg fun i _ => h i (x i)

private def hybrid (A : Finset ι) (f g : ∀ i, X i → ℝ) (i : ι) (y : X i) : ℝ :=
  if i ∈ A then f i y else g i y

private def variation (A : Finset ι) (f g : ∀ i, X i → ℝ) (k i : ι) (y : X i) : ℝ :=
  if i = k then |f i y - g i y| else hybrid A f g i y

omit [∀ i, Fintype (X i)] in
private theorem one_switch {f g : ∀ i, X i → ℝ} (hf : ∀ i y, 0 ≤ f i y)
    (hg : ∀ i y, 0 ≤ g i y) (A : Finset ι) (k : ι) (hk : k ∉ A) (x : ∀ i, X i) :
    |independent (hybrid (insert k A) f g) x - independent (hybrid A f g) x| =
    independent (variation A f g k) x := by
  unfold independent
  rw [← mul_prod_erase _ _ (mem_univ k), ← mul_prod_erase _ (fun i => hybrid A f g i (x i))
    (mem_univ k), ← mul_prod_erase _ (fun i => variation A f g k i (x i)) (mem_univ k)]
  let T := (univ : Finset ι).erase k
  have hh : (∏ i ∈ T, hybrid (insert k A) f g i (x i)) = ∏ i ∈ T, hybrid A f g i (x i) :=
    prod_congr rfl fun i h => by simp [hybrid, (mem_erase.mp h).1]
  have hv : (∏ i ∈ T, variation A f g k i (x i)) = ∏ i ∈ T, hybrid A f g i (x i) :=
    prod_congr rfl fun i h => by simp [variation, (mem_erase.mp h).1]
  have hn : 0 ≤ ∏ i ∈ T, hybrid A f g i (x i) := by
    refine prod_nonneg fun i _ => ?_
    unfold hybrid
    split
    · exact hf _ _
    · exact hg _ _
  rw [hh, hv, ← sub_mul, abs_mul, abs_of_nonneg hn]
  simp [hybrid, variation, hk]

/-- Sum marginal errors after multiplying each by upper bounds for all other masses.
The factors need not be probability laws or have equal total masses. -/
theorem tensor_error {f g : ∀ i, X i → ℝ} {H E : ι → ℝ}
    (hf : ∀ i y, 0 ≤ f i y) (hg : ∀ i y, 0 ≤ g i y)
    (mf : ∀ i, ∑ y, f i y ≤ H i) (mg : ∀ i, ∑ y, g i y ≤ H i)
    (he : ∀ i, ∑ y, |f i y - g i y| ≤ E i) :
    (∑ x, |independent f x - independent g x|) ≤
      ∑ k, E k * ∏ i ∈ univ.erase k, H i := by
  have aux (A : Finset ι) :
      (∑ x, |independent (hybrid A f g) x - independent g x|) ≤
      ∑ k ∈ A, E k * ∏ i ∈ univ.erase k, H i := by
    induction A using Finset.induction_on with
    | empty =>
      have h : hybrid ∅ f g = g := by funext i y; simp [hybrid]
      simp [h]
    | @insert k A hk ih =>
      have hx : (∑ x, independent (variation A f g k) x) ≤ E k * ∏ i ∈ univ.erase k, H i := by
        rw [independent_total, ← mul_prod_erase _ _ (mem_univ k)]
        have he' : (∑ y, variation A f g k k y) ≤ E k := by simpa [variation] using he k
        have hn : ∀ i y, 0 ≤ variation A f g k i y := by
          intro i y
          unfold variation hybrid
          split
          · exact abs_nonneg _
          · split
            · exact hf _ _
            · exact hg _ _
        refine mul_le_mul he' (prod_le_prod₀ (fun i _ => sum_nonneg fun y _ => hn i y) ?_)
          (prod_nonneg fun i _ => sum_nonneg fun y _ => hn i y)
          ((sum_nonneg fun y _ => hn k y).trans he')
        intro i hi
        by_cases h : i ∈ A
        · simpa [variation, hybrid, (mem_erase.mp hi).1, h] using mf i
        · simpa [variation, hybrid, (mem_erase.mp hi).1, h] using mg i
      rw [sum_insert hk]
      refine le_trans ?_ (add_le_add hx ih)
      rw [← sum_add_distrib]
      exact sum_le_sum fun x _ => by
        rw [← one_switch hf hg A k hk x]
        exact abs_sub_le _ _ _
  have h : hybrid univ f g = f := by funext i y; simp [hybrid]
  simpa only [h] using aux univ

/-- Product probabilities incur no cardinality loss. -/
theorem probability_tensor_error {f g : ∀ i, X i → ℝ} {E : ι → ℝ}
    (hf : ∀ i y, 0 ≤ f i y) (hg : ∀ i y, 0 ≤ g i y)
    (mf : ∀ i, ∑ y, f i y = 1) (mg : ∀ i, ∑ y, g i y = 1)
    (he : ∀ i, ∑ y, |f i y - g i y| ≤ E i) :
    (∑ x, |independent f x - independent g x|) ≤ ∑ i, E i := by
  simpa using tensor_error (H := fun _ => 1) hf hg (fun i => (mf i).le)
    (fun i => (mg i).le) he

end BeyondBox.SiftTuples
