module

public import BeyondBox.SiftTuples.Patterns

/-!
# A relative estimate which survives summation over a rare event
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SiftTuples

variable {J X : Type*}

theorem relative_product (A : Finset J) (f g e : J → ℝ)
    (hg : ∀ j ∈ A, 0 ≤ g j) (he : ∀ j ∈ A, 0 ≤ e j)
    (h : ∀ j ∈ A, |f j - g j| ≤ e j * g j) (hs : ∑ j ∈ A, e j ≤ 1/2) :
    |(∏ j ∈ A, f j) - ∏ j ∈ A, g j| ≤ (2 * ∑ j ∈ A, e j) * ∏ j ∈ A, g j := by
  induction A using Finset.induction_on with
  | empty => simp
  | @insert k A hk ih =>
    obtain ⟨hg₀, hg₁⟩ := (forall_mem_insert _ _ _).mp hg
    obtain ⟨he₀, he₁⟩ := (forall_mem_insert _ _ _).mp he
    obtain ⟨h₀, h₁⟩ := (forall_mem_insert _ _ _).mp h
    rw [sum_insert hk] at hs
    have hs₁ : ∑ i ∈ A, e i ≤ 1/2 := by linarith
    have hin := ih hg₁ he₁ h₁ hs₁
    let P := ∏ j ∈ A, f j
    let Q := ∏ j ∈ A, g j
    have hQ : 0 ≤ Q := prod_nonneg hg₁
    have hP : |P| ≤ 2 * Q := by
      have hx : |P| ≤ |P-Q| + Q := by
        have hz := abs_add_le (P-Q) Q
        rwa [sub_add_cancel, abs_of_nonneg hQ] at hz
      exact hx.trans (by linarith [mul_le_mul_of_nonneg_right hs₁ hQ])
    rw [prod_insert hk, prod_insert hk, sum_insert hk]
    refine (abs_sub_le _ (g k * P) _).trans ?_
    rw [← sub_mul, ← mul_sub, abs_mul, abs_mul, abs_of_nonneg hg₀]
    refine (add_le_add (mul_le_mul h₀ hP (abs_nonneg _) (mul_nonneg he₀ hg₀))
      (mul_le_mul_of_nonneg_left hin hg₀)).trans_eq ?_
    unfold Q
    ring

theorem family_relative [Fintype X] {w : X → ℝ} {empty : J → X → Prop} {δ : J → ℝ}
    (h : emptyMoments w empty δ) (B : Finset J) (F : Finset (Finset J)) (hf : F ⊆ B.powerset)
    (e : J → ℝ) (herr : ∀ j ∈ B, |2 * δ j - 1| ≤ e j) (hs : ∑ j ∈ B, e j ≤ 1/2) :
    |event w (fun x => occupied B empty x ∈ F) - F.card * (1/2:ℝ) ^ B.card| ≤
      (2 * ∑ j ∈ B, e j) * (F.card * (1/2:ℝ) ^ B.card) := by
  have hh (A : Finset J) : |(∏ j ∈ B, if j ∈ A then 1 - δ j else δ j) -
      (1/2:ℝ) ^ B.card| ≤ (2 * ∑ j ∈ B, e j) * (1/2:ℝ) ^ B.card := by
    rw [← prod_const]
    refine relative_product B _ _ e (fun _ _ => by norm_num)
      (fun j hj => (abs_nonneg _).trans (herr j hj)) ?_ hs
    intro j hj
    have hx := abs_le.mp (herr j hj)
    rw [abs_le]
    split <;> constructor <;> linarith
  have he : F.card * (1/2:ℝ) ^ B.card = ∑ _A ∈ F, (1/2:ℝ) ^ B.card := by
    rw [sum_const, nsmul_eq_mul]
  rw [family_probability h B F hf, he, ← sum_sub_distrib, mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A _ => hh A)

open scoped Function

/-- The probability of simultaneous failures is compared to the fair-coin
formula with a relative error controlled by the sum of local band errors. -/
theorem failing_lists {ρ : Type*} [Fintype ρ] [Fintype X]
    {w : X → ℝ} {empty : J → X → Prop} {δ : J → ℝ} (h : emptyMoments w empty δ)
    (L : ρ → Finset J) (K : ℕ) (hd : Pairwise (Disjoint on L)) (e : J → ℝ)
    (herr : ∀ j ∈ univ.biUnion L, |2 * δ j - 1| ≤ e j)
    (hs : ∑ j ∈ univ.biUnion L, e j ≤ 1/2) :
    |event w (fun x => occupied (univ.biUnion L) empty x ∈ patterns L K) -
      ∏ r, listShare K (L r).card| ≤
      (2 * ∑ j ∈ univ.biUnion L, e j) * ∏ r, listShare K (L r).card := by
  rw [← fair_patterns L K hd]
  exact family_relative h _ _ (filter_subset _ _) e herr hs

end BeyondBox.SiftTuples
