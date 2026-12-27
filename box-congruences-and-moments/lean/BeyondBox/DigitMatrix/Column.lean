module

public import BeyondBox.DigitMatrix.Scores

/-!
# One-column concentration with arbitrary independent digits
-/

@[expose] public section

noncomputable section

open Finset Function
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {D : Type*} [Fintype D] {m : ℕ}

private theorem step_upper (q a : Fin m → D → ℝ) (i : Fin m) (F : (Fin m → D) → ℝ) :
    (∑ x : Fin m → D, (∏ j, q j (x j)) *
      ∑ d, q i d * (compareSign (a i (x i)) (a i d) * (F x - F (update x i d)))) =
    2 * ∑ x : Fin m → D, (∏ j, q j (x j)) * (F x * score (q i) (a i) (x i)) := by
  let G (x : Fin m → D) (d : D) := compareSign (a i (x i)) (a i d)
  have he := exchange q i (fun x d => G x d * F (update x i d))
  have hs (x : Fin m → D) (d : D) : G (update x i d) (x i) = - G x d := by
    simp only [G, update_self, compareSign_swap (a i (x i)) (a i d)]
  have hm (x : Fin m → D) :
      (∑ d, q i d * (G x d * F x)) = F x * score (q i) (a i) (x i) := by
    simp only [← mul_assoc, ← sum_mul]
    exact mul_comm _ _
  simp only [hs, update_idem, update_eq_self, neg_mul, mul_neg, sum_neg_distrib, hm] at he
  change (∑ x : Fin m → D, (∏ j, q j (x j)) *
    ∑ d, q i d * (G x d * (F x - F (update x i d)))) = _
  simp only [mul_sub, sum_sub_distrib, hm]
  rw [he]
  ring

private theorem step_lower (q a : Fin m → D → ℝ) (i : Fin m) (u v s : ℝ)
    (hq : ∀ d, 0 ≤ q i d) (ht : ∑ d, q i d = 1) (hs : ∀ d, s ≤ 1 - q i d)
    (hsep : ∀ d e, d ≠ e → v - u < |a i d - a i e|) (x : Fin m → D) :
    let S (z : Fin m → D) := ∑ j, a j (z j)
    (if u ≤ S x ∧ S x ≤ v then s else 0) ≤
      ∑ d, q i d * (compareSign (a i (x i)) (a i d) *
        (plateau u v (S x) - plateau u v (S (update x i d)))) := by
  intro S
  have hs' : (∑ e ∈ univ.erase (x i), q i e) = 1 - q i (x i) :=
    eq_sub_of_add_eq' (by rw [add_sum_erase _ _ (mem_univ _), ht])
  rw [← add_sum_erase _ _ (mem_univ (x i))]
  simp only [update_eq_self, sub_self, mul_zero, zero_add]
  calc
    _ ≤ ∑ _e ∈ univ.erase (x i), q i _e * (if u ≤ S x ∧ S x ≤ v then 1 else 0) := by
      rw [← sum_mul, hs']
      split <;> simp [hs]
    _ ≤ _ := by
      apply sum_le_sum
      intro e he
      have he' := (mem_erase.mp he).1
      have ha : S x - S (update x i e) = a i (x i) - a i e := by
        unfold S
        rw [← sum_sub_distrib, sum_eq_single i]
        · rw [update_self]
        · exact fun j _ hj => by rw [update_of_ne hj, sub_self]
        · simp
      have h := plateau_step u v (S x) (S (update x i e)) (by rw [ha]; exact hsep _ _ he'.symm)
      have hc : compareSign (S x) (S (update x i e)) = compareSign (a i (x i)) (a i e) := by
        unfold compareSign
        split_ifs <;> first | rfl | linarith
      rw [hc] at h
      exact mul_le_mul_of_nonneg_left h (hq e)

/-- An interval narrower than every one-site jump has small product
probability. Each site contributes the complement of its largest atom.
This also allows non-identical laws and either sign of the frequency. -/
theorem column_bound (q : Fin m → D → ℝ) (loss : Fin m → ℝ) (a : Fin m → D → ℝ)
    (u v : ℝ) (hq : ∀ i d, 0 ≤ q i d) (ht : ∀ i, ∑ d, q i d = 1)
    (hs : ∀ i d, loss i ≤ 1 - q i d) (hsep : ∀ i d e, d ≠ e → v - u < |a i d - a i e|) :
    (∑ i, loss i) * (∑ x : Fin m → D with u ≤ (∑ i, a i (x i)) ∧
      (∑ i, a i (x i)) ≤ v, ∏ i, q i (x i)) ≤ 2 * Real.sqrt m := by
  let F (x : Fin m → D) := plateau u v (∑ j, a j (x j))
  let g (i : Fin m) := score (q i) (a i)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (covariance_le q g F hq ht
    (fun i => score_centered _ _) (fun i => score_abs _ _ (hq i) (ht i))
    (fun _ => plateau_abs _ _ _)) (by norm_num : (0 : ℝ) ≤ 2))
  rw [sum_mul]
  simp_rw [mul_sum]
  rw [sum_comm (s := univ) (t := univ) (f := fun x i =>
      (2 : ℝ) * ((∏ j, q j (x j)) * (F x * g i (x i))))]
  apply sum_le_sum
  intro i _
  rw [← mul_sum, ← mul_sum, ← step_upper q a i F]
  simp only [sum_filter, mul_sum]
  apply sum_le_sum
  intro x _
  have hz (w : ℝ) (p : Prop) [Decidable p] : loss i * (if p then w else 0) =
      w * (if p then loss i else 0) := by split <;> ring
  rw [hz, ← mul_sum]
  exact mul_le_mul_of_nonneg_left (step_lower q a i u v (loss i) (hq i) (ht i) (hs i)
    (hsep i) x) (prod_nonneg fun j _ => hq j (x j))

end BeyondBox.DigitMatrix
