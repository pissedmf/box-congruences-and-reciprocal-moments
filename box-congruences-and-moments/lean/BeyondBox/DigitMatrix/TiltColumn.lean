module

public import BeyondBox.DigitMatrix.Column
public import BeyondBox.DigitMatrix.Tilt

/-!
# Tilted concentration for one column
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {D : Type*} [Fintype D] [Nonempty D] {m : ℕ} {δ κ : ℝ}

omit [Nonempty D] in
/-- All tilted mass is bounded by the exponential of the sum of the excesses. -/
theorem tilt_total {q : Fin m → D → ℝ} (hq : ∀ i d, 0 ≤ q i d)
    (ht : ∀ i, ∑ d, q i d = 1) (hδ : 0 ≤ δ) :
    (∑ x : Fin m → D, ∏ i, tilt δ (q i (x i))) ≤
      exp (2 * δ * ∑ i, excess (q i)) := by
  rw [← Fintype.prod_sum (fun i d => tilt δ (q i d)), mul_sum, Real.exp_sum]
  refine prod_le_prod₀ (fun i _ => sum_nonneg (fun d _ =>
    (hq i d).trans (le_tilt (hq i) (ht i) hδ d))) ?_
  intro i _
  rw [tilt_sum _ (ht i), add_comm]
  exact add_one_le_exp _

omit [Nonempty D] in
theorem tilt_total_le {q : Fin m → D → ℝ} (hq : ∀ i d, 0 ≤ q i d) (ht : ∀ i, ∑ d, q i d = 1)
    (hδ : 0 ≤ δ) :
    (∑ x : Fin m → D, ∏ i, tilt δ (q i (x i))) ≤
      exp (2 * δ * Fintype.card D * m) := by
  refine (tilt_total hq ht hδ).trans (Real.exp_le_exp.mpr ?_)
  rw [mul_assoc (2 * δ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hh := sum_le_sum (s := univ) (fun i _ => excess_le (hq i) (ht i))
  simpa [mul_comm] using hh

private theorem tilt_loss_sum (q : Fin m → D → ℝ) (hκ : 0 ≤ κ)
    (hs : 2 * κ * Fintype.card D * m ≤ ∑ i, excess (q i)) :
    κ^2 * m ≤ ∑ i, κ * (excess (q i) - κ * Fintype.card D) / Fintype.card D := by
  rw [← sum_div, ← mul_sum, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, le_div_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hs hκ]

/-- A successful narrow-column constraint costs little tilted mass.
The large-excess case uses the covariance bound after renormalizing. -/
theorem tilt_column {q : Fin m → D → ℝ} (a : Fin m → D → ℝ) (u v : ℝ)
    (hq : ∀ i d, 0 ≤ q i d) (ht : ∀ i, ∑ d, q i d = 1)
    (hsep : ∀ i d e, d ≠ e → v - u < |a i d - a i e|)
    (hδ : 0 ≤ δ) (hd : 2 * δ * Fintype.card D ≤ 1) (hκ : 0 < κ) (hm : 0 < m)
    (hdecay : exp (2 * δ * Fintype.card D * m) * (2 * √(m : ℝ)) ≤ κ^2 * m) :
    (∑ x : Fin m → D with u ≤ (∑ i, a i (x i)) ∧ (∑ i, a i (x i)) ≤ v,
      ∏ i, tilt δ (q i (x i))) ≤ exp (4 * δ * κ * Fintype.card D * m) := by
  have htq (i : Fin m) (d : D) : 0 ≤ tilt δ (q i d) :=
    (hq i d).trans (le_tilt (hq i) (ht i) hδ d)
  rcases le_total (∑ i, excess (q i)) (2 * κ * Fintype.card D * m) with hs | hs
  · refine le_trans (sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
      (fun _ _ _ => prod_nonneg (fun i _ => htq i _))) ((tilt_total hq ht hδ).trans ?_)
    exact exp_le_exp.mpr (by linarith [mul_le_mul_of_nonneg_left hs hδ])
  let T (i : Fin m) := ∑ d, tilt δ (q i d)
  let p (i : Fin m) (d : D) := tilt δ (q i d) / T i
  have hT (i : Fin m) : 0 < T i := by
    have h := sum_le_sum (s := univ) fun d _ => le_tilt (hq i) (ht i) hδ d
    rw [ht i] at h
    exact lt_of_lt_of_le zero_lt_one h
  have hp (i : Fin m) (d : D) : 0 ≤ p i d := div_nonneg (htq i d) (hT i).le
  have hpt (i : Fin m) : ∑ d, p i d = 1 := by
    unfold p
    rw [← sum_div]
    exact div_self (hT i).ne'
  let loss (i : Fin m) := κ * (excess (q i) - κ * Fintype.card D) / Fintype.card D
  have hcol := column_bound p loss a u v hp hpt
    (fun i => excess_loss (hq i) (ht i) hδ hd κ) hsep
  let E := univ.filter (fun x : Fin m → D =>
    u ≤ (∑ i, a i (x i)) ∧ (∑ i, a i (x i)) ≤ v)
  have hE : 0 ≤ ∑ x ∈ E, ∏ i, p i (x i) := sum_nonneg fun x _ => prod_nonneg fun i _ => hp i (x i)
  have hk : κ^2 * m * (∑ x ∈ E, ∏ i, p i (x i)) ≤ 2 * √(m : ℝ) :=
    (mul_le_mul_of_nonneg_right (tilt_loss_sum q hκ.le hs) hE).trans hcol
  have hmT : (∏ i, T i) ≤ exp (2 * δ * Fintype.card D * m) := by
    unfold T
    rw [Fintype.prod_sum]
    exact tilt_total_le hq ht hδ
  calc
    _ = (∏ i, T i) * ∑ x ∈ E, ∏ i, p i (x i) := by
      rw [mul_sum]
      apply sum_congr rfl
      intro x _
      rw [← prod_mul_distrib]
      apply prod_congr rfl
      intro i _
      have hi := hT i
      unfold p
      field_simp
    _ ≤ 1 := by
      apply le_of_mul_le_mul_left _ (show 0 < κ^2 * (m : ℝ) by positivity)
      rw [mul_left_comm, mul_one]
      exact (mul_le_mul hmT hk (mul_nonneg (by positivity) hE) (exp_pos _).le).trans hdecay
    _ ≤ _ := one_le_exp (by positivity)

end BeyondBox.DigitMatrix
