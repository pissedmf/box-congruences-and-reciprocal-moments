module

public import BeyondBox.ArithmeticChart.Cartesian
public import BeyondBox.ArithmeticChart.Energy

/-!
# Translated circles with equal side sizes
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.Sparse BeyondBox.BaseCase BeyondBox.Curves
open scoped Classical

namespace BeyondBox.ArithmeticChart


open scoped Pointwise

variable {U : Type*} [Fintype U] [DecidableEq U]
  {pairs : Datum → Prop} {K C ε : ℝ}

theorem circle_factor (N p : ℕ) :
    (max 1 ((N:ℝ)/(p : ℝ)^Mixed.price 2))^2 = max 1 ((N:ℝ)^2/p) := by
  have ht : ((p:ℝ)^Mixed.price 2)^2 = p := by
    rw [Mixed.price,← Real.rpow_mul_natCast (by positivity),inv_mul_cancel₀ (by norm_num),
      Real.rpow_one]
  let x := (N:ℝ)/(p : ℝ)^Mixed.price 2
  have hx : 0 ≤ x := by unfold x; positivity
  have he : x^2 = (N:ℝ)^2/p := by unfold x; rw [div_pow,ht]
  rw [← he]
  rcases le_total x 1 with h|h
  · rw [max_eq_left h,max_eq_left (by nlinarith : x^2 ≤ 1),one_pow]
  · rw [max_eq_right h,max_eq_right (by nlinarith : 1 ≤ x^2)]

theorem circles (hV : Truncated pairs)
    (hm : (mixed (d := 2) (by decide)).Realizations pairs (Mixed.One U) 2)
    (he : 0 < ε) (hc : 0 ≤ C)
    (h : ProgressionCover (Mixed.One U) (Mixed.One (Fin 2)) (fun _ => C) (K ^ 2)) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (t : ZMod p), 2 < p → t ≠ 0 →
      ∀ (N : ℕ) (S : Fin 2 → Finset (ZMod p)), 0 < N → (∀ i, (S i).card = N) →
      (∀ i, ((S i + S i).card : ℝ) ≤ K * (S i).card) →
      ∀ (c : Fin 2 → ZMod p) (E : Finset (Fin 2 → ZMod p)), E ⊆ box S →
      (∀ x ∈ E, (x 0-c 0)^2 + (x 1-c 1)^2 = t) →
      (E.card : ℝ) ≤ B * (N : ℝ)^ε * (1 + (N : ℝ)^2 / p) := by
  obtain ⟨B,hB⟩ := affine_norm (show 0 < 2 by decide) hV hm (half_pos he) hc h
  refine ⟨|B|,abs_nonneg _,?_⟩
  intro p hp t hp' ht N S hN hn hS c E hE hx
  have hu (i : Fin 2) : (S i).Nonempty := card_pos.mp (by rw [hn]; exact hN)
  have hq := hB p _ t (Mixed.squarefree_quadratic hp') (Polynomial.natDegree_X_pow_sub_C _)
    ht S hu hS (AddEquiv.refl _) (-c) E hE (by
      intro x hx'
      rw [Mixed.circle_identity hp',← hx x hx']
      simp [sub_eq_add_neg])
  simp only [card_box,hn,prod_const,card_univ,Fintype.card_fin,Nat.cast_pow,square_loss,
    circle_factor] at hq
  refine hq.trans (mul_le_mul (mul_le_mul_of_nonneg_right (le_abs_self _) (by positivity))
    (max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one))
    (le_trans zero_le_one (le_max_left _ _)) (by positivity))

end BeyondBox.ArithmeticChart
