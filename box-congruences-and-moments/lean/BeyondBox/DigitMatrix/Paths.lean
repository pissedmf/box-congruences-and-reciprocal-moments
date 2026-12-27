module

public import BeyondBox.DigitMatrix.Trajectory

/-!
# Finite anti-concentration before choosing the tilt
-/

@[expose] public section

noncomputable section

open Finset Function Real
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {D : Type*} [Fintype D] [Nonempty D] {m n : ℕ}
    {wp : (Fin n → D) → ℝ} {C h δ : ℝ}

/-- Spend a fractional power of the *whole path* bound, keeping a product
of one-step weights for the remaining power. -/
theorem path_cost (hwp : ∀ w, 0 ≤ wp w) (ht : ∑ w, wp w = 1) (hC : 0 < C)
    (hp : PrefixBound wp C h) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (w : Fin n → D) :
    wp w ≤ exp ((log C - h * n) * δ) * ∏ k, tilt δ (transition wp k w (w k)) := by
  have ht₁ : (wp w) ^ δ ≤ exp ((log C - h * n) * δ) := by
    have hh := Real.rpow_le_rpow (hwp w) (hp.atom w) hδ.le
    rw [rpow_def_of_pos (mul_pos hC (exp_pos _)), log_mul hC.ne' (exp_pos _).ne',
      log_exp, neg_mul, ← sub_eq_add_neg] at hh
    exact hh
  have ht₂ : (wp w) ^ (1 - δ) ≤ ∏ k, tilt δ (transition wp k w (w k)) := by
    rw [← transition_prod hwp ht w, ← Real.finsetProd_rpow _ _
      (fun k _ => transition_nonneg hwp k w (w k))]
    exact prod_le_prod₀
      (fun k _ => Real.rpow_nonneg (transition_nonneg hwp _ _ _) _)
      (fun k _ => tilt_majorizes hδ hd (transition_nonneg hwp _ _ _))
  have hh := mul_le_mul ht₁ ht₂ (Real.rpow_nonneg (hwp w) _) (exp_pos _).le
  rwa [← rpow_add_of_nonneg (hwp w) hδ.le (by linarith : 0 ≤ 1 - δ),
    show δ + (1 - δ) = 1 by ring, rpow_one] at hh

variable (v : D ↪ ℝ) (dif : Bool) (ξ : Fin m → ℝ) (E : Finset (Fin n))

theorem rows_cost (hwp : ∀ w, 0 ≤ wp w) (ht : ∑ w, wp w = 1) (hC : 0 < C)
    (hp : PrefixBound wp C h) (hδ : 0 < δ) (hd : δ ≤ 1 / 2) (T : ℝ) :
    (∑ w : Fin m → Fin n → D with ∀ k ∉ E, |V v dif w k ⬝ᵥ ξ| ≤ T, ∏ i, wp (w i)) ≤
    exp (m * ((log C - h * n) * δ)) *
      ∑ x : Fin n → Fin m → D, ∏ k, factor v dif wp ξ E T δ k x := by
  let e : (Fin m → Fin n → D) ≃ (Fin n → Fin m → D) :=
    ⟨flip, flip, fun _ => rfl, fun _ => rfl⟩
  let f (x : Fin n → Fin m → D) := ∏ k, factor v dif wp ξ E T δ k x
  change _ ≤ _ * ∑ x, f x
  rw [sum_filter, ← Fintype.sum_equiv e (fun w => f (e w)) f (fun _ => rfl), mul_sum]
  apply sum_le_sum
  intro w _
  split
  · rename_i hw
    have hg (k : Fin n) : k ∈ E ∨ |V v dif w k ⬝ᵥ ξ| ≤ T := or_iff_not_imp_left.mpr (hw k)
    have he : f (e w) = ∏ i, ∏ k, tilt δ (transition wp k (w i) (w i k)) := by
      rw [prod_comm]
      apply prod_congr rfl
      intro k _
      unfold factor
      change (if k ∈ E ∨ |V v dif w k ⬝ᵥ ξ| ≤ T then ∏ i, tilt δ (transition wp k (w i) (w i k)) else (0 : ℝ)) = _
      rw [ite_eq_left (hg k)]
    have hh := prod_le_prod₀ (s := univ) (fun i _ => hwp (w i))
      (fun i _ => path_cost hwp ht hC hp hδ hd (w i))
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin, ← Real.exp_natCast_mul] at hh
    rw [he]
    exact hh
  exact mul_nonneg (exp_pos _).le (prod_nonneg fun k _ =>
    factor_nonneg v dif wp ξ E T δ hwp hδ.le k _)

/-- Conditional estimates multiply even when the good columns depend on
arbitrary pasts. The omitted columns are charged worst-case normalizers. -/
theorem finite_anti_bound {κ Δ R : ℝ} (hwp : ∀ w, 0 ≤ wp w) (ht : ∑ w, wp w = 1)
    (hC : 0 < C) (hp : PrefixBound wp C h)
    (hΔ : 0 < Δ) (hR : 0 < R) (hg : ∀ d e, d ≠ e → Δ ≤ |v d - v e|)
    (hx : ∀ i, R ≤ |ξ i|) (hδ : 0 < δ) (hd : δ ≤ 1 / 2)
    (hdM : 2 * δ * Fintype.card D ≤ 1) (hκ : 0 < κ) (hm : 0 < m)
    (hdecay : exp (2 * δ * Fintype.card D * m) * (2 * √(m : ℝ)) ≤ κ^2 * m) :
    (∑ w : Fin m → Fin n → D with ∀ k ∉ E, |V v dif w k ⬝ᵥ ξ| ≤ Δ * R / 4, ∏ i, wp (w i)) ≤
      exp (δ * m * (log C - h * n + 4 * κ * Fintype.card D * n +
        2 * Fintype.card D * E.card)) := by
  refine (rows_cost v dif ξ E hwp ht hC hp hδ hd _).trans ?_
  let A := 4 * δ * κ * Fintype.card D * m
  let Z := 2 * δ * Fintype.card D * m
  let c (k : Fin n) := exp (A + if k ∈ E then Z else 0)
  have hsum := sum_product_le (fun i : Fin n => i.val)
    (factor v dif wp ξ E (Δ * R / 4) δ) c
    (factor_nonneg v dif wp ξ E _ δ hwp hδ.le)
    (fun _ => (exp_pos _).le) (factor_past v dif wp ξ E _ δ)
    (factor_step v dif wp ξ E δ hwp hΔ hR hg hx hδ.le hdM hκ hm hdecay)
  apply le_trans (mul_le_mul_of_nonneg_left hsum (exp_pos _).le)
  have he : ∑ k : Fin n, (if k ∈ E then Z else 0) = E.card * Z := by
    rw [← sum_filter]
    simp
  unfold c
  rw [← Real.exp_sum, sum_add_distrib, he, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, ← Real.exp_add]
  unfold A Z
  exact le_of_eq (congrArg exp (by ring))

end BeyondBox.DigitMatrix
