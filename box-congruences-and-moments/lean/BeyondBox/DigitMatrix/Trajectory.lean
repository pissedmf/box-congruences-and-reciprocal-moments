module

public import BeyondBox.DigitMatrix.Tree
public import BeyondBox.DigitMatrix.TiltColumn

/-!
# One-column bounds conditioned on the past
-/

@[expose] public section

noncomputable section

open Finset Function Real
open scoped Classical

namespace BeyondBox.DigitMatrix

variable {D : Type*} [Fintype D] [Nonempty D] {m n : ℕ}

variable (v : D ↪ ℝ) (dif : Bool) (wp : (Fin n → D) → ℝ)
    (ξ : Fin m → ℝ) (E : Finset (Fin n)) (T δ : ℝ)

/-- The factor contributed by one column of a history in column-major order. -/
def factor (k : Fin n) (x : Fin n → Fin m → D) :=
  if k ∈ E ∨ |V v dif (flip x) k ⬝ᵥ ξ| ≤ T then
    ∏ i, tilt δ (transition wp k (flip x i) (x k i))
  else 0

theorem factor_nonneg (hwp : ∀ w, 0 ≤ wp w) (hd : 0 ≤ δ)
    (k : Fin n) (x : Fin n → Fin m → D) : 0 ≤ factor v dif wp ξ E T δ k x := by
  unfold factor
  split
  · exact prod_nonneg fun i _ => (transition_nonneg hwp _ _ _).trans
      (le_tilt (transition_nonneg hwp _ _) (transition_sum _ _ _) hd _)
  exact le_rfl

omit [Fintype D] [Nonempty D] in
private theorem row_update (x : Fin n → Fin m → D) (k : Fin n) (d : Fin m → D)
    (i : Fin m) : flip (update x k d) i = update (flip x i) k (d i) := by
  funext j
  by_cases h : j = k
  · simp [flip, h]
  simp [flip, update_of_ne h]

theorem factor_past (k j : Fin n) (hjk : j ≠ k) (hle : j.val ≤ k.val)
    (x : Fin n → Fin m → D) (d : Fin m → D) :
    factor v dif wp ξ E T δ j (update x k d) = factor v dif wp ξ E T δ j x := by
  have hv : V v dif (flip (update x k d)) j = V v dif (flip x) j := by
    funext i
    simp only [V, row_update, entry, update_of_ne hjk]
    split
    · rename_i hj
      rw [update_of_ne (show (⟨j.val - 1, by omega⟩ : Fin n) ≠ k by
        intro eq
        have he : j.val - 1 = k.val := congrArg Fin.val eq
        omega)]
    rfl
  have ht (i : Fin m) : transition wp j (flip (update x k d) i) = transition wp j (flip x i) := by
    apply transition_eq
    intro r hr
    rw [row_update, update_of_ne (show r ≠ k by omega)]
  simp only [factor, hv, ht, update_of_ne hjk]

omit [Fintype D] [Nonempty D] in
private theorem column_sep {Δ R : ℝ} (hΔ : 0 < Δ) (hR : 0 < R)
    (hg : ∀ d e, d ≠ e → Δ ≤ |v d - v e|) (hx : ∀ i, R ≤ |ξ i|)
    (k : Fin n) (x : Fin n → Fin m → D) (i : Fin m) (d e : D) (hne : d ≠ e) :
    Δ * R / 4 - -(Δ * R / 4) <
      |entry v dif (update (flip x i) k d) k * ξ i -
        entry v dif (update (flip x i) k e) k * ξ i| := by
  have he : entry v dif (update (flip x i) k d) k -
      entry v dif (update (flip x i) k e) k = v d - v e := by
    simp only [entry, update_self]
    split
    · rename_i hk
      have hj : (⟨k.val - 1, by omega⟩ : Fin n) ≠ k := by
        intro eq
        have he : k.val - 1 = k.val := congrArg Fin.val eq
        omega
      rw [update_of_ne hj, update_of_ne hj]
      ring
    ring
  rw [← sub_mul, he, abs_mul]
  exact lt_of_lt_of_le (by nlinarith : Δ * R / 4 - -(Δ * R / 4) < Δ * R)
    (mul_le_mul (hg _ _ hne) (hx i) hR.le (abs_nonneg _))

theorem factor_step {Δ R κ : ℝ} (hwp : ∀ w, 0 ≤ wp w)
    (hΔ : 0 < Δ) (hR : 0 < R) (hg : ∀ d e, d ≠ e → Δ ≤ |v d - v e|)
    (hx : ∀ i, R ≤ |ξ i|) (hδ : 0 ≤ δ) (hd : 2 * δ * Fintype.card D ≤ 1)
    (hκ : 0 < κ) (hm : 0 < m)
    (hdecay : exp (2 * δ * Fintype.card D * m) * (2 * √(m : ℝ)) ≤ κ^2 * m)
    (k : Fin n) (x : Fin n → Fin m → D) :
    (∑ d, factor v dif wp ξ E (Δ * R / 4) δ k (update x k d)) ≤
      exp (4 * δ * κ * Fintype.card D * m + if k ∈ E then 2 * δ * Fintype.card D * m else 0) := by
  let q (i : Fin m) := transition wp k (flip x i)
  have he (d : Fin m → D) (i : Fin m) :
      transition wp k (flip (update x k d) i) = q i := by
    apply transition_eq
    intro j hj
    rw [row_update, update_of_ne hj.ne]
  have hq (i : Fin m) : ∀ d, 0 ≤ q i d := transition_nonneg hwp _ _
  have ht (i : Fin m) : ∑ d, q i d = 1 := transition_sum wp _ _
  simp only [factor, he, update_self]
  by_cases hk : k ∈ E
  · simp only [hk, true_or, ite_true]
    exact (tilt_total_le hq ht hδ).trans (exp_le_exp.mpr (le_add_of_nonneg_left (by positivity)))
  let a (i : Fin m) (d : D) := entry v dif (update (flip x i) k d) k * ξ i
  have ha (d : Fin m → D) :
      V v dif (flip (update x k d)) k ⬝ᵥ ξ = ∑ i, a i (d i) := by
    simp only [dotProduct, V, row_update, a]
  simp only [hk, false_or, ite_false, add_zero, ha, abs_le, ← sum_filter]
  exact tilt_column a _ _ hq ht (column_sep v dif ξ hΔ hR hg hx k x) hδ hd hκ hm hdecay

end BeyondBox.DigitMatrix
