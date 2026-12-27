module

public import BeyondBox.ArithmeticChart.Fibres

/-!
# Multiplicative energy with a loss in the size of one set
-/

@[expose] public section

noncomputable section

open Finset BoxMoments BoxMoments.Geometry BeyondBox.Sparse BeyondBox.BaseCase
open scoped Classical

namespace BeyondBox.ArithmeticChart

open scoped Pointwise

variable {D : Fin 2 → Type*} [∀ i, Fintype (D i)] [∀ i, DecidableEq (D i)]
  {pairs : Datum → Prop} {C : Fin 2 → ℝ} {K ε : ℝ}

theorem square_loss (N : ℕ) (ε : ℝ) : ((N : ℝ)^2)^(ε/2) = (N : ℝ)^ε := by
  rw [← Real.rpow_natCast_mul (by positivity),show ((2:ℕ):ℝ)*(ε/2) = ε by push_cast; ring]

theorem energy (hV : Truncated pairs)
    (hm : (single (rect_window (Fin 2))).Realizations pairs D (Fintype.card (Fin 2) + 1))
    (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D (Singles (Fin 2)) C K) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)), S.Nonempty →
      ((S+S).card : ℝ) ≤ K * S.card →
      (S.mulEnergy S : ℝ) ≤ B * (S.card : ℝ)^ε * ((S.card : ℝ)^2 + (S.card : ℝ)^4 / p) := by
  obtain ⟨B,hB,h'⟩ := energy_estimate hV hm hc h (half_pos he)
  have hb : 0 ≤ B := zero_le_one.trans hB
  refine ⟨4+B,by positivity,?_⟩
  intro p hp S hn hs
  have hq := (h' p S hn hs).1
  rw [square_loss] at hq
  let x := (S.card : ℝ)^ε
  let m := max 1 ((S.card : ℝ)^2 / p)
  have hx : 1 ≤ x := Real.one_le_rpow (Nat.one_le_cast.mpr hn.card_pos) he.le
  have hx' : 0 ≤ x := zero_le_one.trans hx
  have hm' : 1 ≤ m := le_max_left _ _
  have hh : (4:ℝ) ≤ 4*x*m := (le_mul_of_one_le_right (by norm_num) hx).trans
    (le_mul_of_one_le_right (by positivity) hm')
  refine hq.trans ((mul_le_mul_of_nonneg_right (add_le_add hh le_rfl) (sq_nonneg _)).trans ?_)
  rw [show (4*x*m + B * (S.card : ℝ)^ε * max 1 ((S.card : ℝ)^2 / p)) * (S.card : ℝ)^2 =
      (4+B) * x * (m * (S.card : ℝ)^2) by unfold x m; ring]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have ht : m ≤ 1 + (S.card : ℝ)^2 / p :=
    max_le (le_add_of_nonneg_right (by positivity)) (le_add_of_nonneg_left zero_le_one)
  exact (mul_le_mul_of_nonneg_right ht (sq_nonneg _)).trans_eq (by ring)

theorem product_growth (hV : Truncated pairs)
    (hm : (single (rect_window (Fin 2))).Realizations pairs D (Fintype.card (Fin 2) + 1))
    (hc : ∀ i, 0 ≤ C i) (h : ProgressionCover D (Singles (Fin 2)) C K) (he : 0 < ε) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (p : ℕ) [Fact p.Prime] (S : Finset (ZMod p)), S.Nonempty →
      ((S+S).card : ℝ) ≤ K * S.card →
      min ((S.card : ℝ)^2) p ≤ ((S*S).card : ℝ) * (B * (S.card : ℝ)^ε) := by
  obtain ⟨B,hB,h'⟩ := energy_estimate hV hm hc h (half_pos he)
  have hb : 0 ≤ B := zero_le_one.trans hB
  refine ⟨4+B,by positivity,?_⟩
  intro p hp S hn hs
  have hq := (h' p S hn hs).2
  rw [square_loss] at hq
  refine hq.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
  rw [add_mul]
  exact add_le_add_left (le_mul_of_one_le_right (by norm_num)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hn.card_pos) he.le)) _

end BeyondBox.ArithmeticChart
