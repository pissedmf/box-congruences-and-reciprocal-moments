module

public import BeyondBox.Energy.Equality

/-!
# A harmonic bound for four restricted divisor weights
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {T R N d e f w v b i j k Z : ℕ}

def price (R : ℕ) (p : Pattern) :=
  small R p.1 * (small R p.2.1 * (small R p.2.2.1 * small R p.2.2.2))

theorem price_nn (R : ℕ) (p : Pattern) : 0 ≤ price R p :=
  mul_nonneg (small_nn ..) (mul_nonneg (small_nn ..) (mul_nonneg (small_nn ..) (small_nn ..)))

theorem pay (R : ℕ) (p : Pattern) : small R (val (decode p).1) ≤ price R p := by
  obtain ⟨b,c,a,z⟩ := p
  simp only [val,decode,price]
  refine (small_mul ..).trans ?_
  refine le_trans (mul_le_mul (small_mul R a b) (small_mul R c z) (small_nn ..)
    (mul_nonneg (small_nn ..) (small_nn ..))) ?_
  exact le_of_eq (by ring)

theorem row_price (hb : 0 < b) (R T : ℕ) :
    ∑ j ∈ segmentN b ×ˢ boxGrid (T/b), price R ⟨b,j⟩ ≤
      (small R b / b) * ((T:ℝ)^2 * H R ^ 3) := by
  simp only [price,boxGrid,sum_product,← mul_sum,← sum_mul]
  have h := small_mean R (T/b)
  have h' := h.trans (mul_le_mul_of_nonneg_right Nat.cast_div_le (H_nn R))
  have nn (K : ℕ) := sum_nonneg (s := segmentN K) (fun i _ => small_nn R i)
  have hq := mul_self_le_mul_self (nn _) h'
  refine le_trans (mul_le_mul_of_nonneg_left
    (mul_le_mul (small_mean R b) hq (mul_nonneg (nn _) (nn _))
      (mul_nonneg (by positivity) (H_nn R))) (small_nn R b)) ?_
  apply le_of_eq
  field_simp

theorem all_prices (T R : ℕ) :
    ∑ p ∈ arrangements T, price R p ≤ (T:ℝ)^2 * H T * H R ^ 4 := by
  rw [arrangements,sum_sigma]
  refine (sum_le_sum fun b hb => row_price (seg.mp hb).1 R T).trans ?_
  rw [← sum_mul]
  have hr := H_nn R
  refine (mul_le_mul_of_nonneg_right (small_harmonic R T)
    (by positivity : 0 ≤ (T:ℝ)^2 * H R^3)).trans ?_
  exact le_of_eq (by ring)

end Variance

end BeyondBox.Pairs
