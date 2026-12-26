module

public import BeyondBox.Truncation.Moment

/-!
# Two deviation estimates for the original pair count
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory

namespace Variance

variable {M T R N d e f w v b i j k Z : ℕ} {u p x δ L : ℝ} {a b' : ℤ}

theorem thin_bound (h₀ : 0 ≤ p) (h₁ : p ≤ 1) (hd : 0 < δ)
    (hz : 2*↑(N^2:ℕ)*(|u|+p) ≤ (Z:ℝ)) (hR : 0 < R) :
    law.real (bad N u p δ) ≤
      (p*N^2*expense R Z N + 2*(P N*p)*(p*loss R N))/(δ/2)^2 + p*loss R N/(δ/2) := by
  let A := {x : ℝ | δ/2 ≤ |retained R N u p x - P N*p|}
  let B := {x : ℝ | δ/2 ≤ pair N u p x - retained R N u p x}
  have hh : bad N u p δ ⊆ A ∪ B := by
    intro x hx
    apply or_iff_not_imp_left.mpr
    have hr := retained_le R N u p x
    change δ ≤ |pair N u p x - P N*p| at hx
    change ¬ δ/2 ≤ |_ - _| → δ/2 ≤ _ - _
    rw [not_le,abs_lt]
    intro he
    rcases le_abs.mp hx with h | h <;> linarith
  have hg : Good (pair N u p) := total_good ..
  have he := retained_good R N u p
  have hp := half_pos hd
  refine (measureReal_mono hh).trans ((measureReal_union_le _ _).trans ?_)
  apply add_le_add
  · exact (chebyshev he hp (m:=P N*p) (fun _ hx => hx)).trans
      (div_le_div_of_nonneg_right (retained_moment h₀ h₁ hz hR) (by positivity))
  exact (markov (hg.sub he) (fun _ => sub_nonneg.mpr (retained_le ..)) hp (fun _ hx => hx)).trans
    (div_le_div_of_nonneg_right (expected_loss h₀ h₁ hR N u) hp.le)

theorem P_bound (N : ℕ) : P N ≤ (N:ℝ)^2 := by
  have h (Q : ℕ → Prop) : (Limit.pairs Q N).card ≤ N^2 := by
    unfold Limit.pairs
    exact (card_filter_le _ _).trans (by rw [card_product,segment_card,sq])
  rw [← Nat.cast_pow]
  exact Nat.cast_le.mpr (h _)

theorem positive_expense (R Z N : ℕ) : 0 ≤ expense R Z N := by
  have := H_nn (2*N)
  unfold expense
  positivity

end Variance

end BeyondBox.Pairs
