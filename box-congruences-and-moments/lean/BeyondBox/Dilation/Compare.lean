module

public import BeyondBox.Dilation.ByProduct

/-!
# One-sided comparison of a rectangle with any fixed dilate
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Divisor BeyondBox.Pairs.Fourier
open scoped ContDiff Topology

namespace Dilation

variable {A B C D X δ t l q k K c u ε : ℝ} {r : ℚ} {Y i n : ℕ} {S : Finset ℕ}

variable {F : ℝ → ℝ} {L h s z : ℝ} {T : Finset (ℝ → ℝ)} {w : ℕ}

theorem compare (m : Mertens) (a : Tail.Mean) (hδ : 0 < δ) (hl : δ ≤ 1/2)
    (hc : 0 < c) (hL : L ≤ A) (B t : ℝ) (hh : 0 < h) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ u,
      mass r u c X A B ≤ mass r u c X L B + mass r u c X (A+h-t) (B+h+t) + ε := by
  obtain ⟨T,ht,hu⟩ := cover L A hh
  have he := together m a hδ hl (exp_pos (A+B)).le hc ht t hε
  filter_upwards [he,eventually_gt_atTop (0:ℝ)] with X he hx
  intro r hw u
  have hz := sum_le_sum fun w (hw : w ∈ sample r u c X (exp (A+B))) =>
    sandwich ht hu hL (before hx hw) t
  rw [sum_add_distrib,sum_add_distrib] at hz
  have hi := hz.trans (add_le_add (add_le_add
    (lower hx r u c L B _) (lower hx r u c (A+h-t) (B+h+t) _)) (he r hw u))
  unfold mass
  rw [by_product hx,← add_div]
  refine (div_le_div_of_nonneg_right hi hx.le).trans_eq ?_
  rw [add_div, mul_div_cancel_right₀ _ hx.ne']

end Dilation

end BeyondBox.Pairs
