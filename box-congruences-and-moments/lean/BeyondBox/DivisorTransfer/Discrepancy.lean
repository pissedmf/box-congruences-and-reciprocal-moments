module

public import BeyondBox.DivisorTransfer.Global
public import BeyondBox.HyperCompletion.Bridge

/-!
# The discrepancy on a reduced residue class
-/

@[expose] public section

noncomputable section

open Finset Real BeyondBox.HyperCompletion BeyondBox.Pairs.Size
open scoped Classical

namespace BeyondBox.DivisorTransfer

variable {q : ℕ} [NeZero q] {a x y : ZMod q}
variable {r i j d e n k u v m X Y N : ℕ} {B D L K H Z ρ : ℝ}

/-- The discrepancy between the divisor sum on a reduced class and the
average over reduced classes. -/
def discrepancy (a : ZMod q) (N : ℕ) : ℝ :=
  (∑ n ∈ Icc 1 N with ((n:ℕ):ZMod q) = a, (n.divisors.card:ℝ)) -
    (1/(q.totient:ℝ)) * ∑ n ∈ Icc 1 N with n.Coprime q, (n.divisors.card:ℝ)

theorem discrepancy_sum (a : ZMod q) (N : ℕ) :
    discrepancy a N = ∑ n ∈ Icc 1 N, (n.divisors.card:ℝ)*weight a n := by
  rw [discrepancy, sum_filter, sum_filter, mul_sum, ←sum_sub_distrib]
  refine sum_congr rfl fun n _ => ?_
  simp only [weight,ZMod.isUnit_iff_coprime]
  split_ifs <;> ring

/-- An explicit polylogarithmic version with the losses kept separate. -/
theorem finite (ha : IsUnit a) (hq : 1 ≤ q) (hN : q ≤ N)
    (hv : Variation (weight a) B) (hb : 0 ≤ B)
    (hm : CenteredMoment a r L) (hr : 0 < r) (hl : 1 ≤ L) :
    |discrepancy a N| ≤ 16*(4*B+2*L)*(1+log N)^2*(scale q r * √((N:ℝ)/q)) := by
  rw [discrepancy_sum]
  apply global _ (rectangle_bound ha hv hb hm hr hl) (by linarith) (scale_one q r) hq hN
  intro x y X Y
  exact (hv x y X Y).trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Uniform centered moment hypothesis. This remains an open input. -/
def MomentInput (r : ℕ) : Prop :=
  ∃ L : ℕ → ℝ, Subpower L ∧ ∀ (q : ℕ) [NeZero q], 1 < q →
    ∀ a : ZMod q, IsUnit a → CenteredMoment a r (L q)

def loss (F L : ℕ → ℝ) (q : ℕ) : ℝ :=
  4*(2*F q + q.divisors.card) + 2*L q

theorem loss_subpower {F L : ℕ → ℝ} (hf : Subpower F) (hl : Subpower L) :
    Subpower (loss F L) := by
  have two := Subpower.const (by norm_num : (1:ℝ) ≤ 2)
  exact ((Subpower.const (by norm_num : (1:ℝ) ≤ 4)).mul
    ((two.mul hf).add subpower_tau)).add (two.mul hl)

end BeyondBox.DivisorTransfer
