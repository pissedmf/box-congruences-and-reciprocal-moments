module

public import BeyondBox.Contact.Expense

/-!
# Frobenius slopes and the cost of all marked digits

The geometric input concerns a semistable quotient for one Frobenius
pullback. The classical bound of Shepherd-Barron suffices. See also
Zhao, arXiv:1408.5117, (2.1) and Proposition 2.1.
-/

@[expose] public section

noncomputable section

open Finset BoxMoments
open scoped Classical

namespace BeyondBox.Contact

variable {J : Type*} [Fintype J] {ℓ : ℕ} {u : ℕ → ℝ} {D : ℝ}

/-- For one pullback, some semistable factor controls the top slope.
The constant can be taken to be (rank - 1) times max(0, 2g - 2). -/
def Step (ℓ : ℕ) (u : ℕ → ℝ) (D : ℝ) :=
  ∀ t, ∃ x ≤ u t, ∃ y ≥ u (t+1), y ≤ ℓ*x + D

theorem iteration (h : Step ℓ u D) (t : ℕ) {ε : ℝ}
    (hb : D ≤ ((ℓ:ℝ)-1)*ε) :
    u t + ε ≤ (ℓ:ℝ)^t * (u 0 + ε) := by
  induction t with
  | zero => simp
  | succ t ih =>
    obtain ⟨x,hx,y,hy,hy'⟩ := h t
    rw [pow_succ',mul_assoc]
    have hu := mul_le_mul_of_nonneg_left ih (Nat.cast_nonneg ℓ)
    have hux := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg ℓ)
    linarith

theorem frobenius (h : Step ℓ u D) (t : ℕ) (hl : 1 < ℓ) (hd : 0 ≤ D) :
    u t ≤ (ℓ:ℝ)^t * (u 0 + D / ((ℓ:ℝ)-1)) := by
  have hp : 0 < (ℓ:ℝ)-1 := sub_pos.mpr (by exact_mod_cast hl)
  have he := div_nonneg hd hp.le
  exact (le_add_of_nonneg_right he).trans
    (iteration h t (by rw [mul_div_cancel₀ _ hp.ne']))

theorem aggregate (r : ℕ) (n : J → ℕ) {μ ν : J → ℝ} {q ε : ℝ}
    (hq : 0 ≤ q) (he : 0 ≤ ε) (h : ∀ j, ν j ≤ q*(μ j + ε)) :
    cost r n ν ≤ q * (cost r n μ + (r * ∑ j, (n j:ℝ)) * ε) := by
  unfold cost
  rw [mul_assoc (r:ℝ) _ ε,← mul_add,← mul_assoc, mul_comm q, mul_assoc,
      sum_mul,← sum_add_distrib,mul_sum _ _ q]
  refine mul_le_mul_of_nonneg_left (sum_le_sum fun j _ => ?_) (Nat.cast_nonneg (α := ℝ) r)
  rw [← mul_add,mul_left_comm q (n j:ℝ)]
  refine mul_le_mul_of_nonneg_left (max_le ?_ ?_) (Nat.cast_nonneg (α := ℝ) (n j))
  · exact mul_nonneg hq (add_nonneg (le_max_left _ _) he)
  exact (h j).trans (mul_le_mul_of_nonneg_left
    (add_le_add_left (le_max_right _ _) _) hq)

end BeyondBox.Contact
