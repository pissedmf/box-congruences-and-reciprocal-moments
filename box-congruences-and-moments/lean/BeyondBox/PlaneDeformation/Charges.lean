module

public import BeyondBox.PlaneDeformation.Cost
public import BoxMoments.Pullbacks.Family

/-!
# Retained contacts of the common divisor
-/

@[expose] public section

noncomputable section

open Finset Filter BoxMoments
open scoped Classical

namespace BeyondBox.PlaneDeformation

open MapSpaces

namespace Charges

variable {α : Type} (r N q : ℕ) (D B : α →₀ ℕ)

abbrev Active := {p : Fin D.support.card // N * B (marks D p) < D (marks D p)}

abbrev Label := Fin r × Active N D B

variable {r N D B}

def m (q : ℕ) (c : Label r N D B) := q * D (marks D c.2.val)

def b (q : ℕ) (c : Label r N D B) := q * B (marks D c.2.val)

variable {q}

theorem live (hq : 0 < q) (c : Label r N D B) : N * b q c < m q c := by
  rw [m,b,mul_left_comm N]
  exact Nat.mul_lt_mul_of_pos_left c.2.property hq

theorem length (c : Label r N D B) : q ≤ m q c :=
  Nat.le_mul_of_pos_right _ (marked_pos D _)

theorem size : Fintype.card (Label r N D B) ≤ r * D.support.card := by
  rw [Fintype.card_prod,Fintype.card_fin]
  apply Nat.mul_le_mul_left
  exact (Fintype.card_le_of_injective (fun i : Active N D B => i.val)
    Subtype.val_injective).trans_eq (Fintype.card_fin _)

theorem mass : ∑ c : Label r N D B, (m q c:ℝ) ≤ r*((q:ℝ)*Poles.Curve.degree D) := by
  have he : ∑ p : Active N D B, D (marks D p.val) ≤ Poles.Curve.degree D := by
    rw [← MapSpaces.total D]
    have hi : Function.Injective (fun p : Active N D B => p.val) := Subtype.val_injective
    refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg (subset_univ
      (univ.image (fun p : Active N D B => p.val))) (fun _ _ _ => Nat.zero_le _))
    rw [sum_image hi.injOn]
  rw [Fintype.sum_prod_type]
  simp only [m,Nat.cast_mul,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_sum,
    ← Nat.cast_sum]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr he) (Nat.cast_nonneg _)) (Nat.cast_nonneg _)

end Charges

end BeyondBox.PlaneDeformation
