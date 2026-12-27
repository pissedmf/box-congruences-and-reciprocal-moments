module

public import BeyondBox.GranvilleCount.Transfer
public import BeyondBox.GranvilleCount.Signs

/-!
# A uniform progression bound and its accumulated cost
-/

@[expose] public section

noncomputable section

open Finset ArithmeticFunction Filter
open scoped Classical

namespace BeyondBox.GranvilleCount

open scoped ArithmeticFunction.Moebius

variable {j : ℕ} {L M : ℝ} {C D : ℕ → ℕ → ℝ} {w V e : ℝ}
  {ρ : ℕ → ℕ → ℝ} {vol : ℝ → ℕ → ℝ}

theorem box_scale (e : ℝ) (L : ℝ) (C : ℕ → ℕ → ℝ) :
    e * box L C = box L (fun m k ↦ e * C m k) := by
  simp only [box, Finset.mul_sum, mul_left_comm e]

theorem box_bound (hL : 0 ≤ L) (hM : 0 ≤ M)
    (h : ∀ m ∈ below L, ∀ k ∈ below L, |C m k - D m k| ≤ M) :
    |box L C - box L D| ≤ L^2 * M := by
  unfold box
  rw [← sum_sub_distrib, sq, mul_assoc]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  refine (sum_le_card_nsmul _ _ (L * M) (fun m hm ↦ ?_)).trans ?_
  · rw [← sum_sub_distrib]
    refine (abs_sum_le_sum_abs _ _).trans ((sum_le_card_nsmul _ _ M (fun k hk ↦ ?_)).trans ?_)
    · rw [← mul_sub, abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (abs_mu _)).trans (h m hm k hk)
    · rw [nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (below_card hL) hM
  · rw [nsmul_eq_mul]
    exact mul_le_mul_of_nonneg_right (below_card hL) (mul_nonneg hL hM)

/-- A convenient intermediate exponent common to the unary and binary
progression bounds. Two indices of length `T^(1/100)` will be summed. -/
def Progress (j : ℕ) (F : ℝ → ℕ → ℕ → ℝ)
    (vol : ℝ → ℕ → ℝ) (ρ : ℕ → ℕ → ℝ) : Prop :=
  ∃ B : ℝ, 0 < B ∧ ∀ᶠ T : ℝ in atTop, ∀ m ∈ below (squareCap T),
    ∀ k ∈ below (squareCap T),
    |F T m k - vol T m * ρ m k| ≤ B * T^((j:ℝ) - 1/4)

variable {F : ℝ → ℕ → ℕ → ℝ}

theorem Progress.accumulate (h : Progress j F vol ρ) :
    Close j (fun T ↦ box (squareCap T) (F T))
      (fun T ↦ box (squareCap T) (fun m k ↦ vol T m * ρ m k)) := by
  obtain ⟨B,hB,h⟩ := h
  refine ⟨23/100,B,by norm_num,hB,?_⟩
  filter_upwards [h, eventually_gt_atTop (0:ℝ)] with T h ht
  have hL : 0 ≤ squareCap T := by unfold squareCap; positivity
  refine (box_bound hL (by positivity) h).trans_eq ?_
  unfold squareCap
  rw [← Real.rpow_mul_natCast ht.le, mul_left_comm, ← Real.rpow_add ht]
  congr 2
  push_cast
  ring

/-- From individual progression estimates to the power-saving asymptotic
for the entire (still signed) double sum. -/
theorem Progress.transfer (h : Progress j F vol ρ)
    (hv : VolumeEstimate j w V vol) (hρ : Density ρ) (hw : 0 ≤ w) (hw' : w < 1) :
    PowerSaving j (fun T ↦ box (squareCap T) (F T)) (V * series w ρ) :=
  h.accumulate.transfer (hv.transfer hρ hw hw')

end BeyondBox.GranvilleCount
