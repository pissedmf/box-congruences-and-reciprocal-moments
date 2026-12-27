module

public import BeyondBox.TwistDirections.Exponents
public import BeyondBox.TwistDirections.Inverse

/-!
# Converting subpower losses into an explicit saving
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistDirections

variable {α η X M Y : ℝ} {long : Bool}

theorem save_power (hM : 1 ≤ M) (hy : 0 ≤ Y) (h : M^20 * Y ≤ X)
    {k : ℕ} (hk : k < 20) : M^k * Y ≤ X/M := by
  have hm : 0 < M := by linarith
  rw [le_div_iff₀ hm, mul_right_comm, ← pow_succ]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hM hk) hy).trans h

namespace Margins

theorem xpos (D : Margins long α η X M) : 1 < X := by linarith [D.large]

theorem mpos (D : Margins long α η X M) : 0 < M := by linarith [D.budget]

theorem index (D : Margins long α η X M) :
    (⌊X^(truncExp long η)⌋₊:ℝ) ≤ X^(truncExp long η) := by
  have h := D.xpos
  have hx : 0 < X := by linarith
  exact Nat.floor_le (by positivity)

theorem index_le (D : Margins long α η X M) : (⌊X^(truncExp long η)⌋₊:ℝ) ≤ X :=
  D.index.trans (D.order.trans (Real.sqrt_le_self_iff.mpr (Or.inr D.xpos.le)))

theorem index_one (D : Margins long α η X M) : 1 ≤ X^(truncExp long η) :=
  (one_le_pow₀ D.budget).trans D.trunc

theorem unit (D : Margins long α η X M) {k : ℕ} (hk : k < 20) :
    M^k ≤ Real.sqrt X / M := by
  have ht := D.trunc.trans D.order
  simpa using save_power D.budget zero_le_one (show M^20*1 ≤ Real.sqrt X by simpa) hk

theorem trunc_saved (D : Margins long α η X M) {k : ℕ} (hk : k < 20) :
    M^k * (Real.sqrt X / X^(truncExp long η)) ≤ Real.sqrt X / M := by
  have h := D.index_one
  have hx : 0 < X^(truncExp long η) := by linarith
  apply save_power D.budget (by positivity) _ hk
  rw [← mul_div_assoc, div_le_iff₀ (by linarith : 0 < X^(truncExp long η))]
  exact (mul_le_mul_of_nonneg_right D.trunc (Real.sqrt_nonneg X)).trans_eq (mul_comm ..)

theorem mixed_saved (D : Margins false α η X M) :
    M * (X^(heightExp α))^2 / Real.sqrt (X^(truncExp false η)) ≤ Real.sqrt X / M := by
  have hi := D.index_one
  have h : 0 < Real.sqrt (X^(truncExp false η)) :=
    Real.sqrt_pos_of_pos (by linarith)
  rw [mul_div_assoc]
  conv_lhs => lhs; rw [← pow_one M]
  apply save_power D.budget (div_nonneg (sq_nonneg _) h.le) _ (by norm_num : 1 < 20)
  rw [← mul_div_assoc, div_le_iff₀ h]
  exact D.mixed rfl

theorem inverse {V W : Type*} {S : Finset W} {h w : V → ℝ} {lam : W → ℝ}
    (D : Margins true α η X M) (H : Minima S h w lam X M)
    (hb : BoxControl h w (X^2) M) :
    (∑ y ∈ S, (lam y)⁻¹) ≤ 5 * M^5 := by
  have hl := Real.log_nonneg D.xpos.le
  have hm := D.budget
  have hm0 := D.mpos
  have hp := logs_pos D.xpos.le
  refine (H.reciprocal D.large hm hb).trans ?_
  calc
    _ ≤ M * M * (M * (M * (5*M))) := by
      gcongr
      · exact D.log
      · exact D.dyadic
      · linarith
    _ = _ := by ring

end Margins

end BeyondBox.TwistDirections
