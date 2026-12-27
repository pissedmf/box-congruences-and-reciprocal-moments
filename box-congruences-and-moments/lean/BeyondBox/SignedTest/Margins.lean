module

public import BeyondBox.SignedTest.Rect
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Quantitative margins for the distribution and deletion errors
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SignedTest


open Real

namespace Margin

variable {H D W L z Y κ R A C E F N : ℝ}

theorem distribution (hH : 26000 ≤ H)
    (hD : 0 ≤ D) (hd : D*(H^6)^2 ≤ L*W)
    (hl : H^6 ≤ L) (hw : H^6 ≤ W) {k : ℕ} (hk : (k:ℝ) ≤ H) :
    1000 * (D + (D/(1/H^6) + 4*(4*H*(L*W))*(1/H^6) + 2*k*(2*H*(W+L)))) ≤
      L*W/H^3 := by
  have h : 1 ≤ H := by linarith
  have h₀ : 0 < H := by linarith
  have h₁ : 1 ≤ H^6 := one_le_pow₀ h
  have hL : 0 < L := by linarith
  have hW : 0 < W := by linarith
  let C := L*W/H^6
  have hc : 0 < C := by unfold C; positivity
  have hd' : D*H^6 ≤ C := by
    unfold C
    rw [le_div_iff₀ (by positivity)]
    linarith only [hd]
  have hd₁ : D ≤ C := (le_mul_of_one_le_right hD h₁).trans hd'
  have hL' : L ≤ C := (le_div_iff₀ (by positivity : 0 < H^6)).mpr
    (mul_le_mul_of_nonneg_left hw hL.le)
  have hW' : W ≤ C := by
    unfold C
    rw [le_div_iff₀ (by positivity),mul_comm W]
    exact mul_le_mul_of_nonneg_right hl hW.le
  have hh : 1 ≤ H^2 := one_le_pow₀ h
  have h₂ : C ≤ H^2*C := le_mul_of_one_le_left hc.le hh
  have h₃ : H*C ≤ H^2*C := mul_le_mul_of_nonneg_right (by nlinarith) hc.le
  have h₄ := mul_le_mul_of_nonneg_left
    (mul_le_mul hk (add_le_add hW' hL') (by positivity) h₀.le) h₀.le
  calc
    _ ≤ 26000 * H^2 * C := by
      rw [show D/(1/H^6) = D*H^6 by field_simp,
        show 4*(4*H*(L*W))*(1/H^6) = 16*H*C by unfold C; ring]
      linarith only [hd',hd₁,h₂,h₃,h₄]
    _ ≤ H * H^2 * C := mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hH (sq_nonneg _)) hc.le
    _ = _ := by unfold C; field_simp

theorem deletion (hH : 26000 ≤ H) (hl : H^6 ≤ L) (hw : H^6 ≤ W) (hz : H^6 ≤ z) :
    H*(2*(L/z)*(W+1)) + L*(H*(W/z+1)) ≤ L*W/H^3 := by
  have h : 1 ≤ H := by linarith
  have h₀ : 0 < H := by linarith
  have h₁ : 1 ≤ H^6 := one_le_pow₀ h
  have hL : 0 < L := by linarith
  have hW : 0 < W := by linarith
  have h₂ := div_le_div_of_nonneg_left hL.le (by positivity) hz
  have h₃ := div_le_div_of_nonneg_left hW.le (by positivity) hz
  have h₄ : 1 ≤ W/H^6 := (one_le_div (by positivity)).mpr hw
  have h₅ : W+1 ≤ 2*W := by linarith
  calc
    _ ≤ H*(2*(L/H^6)*(2*W)) + L*(H*(2*(W/H^6))) := by
      have hz' : 0 < z := by linarith
      exact add_le_add
        (mul_le_mul_of_nonneg_left (mul_le_mul
          (mul_le_mul_of_nonneg_left h₂ (by norm_num)) h₅ (by positivity) (by positivity)) h₀.le)
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by linarith) h₀.le) hL.le)
    _ = 6*(L*W/H^5) := by field_simp; ring
    _ ≤ H^2*(L*W/H^5) := mul_le_mul_of_nonneg_right (by nlinarith) (by positivity)
    _ = _ := by field_simp

theorem after_deletion (hκ : 0 < κ) (hR : 1 ≤ R)
    (hY : 1 < Y) (hN : 1 < N) (hY' : log Y ≤ 2*log N)
    (hH : R ≤ H) (hlog : log N ≤ H) (hκ' : 12/κ ≤ H)
    (hmain : κ*Y/log Y ≤ R*A+(H+1)*C)
    (hpre : A ≤ F+E) (hE : E ≤ Y/H^3) (hC : C ≤ Y/H^3) :
    κ/(4*R)*Y/log N ≤ F := by
  have hR₀ : 0 < R := by linarith
  have hH₀ : 0 < H := by linarith
  have hY₀ : 0 < Y := by linarith
  have hL := log_pos hN
  have h₁ := div_le_div_of_nonneg_left (show 0 ≤ κ*Y by positivity) (log_pos hY) hY'
  have h₂ : 12*log N ≤ κ*H^2 := by
    have hh := mul_le_mul_of_nonneg_right ((div_le_iff₀ hκ).mp hκ') hH₀.le
    linarith
  have h₃ : R*(Y/H^3)+(H+1)*(Y/H^3) ≤ κ*Y/(4*log N) := by
    calc
      _ = (R+H+1)*(Y/H^3) := by ring
      _ ≤ (3*H)*(Y/H^3) := mul_le_mul_of_nonneg_right (by linarith) (by positivity)
      _ ≤ _ := by field_simp; linarith
  have h₄ := mul_le_mul_of_nonneg_left (hpre.trans (add_le_add le_rfl hE)) hR₀.le
  have h₅ := mul_le_mul_of_nonneg_left hC (show 0 ≤ H+1 by positivity)
  have h₆ : κ*Y/(2*log N) = 2*(κ*Y/(4*log N)) := by ring
  have h₇ : κ*Y/(4*log N) ≤ R*F := by linarith only [h₆,hmain,h₁,h₃,h₄,h₅]
  rw [show κ/(4*R)*Y/log N = (κ*Y/(4*log N))/R by ring]
  exact (div_le_iff₀' hR₀).mpr h₇

end Margin

end BeyondBox.SignedTest
