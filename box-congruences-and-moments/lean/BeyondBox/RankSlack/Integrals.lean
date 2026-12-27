module

public import BeyondBox.RankSlack.Geometry
public import BeyondBox.RankStrata.Data

/-!
# Local strata with the signed real volume and its clipped approximation
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RankSlack

open BeyondBox.GranvilleCount BeyondBox.TwistParameters

open Polynomial BeyondBox.RankStrata

variable {f : ℤ[X]} {positive : Bool} {n : ℕ} {C : ℝ}

def strata (M : Mass f n) (hn : 6 ≤ n) (hpos : 0 < full (realForm f n) positive)
    (h : Control (realForm f n) n positive C) : Strata where
  mass := M.mass
  cap := max M.cap C
  sector := full (realForm f n) positive
  integral := fun t => M.mass t * (full (realForm f n) positive * (t:ℝ) ^ (4/(n:ℝ)))
  cap_pos := M.cap_pos.trans_le (le_max_left _ _)
  sector_pos := hpos
  zero := M.zero
  nonneg := M.nonneg
  support := M.support
  density := fun t ht => (M.density t ht).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  lower := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [M.zero]
    have ht' : (1:ℝ) ≤ t := by exact_mod_cast Nat.pos_of_ne_zero ht
    rw [mul_comm _ (M.mass t)]
    exact mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right hpos.le (Real.one_le_rpow ht' (by positivity))) (M.nonneg t)
  upper := by
    intro t
    rcases eq_or_ne t 0 with rfl | ht
    · simp [M.zero]
    have hM := M.nonneg t
    have ht' : (1:ℝ) ≤ t := by exact_mod_cast Nat.pos_of_ne_zero ht
    have hn' : (6:ℝ) ≤ n := by exact_mod_cast hn
    have hx : 4/(n:ℝ) ≤ 3/4 := (div_le_iff₀ (by linarith : 0 < (n:ℝ))).mpr (by linarith)
    rw [abs_of_nonneg (by positivity),← mul_assoc,mul_comm (M.mass t)]
    exact mul_le_mul
      (mul_le_mul_of_nonneg_right (h.full_le.trans (le_max_right _ _)) hM)
      (Real.rpow_le_rpow_of_exponent_le ht' hx) (by positivity)
      (mul_nonneg (M.cap_pos.le.trans (le_max_left _ _)) hM)

def scaled (F : ℝ × ℝ → ℝ) (positive : Bool) (n : ℕ) (L : ℝ) (s : ℕ) :=
  clip F positive (ratio n L s)⁻¹ * (s:ℝ) ^ (4/(n:ℝ))

theorem scaled_bounds {F : ℝ × ℝ → ℝ} {B L : ℝ}
    (h : Control F n positive C) (hc : C ≤ B) (hl : 0 < L) {s : ℕ} (hs : 0 < s) :
    |scaled F positive n L s| ≤ B * (s:ℝ) ^ (4/(n:ℝ)) ∧
    |scaled F positive n L s - full F positive * (s:ℝ) ^ (4/(n:ℝ))| ≤
      B * (s:ℝ) ^ (4/(n:ℝ)) * min 1 (ratio n L s ^ (n-2)) := by
  have hr : 0 < ratio n L s := by unfold ratio; positivity
  have ht : 0 ≤ (s:ℝ) ^ (4/(n:ℝ)) := by positivity
  unfold scaled
  rw [abs_mul,← sub_mul,abs_mul,abs_of_nonneg ht]
  constructor
  · exact mul_le_mul_of_nonneg_right ((h.clip_le _ (inv_pos.mpr hr)).trans hc) ht
  · rw [mul_right_comm B]
    exact mul_le_mul_of_nonneg_right ((h.loss _ hr).trans
      (mul_le_mul_of_nonneg_right hc (by positivity))) ht

end BeyondBox.RankSlack
