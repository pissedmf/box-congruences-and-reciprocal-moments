module

public import BeyondBox.TwistEuler.LocalData

/-!
# Absolute local logarithmic remainders
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistEuler

open Real

variable {p : ℕ}

theorem log_error {y : ℝ} (hy : -(1/2) ≤ y) :
    |log (1+y) - y| ≤ 2*y^2 := by
  have h : 0 < 1+y := by linarith
  apply abs_le.mpr
  constructor
  · have hl := one_sub_inv_le_log_of_pos h
    suffices h' : -(2*y^2) ≤ 1-(1+y)⁻¹-y by linarith
    field_simp
    nlinarith [mul_nonneg (sq_nonneg y) (show 0 ≤ 1 + 2*y by linarith)]
  · nlinarith [log_le_sub_one_of_pos h]

/-- The truncation at zero is used only to get a continuous extension. -/
def x (p : ℕ) (t : ℝ) := (p:ℝ)⁻¹ * exp (-(max t 0) * log p)

theorem continuous_x (p : ℕ) : Continuous (x p) := by unfold x; fun_prop

theorem x_nonneg (p : ℕ) (t : ℝ) : 0 ≤ x p t := by unfold x; positivity

theorem x_le (hp : p.Prime) (t : ℝ) : x p t ≤ (p:ℝ)⁻¹ := by
  have h : 0 ≤ log p := log_nonneg (by exact_mod_cast hp.one_le)
  exact mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (le_max_right _ _)) h))

theorem x_le_half (hp : p.Prime) (t : ℝ) : x p t ≤ 1/2 :=
  (x_le hp t).trans (inv_le_half hp)

theorem x_lt_one (hp : p.Prime) (t : ℝ) : x p t < 1 := by linarith [x_le_half hp t]

def rootQ (p d : ℕ) (t : ℝ) := if d = 0 then 1 else 1 - (x p t)^d

theorem rootQ_pos (hp : p.Prime) (d : ℕ) (t : ℝ) : 0 < rootQ p d t := by
  by_cases h : d = 0
  · simp [rootQ,h]
  rw [rootQ,ite_eq_right h]
  exact sub_pos.mpr (pow_lt_one₀ (x_nonneg p t) (x_lt_one hp t) h)

theorem continuous_rootQ (p d : ℕ) : Continuous (rootQ p d) := by
  by_cases h : d = 0
  · simp [funext (show ∀ t, rootQ p d t = 1 from fun t => by simp [rootQ,h])]
    exact continuous_const
  rw [show rootQ p d = (fun t => 1-(x p t)^d) by funext; simp [rootQ,h]]
  exact continuous_const.sub ((continuous_x p).pow d)

theorem rootQ_error (hp : p.Prime) (d : ℕ) (t : ℝ) :
    |log (rootQ p d t) + (if d = 1 then x p t else 0)| ≤ 4*((p:ℝ)⁻¹)^2 := by
  have hx := x_nonneg p t
  have h2 := x_le_half hp t
  have hsq : x p t ^ 2 ≤ ((p:ℝ)⁻¹)^2 := by gcongr; exact x_le hp t
  by_cases hd : d = 0
  · simp [rootQ,hd]
  have hc : x p t ^ d ≤ x p t := by
    simpa only [pow_one] using
      (pow_le_pow_of_le_one hx (x_lt_one hp t).le (show 1 ≤ d by omega))
  have hl := log_error (y := -(x p t)^d) (by linarith)
  rw [neg_sq,sub_neg_eq_add,← sub_eq_add_neg] at hl
  rw [rootQ,ite_eq_right hd]
  by_cases hd1 : d = 1
  · rw [ite_eq_left hd1]
    rw [hd1,pow_one] at hl ⊢
    nlinarith
  rw [ite_eq_right hd1,add_zero]
  have hc2 : x p t ^ d ≤ x p t ^ 2 :=
    pow_le_pow_of_le_one hx (x_lt_one hp t).le (by omega)
  have hp0 : 0 ≤ x p t ^ d := by positivity
  obtain ⟨hu,hv⟩ := abs_le.mp hl
  exact abs_le.mpr ⟨by nlinarith,by nlinarith⟩

end BeyondBox.TwistEuler
