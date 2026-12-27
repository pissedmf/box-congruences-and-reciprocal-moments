module

public import BeyondBox.DoublePell.Scope

/-!
# Rectangular billiards at a real quadratic aspect ratio
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DoublePell

/-- The consecutive spacings among the first `N` levels of the full spectrum. -/
def consecutiveGaps (α : ℝ) (N : ℕ) : Set ℝ :=
  {g | ∃ x y : ℝ, x ∈ first α N ∧ y ∈ first α N ∧ x < y ∧ g = y - x ∧
    ∀ t, IsLevel α t → x < t → y ≤ t}

/-- The pair-based minimum used by the construction has the consecutive-gap specification. -/
theorem δ_isLeast {α : ℝ} {N : ℕ} (hα : 0 < α) (hi : Irrational α) (hN : 2 ≤ N) :
    IsLeast (consecutiveGaps α N) (δ α N) := by
  refine ⟨δ_consecutive hα hi hN, ?_⟩
  rintro _ ⟨x,y,hx,hy,hxy,rfl,_⟩
  simpa only [abs_of_pos (sub_pos.mpr hxy)] using δ_le hy hx hxy.ne'

theorem sqrt_orbit_conjugate (n : ℕ) :
    ((sqrtOrbit n).re : ℝ) - Real.sqrt 2 * (sqrtOrbit n).im =
      (2-Real.sqrt 2) / (3 + 2*Real.sqrt 2)^n := by
  have hi : (3 : ℝ) - Real.sqrt 2 * 2 = (3 + 2*Real.sqrt 2)⁻¹ := by
    apply eq_inv_of_mul_eq_one_right
    linear_combination -4 * Real.sq_sqrt (show (0:ℝ) ≤ 2 by norm_num)
  have h : negEmb (sqrtOrbit n) =
      (2-Real.sqrt 2) * (3 - Real.sqrt 2 * 2)^n := by
    unfold sqrtOrbit
    rw [map_mul,map_pow,negEmb_def,negEmb_def]
    norm_num
  have he := (negEmb_def (sqrtOrbit n)).symm.trans h
  norm_num at he
  rw [he,hi,inv_pow,div_eq_mul_inv]

/-- Closed form of the error at the explicit lattice points for the square root of two. -/
theorem sqrt_two_formula (n : ℕ) (hn : 0 < n) :
    let x := (sqrtOrbit n).re
    let y := (sqrtOrbit n).im
    level (Real.sqrt 2) (x+2*y).natAbs (x+3).natAbs -
      level (Real.sqrt 2) (x-2*y).natAbs (3*x+1).natAbs =
    -4*((2-Real.sqrt 2) / (3 + 2*Real.sqrt 2)^n)^2 := by
  dsimp only
  rw [(sqrt_two_pair n hn).2.2.2.2,sqrt_orbit_conjugate]

/-- B09, rectangular part. The norm-two branch needs a square times a positive
rational multiple of the radical. The general branch needs no norm-two assumption. -/
theorem billiard {d : ℕ} {α : ℝ} (hd : 0 < d) (hs : ¬ IsSquare d) (hα : 0 < α)
    (hi : Irrational α) (hf : InField d α) :
    (∃ c B C : ℝ, 0 < c ∧ 0 < B ∧ 0 < C ∧ ∀ N : ℕ, 2 ≤ N →
      c / N ≤ δ α N ∧ δ α N ≤ B * Real.exp (C * Real.sqrt (Real.log N)) / N) ∧
    (NormTwo d → ∀ {r : ℚ} {b : ℝ}, 0 < r → InField d b → b ≠ 0 →
      α = (r : ℝ)*Real.sqrt d*b^2 → InverseGaps α) := by
  refine ⟨billiard_general hd hs hα hi hf, ?_⟩
  intro hw r b hr hb hb0 he
  exact billiard_norm_two hd hs hα hi hf hw hr hb hb0 he

end BeyondBox.DoublePell
