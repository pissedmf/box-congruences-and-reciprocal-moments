module

public import BeyondBox.SquareSieve.Admissible
public import BeyondBox.SquareAlgebra.Box

/-!
# Real and archimedean input on one fixed product box
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.SquareSieve

open Icosahedron SquareAlgebra

def Inside (r H : ℝ) (x : Triple) : Prop :=
  |(x.1 : ℝ) / H - 1| < r ∧ |(x.2.1 : ℝ) / H| < r ∧
    |(x.2.2 : ℝ) / H ^ 3 - 2| < r

private theorem cap {x : ℤ} {H t : ℝ} (hp : 0 < H) (ht : 0 ≤ t)
    (h : |(x : ℝ) / H - t| < 1) : (x.natAbs : ℝ) ≤ (t + 1) * H := by
  rw [Nat.cast_natAbs, Int.cast_abs, ← div_le_iff₀ hp, ← abs_of_pos hp, ← abs_div]
  obtain ⟨hl,hu⟩ := abs_lt.mp h
  rw [abs_le]
  constructor <;> linarith

/-- Every point in the scaled fixed box meets all archimedean
hypotheses of the square-divisor argument. -/
theorem geometry_box : ∃ r : ℝ, 0 < r ∧ ∀ H : ℝ, 0 < H → ∀ x : Triple,
    Inside r H x → Geometry H x := by
  obtain ⟨ε,hε,h⟩ := good_box
  refine ⟨min ε 1,lt_min hε zero_lt_one,?_⟩
  intro H hH x hx
  obtain ⟨hd,hu,hv⟩ := hx
  obtain ⟨hd',h1⟩ := lt_min_iff.mp hd
  obtain ⟨hu',h2⟩ := lt_min_iff.mp hu
  obtain ⟨hv',h3⟩ := lt_min_iff.mp hv
  obtain ⟨hd0, hlo,hhi,hr⟩ := h _ _ _ hd' hu' hv'
  have he : ((-R x.1 x.2.1 x.2.2 : ℤ) : ℝ) =
      H ^ 9 * -R ((x.1 : ℝ) / H) ((x.2.1 : ℝ) / H) ((x.2.2 : ℝ) / H ^ 3) := by
    rw [Int.cast_neg, R_scale hH.ne', mul_neg]
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (div_pos_iff_of_pos_right hH).mp hd0
  · simpa only [one_add_one_eq_two] using cap hH zero_le_one h1
  · simpa using cap (x := x.2.1) hH (le_refl (0 : ℝ)) (by simpa using h2)
  · convert cap (x := x.2.2) (pow_pos hH 3) (show (0 : ℝ) ≤ 2 by norm_num) h3 using 1
    norm_num
  · rw [he,mul_comm (7000 : ℝ)]
    exact mul_le_mul_of_nonneg_left hlo.le (by positivity)
  · rw [he,mul_comm (7200 : ℝ)]
    exact mul_le_mul_of_nonneg_left hhi.le (by positivity)
  · rw [div_div_div_cancel_right₀ hH.ne', div_pow,
      div_div_div_cancel_right₀ (pow_ne_zero 3 hH.ne')] at hr
    exact hr

end BeyondBox.SquareSieve
