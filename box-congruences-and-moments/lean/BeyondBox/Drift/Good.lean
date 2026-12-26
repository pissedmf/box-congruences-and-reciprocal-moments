module

public import BeyondBox.Drift.Count

/-!
# Error over all selected cells for a single small gcd
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Arc Endpoint Hyperbola
open Size hiding row
open scoped Topology

namespace Drift

variable {a h k : ℤ} {q d i j m n u v J : ℕ}
  {A B C L T X Y Z t z x y : ℝ}

variable {p w : ℕ × ℕ}

variable (r : Range Z C q) (ha : IsCoprime a (q:ℤ))
    (hx : 0 < X) (hy : 0 < Y) (hJ : 0 < J) (hX : X ≤ C*Z^200) (hY : Y ≤ C*Z^200)
    (hh : Split T L z)
include r ha hx hy hJ hX hY

omit hJ in
theorem tile_error (hu : Supply Z) (he : (common h q:ℝ) ≤ Z^110)
    (hw : w ∈ mesh J) :
    |((tile a h q J X Y w).card:ℝ) - X*Y/q/(J:ℝ)^2*G q h| ≤ 8*C^2*Z^161 := by
  obtain ⟨hi,hj⟩ := mem_product.mp hw
  obtain ⟨hx₀,hx₁,hx₂,hx₃⟩ := edges hx hi
  obtain ⟨hy₀,hy₁,hy₂,hy₃⟩ := edges hy hj
  have hf := good hu r ha he hx₀ hx₁ (hx₂.trans hX) hy₀ hy₁ (hy₂.trans hY)
  rw [hx₃,hy₃] at hf
  rw [← full r.pos ha,show X*Y/q/(J:ℝ)^2 * (Hyperbola.count a h q 0 q 0 q/q) =
    (X/J/q*(Y/J/q))*Hyperbola.count a h q 0 q 0 q by ring]
  exact hf

theorem good_error (hu : Supply Z) (he : (common h q:ℝ) ≤ Z^110) (T t L : ℝ) :
    |observed a q J T X Y t L h - estimate q J T X Y t L h| ≤
      (J:ℝ)^2*(8*C^2*Z^161) := by
  have hz := zero_le_one.trans r.one
  rw [observed,subdivide hx hy hJ,estimate,← mul_assoc,mul_comm _ ((samples _ _ _ _ _).card:ℝ),
    ← nsmul_eq_mul,← sum_const,← sum_sub_distrib]
  apply finite_error _ _ (by positivity) (samples_bound _ _ _ _ _)
  exact fun w hw => tile_error r ha hx hy hX hY hu he (mem_filter.mp hw).1

end Drift

end BeyondBox.Pairs
