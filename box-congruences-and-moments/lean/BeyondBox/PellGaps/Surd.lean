module

public import BeyondBox.PellGaps.Orbit

/-!
# The quadratic forms for the two explicit radical examples
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

def surd (P : Orbit) {H : ℤ} (hH : 0 < H) : Quad where
  α := P.s / H
  A := H ^ 2
  B := 0
  C := -P.d
  pos := sq_pos_of_pos hH
  irr := (irrational_sqrt_intCast_iff.mpr ⟨P.d_nonsquare,P.d_pos.le⟩).div_intCast hH.ne'
  root := by
    push_cast
    have hh := Int.cast_pos (R := ℝ) |>.mpr hH
    field_simp
    linear_combination (H : ℝ) * P.s_sq

namespace Orbit
variable (P : Orbit) {H : ℤ} (hH : 0 < H)

theorem surd_S : (surd P hH).S = 2 * H * P.s := by
  rw [Quad.S_eq]
  simp only [surd, Int.cast_pow, Int.cast_zero, add_zero]
  have hh := Int.cast_pos (R := ℝ) |>.mpr hH
  have hs := P.s_pos
  rw [abs_of_pos (by positivity)]
  field_simp

end Orbit
end BeyondBox.PellGaps
