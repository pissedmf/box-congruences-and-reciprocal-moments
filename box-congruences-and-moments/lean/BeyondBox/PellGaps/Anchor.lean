module

public import BeyondBox.PellGaps.Seed
public import BeyondBox.PellGaps.Bridge

/-!
# The adjustable first factor in each allocation
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.PellGaps

open Real
namespace Seed
variable {F : Shape} (A : Seed F)

def U₀ (h : ℕ) := F.a * (F.P.X h / A.r) * A.s
def V₀ (h : ℕ) := (F.P.Y h / (F.b * A.s)) * A.r

theorem U_mul {m : ℕ} (hm : Odd m) :
    A.U₀ (m*A.base) * A.r = F.a * F.P.X (m*A.base) * A.s := by
  have hd := A.hx.trans (F.P.X_dvd hm _)
  unfold U₀
  rw [mul_right_comm _ A.s, mul_assoc F.a, Int.ediv_mul_cancel hd]

theorem V_mul {m : ℕ} (hm : Odd m) :
    A.V₀ (m*A.base) * (F.b * A.s) = F.P.Y (m*A.base) * A.r := by
  have hd := A.hy.trans (F.P.Y_dvd hm _)
  unfold V₀
  rw [mul_right_comm _ A.r, Int.ediv_mul_cancel hd]

theorem U_pos {m : ℕ} (hm : Odd m) : 0 < A.U₀ (m*A.base) := by
  apply pos_of_mul_pos_left _ A.hr.le
  rw [A.U_mul hm]
  exact mul_pos (mul_pos F.ha (F.P.X_pos _)) A.hs

theorem V_pos {m : ℕ} (hm : Odd m) : 0 < A.V₀ (m*A.base) := by
  apply pos_of_mul_pos_left _ (mul_pos F.hb A.hs).le
  rw [A.V_mul hm]
  exact mul_pos (F.P.Y_pos (mul_pos hm.pos A.odd.pos)) A.hr

theorem first_product {m : ℕ} (hm : Odd m) :
    A.U₀ (m*A.base) * A.V₀ (m*A.base) * F.b =
      F.a * F.P.X (m*A.base) * F.P.Y (m*A.base) := by
  apply mul_right_cancel₀ (mul_pos A.hr A.hs).ne'
  have h := congrArg₂ (fun x y : ℤ ↦ x*y) (A.U_mul hm) (A.V_mul hm)
  linear_combination h

theorem first_log {m : ℕ} (hm : Odd m) :
    log (A.U₀ (m*A.base)) - log (A.V₀ (m*A.base)) =
      A.center - F.P.tilt (m*A.base) 1 := by
  have hU := Int.cast_pos (R := ℝ) |>.mpr (A.U_pos hm)
  have hV := Int.cast_pos (R := ℝ) |>.mpr (A.V_pos hm)
  have hx := Int.cast_pos (R := ℝ) |>.mpr (F.P.X_pos (m*A.base))
  have hy := Int.cast_pos (R := ℝ) |>.mpr (F.P.Y_pos (mul_pos hm.pos A.odd.pos))
  have hr := Int.cast_pos (R := ℝ) |>.mpr A.hr
  have hs := Int.cast_pos (R := ℝ) |>.mpr A.hs
  have ha := Int.cast_pos (R := ℝ) |>.mpr F.ha
  have hb := Int.cast_pos (R := ℝ) |>.mpr F.hb
  have h₁ := congrArg (fun n : ℤ ↦ log n) (A.U_mul hm)
  have h₂ := congrArg (fun n : ℤ ↦ log n) (A.V_mul hm)
  simp only [Int.cast_mul] at h₁ h₂
  rw [log_mul hU.ne' hr.ne', log_mul (by positivity) hs.ne', log_mul ha.ne' hx.ne'] at h₁
  rw [log_mul hV.ne' (by positivity), log_mul hb.ne' hs.ne', log_mul hy.ne' hr.ne'] at h₂
  simp [center,Orbit.tilt,Orbit.coord]
  linarith

end Seed
end BeyondBox.PellGaps
