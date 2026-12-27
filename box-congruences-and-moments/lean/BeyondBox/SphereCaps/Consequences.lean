module

public import BeyondBox.SphereCaps.Actual

/-!
# The predicted exponents and the random-wave cap premise
-/

@[expose] public section

noncomputable section

open Finset Real
open scoped Classical

namespace BeyondBox.SphereCaps

/-- A uniform version on the full range `r ≤ R`, stronger than the
asymptotic input in Maffucci, Conjecture 1.5. -/
def BourgainRudnick : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, 0 < C ∧
    ∀ (R : ℝ) (z : Vec ℝ) (r : ℝ), 1 ≤ R → 0 ≤ r → r ≤ R →
      ((cap Form.round 0 R z r).ncard : ℝ) ≤ C * R^ε * (1+r^2/R)

theorem estimate_unweighted (b : ℕ) (hR : 0 < R) (r : ℝ) :
    1+r^2/(b*R) ≤ 1+r^2/R := by
  rcases eq_or_ne b 0 with rfl | hb
  · simp only [Nat.cast_zero,zero_mul,div_zero,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  have hb' := Nat.one_le_cast (α := ℝ) |>.mpr (Nat.pos_of_ne_zero hb)
  exact add_le_add_right (div_le_div_of_nonneg_left (sq_nonneg _) hR
    (le_mul_of_one_le_left hR.le hb')) _

theorem bourgain_rudnick (h : CapBound Form.round) : BourgainRudnick := by
  intro ε hε
  obtain ⟨A,hA,h⟩ := cap_count h ε hε
  refine ⟨A*2^ε,by positivity,?_⟩
  intro R z r hR hr hrR
  have hr' := Real.rpow_le_rpow (show 0 ≤ 1+r by positivity)
    (show 1+r ≤ 2*R by linarith) hε.le
  rw [Real.mul_rpow (by norm_num) (by positivity)] at hr'
  apply (h 0 R z r (by positivity) hr).trans
  rw [mul_assoc A (2^ε) (R^ε)]
  exact mul_le_mul (mul_le_mul_of_nonneg_left hr' hA.le)
    (estimate_unweighted _ (by positivity) _) (by positivity) (by positivity)

end BeyondBox.SphereCaps
