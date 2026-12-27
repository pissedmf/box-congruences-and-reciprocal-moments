module

public import BeyondBox.DyadicMax.Grid
public import Mathlib.Algebra.Order.Floor.Semiring

/-!
# Monotone interpolation between grid lengths
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.DyadicMax

variable {P x M U X u : ℝ} {N : ℕ} {F : ℝ → ℝ}

/-- A uniform grid of `N` cells and top endpoint `P`. -/
def point (P : ℝ) (N k : ℕ) : ℝ := k * (P / N)

theorem point_top (P : ℝ) (hN : 0 < N) : point P N N = P :=
  mul_div_cancel₀ P (by positivity)

theorem point_succ (P : ℝ) (N k : ℕ) : point P N (k+1) = point P N k + P/N := by
  simp [point, add_mul]

theorem point_le (hP : 0 < P) (hN : 0 < N) {k : ℕ} (hk : k ≤ N) : point P N k ≤ P := by
  apply le_trans _ (point_top P hN).le
  unfold point
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hk) (by positivity)

/-- The cell containing `x` when it lies strictly below the last grid point. -/
theorem bracket (hP : 0 < P) (hN : 0 < N) (hx : 0 ≤ x) (hxp : x < P) :
    ∃ k < N, point P N k ≤ x ∧ x ≤ point P N (k+1) := by
  have hstep : 0 < P/N := by positivity
  have hlt : x / (P/N) < N := by
    rw [div_lt_iff₀ hstep, mul_div_cancel₀ _ (by positivity)]
    exact hxp
  refine ⟨⌊x / (P/N)⌋₊, (Nat.floor_lt (by positivity)).mpr hlt, ?_, ?_⟩
  · exact (le_div_iff₀ hstep).mp (Nat.floor_le (by positivity))
  · unfold point
    rw [Nat.cast_add, Nat.cast_one]
    exact ((div_lt_iff₀ hstep).mp (Nat.lt_floor_add_one _)).le

/-- The mean changes by at most `M * (P/N)` between adjacent grid points. -/
theorem interpolate (hP : 0 < P) (hN : 0 < N) (hM : 0 ≤ M)
    (hF : MonotoneOn F (Set.Icc 0 P)) (hx : 0 ≤ x) (hxp : x ≤ P)
    (h : ∀ k ≤ N, |F (point P N k) - M * point P N k| ≤ U) :
    |F x - M*x| ≤ U + M*(P/N) := by
  rcases hxp.eq_or_lt with he | hlt
  · subst x
    simpa only [point_top P hN] using (h N le_rfl).trans
      (le_add_of_nonneg_right (show 0 ≤ M*(P/N) by positivity))
  obtain ⟨k,hk,hl,hr⟩ := bracket hP hN hx hlt
  have fx : x ∈ Set.Icc 0 P := ⟨hx,hxp⟩
  have fl := hF ⟨by unfold point; positivity, hl.trans hxp⟩ fx hl
  have fr := hF fx ⟨hx.trans hr, point_le hP hN hk⟩ hr
  have hlo := (abs_le.mp (h k hk.le)).1
  have hhi := (abs_le.mp (h (k+1) hk)).2
  have h₁ := mul_le_mul_of_nonneg_left hl hM
  have h₂ := mul_le_mul_of_nonneg_left hr hM
  rw [point_succ, mul_add] at h₂
  rw [point_succ] at fr hhi
  rw [mul_add] at hhi
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- In a band `P/2 ≤ x ≤ P` the relative mesh is at most twice the grid spacing.
The same constant works simultaneously for all lengths of the band. -/
theorem interpolate_band (hX : 0 < X) (hP : 0 < P) (hN : 0 < N) (hM : 0 ≤ M)
    (hF : MonotoneOn F (Set.Icc 0 P)) (hx : P ≤ 2*x) (hxp : x ≤ P)
    (hu : 0 < u) (hmesh : 1 / (N : ℝ) ≤ u)
    (h : ∀ k ≤ N, |F (point P N k) - M * point P N k| ≤ u * (X^2 * P)) :
    |F x - M*x| ≤ 2 * u * (X^2 + M) * x := by
  have hs : P / N ≤ P * u := by
    simpa only [mul_one_div] using mul_le_mul_of_nonneg_left hmesh hP.le
  apply (interpolate hP hN hM hF (by linarith) hxp h).trans
  calc
    _ ≤ u * (X^2 * P) + M*(P*u) :=
      add_le_add_right (mul_le_mul_of_nonneg_left hs hM) _
    _ = u * (X^2 + M) * P := by ring
    _ ≤ u * (X^2 + M) * (2*x) := mul_le_mul_of_nonneg_left hx (by positivity)
    _ = _ := by ring

end BeyondBox.DyadicMax
