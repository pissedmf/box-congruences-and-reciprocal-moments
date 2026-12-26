module

public import BeyondBox.Examples.Limit

/-!
# A rational spacing estimate that also covers unreduced approximants
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Limit
open scoped Topology

namespace Endpoint

variable {α C H K s t ε X : ℝ} {m n p q M N u v d k : ℕ} {r : ℚ}

open Hyperbola

namespace Examples

variable {f : ℕ → ℚ} {β : ℝ}

variable {b : ℤ}

theorem separation (hr : 0 < m) (h : (r:ℝ) ≠ (b:ℝ)/m) :
    1 ≤ |(r:ℝ)-b/m| * (m*(r.den:ℝ)) := by
  have hp : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hq : 0 < (m:ℝ) := by exact_mod_cast hr
  have he : ((r:ℝ)-b/m)*(m*r.den) = ((r.num*m-b*r.den:ℤ):ℝ) := by
    rw [Rat.cast_def]
    push_cast
    field_simp
  have hn : ((r.num*m-b*r.den:ℤ):ℝ) ≠ 0 := by
    rw [← he]
    exact mul_ne_zero (sub_ne_zero.mpr h) (by positivity)
  rw [← abs_of_pos (by positivity : (0:ℝ)<m*r.den),← abs_mul,he]
  exact_mod_cast Int.one_le_abs (show r.num*m-b*r.den ≠ 0 by exact_mod_cast hn)

theorem smaller_den (hr : 0 < m) (he : (r:ℝ) = (b:ℝ)/m) : r.den ≤ m := by
  have hf : r = Rat.divInt b m := Rat.cast_injective (α:=ℝ)
    (by rw [Rat.divInt_eq_div,Rat.cast_div,Rat.cast_intCast,Rat.cast_intCast,Int.cast_natCast,he])
  rw [hf]
  exact Nat.le_of_dvd hr (by exact_mod_cast Rat.den_dvd b m)

theorem tracks.away (ha : tracks α f) (hr : 0 < m)
    (he : (f n:ℝ) ≠ (b:ℝ)/m) (hl : 4*(m:ℝ) ≤ Q f (n+1)) :
    1 ≤ 2*|(m:ℝ)*α-b| * Q f n := by
  have hp : 0 < (m:ℝ) := by exact_mod_cast hr
  have h₁ := qpos f n
  have h₂ := qpos f (n+1)
  have hi : |α-(f n:ℝ)| * (m*Q f n) ≤ 1/2 := by
    refine (mul_le_mul_of_nonneg_right (ha n) (by positivity)).trans ?_
    field_simp
    linarith
  have hj : 1 ≤ (|(f n:ℝ)-α| + |α-b/m|) * (m*Q f n) := (separation hr he).trans (mul_le_mul_of_nonneg_right
    (abs_sub_le (f n:ℝ) α (b/m)) (by positivity))
  rw [abs_sub_comm (f n:ℝ),add_mul,mul_comm (m:ℝ) (Q f n),← mul_assoc (|α-b/m|),
    mul_right_comm (|α-b/m|)] at hj
  have hk : |α-b/m| * m = |(m:ℝ)*α-b| := by
    rw [← abs_of_pos hp,← abs_mul,abs_of_pos hp,sub_mul,div_mul_cancel₀ _ hp.ne',mul_comm]
  rw [hk] at hj
  linarith

end Examples

end Endpoint

end BeyondBox.Pairs
