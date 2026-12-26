module

public import BeyondBox.Drift.Multiples

/-!
# The mean of the complete-box densities over all moving bands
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

def model (q J : ℕ) (T t L : ℝ) :=
  ∑ h ∈ labels t T L, G q h * ((samples J T t L h).card:ℝ)

theorem model_eq (hq : 0 < q) (ht : 0 ≤ T) (hl : 0 ≤ L) (t : ℝ) (J : ℕ) :
    model q J T t L =
    ∑ u ∈ segmentN q, row q u * total J (q.gcd u) T t L := by
  simp only [model,G,sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun u _ => ?_
  rw [← multiples (Nat.gcd_pos_of_pos_left u hq) ht hl, mul_sum]
  refine sum_congr rfl fun h _ => ?_
  split <;> simp

theorem independent (hq : 0 < q) (J : ℕ) (L : ℝ) :
    ∑ u ∈ segmentN q, row q u * ((J:ℝ)^2*(L/(q.gcd u))) = (J:ℝ)^2*L := by
  have he (u : ℕ) : row q u * ((J:ℝ)^2*(L/(q.gcd u))) = (J:ℝ)^2*L/q := by
    have hp := Nat.gcd_pos_of_pos_left u hq
    unfold row
    field_simp
  simp only [he,sum_const,segment_card,nsmul_eq_mul]
  field_simp

theorem mean (hq : 0 < q) (hJ : 0 < J) (hh : Split T L z) (t : ℝ) :
    |model q J T t L - (J:ℝ)^2*L| ≤
      g q * ((J:ℝ)^2*(2*z+(1+T)/J)) := by
  rw [model_eq hq hh.top.le hh.width.le,← independent hq,← sum_sub_distrib,
    ← full_mass hq,sum_mul]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
  intro u _
  rw [← mul_sub,abs_mul,abs_of_nonneg (row_nn _ _)]
  exact mul_le_mul_of_nonneg_left (total_error (Nat.gcd_pos_of_pos_left u hq) hh hJ t)
    (row_nn _ _)

end Drift

end BeyondBox.Pairs
