module

public import BeyondBox.Centers.Ranks

/-!
# First and second moment estimates for the geometric majorant
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Centers

variable {α θ μ A B C L U V X Y W p s u y x t β δ ε κ K a b : ℝ}
variable {d h i j k m n q w N M R D T E : ℕ}

theorem major_sum (ha : Quality α θ A) (hm : 0 < m) (hN : 0 < N)
    (hl : Loss m N B) (hb : H N ≤ B) :
    ∑ h ∈ segmentN m, major α N h ≤ 715*B^3*(N:ℝ)*(m+cap θ A m N) := by
  have he := sum_le_sum (s:=segmentN m) fun h _ => major_at hb hl.one α h
  rw [← mul_sum] at he
  have ho := hl.one
  exact he.trans ((mul_le_mul_of_nonneg_left (rank_sum ha hm hN hl hb)
    (by positivity)).trans_eq (by ring))

theorem major_squares (ha : Quality α θ A) (hm : 0 < m) (hN : 0 < N)
    (hl : Loss m N B) (hb : H N ≤ B) :
    ∑ h ∈ segmentN m, major α N h^2 ≤ 23353*B^4*(N:ℝ)^2*(m+cap θ A m N^2) := by
  have he := sum_le_sum (s:=segmentN m) fun h _ => pow_le_pow_left₀
    ((Nat.cast_nonneg (α:=ℝ) N).trans (major_ge α N h)) (major_at hb hl.one α h) 2
  simp_rw [mul_pow (11*B*N)] at he
  rw [← mul_sum] at he
  exact he.trans ((mul_le_mul_of_nonneg_left (rank_squares ha hm hN hl hb)
    (by positivity)).trans_eq (by ring))

end Centers

end BeyondBox.Pairs
