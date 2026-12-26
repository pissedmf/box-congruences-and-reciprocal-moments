module

public import BeyondBox.Endpoint.Rows

/-!
# From central divisors to solutions in the square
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

theorem horizontal (hq : 0 < q) (M : ℕ) :
    M * (∑ u ∈ segmentN M, ∑ d ∈ piece q M u, (d.totient:ℝ)) ≤
      2*((collection q M).card:ℝ)*q := by
  have hh := sum_le_sum fun u (_ : u ∈ segmentN M) => slice hq M u
  rw [← Finset.mul_sum,← Finset.sum_mul,← Finset.mul_sum] at hh
  rw [collection,← sum_boole,sum_product]
  simpa only [sum_boole] using hh

theorem across (q M : ℕ) :
    M * (∑ d ∈ middle q M, weight d) ≤
      2 * (∑ u ∈ segmentN M, ∑ d ∈ piece q M u, (d.totient:ℝ)) := by
  simp only [piece,sum_filter]
  rw [sum_comm (s:=segmentN M),Finset.mul_sum,Finset.mul_sum]
  apply sum_le_sum
  intro d hd
  have hh := lower_ratio (mem_filter.mp hd).2.1 (Nat.pos_of_mem_divisors (mem_filter.mp hd).1)
  have he : ∑ u ∈ segmentN M, (if d ∣ u then (d.totient:ℝ) else 0) =
      ((M/d:ℕ):ℝ)*d.totient := by
    rw [← sum_filter,sum_const,nsmul_eq_mul,← multiple_count]
    rfl
  rw [he,weight,mul_div_left_comm,← mul_assoc,mul_comm ((d.totient):ℝ)]
  exact mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg _)

theorem square (hq : 0 < q) (h : (q:ℝ) ≤ K*g q*M) (hc : 4*((small q K).card:ℝ) ≤ g q) :
    (M:ℝ)^2*g q ≤ 8*(collection q M).card*(q:ℝ) := by
  have hh := (mul_le_mul_of_nonneg_left (middle_mass h hc) (Nat.cast_nonneg M)).trans (across q M)
  linarith only [mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg M),horizontal hq M]

end Endpoint

end BeyondBox.Pairs
