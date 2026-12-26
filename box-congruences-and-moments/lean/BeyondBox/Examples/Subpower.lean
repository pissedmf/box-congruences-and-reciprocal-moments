module

public import BeyondBox.Examples.Jump

/-!
# The product of the index and three divisor weights is subpolynomial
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

variable {F : Rule}

theorem dominated (hH : 0 < H) (ht : 1 < t) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)*H ≤ t^n := by
  have he := tendsto_pow_const_div_const_pow_of_one_lt 1 ht
  filter_upwards [he.eventually (gt_mem_nhds (by positivity : 0 < 1/(2*H))),
    eventually_ge_atTop (1:ℕ)] with n hn hh
  have hp : (1:ℝ) ≤ n := by exact_mod_cast hh
  have hq := zero_lt_one.trans ht
  rw [pow_one,div_lt_div_iff₀ (by positivity) (by positivity)] at hn
  nlinarith

theorem weighted (h : Chain f) (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ((n:ℝ)+1)*g (f n).den^3 ≤ Q f n ^ ε := by
  let δ := min (ε/6) 1
  have hd : 0 < δ := by unfold δ; positivity
  have hu : δ ≤ 1 := min_le_right _ _
  have hv : δ ≤ ε/6 := min_le_left _ _
  have hc : 0 < Tail.cost δ := exp_pos _
  have ht : 1 < (4:ℝ)^(ε/2) := Real.one_lt_rpow (by norm_num) (by positivity)
  filter_upwards [dominated (pow_pos hc 3) ht] with n hn
  have hp := qpos f n
  have hl : ((n:ℝ)+1)*Tail.cost δ^3 ≤ Q f n ^ (ε/2) := by
    refine hn.trans ?_
    rw [← rpow_mul_natCast (by norm_num : (0:ℝ)≤4),mul_comm,
      rpow_natCast_mul (by norm_num : (0:ℝ)≤4)]
    exact rpow_le_rpow (by positivity) (h.lower n) (by positivity)
  have hg : g (f n).den ≤ Tail.cost δ * Q f n ^ δ := by
    rw [rpow_def_of_pos hp,mul_comm (log _)]
    exact (gle _).trans (Tail.pointwise (f n).den_pos hd hu)
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (gnn _) hg 3)
    (by positivity : 0 ≤ (n:ℝ)+1)).trans ?_
  rw [mul_pow,← mul_assoc,← rpow_mul_natCast hp.le]
  refine (mul_le_mul_of_nonneg_right hl (by positivity)).trans ?_
  rw [← rpow_add hp]
  apply rpow_le_rpow_of_exponent_le (qone _ _)
  norm_num
  linarith

end Examples

end Endpoint

end BeyondBox.Pairs
