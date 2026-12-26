module

public import BeyondBox.Examples.Exponent

/-!
# Divergence from large jumps measured with the divisor weight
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

def Large (f : ℕ → ℚ) := ∀ K : ℝ, 0 < K →
  ∃ᶠ n in atTop, K*Q f n^2 ≤ g (f n).den^3 * Q f (n+1)

theorem Chain.unbounded (h : Chain f) (ha : tracks α f) (hl : Large f) (hs : 0 < s) :
    Unbounded (statistic α s) := by
  intro B
  let t := max 4 (48*B+1)
  have ht : 4 ≤ t := le_max_left _ _
  have hp : 0 < t := by linarith
  have hk : B < t/48 := by linarith [show 48*B+1 ≤ t from le_max_right _ _]
  have hc (q) := tiny (show 0 < 1/t by positivity) (by
    rw [← mul_div_assoc,mul_one,div_le_one hp]; exact ht) q
  refine ((chosen_large hp).comp h.large).frequently ?_
  refine ((hl (432*t^3/s) (by positivity)).and_eventually
    (h.large.eventually (at_scale hp α s))).mono ?_
  intro n hn
  obtain ⟨hi,hh⟩ := hn
  refine hk.trans_le (hh (hc _) ?_)
  rw [div_mul_eq_mul_div,div_le_iff₀ hs] at hi
  apply le_of_mul_le_mul_right _ (qpos f (n+1))
  linarith only [hi,mul_le_mul_of_nonneg_left (ha.bound n) (by positivity : 0 ≤ t^3)]

end Examples

end Endpoint

end BeyondBox.Pairs
