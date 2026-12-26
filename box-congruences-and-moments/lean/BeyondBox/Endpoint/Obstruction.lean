module

public import BeyondBox.Endpoint.Index

/-!
# Necessity and divergence at every positive radius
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

variable {b : ℚ}

theorem to_small (h : CF.Link α r b) (he : 0 < ε)
    (hu : 1/ε * g r.den^3 < severity α r) : ratio r b < ε := by
  have hr : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hb : 0 < (b.den:ℝ) := by exact_mod_cast b.den_pos
  rw [one_div,inv_mul_eq_div,div_lt_iff₀ he] at hu
  rw [ratio,div_lt_iff₀ (by positivity)]
  linarith only [mul_lt_mul_of_pos_right hu hb,mul_le_mul_of_nonneg_left h.compare.1 he.le]

theorem to_large (h : CF.Link α r b) (hK : 0 < K)
    (hu : ratio r b < 1/(2*K)) : K * g r.den^3 < severity α r := by
  have hr : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hb : 0 < (b.den:ℝ) := by exact_mod_cast b.den_pos
  rw [ratio,div_lt_div_iff₀ (by positivity) (by positivity)] at hu
  apply lt_of_mul_lt_mul_right _ hb.le
  linarith only [hu,h.compare.2]

theorem Centered.condition (h : Centered α) (hi : Irrational α) :
    Tendsto (index α) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [(CF.tends hi).eventually (h.necessary (1/ε) (by positivity))] with n hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg (index_nn _ _)]
  exact to_small (CF.adjacent hi n) he hn

theorem lift_large (h : CF.Link α r b) (hs : 0 < s) (ht : 0 < t)
    (hh : 216*t^3/s < ratio r b) :
    216*t^3 * severity α r ≤ s*g r.den^3 := by
  have hr : 0 < (r.den:ℝ) := by exact_mod_cast r.den_pos
  have hb : 0 < (b.den:ℝ) := by exact_mod_cast b.den_pos
  rw [ratio,div_lt_div_iff₀ hs (by positivity)] at hh
  apply le_of_mul_le_mul_right _ hb
  linarith only [hh,mul_le_mul_of_nonneg_left h.compare.1 (show 0 ≤ 216*t^3 by positivity)]

def Unbounded (f : ℕ → ℝ) := ∀ B : ℝ, ∃ᶠ n in atTop, B < f n

theorem divergence (hi : Irrational α) (hh : Unbounded (index α)) (hs : 0 < s) :
    Unbounded (statistic α s) := by
  intro B
  let t := max 4 (48*B+1)
  have ht : 4 ≤ t := le_max_left _ _
  have hp : 0 < t := by linarith
  have hk : B < t/48 := by linarith [show 48*B+1 ≤ t from le_max_right _ _]
  have hc (q) := tiny (show 0 < 1/t by positivity) (by
    rw [← mul_div_assoc,mul_one,div_le_one hp]; exact ht) q
  have hv := (chosen_large hp).comp (CF.tends hi)
  intro hno
  have he := hv.eventually hno
  have hu := (CF.tends hi).eventually (at_scale hp α s)
  obtain ⟨n,hn,h₁,h₂⟩ := ((hh (216*t^3/s)).and_eventually (he.and hu)).exists
  exact h₁ (hk.trans_le (h₂ (hc _) (lift_large (CF.adjacent hi _) hs hp hn)))

end Endpoint

end BeyondBox.Pairs
