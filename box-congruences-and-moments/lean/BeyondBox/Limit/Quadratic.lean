module

public import BeyondBox.Limit.Difference

/-!
# Quadratic pair correlation in moving arcs

This is the pair statement of the revised work B03. The reciprocal-prime
estimate and the divisor average are displayed as hypotheses.
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Dilation
open scoped Topology

namespace Limit

variable {α u l A B C X δ t c ε η : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}

variable {R : ℝ → ℝ → Prop}

variable {a b x y : ℝ} {f g : ℝ → ℝ → ℝ}

variable {s z d e : ℝ} {n : ℕ}

variable {p q m : ℕ}

/-- Uniformity in the arc position, including either endpoint convention. -/
theorem quadratic (m : Mertens) (a : Tail.Mean) (h : Below α) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ u P, ArcTest α u (c/N) P →
      |((pairs P N).card:ℝ)/N - c/2| < ε := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (same m a h hc he),
    eventually_gt_atTop (0:ℕ)] with N hh hn
  intro u P hP
  rw [bijection P hn]
  exact hh u P hP

def near_zero (α s : ℝ) (N : ℕ) (w : ℕ) :=
  ∃ z : ℤ, |α*w-z| ≤ s/N

def statistic (α s : ℝ) (N : ℕ) :=
  ((pairs (near_zero α s N) N).card:ℝ) / N

theorem centered (α s : ℝ) (N : ℕ) :
    near_zero α s N = closed α (-(s/N)) (2*s/N) := by
  funext w
  simp only [near_zero,closed,Set.mem_Icc,abs_le,show -(s/N)+2*s/N=s/N by ring]

theorem vanishes (h : Irrational α) (N : ℕ) : statistic α 0 N = 0 := by
  have he : pairs (near_zero α 0 N) N = ∅ := by
    apply eq_empty_of_forall_notMem
    rintro ⟨i,j⟩ hv
    obtain ⟨hi,hj,_,z,hz⟩ := mem_pairs.mp hv
    have hp : 0 < j^2-i^2 := by rw [diff hj]; exact Nat.mul_pos (by omega) (by omega)
    rw [zero_div,abs_nonpos_iff,sub_eq_zero] at hz
    exact (h.mul_natCast hp.ne').ne_int _ hz
  simp [statistic,he]

/-- The centered law uses all ordered indices m < n and both endpoints. -/
theorem pair_correlation (m : Mertens) (a : Tail.Mean) (h : Below α) (hs : 0 ≤ s) :
    Tendsto (statistic α s) atTop (𝓝 s) := by
  rcases hs.eq_or_lt with hs|hs
  · subst s
    simpa only [funext (vanishes h.1)] using (tendsto_const_nhds (x:=(0:ℝ)) (f:=atTop (α:=ℕ)))
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [quadratic m a h (show 0 < 2*s by positivity) he] with N hh
  have ht := hh _ _ (on_closed α (-(s/N)) (2*s/N))
  rw [Real.dist_eq,statistic,centered]
  rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht

end Limit

end BeyondBox.Pairs
