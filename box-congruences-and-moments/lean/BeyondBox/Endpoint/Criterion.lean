module

public import BeyondBox.Endpoint.Times

/-!
# Exact criterion for quadratic pair correlation at arbitrary irrational rotations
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

def Moving (α : ℝ) :=
  ∀ c ε : ℝ, 0 < c → 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ u P, ArcTest α u (c/N) P →
    |((pairs P N).card:ℝ)/N - c/2| < ε

theorem Moving.centered (h : Moving α) : Centered α := by
  intro s hs
  rw [Metric.tendsto_nhds]
  intro ε he
  filter_upwards [h (2*s) ε (by positivity) he] with N hh
  have ht := hh _ _ (on_closed α (-(s/N)) (2*s/N))
  rw [Real.dist_eq,statistic,Limit.centered]
  rwa [mul_div_cancel_left₀ _ (by norm_num : (2:ℝ) ≠ 0)] at ht

theorem Regular.moving (h : Regular α) (hi : Irrational α)
    (m : Mertens) (a : Tail.Mean) (u : UnitEstimate) : Moving α := by
  have hd : Dilations α := fun _ hd =>
    Drift.law m a u (hi.mul_natCast hd.ne') (h.times hd)
  intro c ε hc he
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (hd.same hc he),
    eventually_gt_atTop (0:ℕ)] with N hh hn
  intro t P hP
  rw [bijection P hn]
  exact hh t P hP

/-- The denominators are those of Mathlib's real continued fraction.
Necessity and divergence are in Endpoint.Obstruction, without analytic inputs. -/
theorem criterion (m : Mertens) (a : Tail.Mean) (u : UnitEstimate) (hi : Irrational α) :
    (Centered α ↔ Tendsto (index α) atTop (𝓝 0)) ∧ (Moving α ↔ Centered α) := by
  have hs (h : Tendsto (index α) atTop (𝓝 0)) := (regular hi h).moving hi m a u
  exact ⟨⟨fun h => h.condition hi,fun h => (hs h).centered⟩,
    ⟨Moving.centered,fun h => hs (h.condition hi)⟩⟩

theorem product_law (m : Mertens) (a : Tail.Mean) (u : UnitEstimate) (hi : Irrational α)
    (h : Tendsto (index α) atTop (𝓝 0)) {D : ℝ → ℝ → Prop} {A c : ℝ} (hD : Jordan D C A)
    (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ t P, ArcTest α t (c/X) P →
      |((pick P X C D).card:ℝ)/X - c*A| < ε := by
  filter_upwards [hD.limit (Drift.law m a u hi (regular hi h)) hc he] with X hX
  exact hX α rfl

end Endpoint

end BeyondBox.Pairs
