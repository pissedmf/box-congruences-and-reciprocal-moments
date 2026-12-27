module

public import BeyondBox.MovingObstruction.Geometry
public import BeyondBox.MovingObstruction.Threshold

/-!
# Quantitative failure at a fixed test radius
-/

@[expose] public section

noncomputable section

open Finset Filter BeyondBox.Pairs
open scoped Classical

namespace BeyondBox.MovingObstruction

open scoped Topology

variable {ι : Type*} {α C t s : ℝ} {N : ℕ}
variable {S : ℕ → Finset ι} {w : ℕ → ι → ℤ}

/-- Normalized number of points in the closed symmetric interval of
radius `r N^(-t)` at center `y N`. Its predicted value is `2r`. -/
def statistic (S : ℕ → Finset ι) (w : ℕ → ι → ℤ) (α t : ℝ) (y : ℕ → ℝ)
    (r : ℝ) (N : ℕ) : ℝ :=
  ((selected (S N) (w N) α (y N) (r * (N : ℝ) ^ (-t))).card : ℝ) /
    ((S N).card * (N : ℝ) ^ (-t))

/-- A relative discrepancy of at least one third. -/
def Deviates (f : ℝ → ℕ → ℝ) (r : ℝ) (N : ℕ) : Prop :=
  2 * r / 3 ≤ |f r N - 2 * r|

theorem three_tests {f : ℝ → ℕ → ℝ} (hs : 0 < s)
    (h : f s N = 0 ∨ f (2 * s) N = f (4 * s) N) :
    Deviates f s N ∨ Deviates f (2 * s) N ∨ Deviates f (4 * s) N := by
  unfold Deviates
  rcases h with h | h
  · left
    rw [h, zero_sub, abs_neg, abs_of_pos (by positivity)]
    linarith
  right
  by_contra! hn
  obtain ⟨h₁, h₂⟩ := hn
  rw [abs_lt] at h₁ h₂
  linarith

theorem Grid.discrepancy (h : Grid α C t s N) (hs : 0 < s)
    (hw : ∀ i ∈ S N, |(w N i : ℝ)| ≤ C * (N : ℝ) ^ 2) (y : ℕ → ℝ) :
    Deviates (statistic S w α t y) s N ∨
    Deviates (statistic S w α t y) (2 * s) N ∨
    Deviates (statistic S w α t y) (4 * s) N := by
  apply three_tests hs
  unfold statistic
  rcases h.dichotomy hs hw (y N) with h₁ | h₂
  · exact Or.inl (by simp [h₁])
  exact Or.inr (by rw [h₂])

/-- A finite choice of three radii suffices simultaneously for all
sequences of centers. The bad radius can depend on the sequence. -/
theorem recurrent_discrepancy (hC : 0 < C) (ht : 0 < t) (h : Recurrent α t)
    (hw : ∀ᶠ N in atTop, ∀ i ∈ S N, |(w N i : ℝ)| ≤ C * (N : ℝ) ^ 2) :
    ∃ s : ℝ, 0 < s ∧ ∀ y : ℕ → ℝ, ∃ r : ℝ,
      (r = s ∨ r = 2 * s ∨ r = 4 * s) ∧ ∃ᶠ N in atTop, Deviates (statistic S w α t y) r N := by
  obtain ⟨s, hs, hg⟩ := grids_recur hC ht h
  refine ⟨s, hs, fun y => ?_⟩
  have hf := (hg.and_eventually hw).mono fun N hN => hN.1.discrepancy (S := S) (w := w) hs hN.2 y
  rcases frequently_or_distrib.mp hf with h₁ | h₂
  · exact ⟨s, Or.inl rfl, h₁⟩
  rcases frequently_or_distrib.mp h₂ with h₂ | h₄
  · exact ⟨2 * s, Or.inr (Or.inl rfl), h₂⟩
  exact ⟨4 * s, Or.inr (Or.inr rfl), h₄⟩

theorem not_tendsto_of_deviates {f : ℝ → ℕ → ℝ} (hs : 0 < s)
    (hf : ∃ᶠ N in atTop, Deviates f s N) : ¬ Tendsto (f s) atTop (𝓝 (2 * s)) := by
  intro h
  have he := Metric.tendsto_nhds.mp h (2 * s / 3) (by positivity)
  obtain ⟨N, hn, hn'⟩ := (hf.and_eventually he).exists
  rw [Real.dist_eq] at hn'
  exact hn'.not_ge hn

/-- Generic obstruction for arbitrary finite multisets of integer
frequencies with an eventual quadratic bound. -/
theorem recurrent_failure (hC : 0 < C) (ht : 0 < t) (h : Recurrent α t)
    (hw : ∀ᶠ N in atTop, ∀ i ∈ S N, |(w N i : ℝ)| ≤ C * (N : ℝ) ^ 2) (y : ℕ → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ¬ Tendsto (statistic S w α t y r) atTop (𝓝 (2 * r)) := by
  obtain ⟨s, hs, hy⟩ := recurrent_discrepancy hC ht h hw
  obtain ⟨r, hr, hf⟩ := hy y
  have hp : 0 < r := by rcases hr with rfl | rfl | rfl <;> positivity
  exact ⟨r, hp, not_tendsto_of_deviates hp hf⟩

/-- The converse in terms of the irrationality exponent, valid even
for an arbitrary sequence of centers. -/
theorem cloud_failure (hα : Irrational α) (h : ConverseRange α t) (hC : 0 < C)
    (hw : ∀ᶠ N in atTop, ∀ i ∈ S N, |(w N i : ℝ)| ≤ C * (N : ℝ) ^ 2) (y : ℕ → ℝ) :
    ∃ r : ℝ, 0 < r ∧ ¬ Tendsto (statistic S w α t y r) atTop (𝓝 (2 * r)) := by
  obtain ⟨ht, hf⟩ := (converseRange_iff hα).mp h
  exact recurrent_failure hC ht hf hw y

end BeyondBox.MovingObstruction
