module

public import BeyondBox.Gauge.Dimension
public import BeyondBox.SelbergArc.Base

/-!
# Moving centers in increasing lists with a quadratic counting law
-/

@[expose] public section

noncomputable section

open Finset Filter MeasureTheory Real BeyondBox.Pairs.Spectrum BeyondBox.SelbergArc
open scoped Classical

namespace BeyondBox.MovingDimension

open scoped Topology ENNReal

variable {ι : Type*} {s : ℕ → Finset ι} {ξ : ι → ℝ}
variable {N M i j m : ℕ} {μ t θ ε D d K c C A γ δ p q u v x y a b r : ℝ}

/-- The input is the single-scale second moment for half-open intervals. -/
def Variance (s : ℕ → Finset ι) (ξ : ι → ℝ) (μ : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/μ → ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ N : ℕ in atTop, ∀ u p : ℝ, 1/(N:ℝ)^2 ≤ p → p ≤ 3/4 →
      (∫ y in Set.Ico (0:ℝ) 1, (count (s N) ξ y u p - (s N).card*p)^2) ≤
        C*(N:ℝ)^ε*((N:ℝ)^2*p + (N:ℝ)^(4-4*θ)*p^(2*θ))

/-- Each list entry contributes once if it belongs to `y + pJ` modulo one. -/
def intervalCount (f : Finset ι) (ξ : ι → ℝ) (y p : ℝ) (J : Set ℝ) : ℝ :=
  ∑ i ∈ f, if ∃ z : ℤ, ∃ w ∈ J, ξ i - y - z = w*p then (1:ℝ) else 0

def cutoff (a b : ℝ) := 1/(4+4*max |a| |b|)

/-- Convergence simultaneously for all real intervals and endpoint choices,
uniform in the admissible scale. The threshold may depend on the interval. -/
def Regular (s : ℕ → Finset ι) (ξ : ι → ℝ) (t y : ℝ) : Prop :=
  ∀ a b : ℝ, a < b → ∀ J : Set ℝ, Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b →
    ∀ ε : ℝ, 0 < ε → ∀ᶠ N : ℕ in atTop, ∀ p : ℝ, (N:ℝ)^(-t) ≤ p → p ≤ cutoff a b →
      |intervalCount (s N) ξ y p J / ((s N).card*p) - (b-a)| < ε

def exceptional (s : ℕ → Finset ι) (ξ : ι → ℝ) (t : ℝ) : Set ℝ :=
  {y ∈ Set.Ico (0:ℝ) 1 | ¬Regular s ξ t y}

/-- The gain in the relative second moment. -/
def gain (μ t : ℝ) := 2*(2+t)/μ-2*t

def Growth (s : ℕ → Finset ι) (c : ℝ) : Prop :=
  Tendsto (fun N : ℕ => ((s N).card:ℝ)/(N:ℝ)^2) atTop (𝓝 c)

theorem Growth.eventually_bounds (hc : 0 < c) (h : Growth s c) (hd : 0 < δ) :
    ∀ᶠ N : ℕ in atTop, (1-δ)*c*N^2 ≤ (s N).card ∧ ((s N).card:ℝ) ≤ (1+δ)*c*N^2 := by
  have hl := h.eventually (le_mem_nhds (show (1-δ)*c < c by nlinarith))
  have hu := h.eventually (ge_mem_nhds (show c < (1+δ)*c by nlinarith))
  filter_upwards [hl,hu,eventually_gt_atTop 0] with N hn hm hp
  exact ⟨(le_div_iff₀ (by positivity : 0 < (N:ℝ)^2)).mp hn,
    (div_le_iff₀ (by positivity : 0 < (N:ℝ)^2)).mp hm⟩

end BeyondBox.MovingDimension
