module

public import BeyondBox.Limit.Quadrant

/-!
# The uniform product law on every bounded Jordan measurable set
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

theorem Step.limit (h : Step C f A) (hl : Law R) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ α, R X α → ∀ u P, ArcTest α u (c/X) P →
      |integral P X C f - c*A| < ε := by
  induction h generalizing ε with
  | zero => exact Eventually.of_forall fun X α _ u P _ => by simpa [integral] using he
  | corner a b ha hb hu hv =>
    filter_upwards [hl ha hb hc he,eventually_gt_atTop (0:ℝ)] with X hh hx
    intro α hr u P hp
    rw [at_corner P hx ha hb hu hv]
    exact hh α hr u P hp
  | add h g ih ig =>
    filter_upwards [ih (half_pos he),ig (half_pos he)] with X hh hg
    intro α hr u P hp
    rw [Limit.add,abs_lt]
    have hi := abs_lt.mp (hh α hr u P hp)
    have hj := abs_lt.mp (hg α hr u P hp)
    constructor <;> linarith
  | sub h g ih ig =>
    filter_upwards [ih (half_pos he),ig (half_pos he)] with X hh hg
    intro α hr u P hp
    rw [Limit.sub,abs_lt]
    have hi := abs_lt.mp (hh α hr u P hp)
    have hj := abs_lt.mp (hg α hr u P hp)
    constructor <;> linarith

variable {D : ℝ → ℝ → Prop}

theorem Jordan.limit (h : Jordan D C A) (hl : Law R) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ α, R X α → ∀ u P, ArcTest α u (c/X) P →
      |((pick P X C D).card:ℝ)/X - c*A| < ε := by
  obtain ⟨f,g,a,b,hf,hg,ha,hb,hu⟩ := h.content (ε/2/c) (by positivity)
  filter_upwards [hf.limit hl hc (half_pos he),hg.limit hl hc (half_pos he),
    eventually_gt_atTop (0:ℝ)] with X hh hg hx
  intro α hr u P hp
  rw [← grid,abs_lt]
  have h₁ := (abs_lt.mp (hh α hr u P hp)).1
  have h₂ := (abs_lt.mp (hg α hr u P hp)).2
  have h₃ := mono P hx C fun x y hx hy => (hu x y hx hy).1
  have h₄ := mono P hx C fun x y hx hy => (hu x y hx hy).2
  have hat := (lt_div_iff₀ hc).mp (by linarith : A-a < ε/2/c)
  have hbt := (lt_div_iff₀ hc).mp (by linarith : b-A < ε/2/c)
  constructor <;> linarith

theorem product (m : Mertens) (a : Tail.Mean) (hδ : 0 < δ) (hl : δ ≤ 1/2)
    (h : Jordan D C A) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ u P, ArcTest r u (c/X) P →
      |((pick P X C D).card:ℝ)/X - c*A| < ε := by
  filter_upwards [h.limit (rational m a hδ hl) hc he] with X hh
  exact fun r hw => hh r ⟨r,hw,rfl⟩

end Limit

end BeyondBox.Pairs
