module

public import BeyondBox.Windows.Shadow

/-!
# The shrinking-window product theorem for a Jordan region
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins BeyondBox.Pairs.Limit BeyondBox.Pairs.Dilation
open scoped Topology

namespace Thin

variable {α u l A B C X δ t c ε η ρ H : ℝ} {r : ℚ} {P Q : ℕ → Prop} {w i j : ℕ}
variable {R D : ℝ → ℝ → Prop} {a b x y : ℝ} {f g : ℝ → ℝ → ℝ}
variable {s z d e : ℝ} {n p q m : ℕ}

theorem steps (h : Step C f A) (hl : ArcLaw ρ R) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ α, R X α → ∀ H, Range ρ X H → ∀ u P, ArcTest α u (c/H/X) P →
      |integral P X C f * H - c*A| < ε := by
  induction h generalizing ε with
  | zero => exact Eventually.of_forall fun X α _ H _ u P _ => by simpa [integral] using he
  | corner a b ha hb hu hv =>
    filter_upwards [hl ha hb hc he,eventually_gt_atTop (0:ℝ)] with X hh hx
    intro α hr H hH u P hp
    rw [at_corner P hx ha hb hu hv,show ∀ z : ℝ, z/X*H = z/(X/H) from fun z => by simp only [div_eq_mul_inv,mul_inv,inv_inv]; ring]
    exact hh α hr H hH u P hp
  | add h g ih ig =>
    filter_upwards [ih (half_pos he),ig (half_pos he)] with X hh hg
    intro α hr H hH u P hp
    rw [Limit.add,add_mul,abs_lt]
    have hi := abs_lt.mp (hh α hr H hH u P hp)
    have hj := abs_lt.mp (hg α hr H hH u P hp)
    constructor <;> linarith
  | sub h g ih ig =>
    filter_upwards [ih (half_pos he),ig (half_pos he)] with X hh hg
    intro α hr H hH u P hp
    rw [Limit.sub,sub_mul,abs_lt]
    have hi := abs_lt.mp (hh α hr H hH u P hp)
    have hj := abs_lt.mp (hg α hr H hH u P hp)
    constructor <;> linarith

theorem jordan (h : Jordan D C A) (hl : ArcLaw ρ R) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ α, R X α → ∀ H, Range ρ X H → ∀ u P, ArcTest α u (c/H/X) P →
      |((pick P X C D).card:ℝ)/(X/H) - c*A| < ε := by
  obtain ⟨f,g,a,b,hf,hg,ha,hb,hu⟩ := h.content (ε/2/c) (by positivity)
  filter_upwards [steps hf hl hc (half_pos he),steps hg hl hc (half_pos he),
    eventually_gt_atTop (0:ℝ)] with X hh hg hx
  intro α hr H hH u P hp
  rw [show ∀ z : ℝ, z/(X/H)=z/X*H from fun z => by simp only [div_eq_mul_inv,mul_inv,inv_inv]; ring,← Limit.grid,abs_lt]
  have h₁ := (abs_lt.mp (hh α hr H hH u P hp)).1
  have h₂ := (abs_lt.mp (hg α hr H hH u P hp)).2
  have h₃ := Limit.mono P hx C fun x y hx hy => (hu x y hx hy).1
  have h₄ := Limit.mono P hx C fun x y hx hy => (hu x y hx hy).2
  have h₅ := mul_le_mul_of_nonneg_right h₃ (zero_le_one.trans hH.1)
  have h₆ := mul_le_mul_of_nonneg_right h₄ (zero_le_one.trans hH.1)
  have hat := (lt_div_iff₀ hc).mp (by linarith : A-a < ε/2/c)
  have hbt := (lt_div_iff₀ hc).mp (by linarith : b-A < ε/2/c)
  constructor <;> linarith

theorem product (m : Mertens) (a : Tail.Mean) (s : Shiu) (hρ : 0 < ρ) (hδ : 0 < δ) (hl : δ ≤ 1/2)
    (h : Jordan D C A) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ H, Range ρ X H → ∀ u P, ArcTest r u (c/H/X) P →
      |((pick P X C D).card:ℝ)/(X/H) - c*A| < ε := by
  filter_upwards [jordan h (fractions_law m a s hδ hl hρ) hc he] with X hh
  exact fun r hw => hh r ⟨r,hw,rfl⟩


end Thin

end BeyondBox.Pairs
