module

public import BeyondBox.Windows.Irrational

/-!
# The finer quadratic law, uniformly in the arc and the thinning factor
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

theorem subtriangle (m : Mertens) (a : Tail.Mean) (s : Shiu) (hρ : 0 < ρ) (h : Below α) (hp : 0 < p) (hq : 0 < q)
    (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ H, Range ρ X H → ∀ u P, ArcTest α u (c/H/X) P →
      |((sector P X p q).card:ℝ)/(X/H) - c*(1/((p:ℝ)*q))| < ε := by
  have hi := Thin.irrational m a s (h.times (Nat.mul_pos hp hq).ne') hρ
  have hh := area.scale (by exact_mod_cast hp : (1:ℝ) ≤ p) (by exact_mod_cast hq : (1:ℝ) ≤ q)
  filter_upwards [jordan hh hi hc he,eventually_gt_atTop (0:ℝ)] with X hz hx
  intro H hH u P hP
  rw [detach P hp hq hx]
  exact hz _ rfl H hH u _ (hP.lift p q)

theorem same (m : Mertens) (a : Tail.Mean) (s : Shiu) (hρ : 0 < ρ) (h : Below α) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ H, Range ρ X H → ∀ u P, ArcTest α u (c/H/X) P →
      |((equal P X).card:ℝ)/(X/H) - c/2| < ε := by
  have hh {p q : ℕ} := Thin.subtriangle (p:=p) (q:=q) m a s hρ h (c:=c) (ε:=ε/5)
  have hε : 0 < ε/5 := by positivity
  have h₁ : 0 < (1:ℕ) := by decide
  have h₂ : 0 < (2:ℕ) := by decide
  filter_upwards [hh h₁ h₁ hc hε, hh h₂ h₁ hc hε, hh h₁ h₂ hc hε, hh h₂ h₂ hc hε]
    with X h₀₀ h₁₀ h₀₁ h₁₁
  intro H hH u P hP
  have e₀ := abs_lt.mp (h₀₀ H hH u P hP)
  have e₁ := abs_lt.mp (h₁₀ H hH u P hP)
  have e₂ := abs_lt.mp (h₀₁ H hH u P hP)
  have e₃ := abs_lt.mp (h₁₁ H hH u P hP)
  norm_num at e₀ e₁ e₂ e₃
  rw [parity,add_div,sub_div,sub_div,mul_div_assoc,abs_lt]
  constructor <;> linarith

/-- Uniformity in the arc position, including either endpoint convention. -/
theorem quadratic (m : Mertens) (a : Tail.Mean) (s : Shiu) (hρ : 0 < ρ) (h : Below α) (hc : 0 < c) (he : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ H, Range ρ N H → ∀ u P, ArcTest α u (c/H/N) P →
      |((pairs P N).card:ℝ)/(N/H) - c/2| < ε := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (Thin.same m a s hρ h hc he),
    eventually_gt_atTop (0:ℕ)] with N hh hn
  intro H hH u P hP
  rw [bijection P hn]
  exact hh H hH u P hP


end Thin

end BeyondBox.Pairs
