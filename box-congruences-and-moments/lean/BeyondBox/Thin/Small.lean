module

public import BeyondBox.Thin.Costs

/-!
# The small-group bound with a quadratic iterated-logarithm loss
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins
open Tail (top gap)

namespace Thin

variable {A B C D X J V U H P β Δ δ ε K W R b k t : ℝ}
  {s : Finset Point} {r : ℚ} {p i n j : ℕ} {v : Point}

def smallCost (C ε : ℝ) :=
  4*C^3+6 + (cost*(24*C^3+6*(2*C))*6 + cost*(4*C^3+6*C))*(100/ε)

theorem short_side (ha : 0 < A) (hb : 0 < B) (hd : 0 < Δ) (h : ∀ v ∈ s, In β A B Δ v) :
    (s.card:ℝ) ≤ 4*A*B*Δ+6*min A B := by
  rcases le_total A B with hh|hh
  · rw [min_eq_left hh]; exact horizontal ha hb hd h
  rw [min_eq_right hh]; exact vertical ha hb hd h

theorem Small.estimate (g : Small ε X J H D) (m : Mertens)
    (hc : 0 < C) (ha : 0 < A) (hb : 0 < B) (h : A*B ≤ top C X D)
    (hh : A+B ≤ 2*C*X*exp J) (hs : ∀ v ∈ s, In β A B (gap (C/H) X D) v) :
    (s.card:ℝ) ≤ smallCost C ε * J^2 * budget X H D ε := by
  have hx := g.xp
  have hp := g.hp
  have hd := g.dp
  have he := g.ep
  have hΔ : 0 < gap (C/H) X D := by unfold gap; positivity
  have ht := g.bp
  have hK := cost_pos
  have hj := g.jp
  have hu : 0 < start ε J := by linarith [g.lo]
  have hv : 1 ≤ stop ε J := by linarith [g.lo,g.upper]
  have h₀ := g.area hc h
  by_cases hl : min A B ≤ X / exp (8*J)
  · have h₁ : (s.card:ℝ) ≤ (4*C^3+6)*budget X H D ε := by
      linarith only [short_side ha hb hΔ hs,hl.trans g.floor,h₀]
    refine h₁.trans (mul_le_mul_of_nonneg_right ?_ ht.le)
    refine le_trans ?_ (le_mul_of_one_le_right (by unfold smallCost; positivity :
      0 ≤ smallCost C ε) (one_le_pow₀ g.big))
    exact le_add_of_nonneg_right (by positivity)
  obtain ⟨hl,hr⟩ := le_min_iff.mp (g.space.trans (le_of_not_ge hl))
  have h₁ := transfer m g.depth hl hr hΔ hs g.big g.hi
  have h₂ := mul_le_mul_of_nonneg_left
    (show 24*A*B*gap (C/H) X D+6*((A+B)/exp (start ε J)) ≤
      (24*C^3+6*(2*C))*budget X H D ε by linarith only [h₀,g.boundary hc hh]) hK.le
  have h₃ : (4*A*B*gap (C/H) X D+6*min A B)/stop ε J ≤
      (4*C^3+6*C)*budget X H D ε := by
    rw [add_div,mul_div_assoc 6]
    linarith only [div_le_self (show 0 ≤ 4*A*B*gap (C/H) X D by positivity) hv,h₀,
      g.missing hc ha hb h]
  refine h₁.trans ?_
  have h₄ := mul_le_mul_of_nonneg_right h₂ (show 0 ≤ 6*start ε J*J by positivity)
  have h₅ := mul_le_mul_of_nonneg_left h₃ (show 0 ≤ cost*start ε J by positivity)
  have h₆ := mul_le_mul_of_nonneg_left g.big
    (show 0 ≤ cost*start ε J*((4*C^3+6*C)*budget X H D ε) by positivity)
  have hk : 0 ≤ (4*C^3+6)*J^2*budget X H D ε := by positivity
  unfold smallCost
  unfold start at h₄ h₅ h₆ ⊢
  simp only [div_eq_mul_inv] at h₄ h₅ h₆ ⊢
  linarith only [h₄,h₅,h₆,hk]

end Thin

end BeyondBox.Pairs
