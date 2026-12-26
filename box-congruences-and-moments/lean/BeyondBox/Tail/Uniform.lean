module

public import BeyondBox.Tail.Small

/-!
# One summable majorant for every group
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc Sieve Primitive Primitive.Point PrimeBins

namespace Tail

variable {A B C D X δ t l q : ℝ} {s : Finset Point} {r : ℚ}

def Control (C X δ K : ℝ) (r : ℚ) : Prop :=
  ∀ {A B D : ℝ} {s : Finset Point}, 1 ≤ D → A*B ≤ top C X D → A+B ≤ 2*C*X*D^2 →
    (∀ v ∈ s, In (r:ℝ) A B (gap C X D) v) →
    D*s.card ≤ K*X*exp (-(δ/16)*log D)

theorem control (m : Mertens) (a : Mean) (hc : 1 ≤ C) (h : 0 < δ) (hl : δ ≤ 1/2) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → Control C X δ K r := by
  obtain ⟨K,hk,he⟩ := setup a hc h hl
  have hp := zero_lt_one.trans_le hc
  have hs : 0 < smallCost C := by unfold smallCost; positivity
  have hm : 0 < largeCost C δ := by unfold largeCost cost; positivity
  have hi : 0 < 8*K*C^3 := by positivity
  refine ⟨smallCost C+8*K*C^3+largeCost C δ,by positivity,?_⟩
  filter_upwards [he,choose_order] with X he ho
  intro r hw A B D s hd hab hu ht
  have g := he r hw
  have hx := g.xp
  rcases s.eq_empty_or_nonempty with hz|⟨v,hv⟩
  · rw [hz,card_empty,Nat.cast_zero,mul_zero]
    positivity
  rcases le_total (exp (δ/4*log X)) D with hh|hh
  · exact (g.toRange.large hd hh hab ht).trans (by gcongr; linarith)
  rcases le_total (log X) (exp (4/5*log D)) with hj|hj
  · exact (g.middle hd hh hj hab ht).trans (by gcongr; linarith)
  obtain ⟨k,hk',hb,hh'⟩ := ho D hd hj
  have hv := ht v hv
  have h₁ := lt_of_lt_of_le (by exact_mod_cast hv.xpos : (0:ℝ) < v.x) hv.xle
  have h₂ := lt_of_lt_of_le (by exact_mod_cast hv.ypos : (0:ℝ) < v.y) hv.yle
  exact (apply_small m h₁ h₂ hp hx hd hl hab hu ht hk' hb hh').trans (by gcongr; linarith)

end Tail

end BeyondBox.Pairs
