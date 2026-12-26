module

public import BeyondBox.Strips.Rational
public import BeyondBox.Limit.Quadratic

/-!
# Changing arc endpoints at the finer resolution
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

def NearArc (ρ : ℝ) (R : ℝ → ℝ → Prop) (δ : ℝ) :=
  ∀ ε : ℝ, 0 < ε → ∀ᶠ X : ℝ in atTop, ∀ α, R X α → ∀ H, Range ρ X H →
    ∃ r, Window X δ r ∧ |α-(r:ℝ)| * X^3 ≤ ε/H

def ArcLaw (ρ : ℝ) (R : ℝ → ℝ → Prop) :=
  ∀ ⦃A B c ε : ℝ⦄, 0 < A → 0 < B → 0 < c → 0 < ε →
    ∀ᶠ X : ℝ in atTop, ∀ α, R X α → ∀ H, Range ρ X H → ∀ u P, ArcTest α u (c/H/X) P →
      |((rect P X A B).card:ℝ)/(X/H) - c*(A*B)| < ε

theorem law (m : Mertens) (a : Tail.Mean) (s : Shiu)
    (hδ : 0 < δ) (hl : δ ≤ 1/2) (hρ : 0 < ρ) (h : NearArc ρ R δ) : ArcLaw ρ R := by
  intro A B c ε ha hb hc he
  let η := min (c/4) (ε/(8*A*B))
  have hi : 0 < η := by unfold η; positivity
  have hj : η ≤ c/4 := min_le_left _ _
  have hk : η*(8*A*B) ≤ ε := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  filter_upwards [Thin.rational m a s hδ hl hρ (by linarith : 0 < c-2*η) ha hb (half_pos he),
    Thin.rational m a s hδ hl hρ (by positivity : 0 < c+2*η) ha hb (half_pos he),
    h (η/(2*A*B)) (by positivity),eventually_gt_atTop (0:ℝ)] with X hl hu hh hx
  intro α hα H hH u P hp
  obtain ⟨r,hw,hr⟩ := hh α hα H hH
  have hv := zero_lt_one.trans_le hH.1
  rw [div_right_comm η] at hr
  obtain ⟨hs,ht⟩ := Limit.shadow hp hx ha hb (show 0 < η/H by positivity) hr
  rw [← mul_div_assoc,← sub_div] at hs
  rw [← mul_div_assoc,← add_div] at ht
  have hs' := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card hs))
    (by positivity : 0 ≤ X/H)
  have ht' := div_le_div_of_nonneg_right (Nat.cast_le (α:=ℝ) |>.mpr (card_le_card ht))
    (by positivity : 0 ≤ X/H)
  rw [abs_lt]
  constructor
  · linarith only [he,hk,hs',(abs_lt.mp (hl r hw H hH (u+η/H/X))).1]
  linarith only [he,hk,ht',(abs_lt.mp (hu r hw H hH (u-η/H/X))).2]

theorem fractions_law (m : Mertens) (a : Tail.Mean) (s : Shiu)
    (hδ : 0 < δ) (hl : δ ≤ 1/2) (hρ : 0 < ρ) :
    ArcLaw ρ (fractions δ) := by
  apply Thin.law m a s hδ hl hρ
  intro ε he
  exact Eventually.of_forall fun X α ⟨r,hw,hr⟩ H hH =>
    ⟨r,hw,by rw [hr,sub_self,abs_zero,zero_mul]; exact div_nonneg he.le (zero_le_one.trans hH.1)⟩

end Thin

end BeyondBox.Pairs
