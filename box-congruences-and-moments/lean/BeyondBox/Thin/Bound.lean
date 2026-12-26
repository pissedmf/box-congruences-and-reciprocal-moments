module

public import BeyondBox.Thin.Middle

/-!
# A common summable bound in all three ranges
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

def coefficient (C K δ ε : ℝ) :=
  smallCost C ε + 16*K*C^3 + Tail.largeCost C (δ/2)

theorem nonnegative (hc : 0 < C) (hk : 0 < K) (he : 0 < ε) :
    0 < coefficient C K δ ε := by
  have := cost_pos
  unfold coefficient smallCost Tail.largeCost Tail.cost; positivity

theorem Shift.large (g : Shift δ ε X J b) (hd : 1 ≤ D) (a : Tail.Range C (X*b) (δ/2) r)
    (ht : exp (δ/2/4*log (X*b)) ≤ D*b^2) (h : A*B ≤ Tail.top C X D)
    (hs : ∀ v ∈ s, In (r:ℝ) A B (gap (C/b^3) X D) v) :
    (s.card:ℝ) ≤ Tail.largeCost C (δ/2) * budget X (b^3) D ε := by
  have hx := g.xp
  have hb := g.bp
  have hp := zero_lt_one.trans_le hd
  have hc := a.cp
  have hl : 0 < Tail.largeCost C (δ/2) := by unfold Tail.largeCost Tail.cost; positivity
  have hd' := one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ (n:=2) g.low)
  rw [← g.top C D] at h
  rw [← shifted_gap] at hs
  have hh := a.large hd' ht h hs
  rw [← le_div_iff₀' (by positivity)] at hh
  refine hh.trans ?_
  unfold budget
  have hz := g.late hd ht
  field_simp at hz ⊢
  linarith only [hz]

def Control (C X J H ε K : ℝ) (r : ℚ) :=
  ∀ {A B D : ℝ} {s : Finset Point}, 1 ≤ D → A*B ≤ top C X D →
    ((1+2*ε)*J ≤ log D ∨ A+B ≤ 2*C*X*exp J) →
    (∀ v ∈ s, In (r:ℝ) A B (gap (C/H) X D) v) →
    D*s.card ≤ K*J^2*(X/H)*exp (-ε*log D)

theorem Shift.estimate (g : Shift δ ε X J b) (m : Mertens) (a : Tail.Regular C (X*b) (δ/2) K r) :
    Control C X J (b^3) ε (coefficient C K δ ε) r := by
  have hx := g.xp
  have hb := g.bp
  have hc := a.cp
  have hk := a.kp
  have he := g.ep
  have hi := cost_pos
  have h₀ : 0 < smallCost C ε := by unfold smallCost; positivity
  have h₁ : 0 < Tail.largeCost C (δ/2) := by unfold Tail.largeCost Tail.cost; positivity
  have h₂ : 0 < coefficient C K δ ε := nonnegative hc hk he
  have ht := le_mul_of_one_le_right h₂.le (one_le_pow₀ (n:=2) g.big)
  intro A B D s hd h hl hs
  have hp := zero_lt_one.trans_le hd
  rw [← le_div_iff₀' hp,neg_mul,exp_neg,show coefficient C K δ ε*J^2*(X/b^3)*
    (exp (ε*log D))⁻¹ / D = coefficient C K δ ε*J^2*budget X (b^3) D ε by
      unfold budget; field_simp]
  have hv : 0 < budget X (b^3) D ε := by unfold budget; positivity
  by_cases hh : (1+2*ε)*J ≤ log D
  · rcases le_total (D*b^2) (exp (δ/2/4*log (X*b))) with hm|hm
    · exact (g.middle hd a hm hh h hs).trans (mul_le_mul_of_nonneg_right
        (le_trans (by unfold coefficient; linarith) ht) hv.le)
    exact (g.large hd a.toRange hm h hs).trans (mul_le_mul_of_nonneg_right
      (le_trans (by unfold coefficient; linarith [show 0 < 16*K*C^3 by positivity]) ht) hv.le)
  rcases s.eq_empty_or_nonempty with hz|⟨v,hv'⟩
  · rw [hz,card_empty,Nat.cast_zero]; positivity
  have ha := lt_of_lt_of_le (by exact_mod_cast (hs v hv').xpos : (0:ℝ) < v.x) (hs v hv').xle
  have hB := lt_of_lt_of_le (by exact_mod_cast (hs v hv').ypos : (0:ℝ) < v.y) (hs v hv').yle
  have hq : Small ε X J (b^3) D := ⟨g.toScale,one_le_pow₀ g.low,g.high,hd,le_of_not_ge hh⟩
  exact (hq.estimate m hc ha hB h (hl.resolve_left hh) hs).trans
    (by gcongr; unfold coefficient; linarith [show 0 < 16*K*C^3 by positivity])

end Thin

end BeyondBox.Pairs
