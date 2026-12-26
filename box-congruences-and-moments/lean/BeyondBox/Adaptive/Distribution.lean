module

public import BeyondBox.Adaptive.Factor

/-!
# A common level of distribution for every adaptive cutoff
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

open BeyondBox.Pairs.Dilation (sample tile)
open scoped Topology

variable {c u F Z Y q : ℝ} {S T E M : Finset ℕ} {w m d : ℕ}
  {L : Finset (ℕ × ℕ)}

open PrimeSum Buckets
open scoped ContDiff

def cap (ε J : ℝ) := exp (J-base ε J)
def depth (ε J : ℝ) := 10^6 * J * cap ε J
def Distributed (C X H J ε : ℝ) (M : Finset ℕ) :=
  ∃ A, 0 ≤ A ∧ A ≤ C*(X/H) ∧ Distribution M A (C*(X/H)*exp (-depth ε J))

theorem depth_small (h : Loss δ ε) :
    ∀ᶠ X : ℝ in atTop, depth ε (time X) + time X ≤ δ*log X := by
  have ht := h.ep
  have ha : 1-ε/2500 < 1 := by linarith
  have hb := h.pos
  filter_upwards [late.eventually (compare (c:=10^6+1) ha hb),
    scales ht h.tiny] with X hh g
  change (10^6+1)*time X*exp ((1-ε/2500)*time X) ≤ δ*exp (1*time X) at hh
  rw [one_mul,g.time,sub_mul,one_mul] at hh
  have he : 1 ≤ exp (time X - ε/2500*time X) := one_le_exp (by nlinarith [h.tiny,g.jp])
  unfold depth cap base
  linarith only [hh,mul_le_mul_of_nonneg_left he g.jp.le]

def coeff (C : ℝ) := 4 + 3*C^2 + C + C^3

theorem coeff_pos (hc : 0 < C) : 0 < coeff C := by unfold coeff; positivity

theorem distributed (g : Scale ε X J) (hc : 1 ≤ C) (hh : C ≤ X)
    (hd : depth ε J + J ≤ δ*log X) (hw : Window X δ r) (hδ : δ ≤ 1)
    (hH : 1 ≤ H) (ht : H ≤ exp J) (ha : 0 < c) (hb : c ≤ C)
    (hD : 0 ≤ D) (hD' : D ≤ C^2) (u : ℝ) :
    Distributed (coeff C) X H J ε (sample r u (c/H) X D) := by
  have hx := g.xp
  have hp := zero_lt_one.trans_le hH
  have hv := zero_lt_one.trans_le hc
  have hl := (div_le_self ha.le hH).trans hb
  have he := hw.progressions g.base.le hδ (A:=C^2) (c:=C) (by positivity) hv.le
    (by positivity : 0 ≤ D*X^2) (by gcongr) (by positivity : 0 ≤ c/H/X)
    ((div_le_one hx).mpr (hl.trans hh)) (by gcongr) u
  refine ⟨D*X^2*(c/H/X),by positivity,?_,?_⟩
  · have hi : D*c ≤ coeff C := (mul_le_mul hD' hb ha.le (sq_nonneg _)).trans
      (by unfold coeff; linarith [sq_nonneg C])
    rw [show D*X^2*(c/H/X) = D*c*(X/H) by field_simp]
    exact mul_le_mul_of_nonneg_right hi (by positivity)
  intro d hd'
  refine (he d hd').trans ?_
  rw [mul_assoc (coeff C)]
  refine mul_le_mul (by unfold coeff; linarith [show 0 < C^3 by positivity])
    ?_ (exp_pos _).le (coeff_pos hv).le
  rw [div_mul_eq_mul_div,le_div_iff₀ hp]
  refine (mul_le_mul_of_nonneg_left ht (exp_pos _).le).trans ?_
  conv => rhs; lhs; rw [← exp_log hx]
  rw [← exp_add,← exp_add,exp_le_exp]
  linarith

end Thin

end BeyondBox.Pairs
