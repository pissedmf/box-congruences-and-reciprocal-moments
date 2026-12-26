module

public import BeyondBox.Adaptive.Total

/-!
# Decay of the exceptional terms for any fixed loss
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

def term (n : ℕ) (a x : ℝ) := x^n * exp (-a*x)

theorem vanishes (n : ℕ) (ha : 0 < A) :
    Tendsto (term n A) atTop (𝓝 0) := by
  have hh := ((tendsto_pow_mul_exp_neg_atTop_nhds_zero n).comp
    (tendsto_id.const_mul_atTop ha)).const_mul (A^n)⁻¹
  rw [mul_zero] at hh
  refine hh.congr fun x => ?_
  change (A^n)⁻¹*((A*x)^n*exp (-(A*x))) = _
  rw [term,neg_mul,mul_pow,← mul_assoc,inv_mul_cancel_left₀ (by positivity)]

theorem margin_zero (K : ℝ) (he : 0 < ε) :
    Tendsto (fun J => margin K J ε) atTop (𝓝 0) := by
  have ht := (vanishes 2 (pow_pos he 2)).const_mul K
  rw [mul_zero] at ht
  exact ht.congr (fun x => by unfold term margin; ring)

theorem rare_zero (C K W : ℝ) (he : 0 < ε) :
    Tendsto (fun J => rareError C K W J ε) atTop (𝓝 0) := by
  have ha := show 0 < 3*ε by positivity
  have ht := ((((vanishes 0 ha).const_mul (4*W)).add
    ((vanishes 1 ha).const_mul (cost*(100/ε)))).const_mul (9*C^3+8*C)).add
      ((margin_zero K he).const_mul 2)
  simp only [mul_zero,add_zero] at ht
  exact ht.congr (fun x => by unfold term rareError; rw [neg_mul (3:ℝ)]; ring)

theorem one_zero (C K W : ℝ) (he : 0 < ε) :
    Tendsto (fun J => oneError C K W J ε) atTop (𝓝 0) := by
  have hv (a : ℝ) (ha : 0 < a) := ((vanishes 1 ha).const_mul 8).add ((vanishes 3 ha).const_mul K)
  have hi := (vanishes 3 (show 0 < ε/2500/100000000 by positivity)).const_mul
    (9*C^3*(4*W*exp 3)*(6*(100/ε)))
  have ht := ((hi.add (hv 9 (by norm_num))).add (hv 10 (by norm_num))).const_mul 40
  simp only [mul_zero,add_zero] at ht
  refine ht.congr (fun x => ?_)
  unfold oneError movedError start loss decay shortError base term
  rw [show -(ε/2500*x)/100000000 = -(ε/2500/100000000)*x by ring,
    show exp (-9*x) = exp x * exp (-10*x) by rw [← exp_add,show x + -10*x = -9*x by ring]]
  ring

theorem square_zero (C : ℝ) :
    Tendsto (fun J => squareError C J) atTop (𝓝 0) := by
  have ht := (((vanishes 1 (by norm_num : (0:ℝ)<80)).const_mul 20000).add
    (vanishes 0 (by norm_num : (0:ℝ)<80))).const_mul C
  simp only [mul_zero,add_zero] at ht
  exact ht.congr (fun x => by unfold term squareError; ring)

theorem tends_zero (C K W : ℝ) (he : 0 < ε) (n : ℕ) :
    Tendsto (fun J => remainder C K W J ε n) atTop (𝓝 0) := by
  have h := rare_zero C K W he
  have ht := (h.add h).add (((square_zero (coeff C)).add
    (((one_zero C K W he).const_mul 9999).const_mul 2)).const_mul (n:ℝ))
  simp only [mul_zero,add_zero] at ht
  exact ht

end Thin

end BeyondBox.Pairs
