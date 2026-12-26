module

public import BeyondBox.Dilation.Marginal

/-!
# Vanishing exceptional mass, uniformly in the arc position
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc PrimeBins Divisor BeyondBox.Pairs.Fourier
open scoped ContDiff Topology

namespace Dilation

variable {A B C D X δ t l q k K c u ε : ℝ} {r : ℚ} {Y i n : ℕ} {S : Finset ℕ}

theorem scarce (m : Mertens) (a : Tail.Mean) (hC : 2 ≤ C)
    (hd : 0 < δ) (hl : δ ≤ 1/2) (hc : 0 < c) (hu : c ≤ C) (hε : 0 < ε) :
    ∀ᶠ X : ℝ in atTop, ∀ r, Window X δ r → ∀ u,
      ((badRegion (clock X) (sample r u c X (C^2)) ⌊C*X⌋₊).card:ℝ) ≤ ε*X := by
  obtain ⟨K,_,he⟩ := Tail.rows m a (show 1 ≤ C by linarith) hd hl
  obtain ⟨k,hk,hk'⟩ := damp hd K (half_pos hε)
  have ht := (eventually_clock.const_div_atTop (100000000000000000*C)).const_mul
    (8*exp k+C*c)
  rw [mul_zero] at ht
  filter_upwards [he,few m hC,ht.eventually (gt_mem_nhds (half_pos hε)),
    eventually_gt_atTop (0:ℝ)] with X he hf ht hx
  intro r hw u
  have h₁ := marginal (he r hw) u hk hx hc hu
    (show fewBad ⌊C*X⌋₊ (clock X) ⊆ segmentN ⌊C*X⌋₊ from filter_subset _ _)
  have h₂ := mul_le_mul_of_nonneg_left hf
    (show 0 ≤ 8*exp k+C*c from by have := hc.trans_le hu; positivity)
  change (8*exp k+C*c)*(100000000000000000*C/clock X) < ε/2 at ht
  refine h₁.trans ?_
  linarith only [h₂,mul_le_mul_of_nonneg_right ht.le hx.le,
    mul_le_mul_of_nonneg_right hk'.le hx.le]

def phase (z : ℂ) := (‖z‖:ℂ)/z

theorem phase_bound (z : ℂ) : ‖phase z‖ ≤ 1 := by
  rw [phase,norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (norm_nonneg z)]
  by_cases h : z = 0
  · simp [h]
  rw [div_self (norm_ne_zero_iff.mpr h)]

theorem extract (z : ℂ) : phase z * z = ‖z‖ := by
  by_cases h : z = 0
  · simp [h]
  exact div_mul_cancel₀ _ h

def weight (W : Finset ℕ) (H : ℝ → ℂ) (X : ℝ) (w : ℕ) :=
  if w ∈ W then phase (value H w (-log X)) else 0

theorem weight_bound (W : Finset ℕ) (H : ℝ → ℂ) (X : ℝ) (w : ℕ) : ‖weight W H X w‖ ≤ 1 := by
  unfold weight
  split
  · exact phase_bound _
  simp

end Dilation

end BeyondBox.Pairs
