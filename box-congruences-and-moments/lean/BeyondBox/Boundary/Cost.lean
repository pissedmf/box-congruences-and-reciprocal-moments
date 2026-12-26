module

public import BeyondBox.Boundary.Drift

/-!
# The boundary bound is summable on powers of two
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Spectrum

variable {M N j i k l m n : ℕ} {u p q x y a b c δ t γ η ε r s D K X L : ℝ}

variable {ρ : ℝ≥0∞}

theorem boundary_content (hu : 0 < u) (he : 0 < ε) (hn : 2*(u+1) ≤ N)
    (hN : 2 ≤ N) (hl : 1 ≤ log N) (hρ : ENNReal.ofReal (1/(N:ℝ)^3) ≤ ρ) :
    content (2/3) ρ (boundaryEvent N u ε) ≤
      ENNReal.ofReal (2 * boundaryFactor (u+1) / ε * (1/(log N)^5)) := by
  have hp : 0 < N := by omega
  have ht : 1 < (N:ℝ) := by exact_mod_cast hN
  have hc := log_pos ht
  let B := {y | ε*N ≤ (near N (u+1) y)^2}
  have h := cover (B:=B) (by norm_num : (0:ℝ) ≤ 2/3) (by positivity)
    ((div_lt_one (by positivity : 0 < (N:ℝ)^3)).mpr (one_lt_pow₀ ht (by decide))) hρ
    (show boundaryEvent N u ε ⊆ Set.Ico 0 1 from fun _ hx => hx.1) (by
      intro x hx y hy
      exact hx.2.trans (pow_le_pow_left₀ (near_nn ..) (near_transport hp hy u) 2))
  refine h.trans (ENNReal.ofReal_le_ofReal ?_)
  have hb : 0 < boundaryFactor (u+1) := by unfold boundaryFactor; positivity
  refine le_trans (mul_le_mul (mul_le_mul_of_nonneg_left
    (boundary_prob (by positivity : 0 < u+1) he hn hN hl) (by positivity))
    (boundary_fee hN) (fee_nonneg _ (by positivity)) (by positivity)) ?_
  exact le_of_eq (by field_simp)

theorem boundary_dyadic (hu : 0 < u) (he : 0 < ε) (hρ : 0 < ρ) :
    ∀ᵐ x ∂content (2/3) ρ, ∀ᶠ j : ℕ in atTop, x ∉ boundaryEvent (2^j) u ε := by
  let A := 2 * boundaryFactor (u+1) / ε / (log 2)^5
  have h := tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ) < 2)
  have hl := tendsto_log_atTop.comp h
  have hr := ENNReal.tendsto_ofReal (((tendsto_pow_atTop (by decide : 3 ≠ 0)).comp h).inv_tendsto_atTop)
  rw [ENNReal.ofReal_zero] at hr
  refine eventually_clear ((summable_one_div_nat_pow.mpr (by decide : 1 < 5)).mul_left A) ?_
  filter_upwards [h.eventually (eventually_ge_atTop (2*(u+1))),h.eventually
    (eventually_ge_atTop 2),hl.eventually (eventually_ge_atTop 1),
    hr.eventually (ge_mem_nhds hρ)] with j hj hn hh hρ'
  have ht := log_pos (by norm_num : (1:ℝ) < 2)
  have he' : 2*(u+1) ≤ ((2^j:ℕ):ℝ) := by push_cast; exact hj
  have hf : (2:ℕ) ≤ 2^j := by exact_mod_cast hn
  have hu' : 1 ≤ log ((2^j:ℕ):ℝ) := by push_cast; exact hh
  have hi : ENNReal.ofReal (1/((2^j:ℕ):ℝ)^3) ≤ ρ := by rw [one_div]; push_cast; exact hρ'
  refine ⟨by unfold A boundaryFactor; positivity,
    (boundary_content hu he he' hf hu' hi).trans (le_of_eq (congrArg ENNReal.ofReal ?_))⟩
  push_cast
  rw [log_pow,mul_pow]
  unfold A
  ring

end Spectrum

end BeyondBox.Pairs
