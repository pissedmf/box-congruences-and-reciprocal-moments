module

public import BeyondBox.CommonFrequency.Allowances
public import BeyondBox.CommonFrequency.Polynomial

/-!
# Fixed-window rates and exceptional counts at the power threshold
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open Real

variable {q H K r z : ℕ} {P G ε θ : ℝ} [NeZero q]

namespace Controlled

variable (h : Controlled q H K r P G ε θ)
include h

theorem subset_size (hχ : CharBound q (G^4)) (hz : z=0 ∨ BoxBound q (G^4)) :
    ((flagged q z (2*H) r K (P^((7:ℝ)-θ))).card:ℝ) ≤ P^((17:ℝ)+2*θ+ε) := by
  have s := h.toRegime
  have hp := s.pos
  have hg := s.gp
  have hs : 0 < P^(θ/3) := by positivity
  have hc : 0 < 1032*(G^4)^11 := by positivity
  have hd := h.large.trans h.cutoff
  rw [← h.threshold] at hd ⊢
  refine (flagged_subset h.divisor hχ hz s.hr h.target (by have := s.hk; omega)
    s.upper s.product s.scale (by linarith only [hc,hd])).trans ?_
  refine (fixed_exponent hp hs hc (show 1032*(G^4)^11 ≤ G^45 by linarith [h.large])
    h.size hd).trans ?_
  have h₁ : 4*(G^45)^2 ≤ P^ε := by
    rw [← pow_mul]
    exact h.cap (le_trans (by norm_num) h.loss) (by decide)
  rw [mul_assoc (4*(G^45)^2),h.comparison.1,rpow_add hp ((17:ℝ)+2*θ),mul_comm _ (P^ε)]
  exact mul_le_mul_of_nonneg_right h₁ (by positivity)

end Controlled


end BeyondBox.CommonFrequency
