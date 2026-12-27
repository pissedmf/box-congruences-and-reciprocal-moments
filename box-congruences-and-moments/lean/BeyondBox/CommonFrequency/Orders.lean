module

public import BeyondBox.CommonFrequency.Allowances
public import BeyondBox.CommonFrequency.SignedFlags
public import BeyondBox.CommonFrequency.Strong

/-!
# The multiplier bounds at the stated exponents
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.CommonFrequency

open BeyondBox.Pairs.Targets BeyondBox.Pairs.Size
open scoped ComplexConjugate

open Real

variable {q H K r z : ℕ} {P G ε θ : ℝ} {A : Finset ℕ} [NeZero q]

namespace Controlled

variable (h : Controlled q H K r P G ε θ)
include h

theorem all (ha : Reduced q A) (z : ℕ) (x : ℕ → Choice)
    (hx : ∀ a ∈ A, (x a).valid H r K) :
    ∑ a ∈ A, V q z a (x a) ≤ P^((31:ℝ)+ε) := by
  have s := h.toRegime
  refine (unconditional h.divisor s.hr h.target s.hk s.side s.product_one s.scale_one ha z x hx).trans ?_
  have hp := s.pos
  rw [← pow_mul,rpow_add hp,show P^(31:ℝ) = P^31 by norm_num,← h.size,mul_comm (q:ℝ)]
  exact mul_le_mul_of_nonneg_right (h.cap (le_trans (by norm_num) h.loss) (by decide))
    (Nat.cast_nonneg _)

theorem signed (ha : Reduced q A) (z : ℕ) (f : ℕ → ℝ)
    (hf : ∀ a ∈ A, ∃ g ∈ q.divisors, ∃ x : Choice, x.valid H r K ∧
      ∃ F ⊆ Ico 1 (q/g), ∃ d G' : ℝ, 0 ≤ d ∧ f a ≤ blockNorm q g z a x F d G') :
    ∑ a ∈ A, f a ≤ P^((31:ℝ)+ε) := by
  have s := h.toRegime
  refine (signed_uniform h.divisor s.hr s.hk s.side s.product_one s.scale_one z ha f hf).trans ?_
  rw [← pow_mul,rpow_add s.pos,show P^(31:ℝ) = P^31 by norm_num,← h.size,mul_comm (q:ℝ)]
  exact mul_le_mul_of_nonneg_right (h.cap (le_trans (by norm_num) h.loss) (by decide))
    (Nat.cast_nonneg _)

theorem subset (hχ : CharBound q (G^4)) (hz : z=0 ∨ BoxBound q (G^4))
    (ha : Reduced q A) (x : ℕ → Choice) (hx : ∀ a ∈ A, (x a).valid H r K) :
    ∑ a ∈ A, V q z a (x a) ≤ P^ε*(A.card + sqrt (q*(A.card:ℝ))) := by
  have s := h.toRegime
  refine (subset_average h.divisor hχ hz s.hr h.target s.hk s.side s.product_one s.scale_one ha x hx).trans ?_
  rw [← pow_mul]
  exact mul_le_mul_of_nonneg_right (h.cap (le_trans (by norm_num) h.loss) (by decide))
    (by positivity)

end Controlled


end BeyondBox.CommonFrequency
