module

public import BeyondBox.Centers.Energy

/-!
# From finite irrationality exponent to uniform control of the Fourier sums
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc MeasureTheory Variance
open scoped Topology ENNReal

namespace Centers

variable {α θ μ A B C L U V X Y W p s u y x t β δ ε κ K a b : ℝ}
variable {d h i j k m n q w N M R D T E : ℕ}

variable {ι : Type*} [DecidableEq ι] {S : ℕ → Finset ι} {ξ : ι → ℝ}

def Admissible (S : ℕ → Finset ι) (ξ : ι → ℝ) (μ : ℝ) : Prop :=
  ∀ θ : ℝ, 0 < θ → θ < 1/μ → ∃ (A : ℝ) (D : ℕ), Energy S ξ θ A D

theorem real_quality (hi : Irrational α) (hex : Limit.exponent α = (μ:EReal))
    (hμ : 2 ≤ μ) (hθ : 0 < θ) (hθ' : θ < 1/μ) : ∃ A, Quality α θ A := by
  have hp : 0 < μ := by linarith
  refine quality hi ?_ hθ (hθ'.le.trans (one_div_le_one_div_of_le (by norm_num) hμ))
  rw [hex,EReal.coe_lt_coe_iff,← one_div,lt_div_iff₀ hθ,mul_comm]
  exact (lt_div_iff₀ hp).mp hθ'

theorem difference_admissible (hi : Irrational α) (hex : Limit.exponent α = (μ:EReal))
    (hμ : 2 ≤ μ) : Admissible index (delta α) μ := by
  intro θ hθ hθ'
  obtain ⟨A,hA⟩ := real_quality hi hex hμ hθ hθ'
  exact ⟨_,_,quadratic_energy hA⟩

theorem product_admissible (hi : Irrational α) (hex : Limit.exponent α = (μ:EReal))
    (hμ : 2 ≤ μ) (ha : 0 ≤ A) (hc : 0 ≤ C) : Admissible (boxes A C) (phase α) μ := by
  obtain ⟨D,hD⟩ := exists_nat_gt (max 1 (max A C))
  have hd : 0 < D := Nat.cast_pos (α:=ℝ) |>.mp
    (zero_lt_one.trans ((le_max_left ..).trans_lt hD))
  intro θ hθ hθ'
  obtain ⟨U,hU⟩ := real_quality hi hex hμ hθ hθ'
  have hu := (le_max_right ..).trans hD.le
  exact ⟨_,_,product_energy hU ha hc hd ((le_max_left ..).trans hu) ((le_max_right ..).trans hu)⟩


end Centers

end BeyondBox.Pairs
