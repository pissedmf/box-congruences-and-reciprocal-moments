module

public import BeyondBox.Centers.Rates

/-!
# Dimension and absolute error at eleven tenths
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

open MovingDimension MovingObstruction Asymptotics

variable {ι : Type*} [DecidableEq ι] {S : ℕ → Finset ι} {ξ : ι → ℝ} {c : ℝ}

def Absolute (S : ℕ → Finset ι) (ξ : ι → ℝ) (y : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ a b : ℝ, a < b →
    ∀ J : Set ℝ, Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b →
      (fun n : ℕ => intervalCount (S n) ξ y ((n:ℝ)^(-(11/10:ℝ))) J -
        (S n).card * (n:ℝ)^(-(11/10:ℝ)) * (b-a))
        =O[atTop] (fun n : ℕ => (n:ℝ)^(9/20+ε))

theorem Direct.absolute (h : Direct S ξ 2 c) :
    ∀ᵐ y ∂Variance.law, Absolute S ξ y := by
  filter_upwards [h.listVariance.eleven_tenths h.mono h.zero h.pos h.growth] with y hy
  intro ε hε a b hab J hl hu
  refine IsBigO.of_bound (2*c*DyadicMax.intervalCost (2/c) a b) ?_
  filter_upwards [hy ε hε a b hab] with n hn
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (n:ℝ)^(9/20+ε))]
  exact hn J hl hu

theorem eleven_tenths_centers (hi : Irrational α)
    (hμ : Limit.exponent α = ((2:ℝ) : EReal)) (hA : 0 < A) (hC : 0 < C) :
    dimH (failedCircle differenceIndices (differencePhase α) (11/10)) ≤ 2/11 ∧
    dimH (failedCircle (productIndices A C) (productPhase α) (11/10)) ≤ 2/11 ∧
    ∀ᵐ y ∂Variance.law, Absolute differenceIndices (differencePhase α) y ∧
      Absolute (productIndices A C) (productPhase α) y := by
  have he : Limit.exponent α ≠ ⊤ := by rw [hμ]; exact EReal.coe_ne_top _
  have hd := difference_direct hi he
  have hp := product_direct hi he hA hC
  rw [hμ,EReal.toReal_coe] at hd hp
  exact ⟨hd.dimension_eleven,hp.dimension_eleven,hd.absolute.and hp.absolute⟩

end Centers

end BeyondBox.Pairs
