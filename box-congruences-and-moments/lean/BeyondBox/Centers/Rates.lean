module

public import BeyondBox.Centers.Dimension
public import BeyondBox.DyadicMax.Main

/-!
# The simultaneous rate for both lists at almost every center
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

/-- The same center works for every admissible exponent, interval and
choice of endpoints. The supremum is over the full moving scale window. -/
def Rates (S : ℕ → Finset ι) (ξ : ι → ℝ) (α y : ℝ) : Prop :=
  ∀ t β : ℝ, 0 < t → t < criticalScale α → 0 < β →
    β < (2*(2+t)/(Limit.exponent α).toReal-2*t)/(3-2/(Limit.exponent α).toReal) →
      ∀ a b : ℝ, a < b → ∀ J : Set ℝ, Set.Ioo a b ⊆ J → J ⊆ Set.Icc a b →
        supError S ξ t y a b J =O[atTop] (fun n : ℕ => (n:ℝ)^(-β))

theorem Direct.ae (h : Direct S ξ (Limit.exponent α).toReal c) :
    ∀ᵐ y ∂Variance.law, Rates S ξ α y := by
  filter_upwards [h.listVariance.ae_sup_rate h.mono h.zero h.lower h.pos h.growth] with y hy
  exact fun t β ht _ hβ hk => hy t β ht hβ hk

theorem almost_all_centers (hi : Irrational α) (hA : 0 < A) (hC : 0 < C) :
    ∀ᵐ y ∂Variance.law,
      Rates differenceIndices (differencePhase α) α y ∧
      Rates (productIndices A C) (productPhase α) α y := by
  by_cases he : Limit.exponent α = ⊤
  · exact ae_of_all _ fun _ =>
      ⟨fun _ _ ht h _ _ => (finite_type_below ht h he).elim,
       fun _ _ ht h _ _ => (finite_type_below ht h he).elim⟩
  exact ((difference_direct hi he).ae).and ((product_direct hi he hA hC).ae)

end Centers

end BeyondBox.Pairs
