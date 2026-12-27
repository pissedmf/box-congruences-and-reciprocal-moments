module

public import BeyondBox.Centers.Second
public import BeyondBox.MovingObstruction.Main

/-!
# Direct estimates for the two concrete lists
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

open MovingObstruction MovingDimension

variable {ι : Type*} [DecidableEq ι] {S : ℕ → Finset ι} {ξ : ι → ℝ} {c : ℝ}

/-- Data needed by the pointwise, metric and dimension arguments. -/
structure Direct (S : ℕ → Finset ι) (ξ : ι → ℝ) (μ c : ℝ) : Prop where
  lower : 2 ≤ μ
  pos : 0 < c
  growth : Growth S c
  mono : Monotone S
  zero : S 0 = ∅
  moments : Admissible S ξ μ

theorem Direct.variance (h : Direct S ξ μ c) :
    MovingDimension.Variance S ξ μ :=
  (h.moments.second h.zero).variance h.lower h.pos h.growth

theorem difference_direct (hi : Irrational α) (he : Limit.exponent α ≠ ⊤) :
    Direct differenceIndices (differencePhase α) (Limit.exponent α).toReal (1/2) := by
  have hμ := two_le_exponent_real hi he
  exact ⟨hμ,by norm_num,difference_growth,difference_mono,difference_zero,
    difference_admissible hi (exponent_real hi he).symm hμ⟩

theorem product_direct (hi : Irrational α) (he : Limit.exponent α ≠ ⊤)
    (hA : 0 < A) (hC : 0 < C) :
    Direct (productIndices A C) (productPhase α) (Limit.exponent α).toReal (A*C) := by
  have hμ := two_le_exponent_real hi he
  exact ⟨hμ,mul_pos hA hC,product_growth hA.le hC.le,product_mono hA.le hC.le,
    product_zero A C,product_admissible hi (exponent_real hi he).symm hμ hA.le hC.le⟩

theorem finite_type_below (ht : 0 < t) (h : t < criticalScale α) :
    Limit.exponent α ≠ ⊤ := by
  intro he
  simp only [criticalScale,he,↓reduceIte] at h
  exact ht.not_gt h

theorem real_threshold (ht : 0 < t) (h : t < criticalScale α) :
    t < 2/((Limit.exponent α).toReal-1) := by
  rwa [criticalScale,ite_eq_right (finite_type_below ht h)] at h

end Centers

end BeyondBox.Pairs
