module

public import BeyondBox.Height.Functional
public import BoxMoments.Geometry.Choice

/-!
# The diagonal and the main height

The counting prime M and the clustering prime p are independent. The
coefficient lifts cost at most twice the log of the counting prime per
coordinate, before choosing the number of copies.
-/

@[expose] public section

noncomputable section

open Filter Topology Set BoxMoments
open scoped Classical

namespace BeyondBox.Height

variable {Ω : Type*} {l : Filter Ω} {v : Ω → ℝ} {f g : Ω → ℝ} {a b : ℝ}

open Geometry Asymptotic

variable {κ : Type*} [Fintype κ] {r M p : ℕ} {σ C A B t : ℝ}
  {Y : Datum} {y : Y.Point} {c : κ → ℤ} {z : ℝ}

def Gap (κ : Type*) [Fintype κ] (C σ t : ℝ) (r : ℕ) : Prop :=
  3 ≤ r ∧ 2*(C + Fintype.card κ * (2:ℝ)) + 1 + r*t + 2 ≤ ((r:ℝ)-2)*σ

theorem gap (κ : Type*) [Fintype κ] (C : ℝ) (ht : t < σ) :
    ∃ r : ℕ, Gap κ C σ t r := by
  obtain ⟨r,hr,h⟩ := copies (sub_pos.mpr ht)
    (2*(C + Fintype.card κ * (2:ℝ)) + 3 + 2*t)
  exact ⟨r,hr,by linarith⟩

structure Evaluation (Y : Datum) (y : Y.Point) (M p r : ℕ) (c : κ → ℤ)
    (C A B t z : ℝ) where
  diag : Diagonal Y y r M p C A B (∑ i, hInt (c i))
  common : ℝ
  divisor : common ≤ Real.log M + B
  main : z ≤ diag.canonical + 2*diag.base + (1+r*t)*common + B

theorem Evaluation.negative (D : Evaluation Y y M p r c C A B t z)
    (hg : Gap κ C σ t r) (ht : 0 ≤ t)
    (hm : 0 < M) (hp : (M:ℝ)^σ < p) (hc : ∀ j, (c j).natAbs ≤ M^2)
    {η E : ℝ} (he : 0 < η) (he' : η*A ≤ 1)
    (hv : Y.canonical y ≤ Y.count y + η*Y.ample y + E) :
    z ≤ -1 * Real.log M + (E + (η + r + 4 + r*t)*B) := by
  have hl := Real.log_nonneg (Nat.one_le_cast.mpr hm)
  have hb := D.diag.bound hg.1 hm hp hc
  norm_num only [Nat.cast_ofNat] at hb
  have h₁ := mul_le_mul_of_nonneg_right hg.2 hl
  have h₂ := mul_le_mul_of_nonneg_left D.divisor (show 0 ≤ 1 + (r:ℝ)*t by positivity)
  have h₃ := mul_le_mul_of_nonneg_left D.diag.ample he.le
  have h₄ := mul_le_mul_of_nonneg_right he' hl
  linarith only [h₁,h₂,h₃,h₄,hv,D.diag.count,D.main,hb]

end BeyondBox.Height
