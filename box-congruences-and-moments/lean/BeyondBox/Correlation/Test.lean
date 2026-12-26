module

public import BeyondBox.Strips.Step
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# A fixed smooth test for nonperiodized higher correlations
-/

@[expose] public section

noncomputable section

open Finset Module Real
open scoped Classical

namespace BeyondBox.Pairs

open Filter Size Arc
open scoped Topology ContDiff ENNReal

namespace Correlation

variable {k d p q n m i j u v w L N : ℕ} {α x y z R A B C D t ε : ℝ} {a : ℤ}

def radius : ℝ := 3/1000

def cutoff (x : ℝ) := smoothTransition (2 - (x/radius)^2)

theorem plateau (h : |x| ≤ radius) : cutoff x = 1 := by
  apply smoothTransition.one_of_one_le
  rw [abs_le,radius] at h
  unfold radius
  nlinarith

theorem vanishes (h : 2*radius ≤ |x|) : cutoff x = 0 := by
  apply smoothTransition.zero_of_nonpos
  rw [radius,le_abs] at h
  unfold radius
  rcases h with h|h <;> nlinarith

def test (k : ℕ) (x : Fin k → ℝ) := ∏ i, ∏ j, cutoff (x i - x j)

theorem smooth : ContDiff ℝ ∞ (test k) := by
  unfold test
  apply contDiff_prod
  intro i _
  apply contDiff_prod
  intro j _
  unfold cutoff
  apply smoothTransition.contDiff.comp
  fun_prop

theorem symmetric (x : Fin k → ℝ) (σ : Equiv.Perm (Fin k)) :
    test k (x ∘ σ) = test k x := by
  unfold test
  exact Fintype.prod_equiv σ _ _ (fun _ => Fintype.prod_equiv σ _ _ (fun _ => rfl))

theorem invariant (x : Fin k → ℝ) (a : ℝ) : test k (fun i => x i + a) = test k x := by
  simp [test]

theorem nonnegative (x : Fin k → ℝ) : 0 ≤ test k x :=
  prod_nonneg (fun _ _ => prod_nonneg (fun _ _ => smoothTransition.nonneg _))

theorem bounded (x : Fin k → ℝ) : test k x ≤ 1 :=
  prod_le_one₀ (fun _ _ => prod_nonneg (fun _ _ => smoothTransition.nonneg _))
    (fun _ _ => prod_le_one₀ (fun _ _ => smoothTransition.nonneg _)
      (fun _ _ => smoothTransition.le_one _))

theorem support {x : Fin k → ℝ} (h : test k x ≠ 0) (i j : Fin k) :
    |x i-x j| < 2*radius := by
  by_contra! hs
  apply h
  exact prod_eq_zero (mem_univ i) (prod_eq_zero (mem_univ j) (vanishes hs))

theorem cluster {x : Fin k → ℝ} (h : ∀ i, x i ∈ Set.Icc 0 radius) :
    test k x = 1 :=
  prod_eq_one fun i _ => prod_eq_one fun j _ => plateau
    (abs_le.mpr ⟨by linarith [(h i).1,(h j).2],by linarith [(h i).2,(h j).1]⟩)

end Correlation

end BeyondBox.Pairs
