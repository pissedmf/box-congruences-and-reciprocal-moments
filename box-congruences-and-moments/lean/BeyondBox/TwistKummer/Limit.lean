module

public import BeyondBox.TwistKummer.Duplication
public import BeyondBox.TwistKummer.Support

/-!
# The normalized canonical height and a uniform comparison
-/

@[expose] public section

noncomputable section

open Filter Topology Height Real
open scoped Classical

namespace BeyondBox.TwistKummer.Duplication

variable {A B : ℤ} {canonical : ℤ → ℚ → ℚ → ℝ}

def sequence (A B : ℤ) (x : ℚ) (n : ℕ) : ℝ :=
  logHeight ((double A B)^[n] ![x, 1])

theorem sequence_zero (A B : ℤ) (x : ℚ) :
    sequence A B x 0 = log (naive x) := log_naive x

theorem uniform (h : 4*A^3 + 27*B^2 ≠ 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x : ℚ, ∀ n : ℕ,
      |sequence A B x (n+1) - 4 * sequence A B x n| ≤ C := by
  obtain ⟨C, hc, hh⟩ := bounded h
  refine ⟨C, hc, ?_⟩
  intro x n
  unfold sequence
  rw [Function.iterate_succ_apply']
  exact hh _

/-- The canonical normalization on the x-line. Each twist has the same
duplication quartics. This predicate only identifies the limit. -/
def Normalized (A B : ℤ) (canonical : ℤ → ℚ → ℚ → ℝ) : Prop :=
  ∀ d : ℤ, Squarefree d → ∀ x y : ℚ, y ≠ 0 → (d:ℚ) * y^2 = cubic A B x →
    Tendsto (fun n : ℕ ↦ ((1:ℝ)/4)^n * sequence A B x n) atTop (𝓝 (2 * canonical d x y))

theorem estimate {C L : ℝ} {a : ℕ → ℝ} (hc : 0 ≤ C) (h : ∀ n, |a (n+1) - 4 * a n| ≤ C)
    (hl : Tendsto (fun n : ℕ ↦ ((1:ℝ)/4)^n * a n) atTop (𝓝 L)) :
    |L - a 0| ≤ C / 3 := by
  have bound (n : ℕ) :
      |((1:ℝ)/4)^n * a n - a 0| ≤ C/3 * (1-((1:ℝ)/4)^n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ]
      obtain ⟨h₁, h₂⟩ := abs_le.mp (h n)
      have hm : 0 ≤ ((1:ℝ)/4)^n := by positivity
      have hm₁ := mul_le_mul_of_nonneg_left h₁ hm
      have hm₂ := mul_le_mul_of_nonneg_left h₂ hm
      obtain ⟨ih₁, ih₂⟩ := abs_le.mp ih
      exact abs_le.mpr ⟨by linarith only [ih₁, hm₁], by linarith only [ih₂, hm₂]⟩
  apply le_of_tendsto ((hl.sub_const (a 0)).abs)
  filter_upwards with n
  refine (bound n).trans ?_
  exact mul_le_of_le_one_right (by positivity) (sub_le_self _ (by positivity))

theorem comparison (h : 4*A^3 + 27*B^2 ≠ 0) (hn : Normalized A B canonical) :
    HeightComparison A B canonical := by
  obtain ⟨C, hc, hu⟩ := uniform h
  refine ⟨C/3, by positivity, ?_⟩
  intro d hd x y hy he
  have hl := estimate hc (hu x) (hn d hd x y hy he)
  rw [sequence_zero] at hl
  linarith only [(abs_le.mp hl).1]

end BeyondBox.TwistKummer.Duplication
