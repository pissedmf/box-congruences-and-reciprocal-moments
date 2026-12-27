module

public import BeyondBox.TwistKummer.Limit
public import BeyondBox.TwistParameters.Potential

/-!
# A common x-line height for all signed twists
-/

@[expose] public section

noncomputable section

open Real Filter Topology BeyondBox.TwistParameters
open scoped Classical

namespace BeyondBox.TwistKummer

namespace Duplication

variable {A B : ℤ}

def defect (A B : ℤ) (x : ℚ) (n : ℕ) : ℝ :=
  sequence A B x (n+1) - 4 * sequence A B x n

/-- The function is normalized by the projective limit. On the twist
d y² = f(x), d disappears because the duplication law on x is unchanged. -/
def canonical (A B : ℤ) (_d : ℤ) (x _y : ℚ) : ℝ :=
  Green.potential (sequence A B x 0) (defect A B x) / 2

theorem canonical_limit (h : 4*A^3 + 27*B^2 ≠ 0) (d : ℤ) (x y : ℚ) :
    Tendsto (fun n : ℕ ↦ ((1:ℝ)/4)^n * sequence A B x n) atTop
      (𝓝 (2 * canonical A B d x y)) := by
  obtain ⟨C, _, hc⟩ := uniform h
  rw [canonical, show ∀ z : ℝ, 2 * (z/2) = z from fun z ↦ by ring]
  exact Green.limit (sequence A B x) (defect A B x)
    (fun k ↦ by
      unfold defect
      ring) (hc x)

theorem canonical_comparison (h : 4*A^3 + 27*B^2 ≠ 0) :
    HeightComparison A B (canonical A B) :=
  comparison h fun d _ x y _ _ ↦ canonical_limit h d x y

/-- The two-sided uniform comparison and the exact signed-twist floor. -/
theorem bounds (h : 4*A^3 + 27*B^2 ≠ 0) :
    ∃ D : ℝ, 0 ≤ D ∧ ∀ d : ℤ, Squarefree d → ∀ x y : ℚ, y ≠ 0 →
      (d:ℚ) * y^2 = cubic A B x →
      |2 * canonical A B d x y - log (naive x)| ≤ D ∧
      log |(d:ℝ)| / 8 - (log (1 + |(A:ℝ)| + |(B:ℝ)|) + 4*D) / 8 ≤
        canonical A B d x y := by
  obtain ⟨C, hc, hu⟩ := uniform h
  refine ⟨C/3, by positivity, ?_⟩
  intro d hd x y hy he
  have ht := estimate hc (hu x) (canonical_limit h d x y)
  rw [sequence_zero] at ht
  exact ⟨ht, height_floor hd hy he (by linarith only [(abs_le.mp ht).1])⟩

theorem exceptional (h : 4*A^3 + 27*B^2 ≠ 0) :
    {d : ℤ | Squarefree d ∧ ∃ x y : ℚ, y ≠ 0 ∧ (d:ℚ) * y^2 = cubic A B x ∧
      canonical A B d x y = 0}.Finite := by
  obtain ⟨C, _, hc⟩ := canonical_comparison h
  refine (finite_low_twists A B C).subset ?_
  rintro d ⟨hd, x, y, hy, he, hz⟩
  exact ⟨hd, x, y, hy, he, by simpa [hz] using hc d hd x y hy he⟩

end Duplication

end BeyondBox.TwistKummer
