module

public import BeyondBox.MovingObstruction.Scale

/-!
# The three-radius test at an arbitrary center
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.MovingObstruction

variable {α C t s x y d : ℝ} {q N : ℕ} {a b : ℤ}

/-- A closed symmetric interval interpreted modulo one. -/
def Hits (x y d : ℝ) : Prop := ∃ z : ℤ, |x - y - z| ≤ d

/-- Two points shadowing the same translated integer lattice must shadow
the same integer when they lie in these two windows. -/
theorem same_integer {u v : ℝ} (hlo : 1 / 16 ≤ d) (hhi : d ≤ 1 / 8)
    (hu : |u| ≤ d) (hv : |v| ≤ 4 * d)
    (ha : |u - (a - y)| ≤ 1 / 100) (hb : |v - (b - y)| ≤ 1 / 100) :
    |v| < 2 * d := by
  rw [abs_le] at hu hv ha hb
  have he : a = b := by
    have h : |((a - b : ℤ) : ℝ)| < 1 := by
      rw [Int.cast_sub, abs_lt]
      constructor <;> linarith
    by_contra hne
    exact h.not_ge (by exact_mod_cast Int.one_le_abs (sub_ne_zero.mpr hne))
  subst b
  rw [abs_lt]
  constructor <;> linarith

theorem grid_translate (y : ℝ) (z : ℤ) (h : ∃ m : ℤ, |(q : ℝ) * x - m| ≤ 1 / 100) :
    ∃ a : ℤ, |(q : ℝ) * (x - y - z) - (a - (q : ℝ) * y)| ≤ 1 / 100 := by
  obtain ⟨m, hm⟩ := h
  refine ⟨m - q * z, ?_⟩
  push_cast
  rw [show (q : ℝ) * (x - y - z) - (m - q * z - (q : ℝ) * y) = q * x - m by ring]
  exact hm

/-- If the inner interval is occupied, the annulus from twice to four
times the radius is empty. Both edge circles are excluded. -/
theorem Grid.squeeze (h : Grid α C t s N) (y : ℝ)
    (ha : |(a : ℝ)| ≤ C * (N : ℝ) ^ 2) (hb : |(b : ℝ)| ≤ C * (N : ℝ) ^ 2)
    (h₁ : Hits (α * a) y (s * (N : ℝ) ^ (-t)))
    (h₄ : Hits (α * b) y (4 * s * (N : ℝ) ^ (-t))) :
    ∃ z : ℤ, |α * b - y - z| < 2 * s * (N : ℝ) ^ (-t) := by
  obtain ⟨q, hq, hlo, hhi, hg⟩ := h
  obtain ⟨z, hz⟩ := h₁
  obtain ⟨w, hw⟩ := h₄
  obtain ⟨m, hm⟩ := grid_translate y z (hg a ha)
  obtain ⟨n, hn⟩ := grid_translate y w (hg b hb)
  have hp : 0 < (q : ℝ) := by positivity
  have hleft := mul_le_mul_of_nonneg_left hz hp.le
  have hright := mul_le_mul_of_nonneg_left hw hp.le
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp] at hleft hright
  rw [mul_assoc (4 : ℝ), mul_left_comm (q : ℝ) 4] at hright
  have he := same_integer hlo hhi hleft hright hm hn
  rw [abs_mul, abs_of_pos hp, mul_left_comm 2, ← mul_assoc 2] at he
  exact ⟨w, lt_of_mul_lt_mul_left he hp.le⟩

variable {ι : Type*}

/-- Filtering the index set keeps repeated frequencies with their multiplicities. -/
def selected (S : Finset ι) (w : ι → ℤ) (α y d : ℝ) : Finset ι :=
  S.filter fun i => Hits (α * w i) y d

/-- The dichotomy holds simultaneously for all centers, with no lower
bound on the size of the finite index set. -/
theorem Grid.dichotomy (h : Grid α C t s N) (hs : 0 < s)
    {S : Finset ι} {w : ι → ℤ} (hw : ∀ i ∈ S, |(w i : ℝ)| ≤ C * (N : ℝ) ^ 2)
    (y : ℝ) :
    selected S w α y (s * (N : ℝ) ^ (-t)) = ∅ ∨
    selected S w α y (2 * s * (N : ℝ) ^ (-t)) =
      selected S w α y (4 * s * (N : ℝ) ^ (-t)) := by
  by_cases he : (selected S w α y (s * (N : ℝ) ^ (-t))).Nonempty
  · right
    obtain ⟨i, hi⟩ := he
    obtain ⟨hiS, h₁⟩ := mem_filter.mp hi
    apply filter_congr
    intro j hj
    constructor
    · rintro ⟨z, hz⟩
      exact ⟨z, hz.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))⟩
    intro h₄
    obtain ⟨z, hz⟩ := h.squeeze y (hw i hiS) (hw j hj) h₁ h₄
    exact ⟨z, hz.le⟩
  exact Or.inl (not_nonempty_iff_eq_empty.mp he)

end BeyondBox.MovingObstruction
