module

public import BeyondBox.TwistRank.Models
public import BeyondBox.TwistRank.Support
public import Mathlib.Data.Int.Interval
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Data.Rat.Squarefree

/-!
# The signed and positive distinct-twist counts
-/

@[expose] public section

noncomputable section

open Polynomial Finset Filter
open scoped Classical

namespace BeyondBox.TwistRank

variable {E : Type*} [AddCommGroup E] {r : ℕ}

/-- Coordinates are evaluated in a common geometric group by untwisting.
The canonical height normalization is external arithmetic data. -/
structure Heights (E : Type*) [AddCommGroup E] where
  point : ℤ → ℚ → ℚ → E
  odd : ∀ d x y, point d x (-y) = -point d x y
  canonical : ℤ → ℚ → ℚ → ℝ

def independent (H : Heights E) (d : ℤ) (x y : Fin r → ℚ) : Prop :=
  ∀ a : Fin r → ℤ, ∀ n : ℕ, n ≠ 0 →
    n • (∑ i, a i • H.point d (x i) (y i)) = 0 → ∀ i, a i = 0

theorem independent.nonzero {H : Heights E} {d : ℤ} {x y : Fin r → ℚ}
    (h : independent H d x y) (i : Fin r) : y i ≠ 0 := by
  intro hy
  have ht := H.odd d (x i) (y i)
  rw [hy, neg_zero] at ht
  have he : (2 : ℕ) • H.point d (x i) (y i) = 0 := by
    rw [hy,two_nsmul]
    calc
      _ = -H.point d (x i) 0 + H.point d (x i) 0 :=
        congrArg (fun t => t + H.point d (x i) 0) ht
      _ = 0 := neg_add_cancel _
  have ha := h (fun j => if i = j then 1 else 0) 2 (by decide) (by simpa using he) i
  simp at ha

def qualifies (H : Heights E) (f : Cubic) (pos : Bool) (c X : ℝ)
    (d : ℤ) (x y : Fin r → ℚ) : Prop :=
  Squarefree d ∧ (pos = true → 0 < d) ∧
  (∀ i, (d : ℚ) * y i ^ 2 = f.form (x i) 1) ∧
  (∀ i, y i ≠ 0) ∧ independent H d x y ∧
  ∀ i, H.canonical d (x i) (y i) ≤ c * Real.log X

def twists (H : Heights E) (f : Cubic) (r : ℕ) (pos : Bool) (c X : ℝ) : Finset ℤ :=
  (Icc (-⌊X⌋) ⌊X⌋).filter fun d => ∃ x y : Fin r → ℚ, qualifies H f pos c X d x y

theorem mem_twists {H : Heights E} {f : Cubic} {pos : Bool} {c X : ℝ} {d : ℤ} :
    d ∈ twists H f r pos c X ↔ |(d:ℝ)| ≤ X ∧
      ∃ x y : Fin r → ℚ, qualifies H f pos c X d x y := by
  rw [twists, mem_filter, mem_Icc]
  refine and_congr ?_ Iff.rfl
  rw [neg_le, Int.le_floor, Int.le_floor, Int.cast_neg, abs_le, neg_le]

variable {f : Cubic} {F : ℚ[X]}

def SectionMap.abscissa (m : SectionMap f F) (t : ℚ) : ℚ := m.A.eval t / m.B.eval t

def SectionMap.ordinate (m : SectionMap f F) (t u : ℚ) : ℚ :=
  u * (derivative m.A * m.B - m.A * derivative m.B).eval t /
    ((m.B.eval t)^2 * m.L.eval t)

theorem SectionMap.on_twist (m : SectionMap f F) (t u : ℚ) (d : ℤ)
    (hB : m.B.eval t ≠ 0) (hL : m.L.eval t ≠ 0)
    (hu : F.eval t = (d : ℚ)*u^2) :
    (d : ℚ)*(m.ordinate t u)^2 = f.form (m.abscissa t) 1 := by
  have h := congrArg (Polynomial.eval t) m.equation
  simp only [Cubic.form,eval_mul,eval_add,eval_sub,eval_pow,eval_intCast,hu] at h
  unfold ordinate abscissa Cubic.form
  rw [eval_sub,eval_mul,eval_mul]
  field_simp
  linear_combination -h

end BeyondBox.TwistRank
