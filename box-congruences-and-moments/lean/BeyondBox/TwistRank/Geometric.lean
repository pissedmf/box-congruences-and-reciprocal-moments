module

public import BeyondBox.TwistRank.Kummer
public import BeyondBox.TwistRank.Nonsingular
public import BeyondBox.TwistKummer.Concrete

/-!
# The canonical height and elliptic group on every monic integral cubic
-/

@[expose] public section

noncomputable section

open Finset Filter
open scoped Classical

namespace BeyondBox.TwistRank

open TwistKummer.Geometric

variable {E : Type*} [AddCommGroup E]

def Heights.pull (H : Heights E) (f : Cubic) : Heights E where
  point d x y := H.point d (f.shortX x) (27*y)
  canonical d x y := H.canonical d (f.shortX x) (27*y)
  odd := by intro d x y; rw [mul_neg,H.odd]

theorem Heights.ext (H H' : Heights E)
    (p : ∀ d x y, H.point d x y = H'.point d x y)
    (c : ∀ d x y, H.canonical d x y = H'.canonical d x y) : H = H' := by
  have hp : H.point = H'.point := by funext d x y; exact p _ _ _
  have hc : H.canonical = H'.canonical := by funext d x y; exact c _ _ _
  cases H
  cases H'
  cases hp
  cases hc
  rfl

theorem Heights.pull_short (H : Heights E) (f : Cubic) : (H.pull f).short f = H := by
  have hx (x : ℚ) : f.shortX (f.recover x) = x := by
    unfold Cubic.shortX Cubic.recover
    ring
  have hy (y : ℚ) : 27*(y/27) = y := by ring
  apply Heights.ext <;> intro d x y <;> simp only [pull,short,hx,hy]

theorem Cubic.short_discriminant (f : Cubic) :
    4*f.shortA^3 + 27*f.shortB^2 = -531441*f.discriminant := by
  unfold shortA shortB discriminant
  ring

theorem Cubic.good_short (f : Cubic) (hf : f.discriminant ≠ 0) :
    4*f.shortA^3 + 27*f.shortB^2 ≠ 0 := by
  rw [f.short_discriminant]
  exact mul_ne_zero (by norm_num) hf

def geometricHeight {a b : ℤ} (h : 4*a^3+27*b^2 ≠ 0) : Heights (curve a b).Point where
  point := point h
  odd := point_neg h
  canonical := TwistKummer.Duplication.canonical a b

def arithmeticHeight (f : Cubic) (hf : f.discriminant ≠ 0) :
    Heights (curve f.shortA f.shortB).Point :=
  (geometricHeight (f.good_short hf)).pull f

theorem evaluation_eq (f : Cubic) (hf : f.discriminant ≠ 0) :
    (arithmeticHeight f hf).evaluation f = evaluate (f.good_short hf) := by
  exact congrArg (fun H : Heights (curve f.shortA f.shortB).Point =>
    (⟨H.point,H.odd⟩ : TwistKummer.Evaluation (curve f.shortA f.shortB).Point))
    ((geometricHeight (f.good_short hf)).pull_short f)

theorem comparison_height (f : Cubic) (hf : f.discriminant ≠ 0) :
    TwistKummer.HeightComparison f.shortA f.shortB
      ((arithmeticHeight f hf).short f).canonical := by
  rw [arithmeticHeight,Heights.pull_short]
  exact TwistKummer.Duplication.canonical_comparison (f.good_short hf)

/-- R counts integers. Each qualifying integer appears once, regardless
of the number of independent tuples witnessing it. -/
def R (f : Cubic) (hf : f.discriminant ≠ 0) (r : ℕ) (pos : Bool) (c X : ℝ) : ℝ :=
  count (twists (arithmeticHeight f hf) f r pos c) X

end BeyondBox.TwistRank
