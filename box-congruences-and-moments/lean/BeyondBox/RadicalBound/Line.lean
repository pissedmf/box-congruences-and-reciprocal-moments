module

public import BeyondBox.RadicalBound.Form
public import BeyondBox.RadicalBound.Source

/-!
# From the degree and reduced divisor to the pointwise input
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.RadicalBound

open Real BoxMoments.Geometry

variable {A : Type} {height : A → ℝ} {F : A → ℕ} {n j s r : ℕ} {u : Form height F n}

/-- The line model, its affine chart and boundary spread. Here `r` counts the reduced geometric boundary points. The two class
identifications specify the degrees of the ample and log canonical
divisors, with no numerical height comparisons as assumptions. -/
structure LinePresentation (u : Form height F n) (r : ℕ) where
  Y : FixedPair
  model : BoxMoments.Vojta.Presentation Y
  point : A → InteriorPoint Y.π Y.D
  inverse : Affine Y 1
  identifies : ∀ x (h : MvPolynomial.eval (fun _ : Fin 1 => u.coord x) inverse.d ≠ 0),
    point x = inverse.point ⟨MvPolynomial.eval (fun _ : Fin 1 => u.coord x), h⟩
  contact : ∀ x, ∀ p ∈ Y.contacts (point x), u.reduces p x
  size : ℕ
  theory : BoxMoments.Birational.Theory A (Fin size)
  hyperplane : Hyperplane theory u id
  ample : Bundle theory (fun x => Y.hA (point x))
  canonical : Bundle theory (fun x => Y.hKD (point x))
  ample_class : ample.divisor = hyperplane.divisor
  canonical_class : canonical.divisor = ((r : ℤ) - 2) • hyperplane.divisor

namespace LinePresentation

variable (L : LinePresentation u r)

theorem ample_le : ∃ B : ℝ, ∀ x, L.Y.hA (L.point x) ≤ log (height x) + B := by
  obtain ⟨B, -, h⟩ := L.ample.upper L.hyperplane.bundle L.ample_class
  exact ⟨B, h⟩

theorem canonical_le (hd : (r : ℤ) - 2 = (n : ℤ) - j) : ∃ B : ℝ, ∀ x,
    ((n : ℝ) - j) * log (height x) ≤ L.Y.hKD (L.point x) + B := by
  have hclass := L.canonical_class
  rw [hd] at hclass
  obtain ⟨B, -, h⟩ := (L.hyperplane.bundle.multiple ((n : ℤ) - j)).upper
    L.canonical hclass.symm
  exact ⟨B, fun x => by simpa only [Int.cast_sub, Int.cast_natCast, id_eq] using h x⟩

def line (hd : (r : ℤ) - 2 = (n : ℤ) - j) : Line height F n j where
  Y := L.Y
  point := L.point
  chart := Pair.chart u.rep u.injective u.primitive
  inverse := L.inverse
  identifies := L.identifies
  cost := max (L.canonical_le hd).choose L.ample_le.choose
  canonical x := ((L.canonical_le hd).choose_spec x).trans (add_le_add_right (le_max_left _ _) _)
  ample x := (L.ample_le.choose_spec x).trans (add_le_add_right (le_max_right _ _) _)
  contacts x _ hp := u.contact (L.Y.prime _ _ hp) (L.contact x _ hp)

end LinePresentation

/-- The domain of the fixed inverse chart on the product of lines.
Its denominator can contain all nonzero-coordinate conditions and any
chosen equation excluding the original diagonal. -/
abbrev Domain {Y : FixedPair} (u : Form height F n) (U : Affine Y s) :=
  {t : Fin s → A // MvPolynomial.eval (u.coord ∘ t) U.d ≠ 0}

namespace Domain

variable {Y : FixedPair} {U : Affine Y s}

def tuple (z : Domain u U) : Fin s → A := z.val

def point (z : Domain u U) : InteriorPoint Y.π Y.D :=
  U.point ⟨MvPolynomial.eval (u.coord ∘ z.val), z.property⟩

theorem log_sum (z : Domain u U) :
    inputHeight (u.coord ∘ z.val) = ∑ i, log (height (z.val i)) := by
  simp only [inputHeight, Function.comp_apply, u.logHeight]

end Domain

end BeyondBox.RadicalBound
