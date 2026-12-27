module

public import BeyondBox.TwistLogTest.Grid
public import Mathlib.Data.Nat.Sqrt

/-!
# The split quartic, primitive pairs and the moving twist count
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.TwistLogTest

/-- The four factors after dividing out the fixed content 6. -/
def factors (u b : ℕ) : Quad := (b,b+4*u,b+6*u,b+12*u)

/-- The four residual factors after removing their assigned squares. -/
def quotients (v : Quad) (u b : ℕ) : Quad :=
  (b/v.1^2,(b+4*u)/v.2.1^2,(b+6*u)/v.2.2.1^2,(b+12*u)/v.2.2.2^2)

def sf (v : Quad) : Prop := Squarefree v.1 ∧ Squarefree v.2.1 ∧
  Squarefree v.2.2.1 ∧ Squarefree v.2.2.2

/-- An integral approximation to the natural scale U√m. -/
def side (U m : ℕ) := U * Nat.sqrt m

abbrev Vec := ℕ × ℕ

structure Cell (W U : ℕ) (v : Quad) (x : Vec) : Prop where
  row_range : W * side U (modulus v) ≤ x.1 ∧ x.1 ≤ 2*W*side U (modulus v)
  col_range : W * side U (modulus v) ≤ x.2 ∧ x.2 ≤ 2*W*side U (modulus v)
  primitive : Primitive W x.1 x.2
  assigned : fits v x.1 x.2
  exact_parts : sf (quotients v x.1 x.2)

/-- Primitive points in the box with the exact prescribed square parts. -/
def cells (W U : ℕ) (v : Quad) : Finset Vec :=
  let T := 2 * W * side U (modulus v)
  (Icc 0 T ×ˢ Icc 0 T).filter (Cell W U v)

abbrev Seed := Quad × Vec

/-- Ordered assignments paired with all admissible primitive points. -/
def samples (W U Y : ℕ) : Finset Seed := bundle (packs W Y) (cells W U)

lemma sample_mem {W U Y : ℕ} {s : Seed} (hs : s ∈ samples W U Y) :
    Pack W Y s.1 ∧ Cell W U s.1 s.2 := by
  obtain ⟨hv,hx⟩ := mem_bundle.mp hs
  exact ⟨pack_properties hv,(mem_filter.mp hx).2⟩

/-- Return to the numerator and denominator of the elliptic x-coordinate. -/
def vector (s : Seed) : Vec := (12*s.2.1 + 2*s.2.2, s.2.2)

def quartic (z : Vec) := z.1 * z.2 * (z.1-z.2) * (z.1+z.2)

def twist (s : Seed) := 6 * modulus (quotients s.1 s.2.1 s.2.2)

/-- Direction data used in the determinant estimate and the height comparison. -/
structure Direction (z : Vec) : Prop where
  den : 0 < z.2
  cone : 3*z.2 < z.1
  cop : z.1.Coprime z.2

lemma Direction.positive {z : Vec} (h : Direction z) : 0 < z.1 := by
  have := h.cone
  omega

structure Controlled (W U : ℕ) (s : Seed) : Prop where
  dir : Direction (vector s)
  low : U ≤ (vector s).1
  high : (vector s).1 ≤ 32*W*side U (modulus s.1)
  squarefree : Squarefree (twist s)
  lower : U^4 ≤ twist s
  upper : twist s ≤ (32*W*U)^4
  relation : quartic (vector s) = modulus s.1 ^ 2 * twist s

abbrev Height := ℕ → ℚ → ℚ → ℝ

/-- Le Boudec, Lemma 3, in the positive coprime chart used below. -/
def LeBoudecHeight (h : Height) (K : ℝ) : Prop :=
  ∀ d : ℕ, Squarefree d → ∀ a b : ℕ, 0 < b → b ≤ a → a.Coprime b →
    ∀ t : ℚ, d*t^2 = (a/(b:ℚ))^3 - a/(b:ℚ) →
      |h d (a/(b:ℚ)) t - Real.log a / 2| ≤ K

def eligible (h : Height) (α : ℝ) (d : ℕ) : Prop :=
  Squarefree d ∧ ∃ x t : ℚ, d*t^2 = x^3-x ∧ 0 < h d x t ∧
    h d x t ≤ (1/8 + α) * Real.log d

def twists (h : Height) (α X : ℝ) : Finset ℕ :=
  (Icc 1 ⌊X⌋₊).filter (eligible h α)

/-- Count of positive squarefree twists, with the threshold varying with d. -/
def count (h : Height) (α X : ℝ) : ℝ := (twists h α X).card

def cutoff (W n y : ℕ) : ℕ := (32*W*y^(4*n))^4

end BeyondBox.TwistLogTest
