module

public import BeyondBox.GranvilleTwists.RationalGroup
public import BeyondBox.GranvilleTwists.Lattice

/-!
# The fixed double cover and the empty-boundary height inequality
-/

@[expose] public section

noncomputable section

open Polynomial Finset
open scoped Classical

namespace BeyondBox.GranvilleTwists

abbrev RPair (f : ℤ[X]) (k : ℕ) := RArg f (2*k) × RArg f (2*k)

/-- Rational points above active directions, recorded using the chosen
primitive representatives. The resolution is unchanged on this open. -/
abbrev DoublePoint (f : ℤ[X]) (k : ℕ) :=
  {w : RPair f k × ℤ // w.2^2 = rValue f (2*k) w.1.1 * rValue f (2*k) w.1.2}

variable {f : ℤ[X]} {k : ℕ}

def pairHeight (z : RPair f k) : ℝ := max (rHeight z.1) (rHeight z.2)

/-- Geometric inputs on a single fixed surface. `proper E` means
containment in a proper Zariski-closed set of the model. The two height
comparisons express the canonical class formula and a projective upper
bound on this open. -/
structure CoverHeights (f : ℤ[X]) (k : ℕ) where
  proper : Set (DoublePoint f k) → Prop
  canonical : DoublePoint f k → ℝ
  ample : DoublePoint f k → ℝ
  lower : ∃ C : ℝ, ∀ w, ((k:ℝ)-2)*Real.log (pairHeight w.val.1) ≤ canonical w + C
  upper : ∃ a : ℕ, 0 < a ∧ ∀ w, ample w ≤ (a:ℝ)*(1 + Real.log (pairHeight w.val.1))

/-- The required instance of Vojta with empty boundary on the smooth
model of the double cover. -/
def EmptyBoundary (Y : CoverHeights f k) : Prop :=
  ∀ ε : ℚ, 0 < ε → ∃ E : Set (DoublePoint f k), Y.proper E ∧
    ∃ C : ℝ, ∀ w ∉ E, Y.canonical w ≤ (ε:ℝ) * Y.ample w + C

theorem CoverHeights.bounded (Y : CoverHeights f k) (V : EmptyBoundary Y)
    (hk : 3 ≤ k) (hH : ∀ x : RArg f (2*k), 1 ≤ rHeight x) :
    ∃ E : Set (DoublePoint f k), Y.proper E ∧
      ∃ B : ℝ, ∀ w ∉ E, pairHeight w.val.1 ≤ B := by
  obtain ⟨C,hK⟩ := Y.lower
  obtain ⟨a,ha,hA⟩ := Y.upper
  let ε := 1/(2*(a:ℚ))
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨E,hE,D,hV⟩ := V ε he
  have he' : 0 < (ε:ℝ) := by exact_mod_cast he
  have heq : (ε:ℝ)*a = 1/2 := by
    unfold ε
    push_cast
    field_simp
  refine ⟨E,hE,Real.exp (1+2*(C+D)), ?_⟩
  intro w hw
  have h₁ : 1 ≤ pairHeight w.val.1 := (hH w.val.1.1).trans (le_max_left _ _)
  have h₂ : 1 ≤ (k:ℝ) - 2 := by
    have : (3:ℝ) ≤ k := by exact_mod_cast hk
    linarith
  have h₃ := mul_le_mul_of_nonneg_left (hA w) he'.le
  rw [← mul_assoc, heq] at h₃
  have h₄ := le_mul_of_one_le_left (Real.log_nonneg h₁) h₂
  rw [← Real.log_le_iff_le_exp (zero_lt_one.trans_le h₁)]
  linarith only [h₄, hK w, h₃, hV w hw]

end BeyondBox.GranvilleTwists
