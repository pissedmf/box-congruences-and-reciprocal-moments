module

public import BeyondBox.FieldParameters.Volume
public import Mathlib.Data.Set.Card
public import Mathlib.Data.Int.ModEq

/-!
# The unrestricted translated-lattice estimate in ordinary coordinates
-/

@[expose] public section

noncomputable section

open Finset
open scoped Classical

namespace BeyondBox.FieldParameters

open MeasureTheory BranchFactors

namespace Volume

def realPoint (z : ℤ × ℤ) : ℝ × ℝ := (z.1,z.2)

def lattice (f : ℝ × ℝ → ℝ) (L Y : ℝ) (n r s : ℕ) : Set (ℤ × ℤ) :=
  {z | realPoint z ∈ domain f L Y ∧ z.1 ≡ r [ZMOD n] ∧ z.2 ≡ s [ZMOD n]}

/-- Barroero and Widmer, Counting lattice points and o-minimal structures,
Theorem 1.3 applied to all positive levels of a fixed semialgebraic family,
the lattice n times the square lattice, and arbitrary translates.
This input does not count primitive points or impose any arithmetic tests. -/
def BarroeroWidmer (f : ℝ × ℝ → ℝ) : Prop :=
  ∃ D : ℝ, 0 ≤ D ∧ ∀ L : ℝ, 1 ≤ L → ∀ Y : ℝ, 0 < Y →
    ∀ n : ℕ, 0 < n → ∀ r s : ℕ,
      |((lattice f L Y n r s).ncard:ℝ) - volume.real (domain f L Y) / (n:ℝ)^2| ≤
        D * (1 + L / n)

variable {B : ℕ} {T Y θ : ℝ} {f : ℝ × ℝ → ℝ} {G : Region θ}

theorem scaled_radius (hT : 0 < T) (hY : 0 < Y) :
    P T / (T * Y ^ (1 / (B:ℝ))) = Real.sqrt (T ^ (2*δ) / Y ^ (2 / (B:ℝ))) := by
  have hy : 0 < Y ^ (1 / (B:ℝ)) := by positivity
  have he : (Y ^ (1 / (B:ℝ))) ^ 2 = Y ^ (2 / (B:ℝ)) := by
    rw [← Real.rpow_mul_natCast hY.le]
    push_cast
    ring_nf
  have ht : T ^ (2 * δ) = (T ^ δ) ^ 2 := by
    rw [← Real.rpow_mul_natCast hT.le]
    push_cast
    rw [mul_comm]
  rw [P, Real.rpow_add hT, Real.rpow_one, mul_div_mul_left _ _ hT.ne',
    ht, ← he, ← div_pow, Real.sqrt_sq (by positivity)]

theorem scaled_area (h : Homogeneous f B) (hb : 0 < B) (hT : 0 < T) (hY : 0 < Y)
    (hc : ∀ y, G.cap y = volume.real (clip f (Real.sqrt y))) :
    volume.real (domain f (P T) (T ^ (B:ℝ) * Y)) = G.area T (Y ^ (2 / (B:ℝ))) := by
  let r := T * Y ^ (1 / (B:ℝ))
  have hr : 0 < r := by unfold r; positivity
  have he : T ^ (B:ℝ) * Y = r ^ B := by
    unfold r
    rw [mul_pow, ← Real.rpow_mul_natCast hY.le,
      div_mul_cancel₀ _ (by positivity : (B:ℝ) ≠ 0), Real.rpow_one, Real.rpow_natCast]
  have hs : r ^ 2 = T ^ 2 * Y ^ (2 / (B:ℝ)) := by
    unfold r
    rw [mul_pow, ← Real.rpow_mul_natCast hY.le]
    push_cast
    ring_nf
  rw [he, scale h _ hr, hs, Region.area, hc]
  rw [show P T / r = _ from scaled_radius hT hY]

end Volume

end BeyondBox.FieldParameters
